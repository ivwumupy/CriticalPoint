module

public import CriticalPoint.Geometry.FlatAtlasDevelopment
public import CriticalPoint.Geometry.FlatChartTransition
public import CriticalPoint.RevisedStatements
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Tactic

/-! Smoothness and metric pullback of the Euclidean development in §5.4. -/

public section
open Bundle Filter Function Metric Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

omit [IsManifold model ∞ M] in
private theorem localDiffeomorphAt_congr {f p : Plane → M} {z : Plane}
    (hf : IsLocalDiffeomorphAt model model ∞ f z) (he : p =ᶠ[𝓝 z] f) :
    IsLocalDiffeomorphAt model model ∞ p z := by
  obtain ⟨φ, hz, hφ⟩ := hf
  obtain ⟨U, hUsub, hU, hzU⟩ := _root_.mem_nhds_iff.mp he
  let q := φ.toOpenPartialHomeomorph.restrOpen U hU
  let ψ : PartialDiffeomorph model model Plane M ∞ := {
    q with
    contMDiffOn_toFun := φ.contMDiffOn_toFun.mono inter_subset_left
    contMDiffOn_invFun := φ.contMDiffOn_invFun.mono inter_subset_left }
  exact ⟨ψ, ⟨hz, hzU⟩, fun x hx ↦ (hUsub hx.2).trans (hφ hx.1)⟩

/-- In a developed metric chart, the developing map is a local diffeomorphism
whose pullback metric is the prescribed conformal multiple of Euclidean space. -/
theorem DevelopsEuclideanDisks.metric_on_image (g : SmoothMetric M) (v : M → ℝ)
    {A : Set (OpenPartialHomeomorph M Plane)} (hA : ∀ c ∈ A, IsFlatMetricChart g v c)
    {p : Plane → M} (hcover : ∀ z, ∃ c ∈ A, p z ∈ c.source) {r : ℝ} (hr : 0 < r)
    (hp : DevelopsEuclideanDisks A r p) :
    IsLocalDiffeomorph model model ∞ p ∧
      ∀ z a b : Plane,
        let D := mfderiv model model p z
        let ι := (NormedSpace.fromTangentSpace z).symm
        g.inner (p z) (D (ι a)) (D (ι b)) = Real.exp (-2 * v (p z)) * inner ℝ a b := by
  suffices ∀ z, IsLocalDiffeomorphAt model model ∞ p z ∧
      ∀ a b : Plane, g.inner (p z)
        (mfderiv model model p z ((NormedSpace.fromTangentSpace z).symm a))
        (mfderiv model model p z ((NormedSpace.fromTangentSpace z).symm b)) =
        Real.exp (-2 * v (p z)) * inner ℝ a b from ⟨fun z ↦ (this z).1, fun z ↦ (this z).2⟩
  intro z
  obtain ⟨c, hc, hz⟩ := hcover z
  obtain ⟨ρ, hρ, hB⟩ := Metric.isOpen_iff.mp c.open_target (c (p z)) (c.map_source hz)
  let s := min ρ r
  have hs : 0 < s := lt_min hρ hr
  obtain ⟨L, hL⟩ := hp c hc z hz s hs (min_le_right ..)
    ((ball_subset_ball (min_le_left ..)).trans hB)
  let F (w : Plane) := c (p z) + L (w - z)
  have hF : F z = c (p z) := by simp [F]
  have he : p =ᶠ[𝓝 z] c.symm ∘ F := by
    filter_upwards [ball_mem_nhds z hs] with w hw
    simpa [F, Function.comp_def] using hL (w-z) (by simpa [mem_ball, dist_eq_norm] using hw)
  let φ : PartialDiffeomorph model model M Plane ∞ := {
    c with
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (hA c hc).1
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (hA c hc).1 }
  have hi : IsLocalDiffeomorphAt model model ∞ c.symm (F z) :=
    φ.symm.isLocalDiffeomorphAt model model ∞ (hF ▸ c.map_source hz)
  let E : Diffeomorph model model Plane Plane ∞ :=
    { toFun := F, invFun := fun w ↦ L.symm (w - c (p z)) + z
      left_inv := fun w ↦ by simp [F]
      right_inv := fun w ↦ by simp [F]
      contMDiff_toFun := by apply ContDiff.contMDiff; dsimp [F]; fun_prop
      contMDiff_invFun := by
        change ContMDiff model model ∞ (fun w : Plane ↦ L.symm (w - c (p z)) + z)
        apply ContDiff.contMDiff
        fun_prop }
  have hD : HasFDerivAt F L.toContinuousLinearEquiv.toContinuousLinearMap z := by
    simpa [F] using (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const z)).const_add (c (p z))
  refine ⟨localDiffeomorphAt_congr ((E.isLocalDiffeomorph z).comp model M hi) he, ?_⟩
  intro a b
  have hDp := he.mfderiv_eq (I := model) (I' := model)
  rw [mfderiv_comp z (hi.mdifferentiableAt (by simp)) hD.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, hD.fderiv] at hDp
  have hd (w : Plane) : mfderiv model model p z ((NormedSpace.fromTangentSpace z).symm w) =
      mfderiv model model c.symm (F z) ((NormedSpace.fromTangentSpace (F z)).symm (L w)) :=
    DFunLike.congr_fun hDp ((NormedSpace.fromTangentSpace z).symm w)
  have hm := (hA c hc).2 (F z) (hF ▸ c.map_source hz) (L a) (L b)
  have hval : c.symm (F z) = p z := by rw [hF, c.left_inv hz]
  dsimp only at hm
  rw [← hd a, ← hd b, hval] at hm
  simpa using hm

/-- Smoothness and metric pullback when the charts cover the whole base. -/
theorem DevelopsEuclideanDisks.metric (g : SmoothMetric M) (v : M → ℝ)
    {A : Set (OpenPartialHomeomorph M Plane)} (hA : ∀ c ∈ A, IsFlatMetricChart g v c)
    (hcover : ∀ x, ∃ c ∈ A, x ∈ c.source) {r : ℝ} (hr : 0 < r)
    {p : Plane → M} (hp : DevelopsEuclideanDisks A r p) :
    IsLocalDiffeomorph model model ∞ p ∧
      ∀ z a b : Plane,
        let D := mfderiv model model p z
        let ι := (NormedSpace.fromTangentSpace z).symm
        g.inner (p z) (D (ι a)) (D (ι b)) = Real.exp (-2 * v (p z)) * inner ℝ a b :=
  hp.metric_on_image g v hA (fun z ↦ hcover (p z)) hr

/-- A compact connected surface covered by charts straightening its conformal
metric has a smooth Euclidean covering with the stated pullback formula. -/
theorem exists_developed_metric_cover [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (g : SmoothMetric M) (v : M → ℝ)
    (hlocal : ∀ x : M, ∃ c, IsFlatMetricChart g v c ∧ x ∈ c.source) :
    ∃ p : Plane → M, Surjective p ∧ IsCoveringMap p ∧ IsLocalDiffeomorph model model ∞ p ∧
      ∀ z a b : Plane,
        let D := mfderiv model model p z
        let ι := (NormedSpace.fromTangentSpace z).symm
        g.inner (p z) (D (ι a)) (D (ι b)) = Real.exp (-2 * v (p z)) * inner ℝ a b := by
  let A := {c | IsFlatMetricChart g v c}
  have hA : ∀ c ∈ A, IsFlatMetricChart g v c := fun _ h ↦ h
  obtain ⟨r, p, hr, hs, hcov, hdev⟩ :=
    exists_cover_of_compact_flat_atlas (hasFlatTransitions_of_metric_charts g v hA) hlocal
  exact ⟨p, hs, hcov, hdev.metric g v hA hlocal hr⟩

end CriticalPoint
