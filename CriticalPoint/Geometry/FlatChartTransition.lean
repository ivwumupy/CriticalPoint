module

public import CriticalPoint.Geometry.FlatAtlasGerms
public import CriticalPoint.Geometry.LocalFlatRigidity
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic

/-! Coordinate changes of the flat conformal metric in Proposition 5.5. -/

@[expose] public section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- A smooth chart in which the conformally rescaled surface metric is Euclidean. -/
def IsFlatMetricChart (g : SmoothMetric M) (v : M → ℝ) (c : OpenPartialHomeomorph M Plane) : Prop :=
  c ∈ IsManifold.maximalAtlas model ∞ M ∧ ∀ z ∈ c.target, ∀ a b : Plane,
    let D := mfderiv model model c.symm z
    let ι := (NormedSpace.fromTangentSpace z).symm
    g.inner (c.symm z) (D (ι a)) (D (ι b)) = Real.exp (-2 * v (c.symm z)) * inner ℝ a b

private theorem flat_transition_derivative (g : SmoothMetric M) (v : M → ℝ)
    {c d : OpenPartialHomeomorph M Plane} (hc : IsFlatMetricChart g v c)
    (hd : IsFlatMetricChart g v d) {z : Plane} (hz : z ∈ (c.symm.trans d).source) :
    ∃ L : Plane ≃ₗᵢ[ℝ] Plane,
      HasFDerivAt (d ∘ c.symm) L.toContinuousLinearEquiv.toContinuousLinearMap z := by
  let F := d ∘ c.symm
  have hsrc : z ∈ c.target ∧ c.symm z ∈ d.source := hz
  have hF : DifferentiableAt ℝ F z :=
    ((contMDiffAt_of_mem_maximalAtlas hd.1 hsrc.2).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas hc.1 hsrc.1)).contDiffAt.differentiableAt (by simp)
  have heq : d.symm ∘ F =ᶠ[𝓝 z] c.symm := by
    filter_upwards [(c.symm.trans d).open_source.mem_nhds hz] with w hw
    exact d.left_inv hw.2
  have hval : d.symm (F z) = c.symm z := d.left_inv hsrc.2
  have hD := heq.mfderiv_eq (I := model) (I' := model)
  rw [mfderiv_comp z
    ((contMDiffAt_symm_of_mem_maximalAtlas hd.1 (d.map_source hsrc.2)).mdifferentiableAt (by simp))
    hF.mdifferentiableAt, mfderiv_eq_fderiv] at hD
  let L := fderiv ℝ F z
  have hinner (a b : Plane) : inner ℝ (L a) (L b) = inner ℝ a b := by
    have hm := hd.2 (F z) (d.map_source hsrc.2) (L a) (L b)
    have he (u : Plane) :
        mfderiv model model d.symm (F z) ((NormedSpace.fromTangentSpace (F z)).symm (L u)) =
          mfderiv model model c.symm z ((NormedSpace.fromTangentSpace z).symm u) :=
      DFunLike.congr_fun hD ((NormedSpace.fromTangentSpace z).symm u)
    dsimp only at hm
    rw [he a, he b, hval] at hm
    exact mul_left_cancel₀ (Real.exp_ne_zero _) (hm.symm.trans (hc.2 z hsrc.1 a b))
  let i : Plane →ₗᵢ[ℝ] Plane := {
    L.toLinearMap with
    norm_map' := fun a ↦ by
      have h := hinner a a
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h }
  exact ⟨LinearIsometryEquiv.ofSurjective i
    ((LinearMap.injective_iff_surjective).mp i.injective), hF.hasFDerivAt⟩

/-- Smooth charts straightening the same conformal metric have locally affine
Euclidean coordinate changes. -/
theorem hasFlatTransitions_of_metric_charts (g : SmoothMetric M) (v : M → ℝ)
    {A : Set (OpenPartialHomeomorph M Plane)} (hA : ∀ c ∈ A, IsFlatMetricChart g v c) :
    HasFlatTransitions A := by
  intro c hc d hd p hp
  let e := c.symm.trans d
  have hz : c p ∈ e.source := ⟨c.map_source hp.1, by simpa [c.left_inv hp.1] using hp.2⟩
  obtain ⟨L, hL⟩ := exists_local_affine_of_isometric_derivatives e hz (by
    filter_upwards [e.open_source.mem_nhds hz] with z hz'
    exact flat_transition_derivative g v (hA c hc) (hA d hd) hz') (by
    filter_upwards [e.open_target.mem_nhds (e.map_source hz)] with z hz'
    exact flat_transition_derivative g v (hA d hd) (hA c hc) hz')
  refine ⟨L, ?_⟩
  filter_upwards [(c.continuousAt hp.1).tendsto.eventually hL, c.open_source.mem_nhds hp.1]
    with x hx hxc
  change d (c.symm (c x)) = L (c x - c p) + d (c.symm (c p)) at hx
  simpa only [c.left_inv hxc, c.left_inv hp.1] using hx

end CriticalPoint
