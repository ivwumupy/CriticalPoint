module

public import CriticalPoint.Geometry.ChartHessianNondegeneracy
import CriticalPoint.Geometry.ChartScalarLocalizationDerivative
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Finite chart C² stability of Morse and regular-zero functions

For a Morse scalar function with zero a regular value on a compact Hausdorff
smooth surface, there are finitely many canonical charts, compact subsets of
their true targets whose inverse-chart interiors cover the surface, and one
positive tolerance on all coordinate derivatives of orders zero through two.
Every smooth scalar perturbation satisfying these bounds is again Morse and
has zero regular. The chart sets and tolerance precede the perturbation in the
quantifiers. Both predicates use the caller's exact smooth Riemannian bundle
and its actual Levi-Civita Hessian.

In the space of value, differential, and second-derivative triples, the good
condition is open: the differential is nonzero or the second derivative is
invertible, and the value or differential is nonzero. The chart differential
vanishes exactly at intrinsic critical points. At such points the imported
coordinate-Hessian comparison gives invertibility from the Morse hypothesis;
a nonzero scalar differential is surjective. Thus every base jet is good.
Continuity gives a small compact chart ball and a positive perturbation radius
at each point. A finite neighborhood subcover and a finite minimum of radii
supply the uniform tolerance, including the case of an empty surface. Currying
isometries identify the required iterated-derivative bounds with these jets.
The same chart comparisons transfer the perturbed good jets back to the
intrinsic predicates.

Source: Gu–Yau, `critical-points.pdf`, p. 2, §2.1, and the Uhlenbeck Theorem 8
input on that page (Uhlenbeck 1976, p. 1076). This is the compact C² stability
ingredient for openness of regular-eigenfunction finite bands in the existing
C∞ metric topology; the spectral and varying-metric arguments are consumers.
-/

open Bundle Filter Function Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

private abbrev ScalarC2Jet :=
  ℝ × (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] (Plane →L[ℝ] ℝ))

private def scalarC2Jet (f : Plane → ℝ) (z : Plane) : ScalarC2Jet :=
  (f z, fderiv ℝ f z, fderiv ℝ (fderiv ℝ f) z)

private def goodC2Jets : Set ScalarC2Jet :=
  {j | (j.2.1 ≠ 0 ∨ j.2.2.IsInvertible) ∧ (j.1 ≠ 0 ∨ j.2.1 ≠ 0)}

private theorem isOpen_goodC2Jets : IsOpen goodC2Jets := by
  have hD : IsOpen {j : ScalarC2Jet | j.2.1 ≠ 0} :=
    isOpen_ne.preimage continuous_snd.fst
  have hH : IsOpen {j : ScalarC2Jet | j.2.2.IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage continuous_snd.snd
  exact (hD.union hH).inter ((isOpen_ne.preimage continuous_fst).union hD)

private theorem scalarC2Jet_continuousAt (f : Plane → ℝ) (z : Plane)
    (hf : ContDiffAt ℝ ∞ f z) : ContinuousAt (scalarC2Jet f) z := by
  have hD := hf.fderiv_right (m := ∞) (by simp)
  have hH := hD.fderiv_right (m := 0) (by simp)
  exact hf.continuousAt.prodMk (hD.continuousAt.prodMk hH.continuousAt)

private theorem norm_sub_iteratedFDeriv_one
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : Plane → F) (z : Plane) :
    ‖iteratedFDeriv ℝ 1 f z - iteratedFDeriv ℝ 1 g z‖ =
      ‖fderiv ℝ f z - fderiv ℝ g z‖ := by
  simpa only [iteratedFDerivWithin_univ, fderivWithin_univ, dist_eq_norm] using
    (dist_iteratedFDerivWithin_one (𝕜 := ℝ) f g
      (x := z) (y := z) uniqueDiffWithinAt_univ uniqueDiffWithinAt_univ)

private theorem scalarC2Jet_dist_lt (f g : Plane → ℝ) (z : Plane) (ε : ℝ)
    (h : ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℝ k f z - iteratedFDeriv ℝ k g z‖ < ε) :
    dist (scalarC2Jet f z) (scalarC2Jet g z) < ε := by
  have h0 : dist (f z) (g z) < ε := by
    simpa only [iteratedFDeriv_zero_eq_comp, comp_apply, ← dist_eq_norm,
      LinearIsometryEquiv.dist_map] using h 0 (by decide)
  have h1 : dist (fderiv ℝ f z) (fderiv ℝ g z) < ε := by
    simpa only [norm_sub_iteratedFDeriv_one, dist_eq_norm] using h 1 (by decide)
  have h2 : dist (fderiv ℝ (fderiv ℝ f) z) (fderiv ℝ (fderiv ℝ g) z) < ε := by
    have hh := h 2 (by decide)
    rw [iteratedFDeriv_succ_eq_comp_right (n := 1),
      iteratedFDeriv_succ_eq_comp_right (n := 1)] at hh
    simp only [comp_apply] at hh
    rw [← dist_eq_norm, LinearIsometryEquiv.dist_map, dist_eq_norm,
      norm_sub_iteratedFDeriv_one] at hh
    exact lt_of_eq_of_lt
      (dist_eq_norm (fderiv ℝ (fderiv ℝ f) z) (fderiv ℝ (fderiv ℝ g) z)) hh
  exact max_lt h0 (max_lt h1 h2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem scalar_comp_chart_contDiffAt
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    ContDiffAt ℝ ∞ (u ∘ (extChartAt model p).symm) z := by
  have hc := (contMDiffOn_extChartAt_symm (I := model) (n := ∞) p z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  exact ((hu _).comp z hc).contDiffAt

private theorem chart_differential_zero_iff
    (u : M → ℝ) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z)) :
    fderiv ℝ (u ∘ (extChartAt model p).symm) z = 0 ↔
      (extChartAt model p).symm z ∈ criticalSet u := by
  have heq : chartScalarLocalization p u =ᶠ[𝓝 z] u ∘ (extChartAt model p).symm := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
    dsimp only [chartScalarLocalization, Function.comp_apply]
    exact Subtype.val_injective.extend_apply _ _ ⟨w, hw⟩
  rw [← heq.fderiv_eq, (hasFDerivAt_chartScalarLocalization p u hz hu).fderiv]
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hx : (extChartAt model p).symm z ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  let e := τ.continuousLinearEquivAt ℝ ((extChartAt model p).symm z) hx
  change (mfderiv model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z)).comp
      (τ.symmL ℝ ((extChartAt model p).symm z)) = 0 ↔
    mfderiv model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z) = 0
  rw [← τ.symm_continuousLinearEquivAt_eq' hx]
  constructor
  · intro h
    ext v
    obtain ⟨w, rfl⟩ := e.symm.surjective v
    exact congrArg (fun L : Plane →L[ℝ] ℝ ↦ L w) h
  · intro h
    simp only [h, ContinuousLinearMap.zero_comp]

variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem base_jet_good (u : M → ℝ) (hm : IsMorse u) (hr : ZeroIsRegular u)
    (p : M) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    scalarC2Jet (u ∘ (extChartAt model p).symm) z ∈ goodC2Jets := by
  have hcrit := chart_differential_zero_iff u p hz ((hm.1 _).mdifferentiableAt (by simp))
  constructor
  · by_cases hD : fderiv ℝ (u ∘ (extChartAt model p).symm) z = 0
    · right
      have hc := hcrit.mp hD
      have hsurj := (hessian_bijective_iff_chart_second_derivative_surjective
        u hm.1 p z hz hc).mp (hm.2 _ hc)
      let H := fderiv ℝ (fderiv ℝ (u ∘ (extChartAt model p).symm)) z
      have hdim : Module.finrank ℝ Plane = Module.finrank ℝ (Plane →L[ℝ] ℝ) :=
        (InnerProductSpace.toDual ℝ Plane).toLinearEquiv.finrank_eq
      have hinj : Function.Injective H :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          hdim (f := H.toLinearMap)).mpr hsurj
      exact ⟨(LinearEquiv.ofBijective H.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
        rfl⟩
    · exact Or.inl hD
  · by_cases hv : u ((extChartAt model p).symm z) = 0
    · right
      intro hD
      have hc := hcrit.mp hD
      have hs : Function.Surjective (mvfderiv model u ((extChartAt model p).symm z)) := hr _ hv
      obtain ⟨w, hw⟩ := hs (1 : ℝ)
      change mvfderiv model u ((extChartAt model p).symm z) = 0 at hc
      exact zero_ne_one (by simpa only [hc, zero_apply] using hw)
    · exact Or.inl hv

private theorem good_jet_surface (v : M → ℝ)
    (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hg : scalarC2Jet (v ∘ (extChartAt model p).symm) z ∈ goodC2Jets) :
    ((extChartAt model p).symm z ∈ criticalSet v →
      Function.Bijective (hessian v ((extChartAt model p).symm z))) ∧
    (v ((extChartAt model p).symm z) = 0 →
      Function.Surjective (mfderiv model 𝓘(ℝ, ℝ) v ((extChartAt model p).symm z))) := by
  have hcrit := chart_differential_zero_iff v p hz ((hv _).mdifferentiableAt (by simp))
  constructor
  · intro hc
    have hH := hg.1.resolve_left (not_not.mpr (hcrit.mpr hc))
    exact (hessian_bijective_iff_chart_second_derivative_surjective v hv p z hz hc).mpr
      hH.surjective
  · intro hzero
    apply LinearMap.surjective (f := (mfderiv model 𝓘(ℝ, ℝ) v
      ((extChartAt model p).symm z)).toLinearMap)
    intro hc
    apply hg.2.resolve_left (not_not.mpr hzero)
    apply hcrit.mpr
    exact ContinuousLinearMap.coe_injective hc

private theorem local_chart_tolerance (u : M → ℝ) (hm : IsMorse u) (hr : ZeroIsRegular u)
    (p : M) :
    ∃ (K : Set Plane) (ε : ℝ), IsCompact K ∧ K ⊆ (extChartAt model p).target ∧
      extChartAt model p p ∈ interior K ∧ 0 < ε ∧
      ∀ z ∈ K, ∀ j : ScalarC2Jet,
        dist j (scalarC2Jet (u ∘ (extChartAt model p).symm) z) < ε → j ∈ goodC2Jets := by
  let f := u ∘ (extChartAt model p).symm
  let z₀ := extChartAt model p p
  have hz₀ : z₀ ∈ (extChartAt model p).target := mem_extChartAt_target p
  obtain ⟨δ, hδ, hball⟩ := (Metric.isOpen_iff (α := ScalarC2Jet)).mp isOpen_goodC2Jets
    (scalarC2Jet f z₀) (base_jet_good u hm hr p hz₀)
  have hnear : {z | dist (scalarC2Jet f z) (scalarC2Jet f z₀) < δ / 2} ∈ 𝓝 z₀ := by
    have hballmem : Metric.ball (scalarC2Jet f z₀) (δ / 2) ∈ 𝓝 (scalarC2Jet f z₀) :=
      Metric.ball_mem_nhds (α := ScalarC2Jet) (scalarC2Jet f z₀) (half_pos hδ)
    exact (scalarC2Jet_continuousAt f z₀
      (scalar_comp_chart_contDiffAt u hm.1 p hz₀)).preimage_mem_nhds hballmem
  obtain ⟨r, hrpos, hrball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((isOpen_extChartAt_target (I := model) p).mem_nhds hz₀) hnear)
  refine ⟨Metric.closedBall z₀ r, δ / 2, isCompact_closedBall _ _,
    fun z hz ↦ (hrball hz).1, ?_, half_pos hδ, ?_⟩
  · exact mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hrpos)
  · intro z hz j hj
    apply hball
    change dist j (scalarC2Jet f z₀) < δ
    calc
      dist j (scalarC2Jet f z₀) ≤
          dist j (scalarC2Jet f z) + dist (scalarC2Jet f z) (scalarC2Jet f z₀) :=
        dist_triangle j (scalarC2Jet f z) (scalarC2Jet f z₀)
      _ < δ / 2 + δ / 2 := add_lt_add hj (hrball hz).2
      _ = δ := add_halves δ

/-- A finite family of compact true-chart sets and one positive C2 tolerance
preserve Morse nondegeneracy and regularity of zero for every smooth perturbation. -/
public theorem exists_chart_C2_tolerance_morse_regular [CompactSpace M] [T2Space M]
    (u : M → ℝ) (hm : IsMorse u) (hr : ZeroIsRegular u) :
    ∃ (s : Finset M) (K : M → Set Plane) (ε : ℝ), 0 < ε ∧
      (∀ p ∈ s, IsCompact (K p) ∧ K p ⊆ (extChartAt model p).target) ∧
      (∀ x : M, ∃ p ∈ s, x ∈ (extChartAt model p).source ∧
        extChartAt model p x ∈ interior (K p)) ∧
      ∀ v : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ v →
        (∀ p ∈ s, ∀ k : ℕ, k ≤ 2 → ∀ z ∈ K p,
          ‖iteratedFDeriv ℝ k (v ∘ (extChartAt model p).symm) z -
            iteratedFDeriv ℝ k (u ∘ (extChartAt model p).symm) z‖ < ε) →
        IsMorse v ∧ ZeroIsRegular v := by
  classical
  choose K δ hK htarget hcenter hδ hgood using local_chart_tolerance u hm hr
  let V : M → Set M := fun p ↦ (extChartAt model p).source ∩
    (extChartAt model p) ⁻¹' interior (K p)
  have hV (p : M) : V p ∈ 𝓝 p :=
    inter_mem (extChartAt_source_mem_nhds (I := model) p)
      ((continuousAt_extChartAt (I := model) p).preimage_mem_nhds
        (isOpen_interior.mem_nhds (hcenter p)))
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover V hV
  have hcover (x : M) : ∃ p ∈ s, x ∈ (extChartAt model p).source ∧
      extChartAt model p x ∈ interior (K p) := by
    have hx : x ∈ ⋃ p ∈ s, V p := by rw [hs]; trivial
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
    exact ⟨p, hp, hxp⟩
  have hmin : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ s, ε ≤ δ p := by
    clear hs hcover
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert p t hp ih =>
      obtain ⟨ε, hε, hle⟩ := ih
      refine ⟨min (δ p) ε, lt_min (hδ p) hε, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hle q hq)
  obtain ⟨ε, hε, hle⟩ := hmin
  refine ⟨s, K, ε, hε, fun p _ ↦ ⟨hK p, htarget p⟩, hcover, ?_⟩
  intro v hv hclose
  have hpoint (x : M) :
      (x ∈ criticalSet v → Function.Bijective (hessian v x)) ∧
      (v x = 0 → Function.Surjective (mfderiv model 𝓘(ℝ, ℝ) v x)) := by
    obtain ⟨p, hp, hx, hz⟩ := hcover x
    have hzK := interior_subset hz
    have hg : scalarC2Jet (v ∘ (extChartAt model p).symm) (extChartAt model p x)
        ∈ goodC2Jets :=
      hgood p _ hzK _ (scalarC2Jet_dist_lt _ _ _ _
        (fun k hk ↦ (hclose p hp k hk _ hzK).trans_le (hle p hp)))
    have h := good_jet_surface v hv p (htarget p hzK) hg
    rwa [(extChartAt model p).left_inv hx] at h
  exact ⟨⟨hv, fun x hx ↦ (hpoint x).1 hx⟩, fun x hx ↦ (hpoint x).2 hx⟩

end CriticalPoint
