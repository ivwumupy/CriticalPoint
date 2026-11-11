module

public import CriticalPoint.Geometry.EnergyGradient
import CriticalPoint.Geometry.HessianSmoothness
import CriticalPoint.Geometry.EndomorphismTraceSmoothness
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Topology.Order.Compact

/-!
# A fixed-function compact bound for the energy-gradient quotient

For a smooth real function on a compact smooth Riemannian surface, the actual
scalar `‖grad E‖² / ‖grad u‖²`, with `E = ‖grad u‖² + lam*u²`, is bounded by a
nonnegative constant. The metric and its tangent norms are exactly the given
ones. The parameter `lam` is any real number. Neither an eigenfunction equation,
Morse regularity, regularity of zero, nonemptiness, nor Hausdorffness is needed.
Division is the usual totalized real division, so the quotient is zero wherever
`grad u` vanishes; no continuity of this quotient at such points is asserted.

A genuine metric orthonormal basis and Hessian self-adjointness give the
Hilbert–Schmidt estimate `‖H v‖² ≤ tr(H²)*‖v‖²`. This is not an identification of
operator norm with Hilbert–Schmidt norm. Actual Hom coordinates show that the
squared Hessian section is smooth; the proved trace theorem then gives a smooth
scalar trace. The genuine energy-gradient formula and the norm-square triangle
estimate bound the quotient by `8*(tr(H²)+(lam*u)²)` away from critical points.
Compactness bounds this continuous scalar majorant, including when M is empty.

Source: Gu–Yau, Eq.(2.3), and the integrability needed for the weighted identity
(2.6). The constant depends on the fixed function and parameter. This is not a
critical-count-uniform estimate, nor a proof of the weighted Green identity.
-/

@[expose] public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

private theorem quotient_hilbertSchmidt_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    (hA : ∀ v w : E, inner ℝ (A v) w = inner ℝ v (A w)) (v : E) :
    ‖A v‖ ^ 2 ≤ LinearMap.trace ℝ E (A.comp A).toLinearMap * ‖v‖ ^ 2 := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have htrace : LinearMap.trace ℝ E (A.comp A).toLinearMap =
      ∑ i, ‖A (b i)‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ (b i) (A (A (b i))) = ‖A (b i)‖ ^ 2
    rw [← hA, real_inner_self_eq_norm_sq]
  calc
    ‖A v‖ ^ 2 = ∑ i, inner ℝ (b i) (A v) ^ 2 := (b.sum_sq_inner_right _).symm
    _ = ∑ i, inner ℝ (A (b i)) v ^ 2 := by simp_rw [hA]
    _ ≤ ∑ i, ‖A (b i)‖ ^ 2 * ‖v‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (norm_inner_le_norm (𝕜 := ℝ) (A (b i)) v)
      simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using h
    _ = LinearMap.trace ℝ E (A.comp A).toLinearMap * ‖v‖ ^ 2 := by
      rw [htrace, Finset.sum_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem quotient_hessian_square_smooth
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        ((hessian u y).comp (hessian u y))) x := by
  let t := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
  let C : M → Plane →L[ℝ] Plane := fun y ↦ ContinuousLinearMap.inCoordinates
    Plane (TangentSpace model : M → Type _) Plane (TangentSpace model : M → Type _)
    x y x y (hessian u y)
  have hC : ContMDiffAt model 𝓘(ℝ, Plane →L[ℝ] Plane) ∞ C x :=
    ((contMDiffAt_hom_bundle _).mp (hessian_contMDiff u hu x)).2
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (hC.clm_comp hC).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  dsimp only [C]
  rw [ContinuousLinearMap.inCoordinates_eq hy hy, ContinuousLinearMap.inCoordinates_eq hy hy]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

private theorem quotient_hessian_trace_square_continuous
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) :
    Continuous (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      ((hessian u x).comp (hessian u x)).toLinearMap) := by
  apply ContMDiff.continuous (n := ∞) (I := model) (I' := 𝓘(ℝ, ℝ))
  intro x
  exact contMDiffAt_trace_endomorphism (fun y ↦ (hessian u y).comp (hessian u y))
    (quotient_hessian_square_smooth u hu x)

private theorem quotient_energy_numerator_le
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ) (x : M) :
    ‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 ≤
      (8 * (LinearMap.trace ℝ (TangentSpace model x)
        ((hessian u x).comp (hessian u x)).toLinearMap + (lam * u x) ^ 2)) *
        ‖gradient u x‖ ^ 2 := by
  have hH := quotient_hilbertSchmidt_bound (hessian u x)
    (fun v w ↦ hessian_inner_comm u hu x v w) (gradient u x)
  let a := hessian u x (gradient u x)
  let b := (lam * u x) • gradient u x
  have hab : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    nlinarith [norm_add_sq_real a b, norm_sub_sq_real a b, sq_nonneg ‖a - b‖]
  have hb : ‖b‖ ^ 2 = (lam * u x) ^ 2 * ‖gradient u x‖ ^ 2 := by
    simp only [b, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hb] at hab
  rw [gradient_energy u hu lam x, norm_smul]
  simp only [Real.norm_ofNat, mul_pow]
  change (2 : ℝ) ^ 2 * ‖a + b‖ ^ 2 ≤ _
  change ‖a‖ ^ 2 ≤ _ at hH
  nlinarith

/-- For one fixed smooth function and real parameter on a compact surface, the
actual totalized energy-gradient quotient is bounded by a nonnegative constant. -/
theorem exists_bound_energyGradient_quotient [CompactSpace M]
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M,
      ‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
        ‖gradient u x‖ ^ 2 ≤ C := by
  let F : M → ℝ := fun x ↦ 8 * (LinearMap.trace ℝ (TangentSpace model x)
    ((hessian u x).comp (hessian u x)).toLinearMap + (lam * u x) ^ 2)
  have hF : Continuous F := continuous_const.mul
    ((quotient_hessian_trace_square_continuous u hu).add
      ((continuous_const.mul hu.continuous).pow 2))
  obtain ⟨C, hC⟩ := (isCompact_range hF).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hg : ‖gradient u x‖ = 0
  · simpa only [hg, zero_pow (by decide : 2 ≠ 0), div_zero] using le_max_right C 0
  · have hpos : 0 < ‖gradient u x‖ ^ 2 := sq_pos_of_ne_zero hg
    have hbound : ‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
        ‖gradient u x‖ ^ 2 ≤ F x :=
      (div_le_iff₀ hpos).mpr (quotient_energy_numerator_le u hu lam x)
    exact hbound.trans ((hC (mem_range_self x)).trans (le_max_left _ _))

end CriticalPoint
