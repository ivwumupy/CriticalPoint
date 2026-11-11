module

public import CriticalPoint.Geometry.EndomorphismScalarDivergence
public import CriticalPoint.Geometry.RankOneDivergence
public import CriticalPoint.Geometry.EnergyGradient
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Divergence of the actual gradient-line projection

The totalized rank-one field `gradientProjection u` is the orthogonal projection
onto the metric gradient at every regular point and zero at critical points.
For an actual smooth eigenfunction, its genuine endomorphism divergence is
`E / (2 * ‖grad u‖²) • (id - 2 Q) (grad (log E))` wherever the differential is
nonzero and the energy is positive. Only pointwise energy positivity is needed;
no Morse, global regular-zero, normalization, or compactness assumption enters.

The rank-one Hom field and its inverse squared-length weight supply genuine
bundle differentiability. The scalar-endomorphism product rule and rank-one
divergence reduce the formula to the Hessian, the eigenfunction trace equation,
and differentiation of the squared length. The actual energy-gradient identity
and the scalar log chain rule finish the computation, without choosing a frame.

Source: Gu–Yau, `critical-points.pdf`, Proposition 3.1, first identity. The
Hilbert–Schmidt derivative-norm identity and distributional extensions are
separate results.
-/

@[expose] public section

open Bundle ContinuousLinearMap Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]

/-- Projection onto the actual metric gradient line, totalized to zero when
that gradient vanishes. -/
def gradientProjection (u : M → ℝ) (x : M) :
    TangentSpace model x →L[ℝ] TangentSpace model x :=
  (‖gradient u x‖ ^ 2)⁻¹ • (innerSL ℝ (gradient u x)).smulRight (gradient u x)

/-- The totalized gradient-line projection is self-adjoint at every point. -/
theorem gradientProjection_adjoint (u : M → ℝ) (x : M) :
    (gradientProjection u x).adjoint = gradientProjection u x := by
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [gradientProjection, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_smul_right, real_inner_smul_left]
  rw [real_inner_comm v (gradient u x)]
  ring

/-- The totalization agrees with zero on the actual critical set. -/
theorem gradientProjection_eq_zero_of_critical (u : M → ℝ) {x : M}
    (hx : x ∈ criticalSet u) : gradientProjection u x = 0 := by
  have hg : gradient u x = 0 := (gradient_eq_zero_iff u x).mpr hx
  simp [gradientProjection, hg]

/-- The actual projection fixes the gradient at a regular point. -/
theorem gradientProjection_gradient (u : M → ℝ) {x : M}
    (hx : x ∉ criticalSet u) : gradientProjection u x (gradient u x) = gradient u x := by
  have hg : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  have ha : ‖gradient u x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  simp only [gradientProjection, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_smul, inv_mul_cancel₀ ha, one_smul]

/-- The actual gradient-line projection is idempotent, including its zero
value at critical points. -/
theorem gradientProjection_idempotent (u : M → ℝ) (x : M) :
    (gradientProjection u x).comp (gradientProjection u x) = gradientProjection u x := by
  by_cases hx : x ∈ criticalSet u
  · rw [gradientProjection_eq_zero_of_critical u hx]
    simp
  · ext v
    change gradientProjection u x (gradientProjection u x v) = _
    change gradientProjection u x
      ((‖gradient u x‖ ^ 2)⁻¹ • (inner ℝ (gradient u x) v • gradient u x)) = _
    rw [map_smul, map_smul, gradientProjection_gradient u hx]
    rfl

/-- At each regular point the actual projection has trace one. -/
theorem trace_gradientProjection (u : M → ℝ) {x : M} (hx : x ∉ criticalSet u) :
    LinearMap.trace ℝ (TangentSpace model x) (gradientProjection u x).toLinearMap = 1 := by
  have hg : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  have ha : ‖gradient u x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  change LinearMap.trace ℝ (TangentSpace model x)
    ((‖gradient u x‖ ^ 2)⁻¹ • ((innerSL ℝ (gradient u x)).toLinearMap.smulRight
      (gradient u x))) = 1
  rw [map_smul, LinearMap.trace_smulRight]
  change (‖gradient u x‖ ^ 2)⁻¹ * inner ℝ (gradient u x) (gradient u x) = 1
  rw [real_inner_self_eq_norm_sq, inv_mul_cancel₀ ha]

variable [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance gradientProjectionMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma gradientProjection_rankOne_smooth
    (n : ∀ y : M, TangentSpace model y) {x : M}
    (hn : ContMDiffAt model model.tangent ∞ (fun y ↦ (n y : TangentBundle model M)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        ((innerSL ℝ (n y)).smulRight (n y))) x := by
  let R : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ (innerSL ℝ (n y)).smulRight (n y)
  let e := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have htest (v : Plane) : ContMDiffAt model model ∞
      (fun y ↦ inCoordinates Plane (TangentSpace model : M → Type _) Plane
        (TangentSpace model : M → Type _) x y x y (R y) v) x := by
    have hv : ContMDiffAt model (model.prod 𝓘(ℝ, Plane)) ∞
        (fun y : M ↦ TotalSpace.mk' Plane (E := fun _ : M ↦ Plane) y v) x := by
      rw [contMDiffAt_section]
      exact contMDiffAt_const
    have hZ := (e.contMDiffAt_symmL (n := ∞) hx).clm_bundle_apply hv
    have hRZ := (hn.inner_bundle hZ).smul_section hn
    have hc := (e.contMDiffAt_section_iff hx).mp hRZ
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    change e.continuousLinearMapAt ℝ y (R y (e.symmL ℝ y v)) =
      (e ⟨y, R y (e.symmL ℝ y v)⟩).2
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy _
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_clm_apply.mpr (fun v ↦ (htest v).continuousAt), ?_⟩
  apply contDiffWithinAt_clm_apply.mpr
  intro v
  exact (contMDiffAt_iff.mp (htest v)).2

/-- The actual projection field is smooth at every regular point of a smooth
function, without an eigenfunction or positive-energy hypothesis. -/
theorem gradientProjection_contMDiffAt (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M} (hx : x ∉ criticalSet u) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        (gradientProjection u y)) x := by
  have hg : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  have ha : ‖gradient u x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hA : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ ‖gradient u y‖ ^ 2) := by
    simpa only [energy, zero_mul, add_zero] using energy_contMDiff u hu 0
  exact ((hA x).inv₀ ha).smul_section
    (gradientProjection_rankOne_smooth (gradient u) (gradient_contMDiff u hu x))

omit [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma gradientProjection_scalar_chain (f : M → ℝ) {x : M}
    (hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f x) (F : ℝ → ℝ) (c : ℝ)
    (hF : HasDerivAt F c (f x)) (v : TangentSpace model x) :
    mvfderiv model (fun y ↦ F (f y)) x v = c * mvfderiv model f x v := by
  change mvfderiv model (F ∘ f) x v = _
  rw [mvfderiv_comp x hF.differentiableAt.mdifferentiableAt hf]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ F (f x) (mvfderiv model f x v) = _
  rw [hF.hasFDerivAt.fderiv]
  change mvfderiv model f x v * c = c * mvfderiv model f x v
  exact mul_comm _ _

private lemma gradientProjection_divergence_energy
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) {x : M}
    (hx : x ∉ criticalSet u) :
    endomorphismDivergence (gradientProjection u) x =
      (2 * ‖gradient u x‖ ^ 2)⁻¹ •
        ((ContinuousLinearMap.id ℝ (TangentSpace model x) -
          (2 : ℝ) • gradientProjection u x)
          (gradient (fun y ↦ energy lam (u y) (gradient u y)) x)) := by
  let a : M → ℝ := fun y ↦ ‖gradient u y‖ ^ 2
  let R : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ (innerSL ℝ (gradient u y)).smulRight (gradient u y)
  have hg : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  have ha : a x ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hA : ContMDiff model 𝓘(ℝ, ℝ) ∞ a := by
    simpa only [a, energy, zero_mul, add_zero] using energy_contMDiff u hu.1 0
  have hG := gradient_contMDiff u hu.1 x
  have hR := (gradientProjection_rankOne_smooth (gradient u) hG).mdifferentiableAt (by simp)
  have hInv := ((hA x).inv₀ ha).mdifferentiableAt (by simp)
  have hscalar := endomorphismDivergence_smul (fun y ↦ (a y)⁻¹) R hInv hR
  have hrep : ∀ᶠ y in 𝓝 x, ∀ z, R y z = inner ℝ (gradient u y) z • gradient u y :=
    Filter.Eventually.of_forall (fun _ _ ↦ rfl)
  have hrank := endomorphismDivergence_rankOne R (gradient u) hR
    (hG.mdifferentiableAt (by simp)) hrep
  change endomorphismDivergence R x = laplacian u x • gradient u x +
    hessian u x (gradient u x) at hrank
  have hpde : laplacian u x = -lam * u x := by
    have h := congrArg Neg.neg (hu.2.2 x)
    simpa only [neg_neg, neg_mul] using h
  rw [hpde] at hrank
  have hda (w : TangentSpace model x) : mvfderiv model a x w =
      2 * inner ℝ (hessian u x w) (gradient u x) := by
    simpa only [a, energy, zero_mul, mul_zero, add_zero] using mvfderiv_energy u hu.1 0 x w
  have hinv_pair (w : TangentSpace model x) :
      inner ℝ (gradient (fun y ↦ (a y)⁻¹) x) w =
        -((a x)^2)⁻¹ * (2 * inner ℝ (hessian u x w) (gradient u x)) := by
    have hdual : inner ℝ (gradient (fun y ↦ (a y)⁻¹) x) w =
        mvfderiv model (fun y ↦ (a y)⁻¹) x w := InnerProductSpace.toDual_symm_apply
    rw [hdual, gradientProjection_scalar_chain a ((hA x).mdifferentiableAt (by simp))
      (fun t : ℝ ↦ t⁻¹) _ (hasDerivAt_inv ha), hda]
  change endomorphismDivergence (fun y ↦ (a y)⁻¹ • R y) x = _
  apply ext_inner_right ℝ
  intro v
  rw [hscalar, hrank, inner_add_left, real_inner_smul_left,
    inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    hinv_pair, gradient_energy u hu.1 lam x]
  simp only [R, gradientProjection, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul,
    inner_sub_left, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [real_inner_comm (gradient u x) (hessian u x (gradient u x))]
  dsimp only [a] at ha ⊢
  field_simp [ha]
  ring

/-- The actual gradient-line projection satisfies the first divergence identity
of Gu–Yau Proposition 3.1. Only positivity of the energy at this regular point is
required for the logarithmic chain rule. -/
theorem endomorphismDivergence_gradientProjection
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) {x : M}
    (hx : x ∉ criticalSet u) (hEpos : 0 < energy lam (u x) (gradient u x)) :
    endomorphismDivergence (gradientProjection u) x =
      (energy lam (u x) (gradient u x) / (2 * ‖gradient u x‖ ^ 2)) •
        ((ContinuousLinearMap.id ℝ (TangentSpace model x) -
          (2 : ℝ) • gradientProjection u x)
          (gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x)) := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu.1 lam
  have hlog : gradient (fun y ↦ Real.log (E y)) x =
      (E x)⁻¹ • gradient E x := by
    apply ext_inner_right ℝ
    intro v
    have hdual : inner ℝ (gradient (fun y ↦ Real.log (E y)) x) v =
        mvfderiv model (fun y ↦ Real.log (E y)) x v := InnerProductSpace.toDual_symm_apply
    have hdualE : inner ℝ (gradient E x) v = mvfderiv model E x v :=
      InnerProductSpace.toDual_symm_apply
    rw [hdual, real_inner_smul_left, hdualE,
      gradientProjection_scalar_chain E ((hE x).mdifferentiableAt (by simp))
        Real.log _ (Real.hasDerivAt_log hEpos.ne')]
  rw [gradientProjection_divergence_energy u lam hu hx]
  change (2 * ‖gradient u x‖ ^ 2)⁻¹ •
      ((ContinuousLinearMap.id ℝ (TangentSpace model x) -
        (2 : ℝ) • gradientProjection u x) (gradient E x)) =
    (E x / (2 * ‖gradient u x‖ ^ 2)) •
      ((ContinuousLinearMap.id ℝ (TangentSpace model x) -
        (2 : ℝ) • gradientProjection u x) (gradient (fun y ↦ Real.log (E y)) x))
  rw [hlog, map_smul, smul_smul]
  congr 1
  have hEnz : E x ≠ 0 := hEpos.ne'
  calc
    (2 * ‖gradient u x‖ ^ 2)⁻¹ =
        (2 * ‖gradient u x‖ ^ 2)⁻¹ * (E x * (E x)⁻¹) := by
          rw [mul_inv_cancel₀ hEnz, mul_one]
    _ = E x / (2 * ‖gradient u x‖ ^ 2) * (E x)⁻¹ := by
      rw [div_eq_mul_inv]
      ring

/-- Positive eigenvalue already ensures the required energy positivity at a
regular point, with no global regular-zero or Morse hypothesis. -/
theorem endomorphismDivergence_gradientProjection_of_pos
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) (hlam : 0 < lam)
    {x : M} (hx : x ∉ criticalSet u) :
    endomorphismDivergence (gradientProjection u) x =
      (energy lam (u x) (gradient u x) / (2 * ‖gradient u x‖ ^ 2)) •
        ((ContinuousLinearMap.id ℝ (TangentSpace model x) -
          (2 : ℝ) • gradientProjection u x)
          (gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x)) := by
  apply endomorphismDivergence_gradientProjection u lam hu hx
  have hg : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hg) 2)
    (mul_nonneg hlam.le (sq_nonneg (u x)))

end CriticalPoint
