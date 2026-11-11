module

public import CriticalPoint.Geometry.GradientProjectionDivergence
import CriticalPoint.Geometry.EndomorphismProductDivergence
public import CriticalPoint.Geometry.NormalizedLogEnergyEstimates
import CriticalPoint.Geometry.ConnectionSmoothness
import CriticalPoint.Geometry.HessianSmoothness
import CriticalPoint.Geometry.FiniteSingularityDivergence
import CriticalPoint.Geometry.RiemannianVolumeFinite
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import CriticalPoint.Geometry.EndomorphismTraceSmoothness
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Weak divergence of the actual weighted complementary projection

For `Q = gradientProjection u`, put `W = ‖grad u‖ / sqrt(E) • (id - Q)`.
The principal theorem proves that its actual Levi-Civita endomorphism divergence
represents the distributional divergence on the original compact Riemannian
surface. For every actual smooth tangent test field `X`, both scalar integrands
are integrable and `∫ inner(div W, X) = -∫ trace(W ∘ ∇X)`. The derivative/output
contraction is exactly that of `endomorphismDivergence`, without a substituted
connection, tensor, metric, measure, or supplied extension identity.

For actual normalized Morse eigenfunctions with positive eigenvalue, regular
zero, at most `N` critical points and mean-zero `log E`, one constant chosen
before the eigenfunction bounds `‖div W‖` in `L^(12/7)`. This is the fixed-exponent
variant required by the final compactness chain, not the paper's all-`p<2` claim.
Every tangent norm belongs to the unchanged metric. Operator-norm estimates are
used only for boundedness of smooth test-field derivatives, not as substitutes
for Hilbert–Schmidt tensor norms.

At each noncritical point the genuine scalar product rule and the proved
projection divergence give
`div W = -(‖grad u‖/(2*sqrt(E))) • (id-Q) grad(log E)
         + (sqrt(E)/(2*‖grad u‖)) • Q grad(log E)`.
This same proved pointwise identity is public for the transverse-limit argument;
applying the complementary projection removes its second summand.
Orthogonality of the two projection ranges yields `‖div W‖ ≤ A/2`, where
`A = weightedLogEnergyGradient u lam`. Its proved uniform normalized bound gives
the actual `L^(12/7)` estimate and integrability. Smoothness off the finite
critical set supplies measurability, including arbitrary totalized values there.

For distributional extension, `‖W X‖ ≤ ‖X‖` bounds the actual field `W X`.
The imported bounded finite-singularity Stokes theorem proves that its actual
integrable divergence has zero integral, with no puncture defect. The genuine
trace product rule gives the test identity. Compact bounds on smooth tangent
Hom sections follow from their true bundle coordinates and the original metric's
local norm comparisons; these also establish trace-contraction integrability.

Source: Gu–Yau, `critical-points.pdf`, Corollary 3.2, pp. 8–9; the uniform
estimate is the explicitly fixed `p = 12/7` specialization used in the campaign.
-/

@[expose] public section

open Bundle ContinuousLinearMap Filter MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]

/-- The actual weighted complementary gradient-line projection, totalized by
real division and the existing critical-point value of `gradientProjection`. -/
def weightedComplementaryProjection (u : M → ℝ) (lam : ℝ) (x : M) :
    TangentSpace model x →L[ℝ] TangentSpace model x :=
  (‖gradient u x‖ / Real.sqrt (energy lam (u x) (gradient u x))) •
    (ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x)

variable [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]
local instance weightedProjectionMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
local notation "∇" => CovariantDerivative.leviCivitaConnection model M

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma identity_hom_smooth (x : M) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        (ContinuousLinearMap.id ℝ (TangentSpace model y))) x := by
  let t := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (contMDiffAt_const (c := ContinuousLinearMap.id ℝ Plane)).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  rw [ContinuousLinearMap.inCoordinates_eq hy hy]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

private lemma complement_hom_smooth (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M} (hx : x ∉ criticalSet u) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        (ContinuousLinearMap.id ℝ (TangentSpace model y) - gradientProjection u y)) x :=
  (identity_hom_smooth x).sub_section (gradientProjection_contMDiffAt u hu hx)

private lemma norm_gradient_smooth (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M} (hx : x ∉ criticalSet u) :
    ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (fun y ↦ ‖gradient u y‖) x := by
  have hg : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  have hG := gradient_contMDiff u hu x
  have hpos := real_inner_self_pos.mpr hg
  have h := (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x (hG.inner_bundle hG)
  simpa only [Function.comp_def, ← norm_eq_sqrt_real_inner] using h

private lemma weight_smooth (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M} (hx : x ∉ criticalSet u)
    (hEpos : 0 < energy lam (u x) (gradient u x)) :
    ContMDiffAt model 𝓘(ℝ, ℝ) ∞
      (fun y ↦ ‖gradient u y‖ / Real.sqrt (energy lam (u y) (gradient u y))) x :=
  (norm_gradient_smooth u hu hx).div₀
    ((Real.contDiffAt_sqrt hEpos.ne').contMDiffAt.comp x (energy_contMDiff u hu lam x))
    (Real.sqrt_pos.mpr hEpos).ne'

private lemma weightedComplementaryProjection_smooth (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M} (hx : x ∉ criticalSet u)
    (hEpos : 0 < energy lam (u x) (gradient u x)) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        (weightedComplementaryProjection u lam y)) x :=
  (weight_smooth u lam hu hx hEpos).smul_section (complement_hom_smooth u hu hx)

private lemma divergence_complement (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M} (hx : x ∉ criticalSet u) :
    endomorphismDivergence
        (fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace model y) - gradientProjection u y) x =
      -endomorphismDivergence (gradientProjection u) x := by
  let P : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace model y) - gradientProjection u y
  have hP := (complement_hom_smooth u hu hx).mdifferentiableAt (by simp)
  have hQ := (gradientProjection_contMDiffAt u hu hx).mdifferentiableAt (by simp)
  have hd (v w : TangentSpace model x) :
      endomorphismDerivative P x v w = -endomorphismDerivative (gradientProjection u) x v w := by
    let Y : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane w
    have hY := FiberBundle.mdifferentiableAt_extend model Plane w
    have hYx : Y x = w := FiberBundle.extend_apply_self Plane w
    rw [← hYx, endomorphismDerivative_apply P hP Y hY,
      endomorphismDerivative_apply (gradientProjection u) hQ Y hY]
    have hQY := hQ.clm_bundle_apply hY
    have hsum := (∇).isCovariantDerivativeOnUniv.add (hP.clm_bundle_apply hY) hQY
    have heq : (fun y ↦ P y (Y y)) + (fun y ↦ gradientProjection u y (Y y)) = Y := by
      funext y
      change (Y y - gradientProjection u y (Y y)) + gradientProjection u y (Y y) = Y y
      module
    rw [heq] at hsum
    have hcov : ∇ (fun y ↦ P y (Y y)) x v =
        ∇ Y x v - ∇ (fun y ↦ gradientProjection u y (Y y)) x v := by
      apply eq_sub_iff_add_eq.mpr
      exact (congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A v)
        hsum).symm
    rw [hcov]
    simp only [P, sub_apply, ContinuousLinearMap.id_apply]
    module
  apply ext_inner_right ℝ
  intro w
  have heq : (endomorphismDerivative P x).flip w =
      - (endomorphismDerivative (gradientProjection u) x).flip w := by
    ext v
    exact hd v w
  rw [inner_endomorphismDivergence, heq, ContinuousLinearMap.toLinearMap_neg,
    map_neg, inner_neg_left, inner_endomorphismDivergence]

omit [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma scalar_chain (f : M → ℝ) {x : M}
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

private lemma gradient_weight (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M} (hx : x ∉ criticalSet u)
    (hEpos : 0 < energy lam (u x) (gradient u x)) :
    gradient (fun y ↦ ‖gradient u y‖ / Real.sqrt (energy lam (u y) (gradient u y))) x =
      (1 / (‖gradient u x‖ * Real.sqrt (energy lam (u x) (gradient u x)))) •
        hessian u x (gradient u x) -
      (‖gradient u x‖ / (2 * energy lam (u x) (gradient u x) *
        Real.sqrt (energy lam (u x) (gradient u x)))) •
        gradient (fun y ↦ energy lam (u y) (gradient u y)) x := by
  let a : M → ℝ := fun y ↦ ‖gradient u y‖ ^ 2
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  let r : M → ℝ := fun y ↦ ‖gradient u y‖
  let s : M → ℝ := fun y ↦ Real.sqrt (E y)
  have hg : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  have hrne : r x ≠ 0 := norm_ne_zero_iff.mpr hg
  have hsne : s x ≠ 0 := (Real.sqrt_pos.mpr hEpos).ne'
  have hA : ContMDiff model 𝓘(ℝ, ℝ) ∞ a := by
    simpa only [a, energy, zero_mul, add_zero] using energy_contMDiff u hu 0
  have hE := energy_contMDiff u hu lam
  have hr := (norm_gradient_smooth u hu hx).mdifferentiableAt (by simp)
  have hs := ((Real.contDiffAt_sqrt hEpos.ne').contMDiffAt.comp x (hE x)).mdifferentiableAt (by simp)
  have hd := (hr.hasMFDerivAt.div hs.hasMFDerivAt hsne).mfderiv
  have hd' : mvfderiv model (fun y ↦ r y / s y) x =
      (1 / s x) • mvfderiv model r x - (r x / s x ^ 2) • mvfderiv model s x := hd
  have hdr (v : TangentSpace model x) : mvfderiv model r x v =
      (1 / r x) * inner ℝ (hessian u x v) (gradient u x) := by
    have heq : r = fun y ↦ Real.sqrt (a y) := by
      funext y
      exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq, scalar_chain a ((hA x).mdifferentiableAt (by simp)) _ _
      (Real.hasDerivAt_sqrt (pow_ne_zero 2 hrne))]
    have hda : mvfderiv model a x v = 2 * inner ℝ (hessian u x v) (gradient u x) := by
      simpa only [a, energy, zero_mul, mul_zero, add_zero] using mvfderiv_energy u hu 0 x v
    rw [hda]
    simp only [a, Real.sqrt_sq (norm_nonneg _)]
    ring
  have hds (v : TangentSpace model x) : mvfderiv model s x v =
      (1 / (2 * s x)) * mvfderiv model E x v :=
    scalar_chain E ((hE x).mdifferentiableAt (by simp)) _ _ (Real.hasDerivAt_sqrt hEpos.ne') v
  have hsSq : s x ^ 2 = E x := Real.sq_sqrt hEpos.le
  apply ext_inner_right ℝ
  intro v
  have hdual : inner ℝ (gradient (fun y ↦ r y / s y) x) v =
      mvfderiv model (fun y ↦ r y / s y) x v := InnerProductSpace.toDual_symm_apply
  change inner ℝ (gradient (fun y ↦ r y / s y) x) v = _
  rw [hdual, hd']
  simp only [sub_apply, smul_apply, smul_eq_mul, hdr, hds,
    inner_sub_left, real_inner_smul_left]
  have hsym : inner ℝ (hessian u x (gradient u x)) v =
      inner ℝ (hessian u x v) (gradient u x) :=
    (hessian_inner_comm u hu x (gradient u x) v).trans (real_inner_comm _ _)
  rw [hsym, hsSq]
  have hdualE : inner ℝ (gradient E x) v = mvfderiv model E x v := InnerProductSpace.toDual_symm_apply
  change _ = (1 / (r x * s x)) * inner ℝ (hessian u x v) (gradient u x) -
    (r x / (2 * E x * s x)) * inner ℝ (gradient E x) v
  rw [hdualE]
  field_simp

private lemma gradient_log_energy (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M}
    (hEpos : 0 < energy lam (u x) (gradient u x)) :
    gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x =
      (energy lam (u x) (gradient u x))⁻¹ •
        gradient (fun y ↦ energy lam (u y) (gradient u y)) x := by
  apply ext_inner_right ℝ
  intro v
  have hdual : inner ℝ (gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x) v =
      mvfderiv model (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x v :=
    InnerProductSpace.toDual_symm_apply
  have hdualE : inner ℝ (gradient (fun y ↦ energy lam (u y) (gradient u y)) x) v =
      mvfderiv model (fun y ↦ energy lam (u y) (gradient u y)) x v :=
    InnerProductSpace.toDual_symm_apply
  rw [hdual, real_inner_smul_left, hdualE,
    scalar_chain _ ((energy_contMDiff u hu lam x).mdifferentiableAt (by simp)) Real.log _
      (Real.hasDerivAt_log hEpos.ne')]

/-- The literal regular-point LC divergence formula for the weighted complementary projection. -/
lemma divergence_weightedComplementaryProjection
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) {x : M}
    (hx : x ∉ criticalSet u) (hEpos : 0 < energy lam (u x) (gradient u x)) :
    endomorphismDivergence (weightedComplementaryProjection u lam) x =
      (-(‖gradient u x‖ / (2 * Real.sqrt (energy lam (u x) (gradient u x))))) •
        ((ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x)
          (gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x)) +
      (Real.sqrt (energy lam (u x) (gradient u x)) / (2 * ‖gradient u x‖)) •
        (gradientProjection u x
          (gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x)) := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  let V := gradient (fun y ↦ Real.log (E y)) x
  let P : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace model y) - gradientProjection u y
  let f : M → ℝ := fun y ↦ ‖gradient u y‖ / Real.sqrt (E y)
  have hg : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  have hrne : ‖gradient u x‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hEne : E x ≠ 0 := hEpos.ne'
  have hsne : Real.sqrt (E x) ≠ 0 := (Real.sqrt_pos.mpr hEpos).ne'
  have hsSq : Real.sqrt (E x) ^ 2 = E x := Real.sq_sqrt hEpos.le
  have hP := (complement_hom_smooth u hu.1 hx).mdifferentiableAt (by simp)
  have hf := (weight_smooth u lam hu.1 hx hEpos).mdifferentiableAt (by simp)
  have hPadj : (P x).adjoint = P x := by
    simp only [P, map_sub, ContinuousLinearMap.adjoint_id, gradientProjection_adjoint]
  have hGE : gradient E x = E x • V := by
    dsimp only [V]
    rw [gradient_log_energy u lam hu.1 hEpos, smul_smul, mul_inv_cancel₀ hEne, one_smul]
  have hH : hessian u x (gradient u x) = (E x / 2) • V - (lam * u x) • gradient u x := by
    calc
      hessian u x (gradient u x) = (1 / 2 : ℝ) •
          ((2 : ℝ) • (hessian u x (gradient u x) + (lam * u x) • gradient u x)) -
          (lam * u x) • gradient u x := by module
      _ = _ := by rw [← gradient_energy u hu.1 lam x, hGE]; module
  change endomorphismDivergence (fun y ↦ f y • P y) x = _
  rw [endomorphismDivergence_smul f P hf hP, hPadj,
    divergence_complement u hu.1 hx,
    endomorphismDivergence_gradientProjection u lam hu hx hEpos]
  change f x • (-((E x / (2 * ‖gradient u x‖ ^ 2)) •
      ((ContinuousLinearMap.id ℝ (TangentSpace model x) - (2 : ℝ) • gradientProjection u x) V))) +
    P x (gradient f x) = _
  rw [gradient_weight u lam hu.1 hx hEpos, hGE, hH]
  apply ext_inner_right ℝ
  intro w
  simp only [P, f, gradientProjection, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    map_smul, map_sub, inner_add_left, inner_sub_left, inner_neg_left,
    real_inner_smul_left, smul_smul, real_inner_self_eq_norm_sq]
  dsimp only [E, V] at hEne hsne hsSq ⊢
  field_simp [hrne, hEne, hsne]
  rw [hsSq]
  ring

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma projection_parts (u : M → ℝ) (x : M) (v : TangentSpace model x) :
    inner ℝ ((ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x) v)
      (gradientProjection u x v) = 0 ∧
    ‖(ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x) v‖ ^ 2 +
      ‖gradientProjection u x v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hfix : gradientProjection u x (gradientProjection u x v) = gradientProjection u x v :=
    congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A v)
      (gradientProjection_idempotent u x)
  have hinner : inner ℝ v (gradientProjection u x v) = ‖gradientProjection u x v‖ ^ 2 := by
    calc
      inner ℝ v (gradientProjection u x v) =
          inner ℝ v ((gradientProjection u x).adjoint (gradientProjection u x v)) := by
            rw [gradientProjection_adjoint, hfix]
      _ = inner ℝ (gradientProjection u x v) (gradientProjection u x v) :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = _ := real_inner_self_eq_norm_sq _
  simp only [sub_apply, ContinuousLinearMap.id_apply]
  constructor
  · rw [inner_sub_left, hinner, real_inner_self_eq_norm_sq, sub_self]
  · rw [norm_sub_sq_real, hinner]
    ring

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma weightedComplementaryProjection_apply_norm_le
    (u : M → ℝ) (lam : ℝ) (hlam : 0 < lam) (hreg : ZeroIsRegular u)
    (x : M) (v : TangentSpace model x) :
    ‖weightedComplementaryProjection u lam x v‖ ≤ ‖v‖ := by
  have hEpos := energy_pos_on_surface hlam hreg x
  have hspos := Real.sqrt_pos.mpr hEpos
  have hEbound : ‖gradient u x‖ ≤ Real.sqrt (energy lam (u x) (gradient u x)) := by
    calc
      _ = Real.sqrt (‖gradient u x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt
        (le_add_of_nonneg_right (mul_nonneg hlam.le (sq_nonneg (u x))))
  have hweight : ‖gradient u x‖ / Real.sqrt (energy lam (u x) (gradient u x)) ≤ 1 :=
    (div_le_one hspos).mpr hEbound
  have hweight0 : 0 ≤ ‖gradient u x‖ / Real.sqrt (energy lam (u x) (gradient u x)) :=
    div_nonneg (norm_nonneg _) hspos.le
  have hPnorm : ‖(ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x) v‖ ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have hp := (projection_parts u x v).2
    linarith [sq_nonneg ‖gradientProjection u x v‖]
  rw [weightedComplementaryProjection, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight0]
  exact (mul_le_mul_of_nonneg_right hweight (norm_nonneg _)).trans (by simpa using hPnorm)

private lemma norm_divergence_weightedComplementaryProjection_le
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam)
    (hlam : 0 < lam) (hreg : ZeroIsRegular u) {x : M} (hx : x ∉ criticalSet u) :
    ‖endomorphismDivergence (weightedComplementaryProjection u lam) x‖ ≤
      weightedLogEnergyGradient u lam x / 2 := by
  let E := energy lam (u x) (gradient u x)
  let r := ‖gradient u x‖
  let s := Real.sqrt E
  let v := gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x
  let P := ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x
  let f := r / (2 * s)
  let c := s / (2 * r)
  have hrpos : 0 < r := norm_pos_iff.mpr (fun h ↦ hx ((gradient_eq_zero_iff u x).mp h))
  have hEpos : 0 < E := energy_pos_on_surface hlam hreg x
  have hspos : 0 < s := Real.sqrt_pos.mpr hEpos
  have hf : 0 ≤ f := div_nonneg hrpos.le (by positivity)
  have hc : 0 ≤ c := div_nonneg hspos.le (by positivity)
  have hsq : r ^ 2 ≤ s ^ 2 := by
    rw [Real.sq_sqrt hEpos.le]
    exact le_add_of_nonneg_right (mul_nonneg hlam.le (sq_nonneg (u x)))
  have hfc : f ≤ c := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * s) (by positivity : 0 < 2 * r)).mpr
    nlinarith
  have hfcSq : f ^ 2 ≤ c ^ 2 := (sq_le_sq₀ hf hc).mpr hfc
  have hparts := (projection_parts u x v).2
  have horth := (projection_parts u x v).1
  change inner ℝ (P v) (gradientProjection u x v) = 0 at horth
  have hD : endomorphismDivergence (weightedComplementaryProjection u lam) x =
      (-f) • P v + c • gradientProjection u x v :=
    divergence_weightedComplementaryProjection u lam hu hx hEpos
  have hDsq : ‖endomorphismDivergence (weightedComplementaryProjection u lam) x‖ ^ 2 =
      f ^ 2 * ‖P v‖ ^ 2 + c ^ 2 * ‖gradientProjection u x v‖ ^ 2 := by
    rw [hD, norm_add_sq_real]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq,
      real_inner_smul_left, real_inner_smul_right, horth, mul_zero, add_zero]
  have hmajor : ‖endomorphismDivergence (weightedComplementaryProjection u lam) x‖ ^ 2 ≤
      c ^ 2 * ‖v‖ ^ 2 := by
    rw [hDsq]
    have hmul := mul_nonneg (sub_nonneg.mpr hfcSq) (sq_nonneg ‖P v‖)
    change ‖P v‖ ^ 2 + ‖gradientProjection u x v‖ ^ 2 = ‖v‖ ^ 2 at hparts
    nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (weightedLogEnergyGradient_nonneg u lam x) (by norm_num))).mp
  rw [weightedLogEnergyGradient_eq_source u hu.1 lam hlam hreg x]
  change _ ≤ (s / r * ‖v‖ / 2) ^ 2
  calc
    _ ≤ c ^ 2 * ‖v‖ ^ 2 := hmajor
    _ = _ := by dsimp only [c]; ring

private lemma divergence_weighted_smooth
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam)
    (hlam : 0 < lam) (hreg : ZeroIsRegular u) {x : M} (hx : x ∉ criticalSet u) :
    ContMDiffAt model model.tangent ∞ (fun y ↦
      (endomorphismDivergence (weightedComplementaryProjection u lam) y : TangentBundle model M)) x := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  let v : M → ℝ := fun y ↦ Real.log (E y)
  let P : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace model y) - gradientProjection u y
  have hEpos : 0 < E x := energy_pos_on_surface hlam hreg x
  have hs := (Real.contDiffAt_sqrt hEpos.ne').contMDiffAt.comp x (energy_contMDiff u hu.1 lam x)
  have hr := norm_gradient_smooth u hu.1 hx
  have hrne : ‖gradient u x‖ ≠ 0 := norm_ne_zero_iff.mpr
    (fun h ↦ hx ((gradient_eq_zero_iff u x).mp h))
  have hsne := (Real.sqrt_pos.mpr hEpos).ne'
  have hv := gradient_contMDiff v (log_energy_contMDiff u hu.1 hlam hreg) x
  have hP := complement_hom_smooth u hu.1 hx
  have hQ := gradientProjection_contMDiffAt u hu.1 hx
  have hleft := (hr.div₀ ((contMDiffAt_const (c := (2 : ℝ))).mul hs)
    (mul_ne_zero (by norm_num) hsne)).neg
  have hright := hs.div₀ ((contMDiffAt_const (c := (2 : ℝ))).mul hr)
    (mul_ne_zero (by norm_num) hrne)
  have hform := (hleft.smul_section (hP.clm_bundle_apply hv)).add_section
    (hright.smul_section (hQ.clm_bundle_apply hv))
  apply hform.congr_of_eventuallyEq
  filter_upwards [hr.continuousAt.eventually_ne hrne] with y hy
  have hyreg : y ∉ criticalSet u := by
    intro hc
    exact hy (by rw [(gradient_eq_zero_iff u y).mpr hc, norm_zero])
  exact congrArg (fun z : TangentSpace model y ↦ (z : TangentBundle model M))
    (divergence_weightedComplementaryProjection u lam hu hyreg (energy_pos_on_surface hlam hreg y))

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma hom_comp_smooth
    (A B : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hA : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (A y)) x)
    (hB : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (B y)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y ((A y).comp (B y))) x := by
  let t := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hAC := ((contMDiffAt_hom_bundle _).mp hA).2
  have hBC := ((contMDiffAt_hom_bundle _).mp hB).2
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (hAC.clm_comp hBC).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  rw [ContinuousLinearMap.inCoordinates_eq hy hy,
    ContinuousLinearMap.inCoordinates_eq hy hy, ContinuousLinearMap.inCoordinates_eq hy hy]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

private lemma exists_bound_smooth_hom [CompactSpace M]
    (A : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hA : ∀ x, ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (A y)) x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖A x‖ ≤ B := by
  classical
  have : IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _) := by
    obtain ⟨g, hg, hin⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
      (IB := model) (n := ∞) (F := Plane) (E := (TangentSpace model : M → Type _))
    exact ⟨g, hg.continuous, hin⟩
  have hlocal (x : M) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝 x, ‖A y‖ ≤ B := by
    let t := trivializationAt Plane (TangentSpace model : M → Type _) x
    have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    let C : M → Plane →L[ℝ] Plane := fun y ↦ ContinuousLinearMap.inCoordinates
      Plane (TangentSpace model : M → Type _) Plane (TangentSpace model : M → Type _) x y x y (A y)
    have hC : ContinuousAt C x := ((contMDiffAt_hom_bundle _).mp (hA x)).2.continuousAt
    obtain ⟨U, hU, hUb⟩ := eventually_norm_trivializationAt_lt Plane (TangentSpace model : M → Type _) x
    obtain ⟨V, hV, hVb⟩ := eventually_norm_symmL_trivializationAt_lt Plane (TangentSpace model : M → Type _) x
    refine ⟨V * (‖C x‖ + 1) * U, by positivity, ?_⟩
    filter_upwards [t.open_baseSet.mem_nhds hx, hUb, hVb,
      hC.norm.eventually_lt_const (by linarith : ‖C x‖ < ‖C x‖ + 1)] with y hy hyU hyV hyC
    have hrep : A y = (t.symmL ℝ y).comp ((C y).comp (t.continuousLinearMapAt ℝ y)) := by
      dsimp only [C]
      rw [ContinuousLinearMap.inCoordinates_eq hy hy]
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [← t.coe_continuousLinearEquivAt_eq hy, ← t.symm_continuousLinearEquivAt_eq hy]
      simp only [t, ContinuousLinearEquiv.symm_apply_apply]
    rw [hrep]
    calc
      _ ≤ ‖t.symmL ℝ y‖ * (‖C y‖ * ‖t.continuousLinearMapAt ℝ y‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ V * ((‖C x‖ + 1) * U) := by gcongr
      _ = _ := by ring
  choose B hB hloc using hlocal
  let U : M → Set M := fun x ↦ {y | ‖A y‖ ≤ B x}
  obtain ⟨S, hS⟩ := CompactSpace.elim_nhds_subcover U hloc
  refine ⟨∑ x ∈ S, B x, Finset.sum_nonneg (fun x _ ↦ (hB x).le), fun y ↦ ?_⟩
  have hy : y ∈ ⋃ x ∈ S, U x := by rw [hS]; trivial
  rcases mem_iUnion.mp hy with ⟨x, hx⟩
  rcases mem_iUnion.mp hx with ⟨hxS, hyU⟩
  exact hyU.trans (Finset.single_le_sum (fun z _ ↦ (hB z).le) hxS)

private lemma norm_section_continuousAt
    (Z : ∀ y : M, TangentSpace model y) {x : M}
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x) :
    ContinuousAt (fun y ↦ ‖Z y‖) x := by
  have h := (hZ.inner_bundle hZ).continuousAt.sqrt
  simpa only [← norm_eq_sqrt_real_inner] using h

private lemma trace_comp_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (W A : E →L[ℝ] E) (hW : ∀ v, ‖W v‖ ≤ ‖v‖) (B : ℝ) (hA : ‖A‖ ≤ B) :
    |LinearMap.trace ℝ E (W.comp A).toLinearMap| ≤ 2 * B := by
  classical
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), B := by
      apply Finset.sum_le_sum
      intro i _
      have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
      change |inner ℝ (b i) (W (A (b i)))| ≤ B
      calc
        _ ≤ ‖b i‖ * ‖W (A (b i))‖ := by
          simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (b i) (W (A (b i)))
        _ ≤ ‖b i‖ * ‖A (b i)‖ := mul_le_mul_of_nonneg_left (hW _) (norm_nonneg _)
        _ ≤ ‖b i‖ * (‖A‖ * ‖b i‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ B := by simpa only [hbi, one_mul, mul_one] using hA
    _ = _ := by simp [hdim]

omit [ChartedSpace Plane M] [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma measurable_off_finite [MeasurableSpace M] [BorelSpace M] [T2Space M]
    (S : Set M) (hS : S.Finite) (f : M → ℝ)
    (hf : ∀ x, x ∉ S → ContinuousAt f x) : Measurable f := by
  have hc : ContinuousOn f Sᶜ := fun x hx ↦ (hf x hx).continuousWithinAt
  exact hc.measurable_of_countable_compl (by simpa only [compl_compl] using hS.countable)

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma weak_identity_weighted [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [T2Space M] (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ) :
    letI _weightedProjectionMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    IsEigenfunction u lam → 0 < lam → ZeroIsRegular u → (criticalSet u).Finite →
    Integrable (fun x ↦ ‖endomorphismDivergence (weightedComplementaryProjection u lam) x‖)
      (riemannianVolume g) →
    ∀ X : ∀ y : M, TangentSpace model y,
      ContMDiff model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) →
      Integrable (fun x ↦ inner ℝ (endomorphismDivergence (weightedComplementaryProjection u lam) x) (X x))
        (riemannianVolume g) ∧
      Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((weightedComplementaryProjection u lam x).comp (∇ X x)).toLinearMap) (riemannianVolume g) ∧
      (∫ x, inner ℝ (endomorphismDivergence (weightedComplementaryProjection u lam) x) (X x)
        ∂riemannianVolume g) =
      -(∫ x, LinearMap.trace ℝ (TangentSpace model x)
        ((weightedComplementaryProjection u lam x).comp (∇ X x)).toLinearMap ∂riemannianVolume g) := by
  let _weightedProjectionMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro hu hlam hreg hS hDnorm X hX
  let μ := riemannianVolume g
  have : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume g
  let W := weightedComplementaryProjection u lam
  let D := fun x ↦ endomorphismDivergence W x
  let A := fun x ↦ ∇ X x
  let d₁ := fun x ↦ inner ℝ (D x) (X x)
  let d₂ := fun x ↦ LinearMap.trace ℝ (TangentSpace model x) ((W x).comp (A x)).toLinearMap
  have hD (x : M) (hx : x ∉ criticalSet u) := divergence_weighted_smooth u lam hu hlam hreg hx
  have hd₁meas : Measurable d₁ := measurable_off_finite (criticalSet u) hS d₁
    (fun x hx ↦ ((hD x hx).inner_bundle (hX x)).continuousAt)
  have hA := fun x ↦ leviCivita_hom_contMDiffAt X (hX x)
  have hd₂meas : Measurable d₂ := by
    apply measurable_off_finite (criticalSet u) hS d₂
    intro x hx
    exact (contMDiffAt_trace_endomorphism _ (hom_comp_smooth W A
      (weightedComplementaryProjection_smooth u lam hu.1 hx (energy_pos_on_surface hlam hreg x))
      (hA x))).continuousAt
  have hXnorm : Continuous (fun x ↦ ‖X x‖) :=
    continuous_iff_continuousAt.mpr (fun x ↦ norm_section_continuousAt X (hX x))
  obtain ⟨B, hB⟩ := (isCompact_range hXnorm).bddAbove
  have hBX (x : M) : ‖X x‖ ≤ max B 0 := (hB (mem_range_self x)).trans (le_max_left _ _)
  have hd₁ : Integrable d₁ μ := by
    apply (hDnorm.mul_const (max B 0)).mono' hd₁meas.aestronglyMeasurable
    exact Eventually.of_forall fun x ↦
      (by
        change |inner ℝ (D x) (X x)| ≤ ‖D x‖ * max B 0
        calc
          _ ≤ ‖D x‖ * ‖X x‖ := by
            simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (D x) (X x)
          _ ≤ _ := mul_le_mul_of_nonneg_left (hBX x) (norm_nonneg _))
  obtain ⟨C, hC0, hC⟩ := exists_bound_smooth_hom A hA
  have hd₂ : Integrable d₂ μ := by
    apply (integrable_const (2 * C)).mono' hd₂meas.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change |LinearMap.trace ℝ (TangentSpace model x) ((W x).comp (A x)).toLinearMap| ≤ 2 * C
    apply trace_comp_bound _ (W x) (A x)
      (weightedComplementaryProjection_apply_norm_le u lam hlam hreg x) C (hC x)
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  have hZ : ∀ x, x ∉ hS.toFinset → ContMDiffAt model model.tangent ∞
      (fun y ↦ (W y (X y) : TangentBundle model M)) x := by
    intro x hx
    exact (weightedComplementaryProjection_smooth u lam hu.1 (by simpa using hx)
      (energy_pos_on_surface hlam hreg x)).clm_bundle_apply (hX x)
  have hbound : ∃ B : ℝ, ∀ x, ‖W x (X x)‖ ≤ B :=
    ⟨max B 0, fun x ↦ (weightedComplementaryProjection_apply_norm_le u lam hlam hreg x (X x)).trans (hBX x)⟩
  have hdiv : ∀ x, x ∉ hS.toFinset → LinearMap.trace ℝ (TangentSpace model x)
      (∇ (fun y ↦ W y (X y)) x).toLinearMap = d₁ x + d₂ x := by
    intro x hx
    exact trace_leviCivita_endomorphism_apply W X
      ((weightedComplementaryProjection_smooth u lam hu.1 (by simpa using hx)
        (energy_pos_on_surface hlam hreg x)).mdifferentiableAt (by simp))
      ((hX x).mdifferentiableAt (by simp))
  have hzero := integral_trace_leviCivita_eq_zero_of_finite_singularities g hS.toFinset
    (fun y ↦ W y (X y)) hZ hbound (fun x ↦ d₁ x + d₂ x) (hd₁.add hd₂) hdiv
  have hsum : (∫ x, d₁ x ∂μ) + (∫ x, d₂ x ∂μ) = 0 := by
    rw [← integral_add hd₁ hd₂]
    exact hzero
  exact ⟨hd₁, hd₂, eq_neg_of_add_eq_zero_left hsum⟩

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
/-- The genuine weak divergence of the weighted complementary gradient projection
has an eigenfunction-uniform bound in the fixed exponent needed for compactness. -/
theorem exists_uniform_weakDivergence_weightedComplementaryProjection_bounds
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (g : SmoothMetric M) (N : ℕ) :
    letI _weightedProjectionMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (lam : ℝ),
      IsEigenfunction u lam → 0 < lam → IsMorse u → ZeroIsRegular u →
      (criticalSet u).encard ≤ N →
      (∫ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g) = 0 →
      let W := weightedComplementaryProjection u lam
      let D := fun x ↦ endomorphismDivergence W x
      MemLp (fun x ↦ ‖D x‖) (12 / 7) (riemannianVolume g) ∧
      lpNorm (fun x ↦ ‖D x‖) (12 / 7) (riemannianVolume g) ≤ C ∧
      ∀ X : ∀ y : M, TangentSpace model y,
        ContMDiff model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) →
        Integrable (fun x ↦ inner ℝ (D x) (X x)) (riemannianVolume g) ∧
        Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
          ((W x).comp (∇ X x)).toLinearMap) (riemannianVolume g) ∧
        (∫ x, inner ℝ (D x) (X x) ∂riemannianVolume g) =
          -(∫ x, LinearMap.trace ℝ (TangentSpace model x)
            ((W x).comp (∇ X x)).toLinearMap ∂riemannianVolume g) := by
  let _weightedProjectionMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  obtain ⟨C, hC, hBounds⟩ := exists_uniform_normalized_logEnergy_bounds g N
  refine ⟨C, hC, ?_⟩
  intro u lam hu hlam hm hreg hN hmean
  obtain ⟨hA, _, _, _, hAnorm, _, _, _⟩ := hBounds u lam hu hlam hm hreg hN hmean
  let μ := riemannianVolume g
  let D := fun x ↦ endomorphismDivergence (weightedComplementaryProjection u lam) x
  have hS : (criticalSet u).Finite := finite_of_encard_le_coe hN
  have hDmeas : Measurable (fun x ↦ ‖D x‖) :=
    measurable_off_finite (criticalSet u) hS _ (fun x hx ↦
      norm_section_continuousAt D (divergence_weighted_smooth u lam hu hlam hreg hx))
  have hmajor : ∀ᵐ x ∂μ, ‖‖D x‖‖ ≤ weightedLogEnergyGradient u lam x := by
    filter_upwards [hS.countable.ae_notMem μ] with x hx
    rw [norm_norm]
    have h := norm_divergence_weightedComplementaryProjection_le u lam hu hlam hreg hx
    change ‖D x‖ ≤ weightedLogEnergyGradient u lam x / 2 at h
    exact h.trans (by nlinarith [weightedLogEnergyGradient_nonneg u lam x])
  have hDlp : MemLp (fun x ↦ ‖D x‖) (12 / 7) μ :=
    hA.mono' hDmeas.aestronglyMeasurable hmajor
  have hNorm : lpNorm (fun x ↦ ‖D x‖) (12 / 7) μ ≤
      lpNorm (weightedLogEnergyGradient u lam) (12 / 7) μ := by
    have h := (ENNReal.toReal_le_toReal hDlp.ne hA.ne).mpr
      (eLpNorm_mono_ae_real hDmeas.aestronglyMeasurable hmajor)
    simpa only [toReal_eLpNorm] using h
  refine ⟨hDlp, hNorm.trans hAnorm, ?_⟩
  exact weak_identity_weighted g u lam hu hlam hreg hS (hDlp.integrable (by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num))

end CriticalPoint
