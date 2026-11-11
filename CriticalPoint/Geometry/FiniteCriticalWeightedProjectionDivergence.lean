module

public import CriticalPoint.Geometry.WeightedProjectionDivergence
import CriticalPoint.Geometry.GradientLocal
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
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
# Weighted complementary divergence for finite critical sets

The actual weighted complementary projection remains bounded when energy vanishes.
Its pointwise divergence formula and logarithmic-gradient bound hold off the finite
critical set. Bounded finite-singularity Stokes extends the divergence globally.
Every supplied Lp bound on the weighted logarithmic gradient, with p at least one,
therefore controls this genuine weak divergence, without a Morse or regular-zero
hypothesis.
-/

@[expose] public section

open Bundle ContinuousLinearMap Filter MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]
local instance finiteCriticalWeightedProjectionMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
local notation "∇" => CovariantDerivative.leviCivitaConnection model M

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma energy_pos_of_not_critical (u : M → ℝ) (lam : ℝ) (hlam : 0 < lam)
    {x : M} (hx : x ∉ criticalSet u) : 0 < energy lam (u x) (gradient u x) :=
  (energy_pos_iff hlam).mpr (Or.inl (fun hz ↦ hx ((gradient_eq_zero_iff u x).mp hz)))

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

private theorem weightedLogEnergy_gradient_log (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ)
    {x : M} (hpos : 0 < energy lam (u x) (gradient u x)) :
    gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x =
      (energy lam (u x) (gradient u x))⁻¹ •
        gradient (fun y ↦ energy lam (u y) (gradient u y)) x := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu lam
  change gradient (fun y ↦ Real.log (E y)) x = (E x)⁻¹ • gradient E x
  apply ext_inner_right ℝ
  intro v
  have hleft : inner ℝ (gradient (fun y ↦ Real.log (E y)) x) v =
      mvfderiv model (fun y ↦ Real.log (E y)) x v := InnerProductSpace.toDual_symm_apply
  have hright : inner ℝ (gradient E x) v = mvfderiv model E x v :=
    InnerProductSpace.toDual_symm_apply
  rw [hleft, real_inner_smul_left, hright]
  change mvfderiv model (Real.log ∘ E) x v = _
  rw [mvfderiv_comp x (Real.hasDerivAt_log hpos.ne').differentiableAt.mdifferentiableAt
    (hE.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ Real.log (E x) (mvfderiv model E x v) = _
  rw [(Real.hasDerivAt_log hpos.ne').hasFDerivAt.fderiv]
  change mvfderiv model E x v * (E x)⁻¹ = (E x)⁻¹ * mvfderiv model E x v
  exact mul_comm _ _

private theorem weightedLogEnergyGradient_eq_source_of_energy_pos (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ)
    {x : M} (hpos : 0 < energy lam (u x) (gradient u x)) :
    weightedLogEnergyGradient u lam x =
      Real.sqrt (energy lam (u x) (gradient u x)) / ‖gradient u x‖ *
        ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖ := by
  rw [weightedLogEnergyGradient, weightedLogEnergy_gradient_log u hu lam hpos,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    Real.sqrt_div (sq_nonneg _) _, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul hpos.le _, Real.sqrt_sq (norm_nonneg _)]
  have hs : Real.sqrt (energy lam (u x) (gradient u x)) *
      (energy lam (u x) (gradient u x))⁻¹ =
      (Real.sqrt (energy lam (u x) (gradient u x)))⁻¹ := by
    simpa only [div_eq_mul_inv] using
      (Real.sqrt_div_self (x := energy lam (u x) (gradient u x)))
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [← hs]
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
/-- The totalized weighted complement is contractive, including energy-zero points. -/
theorem weightedComplementaryProjection_apply_norm_le_of_nonneg
    (u : M → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (x : M) (v : TangentSpace model x) :
    ‖weightedComplementaryProjection u lam x v‖ ≤ ‖v‖ := by
  have hEbound : ‖gradient u x‖ ≤ Real.sqrt (energy lam (u x) (gradient u x)) := by
    calc
      _ = Real.sqrt (‖gradient u x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt
        (le_add_of_nonneg_right (mul_nonneg hlam (sq_nonneg (u x))))
  have hweight : ‖gradient u x‖ / Real.sqrt (energy lam (u x) (gradient u x)) ≤ 1 :=
    by
      by_cases hs : Real.sqrt (energy lam (u x) (gradient u x)) = 0
      · simp only [hs, div_zero, zero_le_one]
      · exact (div_le_one (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs))).mpr hEbound
  have hweight0 : 0 ≤ ‖gradient u x‖ / Real.sqrt (energy lam (u x) (gradient u x)) :=
    div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hPnorm : ‖(ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x) v‖ ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have hp := (projection_parts u x v).2
    linarith [sq_nonneg ‖gradientProjection u x v‖]
  rw [weightedComplementaryProjection, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight0]
  exact (mul_le_mul_of_nonneg_right hweight (norm_nonneg _)).trans (by simpa using hPnorm)

/-- The actual divergence is dominated by half the weighted logarithmic gradient. -/
theorem norm_divergence_weightedComplementaryProjection_le_of_not_critical
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam)
    (hlam : 0 < lam) {x : M} (hx : x ∉ criticalSet u) :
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
  have hEpos : 0 < E := energy_pos_of_not_critical u lam hlam hx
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
  rw [weightedLogEnergyGradient_eq_source_of_energy_pos u hu.1 lam hEpos]
  change _ ≤ (s / r * ‖v‖ / 2) ^ 2
  calc
    _ ≤ c ^ 2 * ‖v‖ ^ 2 := hmajor
    _ = _ := by dsimp only [c]; ring

/-- The actual divergence is smooth at every noncritical point. -/
theorem divergence_weightedComplementaryProjection_contMDiffAt_of_not_critical
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam)
    (hlam : 0 < lam) {x : M} (hx : x ∉ criticalSet u) :
    ContMDiffAt model model.tangent ∞ (fun y ↦
      (endomorphismDivergence (weightedComplementaryProjection u lam) y : TangentBundle model M)) x := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  let v : M → ℝ := fun y ↦ Real.log (E y)
  let P : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace model y) - gradientProjection u y
  have hEpos : 0 < E x := energy_pos_of_not_critical u lam hlam hx
  have hs := (Real.contDiffAt_sqrt hEpos.ne').contMDiffAt.comp x (energy_contMDiff u hu.1 lam x)
  have hr := norm_gradient_smooth u hu.1 hx
  have hrne : ‖gradient u x‖ ≠ 0 := norm_ne_zero_iff.mpr
    (fun h ↦ hx ((gradient_eq_zero_iff u x).mp h))
  have hsne := (Real.sqrt_pos.mpr hEpos).ne'
  have hv := gradient_contMDiffAt v
    ((Real.contDiffAt_log.mpr hEpos.ne').contMDiffAt.comp x (energy_contMDiff u hu.1 lam x))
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
    (divergence_weightedComplementaryProjection u lam hu hyreg (energy_pos_of_not_critical u lam hlam hyreg))

/-- The actual weighted complement is smooth at every noncritical point. -/
theorem weightedComplementaryProjection_contMDiffAt_of_not_critical
    (u : M → ℝ) (lam : ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hlam : 0 < lam) {x : M} (hx : x ∉ criticalSet u) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        (weightedComplementaryProjection u lam y)) x :=
  weightedComplementaryProjection_smooth u lam hu hx
    (energy_pos_of_not_critical u lam hlam hx)

/-- Projecting the actual divergence onto the complementary line gives equation (4.5). -/
theorem complementary_divergence_weightedComplementaryProjection_of_not_critical
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam)
    (hlam : 0 < lam) {x : M} (hx : x ∉ criticalSet u) :
    (ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x)
        (endomorphismDivergence (weightedComplementaryProjection u lam) x) =
      (-(‖gradient u x‖ / (2 * Real.sqrt (energy lam (u x) (gradient u x))))) •
        ((ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x)
          (gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x)) := by
  have hfix (w : TangentSpace model x) :
      gradientProjection u x (gradientProjection u x w) = gradientProjection u x w :=
    congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A w)
      (gradientProjection_idempotent u x)
  rw [divergence_weightedComplementaryProjection u lam hu hx
    (energy_pos_of_not_critical u lam hlam hx)]
  simp only [map_add, map_smul, sub_apply, ContinuousLinearMap.id_apply,
    map_sub, hfix, sub_self, sub_zero, smul_zero, add_zero]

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
/-- Bounded finite-singularity removal gives the actual global weak divergence. -/
theorem weakDivergence_weightedComplementaryProjection_of_finite_criticalSet [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [T2Space M] (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ) :
    letI _weightedProjectionMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    IsEigenfunction u lam → 0 < lam → (criticalSet u).Finite →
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
  intro hu hlam hS hDnorm X hX
  let μ := riemannianVolume g
  have : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume g
  let W := weightedComplementaryProjection u lam
  let D := fun x ↦ endomorphismDivergence W x
  let A := fun x ↦ ∇ X x
  let d₁ := fun x ↦ inner ℝ (D x) (X x)
  let d₂ := fun x ↦ LinearMap.trace ℝ (TangentSpace model x) ((W x).comp (A x)).toLinearMap
  have hD (x : M) (hx : x ∉ criticalSet u) := divergence_weightedComplementaryProjection_contMDiffAt_of_not_critical u lam hu hlam hx
  have hd₁meas : Measurable d₁ := measurable_off_finite (criticalSet u) hS d₁
    (fun x hx ↦ ((hD x hx).inner_bundle (hX x)).continuousAt)
  have hA := fun x ↦ leviCivita_hom_contMDiffAt X (hX x)
  have hd₂meas : Measurable d₂ := by
    apply measurable_off_finite (criticalSet u) hS d₂
    intro x hx
    exact (contMDiffAt_trace_endomorphism _ (hom_comp_smooth W A
      (weightedComplementaryProjection_smooth u lam hu.1 hx (energy_pos_of_not_critical u lam hlam (by simpa using hx)))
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
      (weightedComplementaryProjection_apply_norm_le_of_nonneg u lam hlam.le x) C (hC x)
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  have hZ : ∀ x, x ∉ hS.toFinset → ContMDiffAt model model.tangent ∞
      (fun y ↦ (W y (X y) : TangentBundle model M)) x := by
    intro x hx
    exact (weightedComplementaryProjection_smooth u lam hu.1 (by simpa using hx)
      (energy_pos_of_not_critical u lam hlam (by simpa using hx))).clm_bundle_apply (hX x)
  have hbound : ∃ B : ℝ, ∀ x, ‖W x (X x)‖ ≤ B :=
    ⟨max B 0, fun x ↦ (weightedComplementaryProjection_apply_norm_le_of_nonneg u lam hlam.le x (X x)).trans (hBX x)⟩
  have hdiv : ∀ x, x ∉ hS.toFinset → LinearMap.trace ℝ (TangentSpace model x)
      (∇ (fun y ↦ W y (X y)) x).toLinearMap = d₁ x + d₂ x := by
    intro x hx
    exact trace_leviCivita_endomorphism_apply W X
      ((weightedComplementaryProjection_smooth u lam hu.1 (by simpa using hx)
        (energy_pos_of_not_critical u lam hlam (by simpa using hx))).mdifferentiableAt (by simp))
      ((hX x).mdifferentiableAt (by simp))
  have hzero := integral_trace_leviCivita_eq_zero_of_finite_singularities g hS.toFinset
    (fun y ↦ W y (X y)) hZ hbound (fun x ↦ d₁ x + d₂ x) (hd₁.add hd₂) hdiv
  have hsum : (∫ x, d₁ x ∂μ) + (∫ x, d₂ x ∂μ) = 0 := by
    rw [← integral_add hd₁ hd₂]
    exact hzero
  exact ⟨hd₁, hd₂, eq_neg_of_add_eq_zero_left hsum⟩


omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
/-- The actual divergence length is measurable even at its totalized critical values. -/
theorem measurable_norm_divergence_weightedComplementaryProjection_of_finite_criticalSet
    [MeasurableSpace M] [BorelSpace M] [T2Space M]
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsEigenfunction u lam → 0 < lam → (criticalSet u).Finite →
      Measurable (fun x ↦ ‖endomorphismDivergence (weightedComplementaryProjection u lam) x‖) := by
  let _finiteCriticalWeightedProjectionMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hu hlam hS
  exact measurable_off_finite (criticalSet u) hS _ (fun x hx ↦
    norm_section_continuousAt _
      (divergence_weightedComplementaryProjection_contMDiffAt_of_not_critical u lam hu hlam hx))

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
/-- Every genuine weighted-logarithmic-gradient Lp bound with p at least one
controls the global weak divergence, without Morse or regular-value conditions. -/
theorem weightedComplementaryProjection_finite_critical_lp_data
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsEigenfunction u lam → 0 < lam → (criticalSet u).Finite →
    ∀ p : ℝ≥0∞, 1 ≤ p → MemLp (weightedLogEnergyGradient u lam) p (riemannianVolume g) →
      let v := fun x ↦ Real.log (energy lam (u x) (gradient u x))
      let W := weightedComplementaryProjection u lam
      let D := endomorphismDivergence W
      MemLp (fun x ↦ ‖D x‖) p (riemannianVolume g) ∧
      eLpNorm (fun x ↦ ‖D x‖) p (riemannianVolume g) ≤
        eLpNorm (weightedLogEnergyGradient u lam) p (riemannianVolume g) ∧
      (∀ x, x ∉ criticalSet u →
        (ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x) (D x) =
          (-(‖gradient u x‖ / (2 * Real.sqrt (energy lam (u x) (gradient u x))))) •
            ((ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x)
              (gradient v x))) ∧
      ∀ X : ∀ x : M, TangentSpace model x,
        ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
        Integrable (fun x ↦ inner ℝ (D x) (X x)) (riemannianVolume g) ∧
        Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
          ((W x).comp (∇ X x)).toLinearMap) (riemannianVolume g) ∧
        (∫ x, inner ℝ (D x) (X x) ∂riemannianVolume g) =
          -(∫ x, LinearMap.trace ℝ (TangentSpace model x)
            ((W x).comp (∇ X x)).toLinearMap ∂riemannianVolume g) := by
  let _finiteCriticalWeightedProjectionMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hu hlam hS p hp hA v W D
  have : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  have hDm := measurable_norm_divergence_weightedComplementaryProjection_of_finite_criticalSet
    g u lam hu hlam hS
  have hmajor : ∀ᵐ x ∂riemannianVolume g, ‖‖D x‖‖ ≤ weightedLogEnergyGradient u lam x := by
    filter_upwards [hS.countable.ae_notMem (riemannianVolume g)] with x hx
    rw [norm_norm]
    have h := norm_divergence_weightedComplementaryProjection_le_of_not_critical u lam hu hlam hx
    change ‖D x‖ ≤ weightedLogEnergyGradient u lam x / 2 at h
    exact h.trans (by linarith [weightedLogEnergyGradient_nonneg u lam x])
  have hDlp : MemLp (fun x ↦ ‖D x‖) p (riemannianVolume g) :=
    hA.mono' hDm.aestronglyMeasurable hmajor
  refine ⟨hDlp, eLpNorm_mono_ae_real hDm.aestronglyMeasurable hmajor,
    fun x hx ↦ complementary_divergence_weightedComplementaryProjection_of_not_critical
      u lam hu hlam hx, ?_⟩
  exact weakDivergence_weightedComplementaryProjection_of_finite_criticalSet
    g u lam hu hlam hS (hDlp.integrable hp)

end CriticalPoint
