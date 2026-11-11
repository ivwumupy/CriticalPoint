module

public import CriticalPoint.Geometry.WeightedAuxiliaryTensorEstimates
import CriticalPoint.Geometry.EndomorphismScalarDivergence
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Module

/-!
# Auxiliary tensor divergence away from singular energy

For an actual smooth eigenfunction, the normalized tensor and its weighted
tracefree part satisfy their original curvature/divergence identities at every
point where the energy is nonzero. In particular this holds away from the
critical set when the eigenvalue is positive. Neither Morse critical points nor
regularity of the zero value is needed; the energy may vanish elsewhere.

The numerator identity is already proved for the actual Levi-Civita Hessian.
Continuity makes energy nonzero near the chosen point, so the normalized tensor
agrees locally with the numerator divided by energy. Locality of the actual
covariant derivative transfers its divergence identity. The scalar product and
logarithm chain rules then give the original weighted main/error decomposition.
All tensors, derivatives and norms retain the exact ambient metric instance.

Source: Gu–Yau, Section 3.2, Proposition 3.3 and Proposition 3.5. This localizes
the calculations in `AuxiliaryTensorDivergence` and
`WeightedAuxiliaryTensorEstimates`; extending the resulting identity weakly
across the singular set is a separate step.
-/

@[expose] public section
open Bundle ContinuousLinearMap Filter Set
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private theorem localized_divergence_congr
    (Q R : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (hQR : ∀ᶠ y in 𝓝 x, Q y = R y) :
    endomorphismDivergence Q x = endomorphismDivergence R x := by
  have hR : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (R y)) x := by
    apply hQ.congr_of_eventuallyEq
    filter_upwards [hQR] with y hy
    exact congrArg (fun A ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
      (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y A) hy.symm
  have hx : Q x = R x := hQR.self_of_nhds
  apply ext_inner_right ℝ
  intro w
  rw [inner_endomorphismDivergence, inner_endomorphismDivergence]
  congr 1
  ext v
  let Y : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane w
  have hY := FiberBundle.mdifferentiableAt_extend model Plane w
  have hYx : Y x = w := FiberBundle.extend_apply_self Plane w
  change endomorphismDerivative Q x v w = endomorphismDerivative R x v w
  rw [← hYx, endomorphismDerivative_apply Q hQ Y hY,
    endomorphismDerivative_apply R hR Y hY]
  have hcov := (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hQ.clm_bundle_apply hY) (hR.clm_bundle_apply hY) (by simp)
    (hQR.mono (fun y hy ↦ congrArg (fun A ↦ A (Y y)) hy))
  rw [hcov, hx]

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem localized_gradient_log (f : M → ℝ) {x : M}
    (hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f x) (hfx : f x ≠ 0) :
    gradient (fun y ↦ Real.log (f y)) x = (f x)⁻¹ • gradient f x := by
  apply ext_inner_right ℝ
  intro v
  have hleft : inner ℝ (gradient (fun y ↦ Real.log (f y)) x) v =
      mvfderiv model (fun y ↦ Real.log (f y)) x v := InnerProductSpace.toDual_symm_apply
  have hright : inner ℝ (gradient f x) v = mvfderiv model f x v :=
    InnerProductSpace.toDual_symm_apply
  rw [hleft, real_inner_smul_left, hright]
  change mvfderiv model (Real.log ∘ f) x v = _
  have hlog := Real.hasDerivAt_log hfx
  rw [mvfderiv_comp x hlog.differentiableAt.mdifferentiableAt hf]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  rw [hlog.hasFDerivAt.fderiv]
  change mvfderiv model f x v * (f x)⁻¹ = (f x)⁻¹ * mvfderiv model f x v
  exact mul_comm _ _

/-- Local normalized auxiliary-tensor divergence at any point where its actual energy is nonzero. -/
theorem endomorphismDivergence_auxiliaryTensor_of_energy_ne_zero
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) {x : M}
    (hEx : energy lam (u x) (gradient u x) ≠ 0) :
    endomorphismDivergence (auxiliaryTensor u lam) x =
      -(auxiliaryTensor u lam x
        (gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x)) -
        (gaussianCurvature x * u x / energy lam (u x) (gradient u x)) • gradient u x := by
  let P := auxiliaryTensor u lam
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu.1 lam
  have hP := (auxiliaryTensor_contMDiffAt u lam hu.1 hEx).mdifferentiableAt (by simp)
  have hPadj : (P x).adjoint = P x := auxiliaryTensor_adjoint u lam hu.1 x
  have hNorm : ∀ᶠ y in 𝓝 x, E y • P y =
      (innerSL ℝ (gradient u y)).smulRight (gradient u y) - u y • hessian u y := by
    filter_upwards [(hE x).continuousAt.eventually_ne hEx] with y hy
    change E y • ((E y)⁻¹ • _) = _
    rw [smul_smul, mul_inv_cancel₀ hy, one_smul]
  have hlog := localized_gradient_log E ((hE x).mdifferentiableAt (by simp)) hEx
  have hprod := endomorphismDivergence_smul E P
    ((hE x).mdifferentiableAt (by simp)) hP
  rw [hPadj] at hprod
  have hnum := endomorphismDivergence_eigenfunctionTensor u lam hu x
  have hlocal := localized_divergence_congr (fun y ↦ E y • P y)
    (fun y ↦ (innerSL ℝ (gradient u y)).smulRight (gradient u y) - u y • hessian u y)
    (((hE x).mdifferentiableAt (by simp)).smul_section hP) hNorm
  rw [← hlocal] at hnum
  rw [hprod] at hnum
  have hscaled := congrArg (fun v : TangentSpace model x ↦ (E x)⁻¹ • v) hnum
  rw [smul_add, smul_smul, inv_mul_cancel₀ hEx, one_smul] at hscaled
  have hsolve : endomorphismDivergence P x =
      (E x)⁻¹ • (-(gaussianCurvature x * u x) • gradient u x) -
        (E x)⁻¹ • P x (gradient E x) := (eq_sub_iff_add_eq).mpr hscaled
  rw [hsolve]
  change (E x)⁻¹ • (-(gaussianCurvature x * u x) • gradient u x) -
      (E x)⁻¹ • P x (gradient E x) =
    -(P x (gradient (fun y ↦ Real.log (E y)) x)) -
      (gaussianCurvature x * u x / E x) • gradient u x
  rw [hlog, map_smul, smul_smul]
  simp only [div_eq_mul_inv]
  module

private lemma local_weight_smooth : ContDiff ℝ ∞ auxiliaryTensorWeight := by
  exact (contDiff_const.add (contDiff_id.pow 2)).inv (fun s ↦ by positivity)

private abbrev homSection (A : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) :=
  fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
    (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (A y)

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma identity_hom_smooth (x : M) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (homSection (fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace model y))) x := by
  let t := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (contMDiffAt_const (c := ContinuousLinearMap.id ℝ Plane)).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  rw [ContinuousLinearMap.inCoordinates_eq hy hy]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

private lemma divergence_sub_half_identity
    (P : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hP : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection P) x) :
    endomorphismDivergence (fun y ↦ P y - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace model y)) x =
      endomorphismDivergence P x := by
  let T : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ P y - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace model y)
  have hT := (hP.sub_section ((contMDiffAt_const (c := (1 / 2 : ℝ))).smul_section (identity_hom_smooth x))).mdifferentiableAt (by simp)
  have hPm := hP.mdifferentiableAt (by simp)
  have hd (v w : TangentSpace model x) : endomorphismDerivative T x v w = endomorphismDerivative P x v w := by
    let Y : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane w
    have hY := FiberBundle.mdifferentiableAt_extend model Plane w
    have hYx : Y x = w := FiberBundle.extend_apply_self Plane w
    rw [← hYx, endomorphismDerivative_apply T hT Y hY,
      endomorphismDerivative_apply P hPm Y hY]
    have heq : (fun y ↦ T y (Y y)) + (1 / 2 : ℝ) • Y = (fun y ↦ P y (Y y)) := by
      funext y
      simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply]
      module
    have hsum := (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.add
      (hT.clm_bundle_apply hY) ((mdifferentiableAt_const (c := (1 / 2 : ℝ))).smul_section hY)
    change (CovariantDerivative.leviCivitaConnection model M)
      ((fun y ↦ T y (Y y)) + (1 / 2 : ℝ) • Y) x =
        (CovariantDerivative.leviCivitaConnection model M) (fun y ↦ T y (Y y)) x +
          (CovariantDerivative.leviCivitaConnection model M) ((1 / 2 : ℝ) • Y) x at hsum
    rw [heq, (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.smul_const
      (1 / 2 : ℝ) hY] at hsum
    have hc := congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A v) hsum
    simp only [add_apply, smul_apply] at hc
    simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [hc]
    dsimp only [T, Y]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    module
  apply ext_inner_right ℝ
  intro w
  have heq : (endomorphismDerivative T x).flip w = (endomorphismDerivative P x).flip w := by
    ext v
    exact hd v w
  rw [inner_endomorphismDivergence, heq, inner_endomorphismDivergence]

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma gradient_scalar_comp (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (v : M → ℝ) (x : M) (hv : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ v x) :
    gradient (fun y ↦ F (v y)) x = deriv F (v x) • gradient v x := by
  apply ext_inner_right ℝ
  intro w
  have hleft : inner ℝ (gradient (fun y ↦ F (v y)) x) w =
      mvfderiv model (F ∘ v) x w := InnerProductSpace.toDual_symm_apply
  have hright : inner ℝ (gradient v x) w = mvfderiv model v x w :=
    InnerProductSpace.toDual_symm_apply
  rw [hleft, real_inner_smul_left, hright, mvfderiv_comp x
    ((hF.differentiable (by simp)).differentiableAt.mdifferentiableAt)
    (hv.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  rw [(hF.differentiable (by simp) (v x)).hasDerivAt.hasFDerivAt.fderiv]
  change mvfderiv model v x w * deriv F (v x) = deriv F (v x) * mvfderiv model v x w
  exact mul_comm _ _

/-- The original weighted auxiliary divergence identity holds at any point
where the actual energy is nonzero, independently of energy values elsewhere. -/
theorem endomorphismDivergence_weightedAuxiliaryTensor_of_energy_ne_zero (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam) {x : M}
    (hE : energy lam (u x) (gradient u x) ≠ 0) :
    endomorphismDivergence (weightedAuxiliaryTensor u lam) x =
      auxiliaryDivergenceMain u lam x + auxiliaryDivergenceError u lam x := by
  let v : M → ℝ := fun y ↦ Real.log (energy lam (u y) (gradient u y))
  let T : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ auxiliaryTensor u lam y - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace model y)
  have hv : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ v x :=
    ((Real.contDiffAt_log).mpr hE).contMDiffAt.comp x (energy_contMDiff u hu.1 lam x)
  have hf := (local_weight_smooth.contDiffAt.contMDiffAt.comp x hv).mdifferentiableAt (by simp)
  have hP := auxiliaryTensor_contMDiffAt u lam hu.1 hE
  have hT := (hP.sub_section ((contMDiffAt_const (c := (1 / 2 : ℝ))).smul_section (identity_hom_smooth x))).mdifferentiableAt (by simp)
  change endomorphismDivergence (fun y ↦ auxiliaryTensorWeight (v y) • T y) x = _
  rw [endomorphismDivergence_smul (fun y ↦ auxiliaryTensorWeight (v y)) T hf hT,
    divergence_sub_half_identity _ hP,
    endomorphismDivergence_auxiliaryTensor_of_energy_ne_zero u lam hu hE,
    gradient_scalar_comp auxiliaryTensorWeight local_weight_smooth v x hv]
  have hTsym : (T x).adjoint = T x := by
    simp only [T, map_sub, map_smul, ContinuousLinearMap.adjoint_id, auxiliaryTensor_adjoint u lam hu.1]
  rw [hTsym]
  simp only [auxiliaryDivergenceMain, auxiliaryDivergenceError, T, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul]
  dsimp only [v]
  module


/-- Positive eigenvalue ensures that the actual weighted divergence identity
holds at every noncritical point, without Morse or regular-zero assumptions. -/
theorem endomorphismDivergence_weightedAuxiliaryTensor_of_not_critical
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) (hlam : 0 < lam)
    {x : M} (hx : x ∉ criticalSet u) :
    endomorphismDivergence (weightedAuxiliaryTensor u lam) x =
      auxiliaryDivergenceMain u lam x + auxiliaryDivergenceError u lam x := by
  apply endomorphismDivergence_weightedAuxiliaryTensor_of_energy_ne_zero u lam hu
  have hE : 0 < energy lam (u x) (gradient u x) := by
    apply (energy_pos_iff hlam).mpr
    exact Or.inl (fun h ↦ hx ((gradient_eq_zero_iff u x).mp h))
  exact hE.ne'

end CriticalPoint
