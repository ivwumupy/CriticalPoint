module

public import CriticalPoint.Geometry.AuxiliaryProjectionDifference
public import CriticalPoint.Geometry.EigenfunctionTensorDivergence
import CriticalPoint.Geometry.EnergyDifferential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Module

/-!
# Divergence of the actual normalized auxiliary tensor

For a smooth eigenfunction with positive eigenvalue and regular zero level,
the actual auxiliary tensor `P = E⁻¹ • (grad u ⊗ grad u - u • hessian u)`
satisfies `div P = -P(grad(log E)) - (K*u/E) • grad u` at every point.
The original metric, Levi-Civita Hessian, energy, and shared auxiliary tensor
are used throughout. No compactness, noncritical-point restriction, or supplied
tensor-divergence premise is required.

Positive eigenvalue and regular zero give globally positive energy. Thus `E P`
is exactly the actual smooth numerator. Its proved curvature divergence and
the genuine endomorphism scalar product rule give
`E • div P + P(grad E) = -(K*u) • grad u`, using actual Hom-bundle smoothness
and self-adjointness of `P`. The scalar manifold logarithm chain rule gives
`grad(log E) = E⁻¹ • grad E`. Dividing the vector identity by nonzero energy
proves the stated normalized balance, including at critical points.

Source: Gu–Yau, `critical-points.pdf`, §3.2, Proposition 3.3. The numerator
identity is `endomorphismDivergence_eigenfunctionTensor`; this module supplies
the normalization step needed for the source's weighted auxiliary fields.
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

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem normalization_gradient_log (f : M → ℝ) {x : M}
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

/-- The actual normalized auxiliary tensor satisfies the source curvature
balance at every point, including critical points of the eigenfunction. -/
theorem endomorphismDivergence_auxiliaryTensor
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) (hlam : 0 < lam)
    (hreg : ZeroIsRegular u) (x : M) :
    endomorphismDivergence (auxiliaryTensor u lam) x =
      -(auxiliaryTensor u lam x
        (gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x)) -
        (gaussianCurvature x * u x / energy lam (u x) (gradient u x)) • gradient u x := by
  let P := auxiliaryTensor u lam
  have hP := (auxiliaryTensor_contMDiffAt u lam hu.1
    (energy_pos_on_surface hlam hreg x).ne').mdifferentiableAt (by simp)
  have hPadj : (P x).adjoint = P x := auxiliaryTensor_adjoint u lam hu.1 x
  have hNorm : (fun y ↦ energy lam (u y) (gradient u y) • P y) =
      (fun y ↦ (innerSL ℝ (gradient u y)).smulRight (gradient u y) - u y • hessian u y) := by
    funext y
    change energy lam (u y) (gradient u y) •
      ((energy lam (u y) (gradient u y))⁻¹ • _) = _
    rw [smul_smul, mul_inv_cancel₀ (energy_pos_on_surface hlam hreg y).ne', one_smul]
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu.1 lam
  have hEx : E x ≠ 0 := (energy_pos_on_surface hlam hreg x).ne'
  have hlog := normalization_gradient_log E ((hE x).mdifferentiableAt (by simp)) hEx
  have hprod := endomorphismDivergence_smul E P
    ((hE x).mdifferentiableAt (by simp)) hP
  rw [hPadj] at hprod
  have hnum := endomorphismDivergence_eigenfunctionTensor u lam hu x
  rw [← hNorm] at hnum
  change endomorphismDivergence (fun y ↦ E y • P y) x = _ at hnum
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

end CriticalPoint
