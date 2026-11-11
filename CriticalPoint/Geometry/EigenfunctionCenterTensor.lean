module

public import CriticalPoint.Geometry.HessianSmoothness
public import CriticalPoint.Geometry.Hessian
public import CriticalPoint.Algebra.Energy
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The unnormalized energy tensor and its value at a scalar point
in Lemma 6.1 of Gu–Yau, `critical-points-v3.pdf`. -/

@[expose] public section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance : IsContMDiffRiemannianBundle model 1 Plane (fun z : M ↦ TangentSpace model z) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- The endomorphism corresponding to `du ⊗ du − u Hess u`. -/
def eigenfunctionCenterTensor (u : M → ℝ) (x : M) :
    TangentSpace model x →L[ℝ] TangentSpace model x :=
  (innerSL ℝ (gradient u x)).smulRight (gradient u x) - u x • hessian u x

/-- The tensor is smooth everywhere, including the critical zeros of `u`. -/
theorem eigenfunctionCenterTensor_contMDiff (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        (eigenfunctionCenterTensor u y)) := by
  let D := CovariantDerivative.leviCivitaConnection model M
  have hgrad := gradient_contMDiff u hu
  have hrepr (y : M) : eigenfunctionCenterTensor u y =
      (D (fun z ↦ u z • gradient u z) y - u y • hessian u y) - u y • hessian u y := by
    have hprod : D (fun z ↦ u z • gradient u z) y =
        u y • hessian u y + (mvfderiv model u y).smulRight (gradient u y) :=
      D.isCovariantDerivativeOnUniv.leibniz ((hgrad y).mdifferentiableAt (by simp))
        ((hu y).mdifferentiableAt (by simp))
    have hdual : innerSL ℝ (gradient u y) = mvfderiv model u y := by
      ext v
      change inner ℝ (gradient u y) v = mvfderiv model u y v
      exact InnerProductSpace.toDual_symm_apply
    rw [hprod, add_sub_cancel_left, eigenfunctionCenterTensor, hdual]
  simp_rw [hrepr]
  intro x
  have hH := (hu x).smul_section (hessian_contMDiff u hu x)
  exact ((leviCivita_hom_contMDiffAt (fun z ↦ u z • gradient u z)
    ((hu x).smul_section (hgrad x))).sub_section hH).sub_section hH

/-- Contracting the endomorphism gives the intrinsic bilinear tensor. -/
theorem eigenfunctionCenterTensor_pairing (u : M → ℝ) (x : M) (v w : TangentSpace model x) :
    inner ℝ (eigenfunctionCenterTensor u x v) w =
      mvfderiv model u x v * mvfderiv model u x w -
        u x * inner ℝ (hessian u x v) w := by
  have hdual (a : TangentSpace model x) : inner ℝ (gradient u x) a = mvfderiv model u x a :=
    InnerProductSpace.toDual_symm_apply
  simp only [eigenfunctionCenterTensor, sub_apply, smulRight_apply, smul_apply,
    innerSL_apply_apply, inner_sub_left, real_inner_smul_left, hdual]

theorem eigenfunctionCenterTensor_adjoint (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (x : M) : (eigenfunctionCenterTensor u x).adjoint = eigenfunctionCenterTensor u x := by
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left, real_inner_comm (eigenfunctionCenterTensor u x w) v,
    eigenfunctionCenterTensor_pairing, eigenfunctionCenterTensor_pairing,
    hessian_inner_comm u hu x w, real_inner_comm (hessian u x v) w]
  ring

/-- Taking the trace uses the eigenfunction equation at the given point. -/
theorem trace_eigenfunctionCenterTensor (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam) (x : M) :
    LinearMap.trace ℝ (TangentSpace model x) (eigenfunctionCenterTensor u x).toLinearMap =
      energy lam (u x) (gradient u x) := by
  have hpde : LinearMap.trace ℝ (TangentSpace model x) (hessian u x).toLinearMap = -lam * u x := by
    change laplacian u x = -lam * u x
    linarith [hu.2.2 x]
  change LinearMap.trace ℝ (TangentSpace model x)
    ((innerSL ℝ (gradient u x)).toLinearMap.smulRight (gradient u x) -
      u x • (hessian u x).toLinearMap) = _
  rw [map_sub, map_smul, LinearMap.trace_smulRight, hpde]
  change inner ℝ (gradient u x) (gradient u x) - u x * (-lam * u x) = _
  rw [real_inner_self_eq_norm_sq, energy]
  ring

/-- At a scalar point on a surface, the multiplier is half of the energy. -/
theorem eigenfunctionCenterTensor_scalar_eq_half_energy (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam) (x : M) {c : ℝ}
    (hc : eigenfunctionCenterTensor u x = c • ContinuousLinearMap.id ℝ _) :
    c = energy lam (u x) (gradient u x) / 2 := by
  have ht := trace_eigenfunctionCenterTensor u lam hu x
  rw [hc] at ht
  change LinearMap.trace ℝ (TangentSpace model x) (c • LinearMap.id) = _ at ht
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  rw [map_smul, LinearMap.trace_id, hdim] at ht
  simp only [Nat.cast_ofNat, smul_eq_mul] at ht
  linarith

/-- The bilinear identity of Lemma 6.1 at any scalar point of the center tensor. -/
theorem eigenfunctionCenterTensor_isotropic_of_scalar (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam) (x : M) {c : ℝ}
    (hc : eigenfunctionCenterTensor u x = c • ContinuousLinearMap.id ℝ _)
    (v w : TangentSpace model x) :
    mvfderiv model u x v * mvfderiv model u x w - u x * inner ℝ (hessian u x v) w =
      (energy lam (u x) (gradient u x) / 2) * inner ℝ v w := by
  rw [← eigenfunctionCenterTensor_pairing, ← eigenfunctionCenterTensor_scalar_eq_half_energy
    u lam hu x hc, hc, smul_apply, id_apply, real_inner_smul_left]

end CriticalPoint
