module

public import CriticalPoint.Geometry.EnergyFluxDivergence
public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Energy flux and the angle of the gradient

In an ordered metric orthonormal frame, quarter-turn rotation converts the
angular Hessian form into the actual energy flux of an eigenfunction. In a
locally differentiable orthonormal frame, the angular Hessian form splits into
the angular derivative of the two scalar gradient components and the smooth
connection coefficient of the frame. These pointwise identities retain the
original metric and connection and require no Morse or regular-zero premise.

The associated circular-flux residue and its coordinate-density transfer are
separate results; they are not asserted by the identities in this module.
-/

@[expose] public section

open Bundle Filter Set InnerProductSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

section Algebra
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Positive quarter-turn in the ordered orthonormal basis. -/
def frameRotation (b : OrthonormalBasis (Fin 2) ℝ V) : V →L[ℝ] V :=
  rankOne ℝ (b 1) (b 0) - rankOne ℝ (b 0) (b 1)

/-- The coordinate formula for the frame quarter-turn. -/
theorem frameRotation_apply (b : OrthonormalBasis (Fin 2) ℝ V) (v : V) :
    frameRotation b v = inner ℝ (b 0) v • b 1 - inner ℝ (b 1) v • b 0 := rfl

/-- The first frame vector rotates to the second. -/
theorem frameRotation_zero (b : OrthonormalBasis (Fin 2) ℝ V) :
    frameRotation b (b 0) = b 1 := by simp [frameRotation,b.inner_eq_ite]

/-- The second frame vector rotates to minus the first. -/
theorem frameRotation_one (b : OrthonormalBasis (Fin 2) ℝ V) :
    frameRotation b (b 1) = -b 0 := by simp [frameRotation,b.inner_eq_ite]

/-- The frame quarter-turn preserves the actual metric inner product. -/
theorem frameRotation_inner (b : OrthonormalBasis (Fin 2) ℝ V) (v w : V) :
    inner ℝ (frameRotation b v) (frameRotation b w) = inner ℝ v w := by
  conv_rhs => rw [← b.sum_repr' v, ← b.sum_repr' w]
  simp only [Fin.sum_univ_two, frameRotation_apply, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    b.inner_eq_ite]
  norm_num

/-- Rotation conjugates a symmetric two-dimensional endomorphism to its
trace shift. -/
theorem frameRotation_hessian (b : OrthonormalBasis (Fin 2) ℝ V)
    (H : V →L[ℝ] V) (hH : ∀ v w, inner ℝ (H v) w = inner ℝ v (H w)) (v : V) :
    frameRotation b (H (frameRotation b v)) =
      H v - LinearMap.trace ℝ V H.toLinearMap • v := by
  have he : frameRotation b ∘L H ∘L frameRotation b =
      H - LinearMap.trace ℝ V H.toLinearMap • ContinuousLinearMap.id ℝ V := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    apply b.repr.injective
    ext j
    simp only [OrthonormalBasis.repr_apply_apply]
    have h01 : inner ℝ (b 1) (H (b 0)) = inner ℝ (b 0) (H (b 1)) := by
      rw [← hH,real_inner_comm]
    rw [LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [frameRotation_apply,
        inner_sub_right,inner_add_right,inner_neg_right,real_inner_smul_right,b.inner_eq_ite,h01]
  exact congrArg (fun A : V →L[ℝ] V ↦ A v) he

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- The actual energy flux is twice the rotated angular Hessian form. -/
theorem energyFlux_eq_angular_rotation (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam) (x : M)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    energyFlux u lam x = (2 : ℝ) • frameRotation b
      ((‖gradient u x‖ ^ 2)⁻¹ • hessian u x (frameRotation b (gradient u x))) := by
  have ht : LinearMap.trace ℝ (TangentSpace model x) (hessian u x).toLinearMap =
      -(lam * u x) := by
    have he := hu.2.2 x
    change -(LinearMap.trace ℝ (TangentSpace model x) (hessian u x).toLinearMap) =
      lam * u x at he
    linarith
  rw [energyFlux,gradient_energy u hu.1,map_smul,frameRotation_hessian b _
    (hessian_inner_comm u hu.1 x),ht]
  module

/-- Pairing energy flux with a rotated tangent vector gives the angular
Hessian pairing. -/
theorem energyFlux_pairing_rotation (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam) (x : M)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (v : TangentSpace model x) :
    inner ℝ (energyFlux u lam x) (frameRotation b v) =
      2 * (‖gradient u x‖ ^ 2)⁻¹ *
        inner ℝ (hessian u x v) (frameRotation b (gradient u x)) := by
  rw [energyFlux_eq_angular_rotation u lam hu x b,real_inner_smul_left,
    frameRotation_inner,real_inner_smul_left,hessian_inner_comm u hu.1,
    real_inner_comm (frameRotation b (gradient u x))]
  ring

local instance angularFluxMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- Differentiating an orthonormal frame gives a skew connection matrix. -/
theorem frameConnection_inner
    (b : ∀ y : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model y)) (x : M)
    (h0 : MDifferentiableAt model model.tangent
      (fun y ↦ (b y 0 : TangentBundle model M)) x)
    (h1 : MDifferentiableAt model model.tangent
      (fun y ↦ (b y 1 : TangentBundle model M)) x)
    (w : TangentSpace model x) :
    inner ℝ (∇ (fun y ↦ b y 0) x w) (b x 0) = 0 ∧
    inner ℝ (∇ (fun y ↦ b y 1) x w) (b x 1) = 0 ∧
    inner ℝ (b x 0) (∇ (fun y ↦ b y 1) x w) =
      -inner ℝ (∇ (fun y ↦ b y 0) x w) (b x 1) := by
  have hmetric := CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)
  have h00 := hmetric.mvfderiv_inner_eq (FiberBundle.extend Plane w) h0 h0
  have h11 := hmetric.mvfderiv_inner_eq (FiberBundle.extend Plane w) h1 h1
  have h01 := hmetric.mvfderiv_inner_eq (FiberBundle.extend Plane w) h0 h1
  simp only [FiberBundle.extend_apply_self, (b _).inner_eq_ite,
    ↓reduceIte, mvfderiv_const, zero_apply] at h00 h11 h01
  rw [real_inner_comm (b x 0)] at h00
  rw [real_inner_comm (b x 1)] at h11
  refine ⟨?_,?_,by linarith⟩
  · rw [real_inner_comm (b x 0)]
    linarith
  · rw [real_inner_comm (b x 1)]
    linarith

/-- The angular Hessian pairing is the scalar component-angle derivative
plus the smooth frame connection contribution. -/
theorem hessian_angular_eq_frame_derivatives
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (b : ∀ y : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model y)) (x : M)
    (h0 : MDifferentiableAt model model.tangent
      (fun y ↦ (b y 0 : TangentBundle model M)) x)
    (h1 : MDifferentiableAt model model.tangent
      (fun y ↦ (b y 1 : TangentBundle model M)) x)
    (w : TangentSpace model x) :
    inner ℝ (hessian u x w) (frameRotation (b x) (gradient u x)) =
      inner ℝ (b x 0) (gradient u x) *
        mvfderiv model (fun y ↦ inner ℝ (b y 1) (gradient u y)) x w -
      inner ℝ (b x 1) (gradient u x) *
        mvfderiv model (fun y ↦ inner ℝ (b y 0) (gradient u y)) x w +
      ‖gradient u x‖ ^ 2 * inner ℝ (∇ (fun y ↦ b y 0) x w) (b x 1) := by
  obtain ⟨h00,h11,h01⟩ := frameConnection_inner b x h0 h1 w
  have hg := (gradient_contMDiff u hu x).mdifferentiableAt (by simp)
  have hmetric := CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)
  have hd0 := hmetric.mvfderiv_inner_eq (FiberBundle.extend Plane w) h0 hg
  have hd1 := hmetric.mvfderiv_inner_eq (FiberBundle.extend Plane w) h1 hg
  simp only [FiberBundle.extend_apply_self] at hd0 hd1
  have hn : ‖gradient u x‖ ^ 2 =
      inner ℝ (b x 0) (gradient u x) ^ 2 +
        inner ℝ (b x 1) (gradient u x) ^ 2 := by
    have h := (b x).sum_inner_mul_inner (gradient u x) (gradient u x)
    simpa only [Fin.sum_univ_two,real_inner_comm (gradient u x),
      ← pow_two,real_inner_self_eq_norm_sq] using h.symm
  have hg0 : inner ℝ (∇ (fun y ↦ b y 0) x w) (gradient u x) =
      inner ℝ (b x 1) (gradient u x) *
        inner ℝ (∇ (fun y ↦ b y 0) x w) (b x 1) := by
    conv_lhs => rw [← (b x).sum_repr' (gradient u x)]
    simp only [Fin.sum_univ_two,inner_add_right,real_inner_smul_right,h00,mul_zero,zero_add]
  have hg1 : inner ℝ (∇ (fun y ↦ b y 1) x w) (gradient u x) =
      -inner ℝ (b x 0) (gradient u x) *
        inner ℝ (∇ (fun y ↦ b y 0) x w) (b x 1) := by
    conv_lhs => rw [← (b x).sum_repr' (gradient u x)]
    simp only [Fin.sum_univ_two,inner_add_right,real_inner_smul_right,h11,mul_zero,add_zero]
    rw [real_inner_comm (b x 0) (∇ (fun y ↦ b y 1) x w),h01]
    ring
  rw [hd0,hd1,hg0,hg1,hn,frameRotation_apply]
  simp only [inner_sub_right,real_inner_smul_right,hessian,
    real_inner_comm (b x 0),real_inner_comm (b x 1)]
  ring

/-- Away from critical points, the rotated energy-flux pairing is twice
the gradient-component angular rate plus the frame connection coefficient. -/
theorem energyFlux_pairing_eq_frame_derivatives (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam)
    (b : ∀ y : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model y)) (x : M)
    (hx : x ∉ criticalSet u)
    (h0 : MDifferentiableAt model model.tangent
      (fun y ↦ (b y 0 : TangentBundle model M)) x)
    (h1 : MDifferentiableAt model model.tangent
      (fun y ↦ (b y 1 : TangentBundle model M)) x)
    (w : TangentSpace model x) :
    inner ℝ (energyFlux u lam x) (frameRotation (b x) w) =
      2 * ((inner ℝ (b x 0) (gradient u x) *
        mvfderiv model (fun y ↦ inner ℝ (b y 1) (gradient u y)) x w -
      inner ℝ (b x 1) (gradient u x) *
        mvfderiv model (fun y ↦ inner ℝ (b y 0) (gradient u y)) x w) /
      ‖gradient u x‖ ^ 2 + inner ℝ (∇ (fun y ↦ b y 0) x w) (b x 1)) := by
  have hn : ‖gradient u x‖ ^ 2 ≠ 0 := by
    apply pow_ne_zero
    apply norm_ne_zero_iff.mpr
    intro hz
    exact hx ((gradient_eq_zero_iff u x).mp hz)
  rw [energyFlux_pairing_rotation u lam hu x (b x),
    hessian_angular_eq_frame_derivatives u hu.1 b x h0 h1]
  field_simp [hn]
  rw [add_div, mul_div_cancel_left₀ _ hn]

end CriticalPoint
