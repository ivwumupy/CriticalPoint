module

public import CriticalPoint.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-! The isotropic center of Proposition 6.5 excludes a plane wave
(Corollary 6.6 of Gu–Yau). All derivatives are Euclidean Fréchet derivatives. -/

@[expose] public section
noncomputable section
namespace CriticalPoint

/-- The bilinear identity at the rescaling center in Proposition 6.5.
The norm of the differential equals the Euclidean gradient norm by Riesz duality. -/
def IsIsotropicEnergyCenter (u : Plane → ℝ) (x : Plane) : Prop :=
  ∀ v w : Plane,
    fderiv ℝ u x v * fderiv ℝ u x w - u x * fderiv ℝ (fderiv ℝ u) x v w =
      ((u x ^ 2 + ‖fderiv ℝ u x‖ ^ 2) / 2) * inner ℝ v w

/-- The center identity passes through the wavelength limit of Proposition
6.5. At the center the rescaled metric is Euclidean, and its covariant
Hessian differs from the Euclidean second derivative by the first derivative
applied to the Christoffel term. -/
theorem isIsotropicEnergyCenter_of_rescaled_limit
    (u : ℕ → Plane → ℝ) (U : Plane → ℝ) (x : Plane)
    (Γ : ℕ → Plane → Plane → Plane)
    (hval : Filter.Tendsto (fun j ↦ u j x) Filter.atTop (nhds (U x)))
    (hgrad : Filter.Tendsto (fun j ↦ fderiv ℝ (u j) x) Filter.atTop (nhds (fderiv ℝ U x)))
    (hhess : ∀ v w : Plane, Filter.Tendsto
      (fun j ↦ fderiv ℝ (fderiv ℝ (u j)) x v w) Filter.atTop
      (nhds (fderiv ℝ (fderiv ℝ U) x v w)))
    (hΓ : ∀ v w, Filter.Tendsto (fun j ↦ Γ j v w) Filter.atTop (nhds 0))
    (hcenter : ∀ᶠ j in Filter.atTop, ∀ v w : Plane,
      fderiv ℝ (u j) x v * fderiv ℝ (u j) x w -
        u j x * (fderiv ℝ (fderiv ℝ (u j)) x v w - fderiv ℝ (u j) x (Γ j v w)) =
      ((u j x ^ 2 + ‖fderiv ℝ (u j) x‖ ^ 2) / 2) * inner ℝ v w) :
    IsIsotropicEnergyCenter U x := by
  intro v w
  have hEval : Continuous (fun p : (Plane →L[ℝ] ℝ) × Plane ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hv (a : Plane) : Filter.Tendsto (fun j ↦ fderiv ℝ (u j) x a) Filter.atTop
      (nhds (fderiv ℝ U x a)) := (hEval.tendsto _).comp (hgrad.prodMk_nhds tendsto_const_nhds)
  have hcor := (hEval.tendsto _).comp (hgrad.prodMk_nhds (hΓ v w))
  have hleft := ((hv v).mul (hv w)).sub (hval.mul ((hhess v w).sub hcor))
  have hright := (((hval.pow 2).add (hgrad.norm.pow 2)).div_const 2).mul_const (inner ℝ v w)
  simpa using tendsto_nhds_unique (hleft.congr' (hcenter.mono fun _ h ↦ h v w)) hright

/-- A plane wave with nonzero amplitude cannot satisfy the center identity
at any point, including a zero or a critical point of the wave. -/
theorem not_isIsotropicEnergyCenter_planeWave
    (b γ : ℝ) (hb : b ≠ 0) (ξ : Plane) (hξ : ‖ξ‖ = 1) (x : Plane) :
    ¬ IsIsotropicEnergyCenter (fun y ↦ b * Real.cos (inner ℝ ξ y + γ)) x := by
  let L := InnerProductSpace.toDual ℝ Plane ξ
  let θ (y : Plane) := L y + γ
  let u (y : Plane) := b * Real.cos (θ y)
  have hθ (y : Plane) : HasFDerivAt θ L y := L.hasFDerivAt.add_const γ
  have hdu (y : Plane) : fderiv ℝ u y = (-b * Real.sin (θ y)) • L := by
    have h := (((hθ y).cos).const_mul b).fderiv
    simpa only [u, smul_smul, mul_neg, neg_mul] using h
  have hD : fderiv ℝ u = fun y ↦ (-b * Real.sin (θ y)) • L := funext hdu
  have hξξ : L ξ = 1 := by
    simp only [L, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, hξ, one_pow]
  have hL : ‖L‖ = 1 := by simpa [L] using hξ
  have hsecond : fderiv ℝ (fderiv ℝ u) x ξ ξ = -b * Real.cos (θ x) := by
    rw [hD, (((hθ x).sin.const_mul (-b)).smul_const L).fderiv]
    simp [hξξ, smul_eq_mul]
  intro h
  have htest := h ξ ξ
  change fderiv ℝ u x ξ * fderiv ℝ u x ξ - u x * fderiv ℝ (fderiv ℝ u) x ξ ξ =
    ((u x ^ 2 + ‖fderiv ℝ u x‖ ^ 2) / 2) * L ξ at htest
  rw [hsecond, hdu x, norm_smul, hL, mul_one, Real.norm_eq_abs, sq_abs] at htest
  simp only [u, smul_apply, hξξ, smul_eq_mul, mul_one] at htest
  have htrig := Real.sin_sq_add_cos_sq (θ x)
  have hb2 : b ^ 2 = 0 := by
    linear_combination 2 * htest - b ^ 2 * htrig
  exact pow_ne_zero 2 hb hb2

end CriticalPoint
