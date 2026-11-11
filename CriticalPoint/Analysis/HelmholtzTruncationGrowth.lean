module

public import CriticalPoint.Analysis.DiskBesselEnergy
public import CriticalPoint.Analysis.FiniteHankelEnergy
import all CriticalPoint.Analysis.FiniteHankelEnergy
import Mathlib.Tactic

/-! Uniform bounds on the sharp Fourier truncations of the squared field in (7.6). -/

public noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff
namespace CriticalPoint

private abbrev J (m : ℤ) (r : ℝ) := besselJ m r
private def Jd (m : ℤ) (r : ℝ) := (J (m-1) r - J (m+1) r)/2

private theorem J_deriv (m : ℤ) (r : ℝ) : HasDerivAt (J m) (Jd m r) r := by
  have h := ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_besselJ_re_adjacent m r)
  have he (l : ℤ) (x : ℝ) : ((besselJ l x).re : ℂ) = besselJ l x := by
    rw [besselJ_eq_integral_cos, ofReal_re]
  simpa only [Function.comp_def, ofRealCLM_apply, ofReal_div, ofReal_sub, ofReal_ofNat, he, J, Jd] using h

/-- The mode of the squared truncated field is the convolution of its finitely many
angular modes with themselves. -/
def finitePolarSquareCoeff (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) (r : ℝ) : ℂ :=
  ∑ p ∈ S with k-p ∈ S, (c p * J p r) * (c (k-p) * J (k-p) r)

private theorem reflected_product_bound (S : Finset ℤ) (k : ℤ)
    (a b : ℤ → ℂ) {A B : ℝ}
    (ha : ∀ T : Finset ℤ, ∑ p ∈ T, ‖a p‖^2 ≤ A)
    (hb : ∀ T : Finset ℤ, ∑ p ∈ T, ‖b p‖^2 ≤ B) :
    ‖∑ p ∈ S, a p * b (k-p)‖ ≤ (A+B)/2 := by
  have hrefl : (∑ p ∈ S, ‖b (k-p)‖^2) ≤ B := by
    have h := hb (S.image (fun p ↦ k-p))
    rwa [Finset.sum_image (by intro p _ q _ h; exact sub_right_injective h)] at h
  have h := Finset.sum_le_sum (s := S) (fun p _ ↦
    show ‖a p‖ * ‖b (k-p)‖ ≤ (‖a p‖^2 + ‖b (k-p)‖^2)/2 by nlinarith [sq_nonneg (‖a p‖-‖b (k-p)‖)])
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h
  apply (norm_sum_le ..).trans
  simp only [norm_mul]
  linarith [ha S]

private theorem squareCoeff_deriv (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) (r : ℝ) :
    HasDerivAt (finitePolarSquareCoeff S c k)
      (∑ p ∈ S with k-p ∈ S, ((c p * Jd p r) * (c (k-p) * J (k-p) r) +
        (c p * J p r) * (c (k-p) * Jd (k-p) r))) r :=
  HasDerivAt.fun_sum (fun p _ ↦ ((J_deriv p r).const_mul (c p)).mul
    ((J_deriv (k-p) r).const_mul (c (k-p))))

/-- The squared field coefficient, its radial derivative and the full energy
coefficient are controlled by the same circle energy, independently of the truncation. -/
theorem finitePolarCoefficients_le_circle_energy {U : ℂ → ℝ} (hU : ContDiff ℝ 1 U)
    {c : ℤ → ℂ} (hc : ∀ m r, 0 ≤ r → angularFourierMode U m r = c m * besselJ m r)
    (hsym : ∀ m, c (-m) = (-1 : ℂ)^m * star (c m)) (S : Finset ℤ) (k : ℤ)
    {r : ℝ} (hr : 0 < r) :
    let A := Real.circleAverage (fun z ↦ U z^2 + ‖fderiv ℝ U z‖^2) 0 r
    ‖finitePolarSquareCoeff S c k r‖ ≤ A ∧
      ‖deriv (finitePolarSquareCoeff S c k) r‖ ≤ 2*A ∧
      ‖finitePolarEnergyCoeff S c k r‖ ≤ 3*A := by
  intro A
  let a (p : ℤ) := c p * J p r
  let b (p : ℤ) := c p * Jd p r
  let d (p : ℤ) := c p * ((p : ℂ)/r * J p r)
  let w (p : ℤ) := ‖c p‖^2 * (‖J p r‖^2 + (‖J (p-1) r‖^2 + ‖J (p+1) r‖^2)/2)
  have hw (T : Finset ℤ) : ∑ p ∈ T, w p ≤ A :=
    sum_le_hasSum T (fun p _ ↦ by dsimp [w]; positivity) (hasSum_circle_bessel_energy hU hc hsym hr)
  have aux (u v : ℂ) : ‖(u-v)/2‖^2 ≤ (‖u‖^2 + ‖v‖^2)/2 := by
    rw [norm_div, Complex.norm_two]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
    nlinarith [sq_nonneg (‖u‖-‖v‖)]
  have hd' (p : ℤ) : (p : ℂ)/r * J p r = (J (p-1) r + J (p+1) r)/2 := by
    have h := congrArg Complex.ofReal (besselJ_re_adjacent_sum p r)
    have he (l : ℤ) : ((J l r).re : ℂ) = J l r := by rw [J, besselJ_eq_integral_cos, ofReal_re]
    simp only [ofReal_mul, ofReal_add, ofReal_ofNat, ofReal_intCast, he, J] at h
    field_simp [hr.ne']
    linear_combination -h
  have ha (T : Finset ℤ) : ∑ p ∈ T, ‖a p‖^2 ≤ A := by
    apply (Finset.sum_le_sum fun p _ ↦ ?_).trans (hw T)
    simp only [a,w,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  have hb (T : Finset ℤ) : ∑ p ∈ T, ‖b p‖^2 ≤ A := by
    apply (Finset.sum_le_sum fun p _ ↦ ?_).trans (hw T)
    simp only [b,w,norm_mul,mul_pow,Jd]
    exact mul_le_mul_of_nonneg_left ((aux _ _).trans (le_add_of_nonneg_left (sq_nonneg _))) (sq_nonneg _)
  have hd (T : Finset ℤ) : ∑ p ∈ T, ‖d p‖^2 ≤ A := by
    apply (Finset.sum_le_sum fun p _ ↦ ?_).trans (hw T)
    simp only [d,w,hd',norm_mul,mul_pow]
    have h := aux (J (p-1) r) (-(J (p+1) r))
    rw [sub_neg_eq_add, norm_neg] at h
    exact mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_left (sq_nonneg _))) (sq_nonneg _)
  let T := S.filter (fun p ↦ k-p ∈ S)
  have product (u v : ℤ → ℂ) (hu : ∀ T : Finset ℤ, ∑ p ∈ T, ‖u p‖^2 ≤ A)
      (hv : ∀ T : Finset ℤ, ∑ p ∈ T, ‖v p‖^2 ≤ A) :
      ‖∑ p ∈ T, u p * v (k-p)‖ ≤ A := by
    linarith [reflected_product_bound T k u v hu hv]
  refine ⟨product a a ha ha, ?_, ?_⟩
  · rw [(squareCoeff_deriv S c k r).deriv, Finset.sum_add_distrib]
    apply (norm_add_le ..).trans
    linarith [product b a hb ha, product a b ha hb]
  · have he : finitePolarEnergyCoeff S c k r =
        (∑ p ∈ T, a p * a (k-p)) + (∑ p ∈ T, b p * b (k-p)) - ∑ p ∈ T, d p * d (k-p) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      unfold finitePolarEnergyCoeff
      apply Finset.sum_congr rfl
      intro p _
      change _ * (J p r * J (k-p) r + Jd p r * Jd (k-p) r -
        ((p : ℂ)/r * J p r) * (((k-p : ℤ):ℂ)/r * J (k-p) r)) = _
      dsimp only [a,b,d]; ring
    rw [he]
    apply (norm_sub_le ..).trans
    linarith [norm_add_le (∑ p ∈ T, a p * a (k-p)) (∑ p ∈ T, b p * b (k-p)),
      product a a ha ha, product b b hb hb, product d d hd hd]

private theorem smoothJ (p : ℤ) : ContDiff ℝ ∞ (J p) := by
  have h : ContDiff ℂ ∞ (besselJ (p : ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun z ↦ (analyticAt_besselJ_int p z).contDiffAt
  exact (h.restrict_scalars ℝ).comp ofRealCLM.contDiff

theorem finitePolarSquareCoeff_contDiff (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    ContDiff ℝ ∞ (finitePolarSquareCoeff S c k) := by
  unfold finitePolarSquareCoeff
  exact ContDiff.sum fun p _ ↦ (contDiff_const.mul (smoothJ p)).mul
    (contDiff_const.mul (smoothJ (k-p)))

/-- The truncated Fourier modes satisfy the polar form of
`(Δ + 4)(u²) = 2(u² + |∇u|²)`. -/
theorem finitePolarSquareCoeff_ode (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ)
    {r : ℝ} (hr : 0 < r) :
    let F := finitePolarSquareCoeff S c k
    deriv (deriv F) r + (r : ℂ)⁻¹ * deriv F r + (4 - (k : ℂ)^2/r^2) * F r =
      2 * finitePolarEnergyCoeff S c k r := by
  intro F
  let q := fun p : ℤ ↦ k-p
  let a := fun p (r : ℝ) ↦ c p * J p r
  let T := S.filter fun p ↦ k-p ∈ S
  have ha (p : ℤ) : ContDiff ℝ ∞ (a p) := contDiff_const.mul (smoothJ p)
  have hd (p : ℤ) : Differentiable ℝ (a p) := (ha p).differentiable (by simp)
  have hd' (p : ℤ) : Differentiable ℝ (deriv (a p)) :=
    (contDiff_infty_iff_deriv.mp (ha p)).2.differentiable (by simp)
  have ad (p : ℤ) (x : ℝ) : deriv (a p) x = c p * Jd p x :=
    ((J_deriv p x).const_mul (c p)).deriv
  have first (x : ℝ) : deriv F x =
      ∑ p ∈ T, (deriv (a p) x * a (q p) x + a p x * deriv (a (q p)) x) := by
    simp only [ad]
    exact (squareCoeff_deriv S c k x).deriv
  have hp (p : ℤ) : (r : ℂ)^2 * deriv (deriv (a p)) r + r * deriv (a p) r +
      ((r : ℂ)^2 - (p : ℂ)^2) * a p r = 0 := by
    have a' : deriv (a p) = fun x ↦ c p * deriv (J p) x := by
      funext x
      exact deriv_const_mul_field (c p)
    rw [a', deriv_const_mul_field]
    dsimp only [a]
    linear_combination c p * besselJ_int_radial_ode p r
  rw [show deriv F = _ from funext first, deriv_fun_sum (fun p _ ↦
    (show DifferentiableAt ℝ (fun x ↦ deriv (a p) x * a (q p) x +
      a p x * deriv (a (q p)) x) r from
      ((hd' p r).mul (hd (q p) r)).add ((hd p r).mul (hd' (q p) r)))),
    Finset.mul_sum, show F r = ∑ p ∈ T, a p r * a (q p) r from rfl, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, finitePolarEnergyCoeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have h₁ := ((hd' p r).hasDerivAt.mul (hd (q p) r).hasDerivAt).add
    ((hd p r).hasDerivAt.mul (hd' (q p) r).hasDerivAt)
  have h₁' : HasDerivAt (fun x ↦ deriv (a p) x * a (q p) x + a p x * deriv (a (q p)) x)
      _ r := h₁
  rw [h₁'.deriv]
  have h₃ : (k : ℂ) = (p : ℂ) + (q p : ℂ) := by simp [q]
  change _ = 2 * (c p * c (q p) * (J p r * J (q p) r + Jd p r * Jd (q p) r -
    ((p : ℂ)/r * J p r) * (((q p : ℤ):ℂ)/r * J (q p) r)))
  have hp₁ := hp p
  have hp₂ := hp (q p)
  rw [h₃, ad, ad]
  rw [ad] at hp₁ hp₂
  dsimp only [a] at *
  field_simp [hr.ne']
  linear_combination (norm := ring_nf) (c (q p) * J (q p) r) * hp₁ + (c p * J p r) * hp₂

end CriticalPoint
