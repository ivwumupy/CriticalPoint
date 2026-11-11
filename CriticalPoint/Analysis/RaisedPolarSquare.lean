module

public import CriticalPoint.Analysis.HelmholtzTruncationGrowth
import Mathlib.Tactic

/-! The raising operator on angular modes of the squared finite expansion in (7.6). -/

@[expose] public noncomputable section
open Complex Filter
open scoped Topology ContDiff
namespace CriticalPoint

/-- Apply the polar raising operator of order `k` to the squared-field mode. -/
def raisedPolarSquare (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) (r : ℝ) : ℂ :=
  deriv (finitePolarSquareCoeff S c k) r - (k : ℂ)/r * finitePolarSquareCoeff S c k r

theorem raisedPolarSquare_contDiffAt (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ)
    {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ ∞ (raisedPolarSquare S c k) r := by
  let F := finitePolarSquareCoeff S c k
  have h : ContDiff ℝ ∞ F := finitePolarSquareCoeff_contDiff S c k
  have hi : ContDiffAt ℝ ∞ (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) r :=
    ofRealCLM.contDiff.contDiffAt.comp r (contDiffAt_inv ℝ hr.ne')
  simp only [ofReal_inv] at hi
  unfold raisedPolarSquare
  simp only [div_eq_mul_inv]
  exact (contDiff_infty_iff_deriv.mp h).2.contDiffAt.sub
    ((contDiffAt_const.mul hi).mul h.contDiffAt)

private theorem ratio_deriv (a : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ a / (x : ℂ)) (-a / (r : ℂ)^2) r := by
  have h := (ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_inv hr.ne')).const_mul a
  simpa only [Function.comp_def, ofRealCLM_apply, ofReal_neg, ofReal_inv, ofReal_pow,
    div_eq_mul_inv, mul_neg, neg_mul] using h

/-- The polar factors give a first-order equation for the raised mode. -/
theorem deriv_raisedPolarSquare (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) {r : ℝ} (hr : 0 < r) :
    let F := finitePolarSquareCoeff S c k
    let G := raisedPolarSquare S c k
    deriv G r = 2 * finitePolarEnergyCoeff S c k r - 4*F r - ((k:ℂ)+1)/r * G r := by
  intro F G
  have h : ContDiff ℝ ∞ F := finitePolarSquareCoeff_contDiff S c k
  have hd := ((contDiff_infty_iff_deriv.mp h).2.differentiable (by simp) r).hasDerivAt.sub
    ((ratio_deriv (k:ℂ) hr).mul ((h.differentiable (by simp) r).hasDerivAt))
  have he := finitePolarSquareCoeff_ode S c k hr
  change deriv (deriv F) r + (r:ℂ)⁻¹ * deriv F r + (4-(k:ℂ)^2/r^2)*F r = _ at he
  rw [show deriv G r = _ from hd.deriv]
  change _ = _ - _ - _ * (deriv F r - (k:ℂ)/r * F r)
  field_simp [hr.ne'] at he ⊢
  linear_combination he

/-- The radial Helmholtz operator at order `k+1` on the raised squared mode is
twice the corresponding raised energy mode. -/
theorem raisedPolarSquare_ode (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) {r : ℝ} (hr : 0 < r) :
    let G := raisedPolarSquare S c k
    let E := finitePolarEnergyCoeff S c k
    deriv (deriv G) r + (r:ℂ)⁻¹ * deriv G r + (4 - ((k:ℂ)+1)^2/(r:ℂ)^2)*G r =
      2*(deriv E r - (k:ℂ)/r*E r) := by
  intro G E
  let F := finitePolarSquareCoeff S c k
  have hF : ContDiff ℝ ∞ F := finitePolarSquareCoeff_contDiff S c k
  have hG : ContDiffAt ℝ ∞ G r := raisedPolarSquare_contDiffAt S c k hr
  have hGd : ContDiffAt ℝ ∞ (deriv G) r := hG.derivWithin (by simp)
  have he : E =ᶠ[𝓝 r] (fun x : ℝ ↦ (deriv G x + 4*F x + ((k:ℂ)+1)/x * G x)/2) := by
    filter_upwards [lt_mem_nhds hr] with x hx
    linear_combination (norm := ring) -(1/2:ℂ)*deriv_raisedPolarSquare S c k hx
  have hd := (((hGd.differentiableAt (by simp)).hasDerivAt.add
    ((hF.differentiable (by simp) r).hasDerivAt.const_mul 4)).add
    ((ratio_deriv ((k:ℂ)+1) hr).mul (hG.differentiableAt (by simp)).hasDerivAt)).div_const 2
  rw [show deriv E r = _ from (hd.congr_of_eventuallyEq he).deriv, he.eq_of_nhds]
  have hrel : G r = deriv F r - (k:ℂ)/r * F r := rfl
  change _ + _ + _ * G r = 2 * (_ - _ * ((deriv G r + 4*F r + _ * G r)/2))
  field_simp [hr.ne'] at hrel ⊢
  linear_combination (norm := ring_nf) 4*(r:ℂ) * hrel

theorem raisedPolarSquare_bounds (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) {r A : ℝ}
    (hr : 1 ≤ r) (hF : ‖finitePolarSquareCoeff S c k r‖ ≤ A)
    (hFd : ‖deriv (finitePolarSquareCoeff S c k) r‖ ≤ 2*A)
    (hE : ‖finitePolarEnergyCoeff S c k r‖ ≤ 3*A) :
    let B := (10+(‖(k:ℂ)‖+1)*(2+‖(k:ℂ)‖))*A
    ‖raisedPolarSquare S c k r‖ ≤ B ∧ ‖deriv (raisedPolarSquare S c k) r‖ ≤ B := by
  let F := finitePolarSquareCoeff S c k
  let G := raisedPolarSquare S c k
  let E := finitePolarEnergyCoeff S c k
  let n := ‖(k:ℂ)‖
  have hn : 0 ≤ n := norm_nonneg _
  have hA := (norm_nonneg _).trans hF
  have hr' := zero_lt_one.trans_le hr
  have rat (a : ℂ) : ‖a/(r:ℂ)‖ ≤ ‖a‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr'.le]
    exact div_le_self (norm_nonneg _) hr
  have hg : ‖G r‖ ≤ (2+n)*A := by
    apply (norm_sub_le ..).trans
    rw [norm_mul]
    linarith only [hFd, mul_le_mul (rat (k:ℂ)) hF (norm_nonneg _) hn]
  have hrat := (rat ((k:ℂ)+1)).trans ((norm_add_le ..).trans_eq (by rw [norm_one] : ‖(k:ℂ)‖ + ‖(1:ℂ)‖ = n+1))
  constructor
  · apply hg.trans
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg n]) hA
  · rw [deriv_raisedPolarSquare S c k hr']
    apply (norm_sub_le ..).trans
    apply (add_le_add_left (norm_sub_le ..) _).trans
    rw [norm_mul, norm_mul, norm_mul]
    rw [Complex.norm_two, show ‖(4:ℂ)‖ = 4 by norm_num]
    change 2*‖E r‖ + 4*‖F r‖ + _ ≤ (10+(n+1)*(2+n))*A
    nlinarith only [hF, hE, mul_le_mul hrat hg (norm_nonneg _) (by positivity : 0 ≤ n+1)]

end CriticalPoint
