module

public import CriticalPoint.Analysis.HankelCoefficientPairing
public import CriticalPoint.Analysis.BesselProductFormula
public import CriticalPoint.Analysis.BesselRadialRecurrence
import CriticalPoint.Analysis.BesselTurningPointBound
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic

/-! The finite Fourier–Bessel energy computation in Gu–Yau, Proposition 7.6. -/

public noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology
namespace CriticalPoint

private abbrev J (k : ℤ) (r : ℝ) := besselJ (k : ℂ) (r : ℂ)
private def J' (k : ℤ) (r : ℝ) := (J (k-1) r - J (k+1) r)/2

private theorem contJ (k : ℤ) : Continuous (J k) :=
  (continuous_iff_continuousAt.mpr fun z ↦ (analyticAt_besselJ_int k z).continuousAt).comp
    continuous_ofReal

private theorem coe_re_J (k : ℤ) (r : ℝ) : ((J k r).re : ℂ) = J k r := by
  unfold J
  rw [besselJ_eq_integral_cos, ofReal_re]

private theorem derivJ (k : ℤ) (r : ℝ) : HasDerivAt (J k) (J' k r) r := by
  have h := ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_besselJ_re_adjacent k r)
  simpa only [Function.comp_def, ofRealCLM_apply, ofReal_div, ofReal_sub, ofReal_ofNat,
    coe_re_J, J'] using h

private theorem adjacentJ (k : ℤ) (r : ℝ) :
    (r : ℂ) * (J (k-1) r + J (k+1) r) = 2*k*J k r := by
  have h := congrArg Complex.ofReal (besselJ_re_adjacent_sum k r)
  simpa only [ofReal_mul, ofReal_add, ofReal_ofNat, ofReal_intCast, coe_re_J] using h

private def angleWeight (n : ℤ) (t : ℝ) : ℂ := (Real.cos ((n : ℝ)*t) : ℝ)

private theorem angleWeight_second (n : ℤ) (t : ℝ) :
    angleWeight n t - (angleWeight (n-2) t + angleWeight (n+2) t)/2 =
      2 * (Real.sin t : ℂ)^2 * angleWeight n t := by
  unfold angleWeight
  have h₁ : ((n : ℝ) - 2) * t = n*t - 2*t := by ring
  have h₂ : ((n : ℝ) + 2) * t = n*t + 2*t := by ring
  have h : Real.cos ((n:ℝ)*t) -
    (Real.cos (((n-2:ℤ):ℝ)*t) + Real.cos (((n+2:ℤ):ℝ)*t))/2 =
    2 * Real.sin t ^ 2 * Real.cos ((n:ℝ)*t) := by
    simp only [Int.cast_sub, Int.cast_add, Int.cast_ofNat, h₁, h₂, Real.cos_sub, Real.cos_add,
      Real.cos_two_mul]
    linear_combination (2 * Real.cos ((n : ℝ)*t)) * (Real.sin_sq_add_cos_sq t).symm
  simpa only [ofReal_sub, ofReal_div, ofReal_add, ofReal_mul, ofReal_pow, ofReal_ofNat] using
    congrArg Complex.ofReal h

/-- Contribution of an ordered pair of modes to the polar energy coefficient. -/
def polarBesselPairEnergy (p q : ℤ) (r : ℝ) : ℂ :=
  J p r * J q r + J' p r * J' q r -
    ((p : ℂ) / r * J p r) * ((q : ℂ) / r * J q r)

private theorem pairEnergy_eq_integral (p q : ℤ) {r : ℝ} (hr : r ≠ 0) :
    polarBesselPairEnergy p q r = (4 / Real.pi : ℂ) *
      ∫ t in (0 : ℝ)..Real.pi/2, J (p+q) (2*r*Real.cos t) *
        ((Real.sin t : ℂ)^2 * angleWeight (p-q) t) := by
  have h (k : ℤ) : (k : ℂ)/r * J k r = (J (k-1) r + J (k+1) r)/2 := by
    field_simp [hr]
    linear_combination -(adjacentJ k r)
  let F (n : ℤ) (t : ℝ) := J (p+q) (2*r*Real.cos t) * angleWeight n t
  have hF (n : ℤ) : IntervalIntegrable (F n) volume 0 (Real.pi/2) :=
    ((contJ _ |>.comp (by fun_prop)).mul (show Continuous (angleWeight n) by
      unfold angleWeight; fun_prop)).intervalIntegrable ..
  have hprod (a b : ℤ) (hab : a+b = p+q) : J a r * J b r =
      (2 / Real.pi : ℂ) * ∫ t in (0 : ℝ)..Real.pi/2, F (a-b) t := by
    simpa only [J, F, angleWeight, hab, Int.cast_sub] using besselJ_product_formula a b r
  have hs : polarBesselPairEnergy p q r = J p r * J q r -
      (J (p-1) r * J (q+1) r + J (p+1) r * J (q-1) r)/2 := by
    simp only [polarBesselPairEnergy, h, J']; ring
  rw [hs, hprod p q rfl, hprod (p-1) (q+1) (by omega), hprod (p+1) (q-1) (by omega),
    show p-1-(q+1) = p-q-2 by omega, show p+1-(q-1) = p-q+2 by omega]
  have he (t : ℝ) : F (p-q) t - (F (p-q-2) t + F (p-q+2) t) / 2 =
      2 * (J (p+q) (2*r*Real.cos t) * ((Real.sin t : ℂ)^2 * angleWeight (p-q) t)) := by
    dsimp only [F]
    linear_combination J (p+q) (2*r*Real.cos t) * angleWeight_second (p-q) t
  have hi := congrArg (fun f : ℝ → ℂ ↦ ∫ t in (0:ℝ)..Real.pi/2, f t) (funext he)
  rw [intervalIntegral.integral_sub (hF _) (((hF _).add (hF _)).div_const _),
    intervalIntegral.integral_div, intervalIntegral.integral_add (hF _) (hF _),
    intervalIntegral.integral_const_mul] at hi
  linear_combination (2 / Real.pi : ℂ) * hi

private def pairWeight (n : ℤ) (t : ℝ) := (Real.sin t : ℂ)^2 * angleWeight n t

private theorem raised_pair_integral (k n : ℤ) {r : ℝ} (hr : r ≠ 0) :
    deriv (fun x : ℝ ↦ ∫ t in (0:ℝ)..Real.pi/2, J k (2*x*Real.cos t) * pairWeight n t) r -
      (k : ℂ)/r * (∫ t in (0:ℝ)..Real.pi/2, J k (2*r*Real.cos t) * pairWeight n t) =
      -(1/2 : ℂ) * hankelTransform (k+1) ((Ioc 0 2).indicator (angularWaveProfile n)) r := by
  let F (x t : ℝ) := J k (2*x*Real.cos t) * pairWeight n t
  let D (x t : ℝ) := ((2*Real.cos t : ℝ) : ℂ) * J' k (2*x*Real.cos t) * pairWeight n t
  have hF (x : ℝ) : Continuous (F x) :=
    ((contJ _).comp (by fun_prop)).mul (by unfold pairWeight angleWeight; fun_prop)
  have hD (x : ℝ) : Continuous (D x) := by
    have hc (l : ℤ) : Continuous (fun t ↦ J l (2*x*Real.cos t)) := (contJ l).comp (by fun_prop)
    unfold D J' pairWeight angleWeight
    fun_prop (disch := assumption)
  have hd (x t : ℝ) : HasDerivAt (fun s ↦ F s t) (D x t) x := by
    have h := (derivJ k (2*x*Real.cos t)).scomp x
      (((hasDerivAt_id x).const_mul 2).mul_const (Real.cos t))
    simpa only [F, D, one_mul, mul_one, Function.comp_def, id_eq, real_smul] using
      h.mul_const (pairWeight n t)
  have bound (x t : ℝ) : ‖D x t‖ ≤ 2 := by
    have hb (s : ℝ) : ‖(Real.cos s : ℂ)‖ ≤ 1 := by
      simpa only [norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one s
    have hs : ‖(Real.sin t : ℂ)‖ ≤ 1 := by
      simpa only [norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one t
    have hj : ‖J' k (2*x*Real.cos t)‖ ≤ 1 := by
      rw [J', norm_div, Complex.norm_two, div_le_iff₀ (by norm_num)]
      apply (norm_sub_le ..).trans
      have hl := norm_besselJ_int_le_one (k-1) (2*x*Real.cos t)
      have hu := norm_besselJ_int_le_one (k+1) (2*x*Real.cos t)
      simpa only [one_add_one_eq_two, one_mul] using add_le_add hl hu
    simp only [D, pairWeight, angleWeight, ofReal_mul, ofReal_ofNat, norm_mul, norm_pow,
      Complex.norm_two]
    trans ((2:ℝ)*1) * 1 * (1^2 * 1)
    · gcongr <;> exact hb _
    · norm_num
  have hi := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (s := univ) (x₀ := r) (a := 0) (b := Real.pi/2) (μ := volume)
    (bound := fun _ ↦ (2 : ℝ)) univ_mem
    (Eventually.of_forall fun x ↦ (hF x).aestronglyMeasurable)
    ((hF r).intervalIntegrable ..) (hD r).aestronglyMeasurable
    (Eventually.of_forall fun t _ x _ ↦ bound x t) intervalIntegrable_const
    (Eventually.of_forall fun t _ x _ ↦ hd x t)).2
  change deriv (fun x ↦ ∫ t in (0:ℝ)..Real.pi/2, F x t) r -
    (k:ℂ)/r * (∫ t in (0:ℝ)..Real.pi/2, F r t) = _
  rw [hi.deriv, hankelTransform_angularWave, ← mul_assoc, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hD r).intervalIntegrable ..)
      (((hF r).intervalIntegrable ..).const_mul _)]
  apply intervalIntegral.integral_congr
  intro t _
  have ha := adjacentJ k (2*r*Real.cos t)
  simp only [ofReal_mul, ofReal_ofNat] at ha
  dsimp only [F, D, J', pairWeight, angleWeight]
  simp only [J, ofReal_mul, ofReal_pow, ofReal_ofNat] at ha ⊢
  field_simp [hr]
  rw [show 2*(r:ℂ)*(Real.cos t : ℂ) = 2*(Real.cos t : ℂ)*r by ring] at ha
  linear_combination ((Real.sin t : ℂ)^2 * (Real.cos ((n:ℝ)*t) : ℂ)) * ha

/-- The raised radial derivative of the energy from one ordered pair is the
Hankel wave used in (7.5). -/
theorem raised_polarBesselPairEnergy (p q : ℤ) {r : ℝ} (hr : r ≠ 0) :
    deriv (polarBesselPairEnergy p q) r -
      ((p+q : ℤ) : ℂ)/r * polarBesselPairEnergy p q r =
      -(2/Real.pi : ℂ) * hankelTransform (p+q+1)
        ((Ioc 0 2).indicator (angularWaveProfile (p-q))) r := by
  let A (x : ℝ) := ∫ t in (0:ℝ)..Real.pi/2, J (p+q) (2*x*Real.cos t) * pairWeight (p-q) t
  have he : polarBesselPairEnergy p q =ᶠ[𝓝 r] fun x ↦ (4 / Real.pi : ℂ) * A x :=
    (eventually_ne_nhds hr).mono fun x hx ↦ pairEnergy_eq_integral p q hx
  rw [he.deriv_eq, he.self_of_nhds, deriv_const_mul_field]
  have h := raised_pair_integral (p+q) (p-q) hr
  change deriv A r - _ * A r = _ at h
  linear_combination (4 / Real.pi : ℂ) * h

/-- The coefficient of frequency `k` obtained by convolving the finitely
many modes of the polar energy. -/
def finitePolarEnergyCoeff (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) (r : ℝ) : ℂ :=
  ∑ p ∈ S with k-p ∈ S, c p * c (k-p) * polarBesselPairEnergy p (k-p) r

theorem raised_finitePolarEnergyCoeff (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ)
    {r : ℝ} (hr : r ≠ 0) :
    deriv (finitePolarEnergyCoeff S c k) r - (k : ℂ)/r * finitePolarEnergyCoeff S c k r =
      ∑ p ∈ S with k-p ∈ S, (-(2 / (Real.pi : ℂ))) * c p * c (k-p) *
        hankelTransform (k+1) ((Ioc 0 2).indicator (angularWaveProfile (2*p-k))) r := by
  have hd (p q : ℤ) : DifferentiableAt ℝ (polarBesselPairEnergy p q) r := by
    have h (l : ℤ) := (derivJ l r).differentiableAt
    unfold polarBesselPairEnergy J'
    fun_prop (disch := first | assumption | exact_mod_cast hr)
  unfold finitePolarEnergyCoeff
  rw [deriv_fun_sum (fun p _ ↦ (hd p (k-p)).const_mul _), Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [deriv_const_mul_field]
  have h := raised_polarBesselPairEnergy p (k-p) hr
  rw [show p+(k-p) = k by omega, show p-(k-p) = 2*p-k by omega] at h
  linear_combination c p * c (k-p) * h

private def eMode (p : ℤ) (t : ℝ) := Complex.exp ((p : ℂ)*I*t)

private theorem integral_eMode (n : ℤ) :
    (∫ t in (0:ℝ)..2*Real.pi, eMode n t) = if n = 0 then (2*Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst n
    simp [eMode, real_smul]
  · unfold eMode
    rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hn) I_ne_zero)]
    push_cast
    rw [show (n:ℂ)*I*(2*(Real.pi:ℂ)) = n*(2*Real.pi*I) by ring, exp_int_mul_two_pi_mul_I]
    simp

/-- The trigonometric polynomial obtained by truncating the Fourier–Bessel field. -/
def finitePolarBesselField (S : Finset ℤ) (c : ℤ → ℂ) (r t : ℝ) : ℂ :=
  ∑ p ∈ S, c p * J p r * eMode p t

/-- Bilinear polar energy, equal to the usual real energy on real truncations. -/
def finitePolarBesselEnergy (S : Finset ℤ) (c : ℤ → ℂ) (r t : ℝ) : ℂ :=
  (finitePolarBesselField S c r t)^2 +
    (deriv (fun s ↦ finitePolarBesselField S c s t) r)^2 +
    (deriv (finitePolarBesselField S c r) t / r)^2

theorem finitePolarBesselEnergy_apply (S : Finset ℤ) (c : ℤ → ℂ) (r t : ℝ) :
    finitePolarBesselEnergy S c r t = (finitePolarBesselField S c r t)^2 +
      (deriv (fun s ↦ finitePolarBesselField S c s t) r)^2 +
      (deriv (finitePolarBesselField S c r) t / r)^2 := by unfold finitePolarBesselEnergy; rfl

private theorem energy_times_mode (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) (r t : ℝ) :
    finitePolarBesselEnergy S c r t * eMode (-k) t =
      ∑ p ∈ S, ∑ q ∈ S,
        (c p * c q * polarBesselPairEnergy p q r) * eMode (p+q-k) t := by
  have hR (p : ℤ) := ((derivJ p r).const_mul (c p)).mul_const (eMode p t)
  have hθ (p : ℤ) : HasDerivAt (eMode p) ((p:ℂ)*I*eMode p t) t := by
    have hc := ((Complex.hasDerivAt_exp ((p:ℂ)*I*t)).comp (t:ℂ)
      ((hasDerivAt_id (t:ℂ)).const_mul ((p:ℂ)*I))).comp_ofReal
    change HasDerivAt (fun x : ℝ ↦ exp ((p:ℂ)*I*x)) _ t
    simpa only [Function.comp_def, id_eq, mul_one, eMode, mul_comm] using hc
  have he (p q : ℤ) : eMode (p+q-k) t = eMode p t * eMode q t * eMode (-k) t := by
    dsimp only [eMode]
    rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
  unfold finitePolarBesselEnergy finitePolarBesselField
  rw [deriv_fun_sum (fun p _ ↦ (hR p).differentiableAt),
      deriv_fun_sum (fun p _ ↦ ((hθ p).const_mul (c p * J p r)).differentiableAt)]
  simp only [(hR _).deriv, ((hθ _).const_mul _).deriv, Finset.sum_div, sq,
    Finset.sum_mul, Finset.mul_sum, add_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [he]
  dsimp only [polarBesselPairEnergy]
  linear_combination (norm := ring_nf) c p*c q*J p r*J q r * eMode p t*eMode q t*
    eMode (-k) t * (p:ℂ)*(q:ℂ)*(r:ℂ)⁻¹^2 * I_sq

/-- The convolution coefficient used in (7.5) is the actual angular coefficient
of the truncated polar energy. -/
theorem finitePolarEnergyCoeff_eq_integral (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) (r : ℝ) :
    finitePolarEnergyCoeff S c k r = (2*Real.pi : ℂ)⁻¹ *
      ∫ t in (0:ℝ)..2*Real.pi, finitePolarBesselEnergy S c r t * exp ((-k : ℤ)*I*t) := by
  let A (p q : ℤ) := c p * c q * polarBesselPairEnergy p q r
  have hi (p q : ℤ) : IntervalIntegrable (fun t ↦ A p q * eMode (p+q-k) t)
      volume 0 (2*Real.pi) := (show Continuous _ by unfold eMode; fun_prop).intervalIntegrable ..
  change _ = _ * ∫ t in (0:ℝ)..2*Real.pi, finitePolarBesselEnergy S c r t * eMode (-k) t
  simp_rw [energy_times_mode]
  change _ = _ * ∫ t in (0:ℝ)..2*Real.pi, ∑ p ∈ S, ∑ q ∈ S, A p q * eMode (p+q-k) t
  have hsum (p : ℤ) : IntervalIntegrable (fun t ↦ ∑ q ∈ S, A p q * eMode (p+q-k) t)
      volume 0 (2*Real.pi) := by
    exact (show Continuous (fun t ↦ ∑ q ∈ S, A p q * eMode (p+q-k) t) by
      unfold eMode; fun_prop).intervalIntegrable ..
  rw [intervalIntegral.integral_finsetSum (fun p _ ↦ hsum p)]
  simp_rw [intervalIntegral.integral_finsetSum (fun q _ ↦ hi _ q), intervalIntegral.integral_const_mul,
    integral_eMode, Finset.mul_sum]
  rw [finitePolarEnergyCoeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : k-p ∈ S
  · rw [Finset.sum_eq_single_of_mem (k-p) h (fun q _ hq ↦ by simp [show p+q-k ≠ 0 by omega])]
    simp only [show p+(k-p)-k = 0 by omega, ite_true, A, h]
    field_simp [Real.pi_ne_zero]
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro q hq
    have hn : p+q-k ≠ 0 := by
      intro he
      exact h ((show q = k-p by omega) ▸ hq)
    simp [hn]

/-- The finite-expansion version of the column recovery formula (7.5). -/
theorem finitePolarEnergyCoeff_pairing (S : Finset ℤ) (c : ℤ → ℂ) (m j : ℤ) :
    2 * (∫ r, (deriv (finitePolarEnergyCoeff S c (m+j-4)) r -
        ((m+j-4 : ℤ) : ℂ)/r * finitePolarEnergyCoeff S c (m+j-4) r) *
        angularRecoveryKernel m j r ∂hankelMeasure) =
      angularProductColumn (fun p ↦ if p ∈ S then c p else 0) j m := by
  let d (p : ℤ) := if p ∈ S then c p else 0
  let k := m+j-4
  let W (p : ℤ) (r : ℝ) := hankelTransform (m+j-3)
    ((Ioc (0:ℝ) 2).indicator (angularWaveProfile (2*p-k))) r
  have he {r : ℝ} (hr : r ≠ 0) (T : Finset ℤ) (hT : S ⊆ T) :
      (∑ p ∈ T, (-(2/(Real.pi:ℂ))) * d p * d (k-p) * W p r) =
        deriv (finitePolarEnergyCoeff S c k) r - (k : ℂ)/r * finitePolarEnergyCoeff S c k r := by
    rw [raised_finitePolarEnergyCoeff S c k hr]
    rw [← Finset.sum_subset hT (fun p _ hp ↦ by simp [d, hp])]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    have hk : k+1 = m+j-3 := by dsimp [k]; omega
    by_cases hq : k-p ∈ S <;> simp [d, hp, hq, W, hk]
  have hr : ∀ᵐ r ∂hankelMeasure, r ≠ 0 := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ne_of_gt hr
  apply tendsto_nhds_unique _ (tendsto_integral_angularWave_partialSums d m j)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop S] with T hT
  congr 1
  apply integral_congr_ae
  filter_upwards [hr] with r h
  exact congrArg (· * angularRecoveryKernel m j r) (he h T hT).symm

end CriticalPoint
