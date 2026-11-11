module

public import CriticalPoint.Analysis.HelmholtzBesselExpansion
public import CriticalPoint.Analysis.HelmholtzEnergyDilation
import CriticalPoint.Analysis.PolarEnergyParseval
import Mathlib.Tactic

/-! Critical nodal points of entire planar Helmholtz solutions. -/

public noncomputable section
open Complex Filter Set Metric
open scoped ContDiff Topology
namespace CriticalPoint

private def leadingBessel (n : ℕ) (r : ℝ) : ℝ := (r / 2)^n / n.factorial

private theorem bessel_remainder (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ‖besselJ n r - ↑(leadingBessel n r)‖ ≤ leadingBessel n r / 3 := by
  let a (k : ℕ) : ℂ := (((r : ℂ)/2)^(n+k) / (n+k).factorial) *
    ((-((r : ℂ)/2))^k / k.factorial)
  let L := leadingBessel n r
  have hL : 0 ≤ L := by dsimp [L, leadingBessel]; positivity
  have hq (k : ℕ) : ‖a k‖ ≤ L * (1/4:ℝ)^k := by
    have hf : (n.factorial : ℝ) ≤ (n+k).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right n k)
    have hfk : 1 ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hnf : 0 < (n.factorial : ℝ) := by positivity
    have ht : 0 ≤ r/2 := by positivity
    have hr2 : (r/2)^2 ≤ 1/4 := by nlinarith [sq_nonneg (1-r), mul_nonneg hr (sub_nonneg.mpr hr')]
    dsimp only [a, L, leadingBessel]
    simp only [norm_mul, norm_div, norm_neg, norm_pow, norm_natCast, norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, norm_ofNat, pow_add]
    calc
      _ ≤ ((r/2)^n * (r/2)^k / n.factorial) * ((r/2)^k / 1) := by
        gcongr
      _ = ((r/2)^n / n.factorial) * ((r/2)^2)^k := by rw [pow_right_comm]; ring
      _ ≤ _ := by gcongr
  have hgeo := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left L
  have hsum := hgeo.summable.of_norm_bounded hq
  have h0 : a 0 = ↑L := by simp [a, L, leadingBessel]
  have hJ : besselJ n r = ∑' k, a k := besselJ_nat_eq_tsum _ _
  rw [hJ, hsum.tsum_eq_zero_add, h0, add_sub_cancel_left]
  have htail : HasSum (fun k : ℕ ↦ L * (1/4:ℝ)^(k+1)) (L/3) := by
    apply (hasSum_nat_add_iff (f := fun k : ℕ ↦ L * (1/4:ℝ)^k) 1).mpr
    convert hgeo using 1
    simp
    ring
  apply (norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr hsum).norm).trans
  apply (Summable.tsum_le_tsum (fun k ↦ hq (k+1))
    ((summable_nat_add_iff 1).mpr hsum).norm htail.summable).trans
  rw [htail.tsum_eq]

/-- A uniform comparison with the value at radius one controls all higher
angular frequencies on a small circle. -/
theorem besselJ_small_radius_le (m : ℤ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ‖besselJ m r‖ ≤ 2 * r^m.natAbs * ‖besselJ m 1‖ := by
  have hnat (n : ℕ) : ‖besselJ n r‖ ≤ 2 * r^n * ‖besselJ n 1‖ := by
    have h0 : 0 ≤ leadingBessel n r := by dsimp [leadingBessel]; positivity
    have h1 : 0 ≤ leadingBessel n 1 := by dsimp [leadingBessel]; positivity
    have hh := (norm_le_insert' (besselJ (n:ℂ) (r:ℂ)) (↑(leadingBessel n r) : ℂ))
    have ht := norm_sub_norm_le (↑(leadingBessel n 1) : ℂ) (besselJ n 1)
    rw [norm_sub_rev] at ht
    have hlow := bessel_remainder n (r := 1) (by norm_num) le_rfl
    have hup := bessel_remainder n hr hr'
    simp only [norm_real, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg h1] at hh ht
    have hid : leadingBessel n r = r^n * leadingBessel n 1 := by
      simp [leadingBessel, div_pow]; ring
    rw [hid] at hh hup
    nlinarith [mul_le_mul_of_nonneg_left (ht.trans hlow) (pow_nonneg hr n)]
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega, Int.cast_neg, besselJ_neg_int, besselJ_neg_int]
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    simpa using hnat (n+1)

private def angularDerivative (U : ℂ → ℝ) (z : ℂ) := fderiv ℝ U z (z * I)

private theorem angularDerivative_mode {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U) (m : ℤ) (r : ℝ) :
    angularFourierMode (angularDerivative U) m r = I * m * angularFourierMode U m r := by
  let F (t : ℝ) : ℂ := U (circleMap 0 r t)
  let D (t : ℝ) : ℂ := angularDerivative U (circleMap 0 r t)
  have hD : ContDiff ℝ ∞ (angularDerivative U) :=
    (hU.fderiv_right (by simp)).clm_apply (contDiff_id.mul contDiff_const)
  exact fourierCoeffOn_angular_derivative F D (fun t ↦ ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    ((hU.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap _ _ _)))
    (continuous_ofReal.comp (hD.continuous.comp (continuous_circleMap _ _)))
    (by dsimp [F]; rw [← zero_add (2*Real.pi), periodic_circleMap _ _]) m

private theorem small_radius_tail (a : ℤ → ℂ) (n : ℕ)
    (ha : Summable (fun m : ℤ ↦ ‖a m * besselJ m 1‖)) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1) (T : Finset ℤ) (hT : ∀ m ∈ T, n < m.natAbs) :
    ‖∑ m ∈ T, a m * besselJ m r * z ^ m‖ ≤
      (2 * ∑' m, ‖a m * besselJ m 1‖) * r^(n+1) := by
  calc
    _ ≤ ∑ m ∈ T, ‖a m * besselJ m r * z ^ m‖ := norm_sum_le ..
    _ ≤ ∑ m ∈ T, (2 * ‖a m * besselJ m 1‖) * r^(n+1) := by
      apply Finset.sum_le_sum
      intro m hm
      simp only [norm_mul, norm_zpow, hz, one_zpow, mul_one]
      have hp := pow_le_pow_of_le_one hr hr' (Nat.succ_le_iff.mpr (hT m hm))
      have hb := besselJ_small_radius_le m hr hr'
      calc
        _ ≤ ‖a m‖ * (2 * r^m.natAbs * ‖besselJ m 1‖) :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ ≤ ‖a m‖ * (2 * r^(n+1) * ‖besselJ m 1‖) := by gcongr
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      gcongr
      exact ha.sum_le_tsum T (fun _ _ ↦ norm_nonneg _)

private theorem two_modes_at_zero (a : ℤ → ℂ) (n : ℕ)
    (hn : 0 < n) (hzero : ∀ m : ℤ, m.natAbs < n → a m = 0)
    (ha : Summable (fun m : ℤ ↦ ‖a m * besselJ m 1‖)) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1)
    (hs : HasSum (fun m : ℤ ↦ a m * besselJ m r * z^m) 0) :
    ‖a (n : ℤ) * besselJ n r * z^(n:ℤ) +
      a (-(n : ℤ)) * besselJ (-(n:ℤ) : ℤ) r * z^(-(n:ℤ))‖ ≤
      (2 * ∑' m, ‖a m * besselJ m 1‖) * r^(n+1) := by
  classical
  let F : Finset ℤ := {(n:ℤ),-(n:ℤ)}
  let u (m : ℤ) := a m * besselJ m r * z^m
  have hn' : (n : ℤ) ≠ -(n : ℤ) := by omega
  have hlim := (hs.sub_const (∑ m ∈ F, u m)).norm
  have hh : ‖∑ m ∈ F, u m‖ ≤ (2 * ∑' m, ‖a m * besselJ m 1‖) * r^(n+1) := by
    apply le_of_tendsto (show Tendsto (fun T : Finset ℤ ↦ ‖(∑ m ∈ T, u m) - ∑ m ∈ F, u m‖)
      atTop (𝓝 ‖∑ m ∈ F, u m‖) by simpa using hlim)
    filter_upwards [eventually_ge_atTop F] with T hTF
    rw [← Finset.sum_sdiff_eq_sub hTF]
    let H := (T \ F).filter (fun m : ℤ ↦ n < m.natAbs)
    have hsum : ∑ m ∈ H, u m = ∑ m ∈ T \ F, u m := by
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro m hm h
      have hf : m ∉ F := (Finset.mem_sdiff.mp hm).2
      have hne : m ≠ (n:ℤ) ∧ m ≠ -(n:ℤ) := by simpa [F] using hf
      have hle : ¬ n < m.natAbs := fun hl ↦ h (Finset.mem_filter.mpr ⟨hm, hl⟩)
      have he : m.natAbs < n := by omega
      simp [u, hzero m he]
    rw [← hsum]
    exact small_radius_tail a n ha hr hr' z hz H (fun m hm ↦ (Finset.mem_filter.mp hm).2)
  simpa [F, u, hn'] using hh

private theorem isolation_of_lowest_mode (U : ℂ → ℝ) (hU : ContDiff ℝ ∞ U) (c : ℤ → ℂ)
    (hc : ∀ m r, 0 ≤ r → angularFourierMode U m r = c m * besselJ m r)
    (hexp : ∀ r : ℝ, 0 ≤ r → ∀ z : ℂ, ‖z‖ = 1 →
      HasSum (fun m : ℤ ↦ c m * besselJ m r * z^m) (U (r*z) : ℂ))
    (n : ℕ) (hn : 0 < n) (hnc : c (n:ℤ) ≠ 0)
    (hzero : ∀ m : ℤ, m.natAbs < n → c m = 0) :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, ∀ z : ℂ, ‖z‖ = 1 →
      helmholtzEnergy U (r*z) ≠ 0 := by
  let d (m : ℤ) : ℂ := I * m * c m
  have hD : ContDiff ℝ ∞ (angularDerivative U) :=
    (hU.fderiv_right (by simp)).clm_apply (contDiff_id.mul contDiff_const)
  have hser (r : ℝ) (hr : 0 ≤ r) (z : ℂ) (hz : ‖z‖ = 1) :
      HasSum (fun m : ℤ ↦ d m * besselJ m r * z^m) (angularDerivative U (r*z) : ℂ) := by
    apply (hasSum_circle_fourier_modes (angularDerivative U) (hD.of_le (by simp)) r hz).congr_fun
    intro m
    change _ = angularFourierMode (angularDerivative U) m r * z^m
    rw [angularDerivative_mode hU, hc _ _ hr]
    dsimp [d]
    ring
  have hca : Summable (fun m ↦ ‖c m * besselJ m 1‖) := by
    simpa using (hexp 1 (by norm_num) 1 (by simp)).summable.norm
  have hda : Summable (fun m ↦ ‖d m * besselJ m 1‖) := by
    simpa using (hser 1 (by norm_num) 1 (by simp)).summable.norm
  let B := 2 * ∑' m, ‖c m * besselJ m 1‖
  let D := 2 * ∑' m, ‖d m * besselJ m 1‖
  let a := ‖c (n : ℤ)‖ * leadingBessel n 1
  have ha : 0 < a := by dsimp [a, leadingBessel]; positivity [norm_pos_iff.mpr hnc]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD' : 0 ≤ D := by dsimp [D]; positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨min 1 (a / (B+D+1)), lt_min zero_lt_one (by positivity), ?_⟩
  intro r hr z hz he
  have hr0 := hr.1
  have hr1 := hr.2.trans_le (min_le_left ..)
  have hsmall := (lt_div_iff₀ (by positivity : 0 < B+D+1)).mp
    (hr.2.trans_le (min_le_right ..))
  have hu : U (r*z) = 0 := by
    unfold helmholtzEnergy at he
    nlinarith [sq_nonneg ‖fderiv ℝ U (r*z)‖, sq_nonneg (U (r*z))]
  have hg : fderiv ℝ U (r*z) = 0 := by
    unfold helmholtzEnergy at he
    simpa [hu] using he
  have h₁ := two_modes_at_zero c n hn hzero hca hr0.le hr1.le z hz
    (by simpa only [hu, ofReal_zero] using hexp r hr0.le z hz)
  have h₂ := two_modes_at_zero d n hn (fun m hm ↦ by simp [d,hzero m hm]) hda hr0.le hr1.le z hz
    (by simpa only [angularDerivative, hg, zero_apply, ofReal_zero] using
      hser r hr0.le z hz)
  let P := c (n:ℤ) * besselJ n r * z^(n:ℤ)
  let Q := c (-(n:ℤ)) * besselJ (-(n:ℤ) : ℤ) r * z^(-(n:ℤ))
  change ‖P+Q‖ ≤ B * r^(n+1) at h₁
  have heq : d (n:ℤ) * besselJ n r * z^(n:ℤ) +
      d (-(n:ℤ)) * besselJ (-(n:ℤ) : ℤ) r * z^(-(n:ℤ)) = I * n * (P-Q) := by
    dsimp [P,Q,d]
    push_cast
    ring
  rw [heq, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_natCast] at h₂
  change (n:ℝ) * ‖P-Q‖ ≤ D * r^(n+1) at h₂
  have hh := (le_mul_of_one_le_left (norm_nonneg (P-Q)) hn1).trans h₂
  have hupper : 2 * ‖P‖ ≤ (B+D) * r^(n+1) := by
    have h := norm_add_le (P+Q) (P-Q)
    rw [show P+Q+(P-Q) = 2*P by ring, norm_mul, norm_ofNat] at h
    linarith
  have hlow : leadingBessel n r - ‖besselJ n r‖ ≤ leadingBessel n r / 3 := by
    have h := norm_sub_norm_le (↑(leadingBessel n r) : ℂ) (besselJ n r)
    rw [norm_sub_rev, norm_real, Real.norm_of_nonneg (by dsimp [leadingBessel]; positivity)] at h
    exact h.trans (bessel_remainder n hr0.le hr1.le)
  have hlead : leadingBessel n r = leadingBessel n 1 * r^n := by
    simp [leadingBessel, div_pow]; ring
  have hP : ‖P‖ = ‖c (n:ℤ)‖ * ‖besselJ n r‖ := by simp [P, hz]
  rw [hP, pow_succ] at hupper
  rw [hlead] at hlow
  have hlarge : a * r^n ≤ ((B+D)*r)*r^n := by
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_left hlow (norm_nonneg (c (n:ℤ))),
      mul_nonneg (norm_nonneg (c (n:ℤ))) (norm_nonneg (besselJ n r))]
  have := le_of_mul_le_mul_right hlarge (pow_pos hr0 n)
  linarith


private theorem isolation_at_origin {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z) (hn : U ≠ 0) (h0 : U 0 = 0) :
    ∃ δ > (0 : ℝ), ∀ z : ℂ, z ≠ 0 → ‖z‖ < δ → helmholtzEnergy U z ≠ 0 := by
  classical
  obtain ⟨c, ⟨hc, hs, hexp⟩, _⟩ := existsUnique_helmholtz_bessel_coefficients U hU he
  have reflect (m : ℤ) (hm : c (m.natAbs : ℤ) = 0) : c m = 0 := by
    rcases m with n | n
    · exact hm
    · rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega, hs]
      change c ((n+1 : ℕ) : ℤ) = 0 at hm
      rw [hm, star_zero, mul_zero]
  have hex : ∃ n : ℕ, c (n:ℤ) ≠ 0 := by
    by_contra! h
    apply hn
    funext w
    have H := hexp ‖w‖ (norm_nonneg _) (exp (w.arg*I)) (by simp [norm_exp])
    rw [norm_mul_exp_arg_mul_I] at H
    simpa [fun m ↦ reflect m (h m.natAbs)] using H.tsum_eq.symm
  let n := Nat.find hex
  have hnc : c (n:ℤ) ≠ 0 := Nat.find_spec hex
  have hcz : c 0 = 0 := by
    have H := (hexp 0 le_rfl 1 (by simp)).tsum_eq
    simpa [besselJ_zero, mul_ite, h0] using H
  have hn' : 0 < n := by
    by_contra! h
    exact hnc (by simpa [show n = 0 by omega] using hcz)
  have hzero (m : ℤ) (hm : m.natAbs < n) : c m = 0 :=
    reflect m (not_ne_iff.mp (Nat.find_min hex hm))
  obtain ⟨δ, hδ, h⟩ := isolation_of_lowest_mode U hU c hc hexp n hn' hnc hzero
  refine ⟨δ,hδ, fun z hz hz' ↦ ?_⟩
  have H := h ‖z‖ ⟨norm_pos_iff.mpr hz,hz'⟩ (exp (z.arg*I)) (by simp [norm_exp])
  rwa [norm_mul_exp_arg_mul_I] at H

/-- Critical nodal points of a nonzero entire Helmholtz solution are isolated.
The lowest nonzero angular mode and its angular derivative cannot both vanish
on sufficiently small circles about a critical nodal point. -/
theorem isDiscrete_helmholtz_energy_zeros (U : ℂ → ℝ) (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z) (hn : U ≠ 0) :
    IsDiscrete {z | helmholtzEnergy U z = 0} := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  let V (z : ℂ) := U (x+z)
  have hs : ContDiff ℝ ∞ V := hU.comp (contDiff_const.add contDiff_id)
  have heV (z : ℂ) : -Laplacian.laplacian V z = V z := by
    simpa only [V, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
      iteratedFDeriv_comp_add_left] using he (x+z)
  have hnV : V ≠ 0 := by
    intro hn'
    apply hn
    funext z
    simpa [V] using congrFun hn' (z-x)
  have hx0 : V 0 = 0 := by
    change U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2 = 0 at hx
    simp only [V, add_zero]
    nlinarith [sq_nonneg ‖fderiv ℝ U x‖, sq_nonneg (U x)]
  obtain ⟨δ,hδ,hi⟩ := isolation_at_origin hs heV hnV hx0
  refine ⟨ball x δ, isOpen_ball, eq_singleton_iff_unique_mem.mpr ⟨⟨mem_ball_self hδ,hx⟩, ?_⟩⟩
  intro y hy
  by_contra hne
  have h := hi (y-x) (sub_ne_zero.mpr hne) (by simpa [dist_eq_norm] using hy.1)
  apply h
  simpa [helmholtzEnergy, V, fderiv_comp_add_left] using
    (show helmholtzEnergy U y = 0 from hy.2)

/-- A closed disk meets only finitely many critical nodal points of a nonzero
planar Helmholtz solution. -/
theorem finite_helmholtz_energy_zeros (U : ℂ → ℝ) (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z) (hn : U ≠ 0) (R : ℝ) :
    ({z | helmholtzEnergy U z = 0} ∩ closedBall 0 R).Finite := by
  have hE : Continuous (helmholtzEnergy U) :=
    (hU.continuous.pow 2).add ((hU.continuous_fderiv (by simp)).norm.pow 2)
  exact ((isCompact_closedBall (0 : ℂ) R).inter_left (isClosed_eq hE continuous_const)).finite
    ((isDiscrete_helmholtz_energy_zeros U hU he hn).mono inter_subset_left)

end CriticalPoint
