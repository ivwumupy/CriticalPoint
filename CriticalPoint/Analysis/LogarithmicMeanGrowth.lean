module

public import CriticalPoint.Analysis.DiskCircleAverage
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic

/-! Circle averages and the dyadic estimate for the logarithmic energy
in Gu–Yau, Proposition 6.9. -/

public section
open Metric Set Filter Real InnerProductSpace MeasureTheory
open scoped Topology
namespace CriticalPoint

private theorem harmonicAt_sum_log {s : Finset ℂ} {z : ℂ} (hz : z ∉ s) :
    HarmonicAt (fun w ↦ ∑ p ∈ s, log ‖w - p‖) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    simp only [Finset.mem_insert, not_or] at hz
    have h : HarmonicAt (fun w : ℂ ↦ log ‖w - p‖) z :=
      AnalyticAt.harmonicAt_log_norm (f := fun w : ℂ ↦ w - p)
        (by fun_prop) (sub_ne_zero.mpr hz.1)
    simpa only [Finset.sum_insert hp, Pi.add_def] using h.add (ih hz.2)

private theorem circleAverage_log_pole {r : ℝ} (hr : 0 < r) (p : ℂ) :
    circleAverage (fun z : ℂ ↦ log ‖z - p‖) 0 r = log (max r ‖p‖) := by
  by_cases hp : ‖p‖ ≤ r
  · rw [max_eq_left hp, circleAverage_log_norm_sub_const_of_mem_closedBall]
    simpa [abs_of_pos hr] using hp
  · rw [max_eq_right (le_of_not_ge hp), InnerProductSpace.HarmonicOnNhd.circleAverage_eq]
    · simp
    · intro z hz
      apply AnalyticAt.harmonicAt_log_norm (f := fun w : ℂ ↦ w - p) (by fun_prop)
      apply sub_ne_zero.mpr
      rintro rfl
      exact hp (by simpa [abs_of_pos hr] using hz)

/-- On a closed disk, negative logarithmic poles make the outer circular
mean no larger than any inner circular mean. -/
theorem circleAverage_le_of_log_poles_on_closedBall {w : ℂ → ℝ} {D : Set ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hfin : (D ∩ closedBall 0 R).Finite)
    (hreg : HarmonicOnNhd w (closedBall 0 R \ D))
    (hpole : ∀ p ∈ D, ∃ ψ : ℂ → ℝ, HarmonicAt ψ p ∧
      w =ᶠ[𝓝[≠] p] (fun z ↦ -log ‖z - p‖ + ψ z)) :
    circleAverage w 0 R ≤ circleAverage w 0 r := by
  classical
  have hR : 0 < R := hr.trans_le hrR
  let s := hfin.toFinset
  have hs (x : ℂ) : x ∈ s ↔ x ∈ D ∧ x ∈ closedBall 0 R := by simp [s]
  choose ψ hψ heq using hpole
  let H (x : ℂ) := if hx : x ∈ s then
    ψ x ((hs x).mp hx).1 x + ∑ p ∈ s.erase x, log ‖x - p‖
    else w x + ∑ p ∈ s, log ‖x - p‖
  have hH : HarmonicOnNhd H (closedBall 0 R) := by
    intro x hx
    by_cases hxs : x ∈ s
    · let hD := ((hs x).mp hxs).1
      have hrest : ∀ᶠ y in 𝓝 x, y ∉ s.erase x :=
        (s.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      have hloc := eventually_nhdsWithin_iff.mp (heq x hD)
      apply (harmonicAt_congr_nhds (f₂ := fun y ↦
        ψ x hD y + ∑ p ∈ s.erase x, log ‖y - p‖) ?_).2
      · exact (hψ x hD).add (harmonicAt_sum_log (by simp))
      filter_upwards [hrest, hloc] with y hy hloc
      by_cases hyx : y = x
      · subst y
        simp [H, hxs]
      have hys : y ∉ s := fun hy' ↦ hy (Finset.mem_erase.mpr ⟨hyx, hy'⟩)
      have h := Finset.add_sum_erase s (fun p ↦ log ‖y - p‖) hxs
      simp only [H, dite_eq_right hys, hloc hyx]
      linarith
    · have hn : ∀ᶠ y in 𝓝 x, y ∉ s :=
        s.finite_toSet.isClosed.isOpen_compl.mem_nhds hxs
      apply (harmonicAt_congr_nhds (f₂ := fun y ↦ w y + ∑ p ∈ s, log ‖y - p‖) ?_).2
      · exact (hreg x ⟨hx, fun h ↦ hxs ((hs x).mpr ⟨h, hx⟩)⟩).add (harmonicAt_sum_log hxs)
      filter_upwards [hn] with y hy
      simp [H, hy]
  have formula (t : ℝ) (ht : 0 < t) (htR : t ≤ R) :
      circleAverage w 0 t = H 0 - ∑ p ∈ s, log (max t ‖p‖) := by
    have hsmall := hH.mono (closedBall_subset_closedBall (x := (0 : ℂ)) htR)
    have hint (p : ℂ) : CircleIntegrable (fun z : ℂ ↦ log ‖z - p‖) 0 t :=
      MeromorphicOn.circleIntegrable_log_norm (f := fun z : ℂ ↦ z - p) (fun _ _ ↦ by fun_prop)
    calc
      _ = circleAverage (fun z ↦ H z - ∑ p ∈ s, log ‖z - p‖) 0 t := by
        apply circleAverage_congr_codiscreteWithin _ ht.ne'
        filter_upwards [compl_finite_mem_codiscreteWithin (s := sphere 0 |t|) s.finite_toSet] with z hz
        simp [H, show z ∉ s from hz]
      _ = _ := by
        rw [circleAverage_fun_sub
          (hsmall.continuousOn.mono sphere_subset_closedBall |>.circleIntegrable ht.le)
          (show CircleIntegrable (fun z ↦ ∑ p ∈ s, log ‖z - p‖) 0 t by
            convert CircleIntegrable.sum s (fun p _ ↦ hint p) using 1
            ext z
            simp),
          circleAverage_fun_sum (fun p _ ↦ hint p)]
        rw [InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_of_pos ht])]
        simp_rw [circleAverage_log_pole ht]
  rw [formula r hr hrR, formula R hR le_rfl]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro p _
  exact Real.log_le_log (lt_of_lt_of_le hr (le_max_left ..)) (max_le_max_right _ hrR)

/-- A harmonic function with locally finitely many negative logarithmic poles
has nonincreasing circle averages, including at radii passing through poles.
Values assigned at the poles are arbitrary. -/
theorem antitoneOn_circleAverage_of_log_poles {w : ℂ → ℝ} {D : Set ℂ}
    (hfin : ∀ R : ℝ, (D ∩ closedBall 0 R).Finite)
    (hreg : HarmonicOnNhd w Dᶜ)
    (hpole : ∀ p ∈ D, ∃ ψ : ℂ → ℝ, HarmonicAt ψ p ∧
      w =ᶠ[𝓝[≠] p] (fun z ↦ -log ‖z - p‖ + ψ z)) :
    AntitoneOn (circleAverage w 0) (Ioi 0) :=
  fun _ hr R _ hrR ↦ circleAverage_le_of_log_poles_on_closedBall hr hrR
    (hfin R) (fun x hx ↦ hreg x hx.2) hpole

/-- The dyadic increments are eventually at most every positive number if
each sequence of radii tending to infinity has a subsequence whose increment
converges to a nonpositive number. -/
theorem eventually_dyadic_increment_le_of_subsequence (m : ℝ → ℝ)
    (h : ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
      ∃ (k : ℕ → ℕ) (L : ℝ), L ≤ 0 ∧
        Tendsto (fun i ↦ m (2 * R (k i)) - m (R (k i))) atTop (𝓝 L)) :
    ∀ δ > 0, ∀ᶠ r in atTop, m (2 * r) - m r ≤ δ := by
  intro δ hδ
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose R hR hbad using hn
  have htop : Tendsto (fun n : ℕ ↦ R n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ hR n) tendsto_natCast_atTop_atTop
  obtain ⟨k, L, hL, hlim⟩ := h _ htop
  exact (not_lt_of_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    (fun n ↦ (hbad (k n : ℕ)).le))) (lt_of_le_of_lt hL hδ)

/-- Iterating the dyadic estimate down to a bounded interval gives (6.8). -/
theorem mean_le_const_add_log_of_dyadic (m : ℝ → ℝ)
    (hbounded : ∀ T : ℝ, ∃ C : ℝ, ∀ r ∈ Icc 1 T, m r ≤ C)
    (hstep : ∀ δ > 0, ∀ᶠ r in atTop, m (2 * r) - m r ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ r ≥ 1, m r ≤ C + ε * log r := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (hstep (ε * log 2) (mul_pos hε (Real.log_pos (by norm_num))))
  let A := max a 1
  have hA : 1 ≤ A := le_max_right ..
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  obtain ⟨C, hC⟩ := hbounded (2 * A)
  refine ⟨C, fun r hr ↦ ?_⟩
  by_cases h : r < A
  · exact (hC r ⟨hr, by linarith⟩).trans (by linarith [mul_nonneg hε.le (Real.log_nonneg hr)])
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near
    ((one_le_div hA0).mpr (le_of_not_gt h)) (show 1 < (2 : ℝ) by norm_num)
  let b := r / 2 ^ n
  have hb : A ≤ b := (le_div_iff₀ (by positivity)).mpr (by
    simpa [mul_comm] using (le_div_iff₀ hA0).mp hn)
  have hb' : b ≤ 2 * A := (div_le_iff₀ (by positivity)).mpr (by
    have := (div_lt_iff₀ hA0).mp hn'
    rw [pow_succ] at this
    nlinarith only [this])
  have hb1 := hA.trans hb
  have hbase (j : ℕ) : A ≤ 2 ^ j * b := hb.trans
    (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)))
  have hiter (j : ℕ) : m (2 ^ j * b) ≤ C + ε * log (2 ^ j * b) := by
    induction j with
    | zero =>
      simp only [pow_zero, one_mul]
      exact (hC b ⟨hb1, hb'⟩).trans (by linarith [mul_nonneg hε.le (Real.log_nonneg hb1)])
    | succ j ih =>
      have h' := ha _ ((le_max_left a 1).trans (hbase j))
      rw [pow_succ', mul_assoc, Real.log_mul two_ne_zero (by positivity)]
      linarith
  simpa [b, ← mul_div_assoc, mul_comm, div_mul_cancel₀] using hiter n

/-- The area average on the open disk of radius `r` in the complex plane. -/
@[expose] noncomputable def diskMean (v : ℂ → ℝ) (r : ℝ) : ℝ :=
  (∫ z in ball 0 r, v z) / (π * r ^ 2)

theorem diskMean_eq_integral (v : ℂ → ℝ) (r : ℝ) :
    diskMean v r = (∫ z in ball 0 r, v z) / (π * r ^ 2) := rfl

private theorem integrableOn_dilate {v : ℂ → ℝ} {r t : ℝ} (hr : 0 < r)
    (hv : IntegrableOn v (ball 0 (r * t)) volume) :
    IntegrableOn (fun z : ℂ ↦ v (r • z)) (ball 0 t) volume := by
  have h := (hv.integrable_indicator measurableSet_ball).comp_smul hr.ne'
  apply (integrable_indicator_iff measurableSet_ball).mp
  convert h using 1
  ext z
  have he : r • z ∈ ball (0 : ℂ) (r * t) ↔ z ∈ ball 0 t := by
    simp [mem_ball, abs_of_pos hr, hr]
  by_cases hz : z ∈ ball (0 : ℂ) t
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (he.mpr hz)]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt he.mp hz)]

private theorem diskMean_normalized_dilate {v : ℂ → ℝ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hv : IntegrableOn v (ball 0 (r * t)) volume) :
    diskMean (fun z : ℂ ↦ v (r • z) - diskMean v r) t = diskMean v (r * t) - diskMean v r := by
  have hvol : volume.real (ball (0 : ℂ) t) = π * t ^ 2 := by
    simp [Measure.real, ENNReal.toReal_ofReal ht.le, mul_comm]
  change (∫ z in ball (0 : ℂ) t, v (r • z) - diskMean v r) / _ = _
  rw [integral_sub (integrableOn_dilate hr hv)
    (g := fun _ ↦ diskMean v r) (integrableOn_const (measure_ball_lt_top ..).ne),
    setIntegral_const, hvol,
    Measure.setIntegral_comp_smul_of_pos volume v _ hr, Complex.finrank_real_complex,
    _root_.smul_ball hr.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hr]
  simp only [diskMean, smul_eq_mul]
  field_simp

/-- The dyadic growth bound only needs a dilation limit on the double disk. -/
theorem diskMean_growth_of_two_disk_log_pole_limits {v : ℂ → ℝ}
    (hv : ∀ r > 0, IntegrableOn v (ball 0 r) volume)
    (hcompact : ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
      ∃ (k : ℕ → ℕ) (w : ℂ → ℝ) (D : Set ℂ), StrictMono k ∧
        (∀ r ∈ Ioc (0 : ℝ) 2, IntegrableOn w (ball 0 r) volume ∧
          Tendsto (fun i ↦ eLpNorm
            ((fun z : ℂ ↦ v (R (k i) • z) - diskMean v (R (k i))) - w) 1
            (volume.restrict (ball 0 r))) atTop (𝓝 0)) ∧
        (D ∩ closedBall 0 2).Finite ∧ HarmonicOnNhd w (closedBall 0 2 \ D) ∧
        ∀ p ∈ D, ∃ ψ : ℂ → ℝ, HarmonicAt ψ p ∧
          w =ᶠ[𝓝[≠] p] (fun z ↦ -log ‖z - p‖ + ψ z)) :
    (∀ δ > 0, ∀ᶠ r in atTop, diskMean v (2 * r) - diskMean v r ≤ δ) ∧
    ∀ ε > 0, ∃ C : ℝ, ∀ r ≥ 1, diskMean v r ≤ C + ε * log r := by
  have step := eventually_dyadic_increment_le_of_subsequence (diskMean v) (by
    intro R hR
    obtain ⟨k, w, D, hk, hw, hD, hreg, hp⟩ := hcompact R hR
    have hpos : ∀ᶠ i in atTop, 0 < R (k i) := (hR.comp hk.tendsto_atTop).eventually (eventually_gt_atTop 0)
    have hlim (t : ℝ) (ht : 0 < t) (ht2 : t ≤ 2) :
        Tendsto (fun i ↦ diskMean v (R (k i) * t) - diskMean v (R (k i))) atTop (𝓝 (diskMean w t)) := by
      have h := tendsto_integral_of_L1' w (hFi := ?_) (hw t ⟨ht, ht2⟩).2
      · exact (h.div_const (π * t ^ 2)).congr' (hpos.mono fun i hi ↦
          diskMean_normalized_dilate hi ht (hv _ (mul_pos hi ht)))
      filter_upwards [hpos] with i hi
      exact (integrableOn_dilate hi (hv _ (mul_pos hi ht))).sub
        (integrableOn_const (measure_ball_lt_top ..).ne)
    have hzero : diskMean w 1 = 0 := by simpa [eq_comm] using hlim 1 one_pos (by norm_num)
    have hmean : diskMean w 2 ≤ diskMean w 1 := by
      apply diskAverage_le_of_scaled_circleAverage_le (by norm_num) (by norm_num)
        (hw 1 (by norm_num)).1 (hw 2 (by norm_num)).1
      intro t ht
      have hball : closedBall (0 : ℂ) (2 * t) ⊆ closedBall 0 2 :=
        closedBall_subset_closedBall (by linarith [ht.2])
      exact circleAverage_le_of_log_poles_on_closedBall (by linarith [ht.1])
        (by linarith [ht.1]) (hD.subset (inter_subset_inter_right _ hball))
        (hreg.mono (sdiff_subset_sdiff_left hball)) hp
    refine ⟨k, diskMean w 2, hmean.trans hzero.le, ?_⟩
    exact (hlim 2 (by norm_num) le_rfl).congr (fun i ↦ by rw [mul_comm (R (k i)) 2]))
  refine ⟨step, fun ε hε ↦ mean_le_const_add_log_of_dyadic _ ?_ step hε⟩
  intro T
  let B := ball (0 : ℂ) (max T 1)
  have hint := (hv (max T 1) (lt_of_lt_of_le zero_lt_one (le_max_right ..))).norm
  refine ⟨(∫ z in B, ‖v z‖) / π, fun r hr ↦ ?_⟩
  have hle := setIntegral_mono_set hint (ae_of_all _ fun _ ↦ norm_nonneg _)
    (ae_of_all _ (ball_subset_ball (hr.2.trans (le_max_left ..))))
  have hnorm := norm_integral_le_integral_norm (μ := volume.restrict (ball 0 r)) v
  calc
    diskMean v r ≤ (∫ z in B, ‖v z‖) / (π * r ^ 2) :=
      div_le_div_of_nonneg_right (((le_abs_self _).trans hnorm).trans hle)
        (mul_nonneg pi_nonneg (sq_nonneg _))
    _ ≤ _ := div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ norm_nonneg _) pi_pos
      (le_mul_of_one_le_right pi_nonneg (one_le_pow₀ hr.1))

/-- The conclusions (6.7) and (6.8) of Proposition 6.9 from the local
`L¹` compactness and logarithmic-pole description in Proposition 6.8. -/
theorem diskMean_growth_of_log_pole_limits {v : ℂ → ℝ}
    (hv : ∀ r > 0, IntegrableOn v (ball 0 r) volume)
    (hcompact : ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
      ∃ (k : ℕ → ℕ) (w : ℂ → ℝ) (D : Set ℂ), StrictMono k ∧
        (∀ r > 0, IntegrableOn w (ball 0 r) volume ∧
          Tendsto (fun i ↦ eLpNorm
            ((fun z : ℂ ↦ v (R (k i) • z) - diskMean v (R (k i))) - w) 1
            (volume.restrict (ball 0 r))) atTop (𝓝 0)) ∧
        (∀ r : ℝ, (D ∩ closedBall 0 r).Finite) ∧ HarmonicOnNhd w Dᶜ ∧
        ∀ p ∈ D, ∃ ψ : ℂ → ℝ, HarmonicAt ψ p ∧
          w =ᶠ[𝓝[≠] p] (fun z ↦ -log ‖z - p‖ + ψ z)) :
    (∀ δ > 0, ∀ᶠ r in atTop, diskMean v (2 * r) - diskMean v r ≤ δ) ∧
    ∀ ε > 0, ∃ C : ℝ, ∀ r ≥ 1, diskMean v r ≤ C + ε * log r := by
  apply diskMean_growth_of_two_disk_log_pole_limits hv
  intro R hR
  obtain ⟨k, w, D, hk, hw, hD, hreg, hp⟩ := hcompact R hR
  exact ⟨k, w, D, hk, fun r hr ↦ hw r hr.1, hD 2, fun z hz ↦ hreg z hz.2, hp⟩

end CriticalPoint
