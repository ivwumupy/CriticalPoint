module

public import CriticalPoint.Analysis.WeakLpProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import CriticalPoint.Analysis.SmoothBallCutoff
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Tactic

/-! Strong--weak pairings used when passing the flat auxiliary balance to a
diskwise dilation limit. -/

public section
open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff

namespace CriticalPoint

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private instance planarBalance_three_ge_one : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance planarBalance_threeHalves_ge_one : Fact (1 ≤ (3 / 2 : ℝ≥0∞)) := by
  constructor
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num

private instance planarBalance_holder : ENNReal.HolderConjugate (3 : ℝ≥0∞) (3 / 2) := by
  rw [ENNReal.holderConjugate_iff,
    ENNReal.inv_div (by norm_num) (by norm_num), ← one_div, ← ENNReal.add_div]
  norm_num [ENNReal.div_self]

/-- Strong `L^3` convergence of scalar factors and weak `L^(3/2)` convergence
of a coefficient give convergence of their integral pairing. -/
theorem tendsto_integral_mul_of_strongLp_weak_function
    {sSeq : ℕ → α → ℝ} {s : α → ℝ}
    {qSeq : ℕ → α → ℝ} {q : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hsSeq : ∀ n, MemLp (sSeq n) 3 μ) (hs : MemLp s 3 μ)
    (hqSeq : ∀ n, MemLp (qSeq n) (3 / 2) μ) (hq : MemLp q (3 / 2) μ)
    (hstrong : Tendsto (fun n ↦ eLpNorm (sSeq n - s) 3 μ) atTop (𝓝 0))
    (hweak : ∀ φ : Lp ℝ 3 μ,
      Tendsto (fun n ↦ ∫ x, φ x * qSeq n x ∂μ) atTop
        (𝓝 (∫ x, φ x * q x ∂μ)))
    (hbound : ∀ n, eLpNorm (qSeq n) (3 / 2) μ ≤ ENNReal.ofReal C) :
    Tendsto (fun n ↦ ∫ x, sSeq n x * qSeq n x ∂μ) atTop
      (𝓝 (∫ x, s x * q x ∂μ)) := by
  let S : ℕ → Lp ℝ 3 μ := fun n ↦ (hsSeq n).toLp (sSeq n)
  let s₀ : Lp ℝ 3 μ := hs.toLp s
  let Q : ℕ → Lp ℝ (3 / 2) μ := fun n ↦ (hqSeq n).toLp (qSeq n)
  let q₀ : Lp ℝ (3 / 2) μ := hq.toLp q
  have hS : Tendsto S atTop (𝓝 s₀) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' sSeq hsSeq s hs).2
    exact hstrong
  have hQbound : ∀ n, ‖Q n‖ ≤ C := by
    intro n
    have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound n)
    simpa only [Q, Lp.norm_toLp, ENNReal.toReal_ofReal hC] using hn
  have hweak' (φ : Lp ℝ 3 μ) :
      Tendsto (fun n ↦ ∫ x, φ x * Q n x ∂μ) atTop (𝓝 (∫ x, φ x * q₀ x ∂μ)) := by
    have eq (n : ℕ) : (∫ x, φ x * Q n x ∂μ) = ∫ x, φ x * qSeq n x ∂μ :=
      integral_congr_ae (EventuallyEq.rfl.mul (hqSeq n).coeFn_toLp)
    have eq' : (∫ x, φ x * q₀ x ∂μ) = ∫ x, φ x * q x ∂μ :=
      integral_congr_ae (EventuallyEq.rfl.mul hq.coeFn_toLp)
    simpa only [eq, eq'] using hweak φ
  have eq (n : ℕ) : (∫ x, S n x * Q n x ∂μ) = ∫ x, sSeq n x * qSeq n x ∂μ :=
    integral_congr_ae ((hsSeq n).coeFn_toLp.mul (hqSeq n).coeFn_toLp)
  have eq' : (∫ x, s₀ x * q₀ x ∂μ) = ∫ x, s x * q x ∂μ :=
    integral_congr_ae (hs.coeFn_toLp.mul hq.coeFn_toLp)
  simpa only [eq, eq'] using tendsto_integral_mul_of_strongLp_weakLp hS hweak' hQbound

/-- Exhausting the range of a logarithmic energy by compact smooth cutoffs
removes both the cutoff and its derivative from a tested divergence identity. -/
theorem integral_eq_of_compact_log_cutoffs {w a b : α → ℝ}
    (hw : AEStronglyMeasurable w μ) (ha : Integrable a μ) (hb : Integrable b μ)
    (ht : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, f (w x) * a x ∂μ) = ∫ x, (f (w x) - deriv f (w x)) * b x ∂μ) :
    (∫ x, a x ∂μ) = ∫ x, b x ∂μ := by
  obtain ⟨K,hK,hcut⟩ := exists_smooth_ball_cutoff (E := ℝ)
  choose χ hχ hk hs h₁ h₀ hd using (fun n : ℕ ↦
    hcut 0 (n+1) (2*(n+1)) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hnorm (n : ℕ) (s : ℝ) : ‖χ n s‖ ≤ 1 := by
    simpa [Real.norm_of_nonneg (h₀ n s).1] using (h₀ n s).2
  have hder (n : ℕ) (s : ℝ) : ‖deriv (χ n) s‖ ≤ K / ((n : ℝ) + 1) := by
    rw [norm_deriv_eq_norm_fderiv]
    simpa only [two_mul, add_sub_cancel_right] using hd n s
  have hsmall : Tendsto (fun n : ℕ ↦ K / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K
  have hlim (s : ℝ) : Tendsto (fun n ↦ χ n s) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖s‖)] with n hn
    exact (h₁ n s (by simpa [Metric.mem_closedBall] using (by linarith : ‖s‖ ≤ (n:ℝ)+1))).symm
  have hdlim (s : ℝ) : Tendsto (fun n ↦ deriv (χ n) s) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ hder n s) hsmall
  have hl := tendsto_integral_of_dominated_convergence (μ := μ) (fun x ↦ ‖a x‖)
    (F := fun n x ↦ χ n (w x) * a x)
    (fun n ↦ ((hχ n).continuous.comp_aestronglyMeasurable hw).mul ha.aestronglyMeasurable)
    ha.norm (fun n ↦ .of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hnorm ..))
    (.of_forall fun x ↦ by simpa using (hlim (w x)).mul_const (a x))
  have hr := tendsto_integral_of_dominated_convergence (μ := μ) (fun x ↦ (1+K) * ‖b x‖)
    (F := fun n x ↦ (χ n (w x) - deriv (χ n) (w x)) * b x)
    (fun n ↦ (((hχ n).continuous.sub ((hχ n).continuous_deriv (by simp))).comp_aestronglyMeasurable
      hw).mul hb.aestronglyMeasurable)
    (hb.norm.const_mul _) (fun n ↦ .of_forall fun x ↦ by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (norm_sub_le ..).trans (add_le_add (hnorm ..) ((hder ..).trans ?_))
      exact div_le_self hK.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (.of_forall fun x ↦ by simpa using ((hlim (w x)).sub (hdlim (w x))).mul_const (b x))
  exact tendsto_nhds_unique (hl.congr (fun n ↦ ht _ (hχ n) (hk n))) hr

private theorem weighted_test_strong [IsFiniteMeasure μ]
    {v q : ℕ → α → ℝ} {w Q θ : α → ℝ} {f : ℝ → ℝ}
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) (hw : AEStronglyMeasurable w μ)
    (hq : ∀ n, AEStronglyMeasurable (q n) μ) (hQ : AEStronglyMeasurable Q μ)
    (hvlim : TendstoInMeasure μ v atTop w) (hqlim : TendstoInMeasure μ q atTop Q)
    (hθ : AEStronglyMeasurable θ μ) {D B : ℝ}
    (hθb : ∀ᵐ x ∂μ, ‖θ x‖ ≤ D) (hqb : ∀ n, ∀ᵐ x ∂μ, ‖q n x‖ ≤ B)
    (hQb : ∀ᵐ x ∂μ, ‖Q x‖ ≤ B)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    let a := fun n x ↦ θ x * f (v n x) * q n x
    let A := fun x ↦ θ x * f (w x) * Q x
    (∀ n, MemLp (a n) 3 μ) ∧ MemLp A 3 μ ∧
      Tendsto (fun n ↦ eLpNorm (a n - A) 3 μ) atTop (𝓝 0) := by
  intro a A
  have ha (n : ℕ) : AEStronglyMeasurable (a n) μ :=
    (hθ.mul (hf.comp_aestronglyMeasurable (hv n))).mul (hq n)
  have hA : AEStronglyMeasurable A μ :=
    (hθ.mul (hf.comp_aestronglyMeasurable hw)).mul hQ
  obtain ⟨C,hC⟩ := hfc.exists_bound_of_continuous hf
  let L := |D| * |C| * |B|
  have bound {x t b : ℝ} (hx : ‖x‖ ≤ D) (hb : ‖b‖ ≤ B) :
      ‖x * f t * b‖ ≤ L := by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (hx.trans (le_abs_self _)) ((hC t).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)) (hb.trans (le_abs_self _)) (norm_nonneg _) (by positivity)
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖a n x‖ ≤ L := by
    filter_upwards [hθb, hqb n] with x hx hq'
    exact bound hx hq'
  have hb' : ∀ᵐ x ∂μ, ‖A x‖ ≤ L := by
    filter_upwards [hθb, hQb] with x hx hq'
    exact bound hx hq'
  have hAm : MemLp A 3 μ := MemLp.of_bound hA L hb'
  refine ⟨fun n ↦ MemLp.of_bound (ha n) L (hb n), hAm, ?_⟩
  apply tendsto_Lp_finite_of_tendstoInMeasure (by norm_num) (by norm_num) ha hAm
  · apply (unifIntegrable_const (ι := ℕ) (by norm_num : 1 ≤ (3 : ℝ≥0∞)) (by norm_num)
      (memLp_const (μ := μ) L)).ae_mono ha
    intro n
    filter_upwards [hb n] with x hx
    exact enorm_le_iff_norm_le.mpr (hx.trans (le_abs_self _))
  · apply (exists_seq_tendstoInMeasure_atTop_iff ha).2
    intro ns hns
    obtain ⟨p,hp,hpv⟩ := (hvlim.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨s,hs,hsq⟩ := ((hqlim.comp hns.tendsto_atTop).comp hp.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨p ∘ s, hp.comp hs, ?_⟩
    filter_upwards [hpv,hsq] with x hx hx'
    exact (((hf.tendsto _).comp (hx.comp hs.tendsto_atTop)).const_mul (θ x)).mul hx'

/-- The flat, compactly weighted divergence balance on a fixed disk. Strong
convergence in measure suffices for the bounded coefficient factors of each
gradient pairing. -/
theorem planarAuxiliary_weighted_divergence_limit [IsFiniteMeasure μ]
    {v : ℕ → α → ℝ} {q g : ℕ → Fin 2 → α → ℝ} {w : α → ℝ}
    {Q G d : Fin 2 → α → ℝ} {ψ : α → ℝ}
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) (hw : AEStronglyMeasurable w μ)
    (hvlim : TendstoInMeasure μ v atTop w)
    (hq : ∀ n j, AEStronglyMeasurable (q n j) μ) (hQ : ∀ j, AEStronglyMeasurable (Q j) μ)
    (hqlim : ∀ j, TendstoInMeasure μ (fun n ↦ q n j) atTop (Q j))
    {B : ℝ} (hqb : ∀ n j, ∀ᵐ x ∂μ, ‖q n j x‖ ≤ B) (hQb : ∀ j, ∀ᵐ x ∂μ, ‖Q j x‖ ≤ B)
    (hg : ∀ n j, MemLp (g n j) (3 / 2) μ) (hG : ∀ j, MemLp (G j) (3/2) μ)
    {C : ℝ} (hC : 0 ≤ C) (hgb : ∀ n j, eLpNorm (g n j) (3/2) μ ≤ ENNReal.ofReal C)
    (hweak : ∀ j (a : Lp ℝ 3 μ), Tendsto (fun n ↦ ∫ x, a x * g n j x ∂μ)
      atTop (𝓝 (∫ x, a x * G j x ∂μ)))
    (hψ : AEStronglyMeasurable ψ μ) (hd : ∀ j, AEStronglyMeasurable (d j) μ)
    {P D : ℝ} (hψb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ P) (hdb : ∀ j, ∀ᵐ x ∂μ, ‖d j x‖ ≤ D)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (ht : Tendsto (fun n ↦ (∫ x, ∑ j : Fin 2, f (v n x) * q n j x * d j x ∂μ) -
      (∫ x, ψ x * (f (v n x) - deriv f (v n x)) * ∑ j : Fin 2, q n j x * g n j x ∂μ))
      atTop (𝓝 0)) :
    (∫ x, ∑ j : Fin 2, f (w x) * Q j x * d j x ∂μ) =
      ∫ x, ψ x * (f (w x) - deriv f (w x)) * ∑ j : Fin 2, Q j x * G j x ∂μ := by
  let u := fun t ↦ f t - deriv f t
  have hu : Continuous u := hf.continuous.sub (hf.continuous_deriv (by simp))
  have huc : HasCompactSupport u := hfc.sub hfc.deriv
  let l := fun n (j : Fin 2) x ↦ d j x * f (v n x) * q n j x
  let L := fun (j : Fin 2) x ↦ d j x * f (w x) * Q j x
  let t := fun n (j : Fin 2) x ↦ ψ x * u (v n x) * q n j x
  let T := fun (j : Fin 2) x ↦ ψ x * u (w x) * Q j x
  have hl (j : Fin 2) : (∀ n, MemLp (l n j) 3 μ) ∧ MemLp (L j) 3 μ ∧
      Tendsto (fun n ↦ eLpNorm (l n j - L j) 3 μ) atTop (𝓝 0) :=
    weighted_test_strong hv hw (fun n ↦ hq n j) (hQ j) hvlim (hqlim j) (hd j) (hdb j)
      (fun n ↦ hqb n j) (hQb j) hf.continuous hfc
  have hT (j : Fin 2) : (∀ n, MemLp (t n j) 3 μ) ∧ MemLp (T j) 3 μ ∧
      Tendsto (fun n ↦ eLpNorm (t n j - T j) 3 μ) atTop (𝓝 0) :=
    weighted_test_strong hv hw (fun n ↦ hq n j) (hQ j) hvlim (hqlim j) hψ hψb
      (fun n ↦ hqb n j) (hQb j) hu huc
  have hc : MemLp (fun _ : α ↦ (1:ℝ)) (3/2) μ := memLp_const _
  have hL (j : Fin 2) : Tendsto (fun n ↦ ∫ x, l n j x ∂μ) atTop (𝓝 (∫ x, L j x ∂μ)) := by
    simpa only [mul_one] using tendsto_integral_mul_of_strongLp_weak_function
      (C := (eLpNorm (fun _ : α ↦ (1:ℝ)) (3/2) μ).toReal) ENNReal.toReal_nonneg
      (hl j).1 (hl j).2.1 (fun _ ↦ hc) hc (hl j).2.2 (fun _ ↦ tendsto_const_nhds)
      (fun _ ↦ (ENNReal.ofReal_toReal hc.eLpNorm_ne_top).ge)
  have hR (j : Fin 2) := tendsto_integral_mul_of_strongLp_weak_function hC
    (hT j).1 (hT j).2.1 (fun n ↦ hg n j) (hG j) (hT j).2.2 (hweak j) (fun n ↦ hgb n j)
  have splitL (a : Fin 2 → α → ℝ) (b : α → ℝ)
      (hI : ∀ j, Integrable (fun x ↦ d j x * b x * a j x) μ) :
      (∫ x, ∑ j, b x * a j x * d j x ∂μ) = ∑ j, ∫ x, d j x * b x * a j x ∂μ := by
    have e (x : α) (j : Fin 2) : b x * a j x * d j x = d j x * b x * a j x := by ring
    simp_rw [e, integral_finsetSum _ (fun j _ ↦ hI j)]
  have splitR (a H : Fin 2 → α → ℝ) (b : α → ℝ)
      (hI : ∀ j, Integrable (fun x ↦ ψ x * b x * a j x * H j x) μ) :
      (∫ x, ψ x * b x * ∑ j, a j x * H j x ∂μ) =
        ∑ j, ∫ x, ψ x * b x * a j x * H j x ∂μ := by
    simp_rw [Finset.mul_sum, ← mul_assoc, integral_finsetSum _ (fun j _ ↦ hI j)]
  have h := (tendsto_finsetSum Finset.univ (fun j _ ↦ hL j)).sub
    (tendsto_finsetSum Finset.univ (fun j _ ↦ hR j))
  have hstage (n : ℕ) :
      (∫ x, ∑ j, f (v n x) * q n j x * d j x ∂μ) -
       (∫ x, ψ x * (f (v n x) - deriv f (v n x)) * ∑ j, q n j x * g n j x ∂μ) =
      (∑ j, ∫ x, l n j x ∂μ) - (∑ j, ∫ x, t n j x * g n j x ∂μ) := by
    rw [splitL _ _ (fun j ↦ ((hl j).1 n).integrable (by norm_num)),
      splitR _ _ _ (fun j ↦ ((hT j).1 n).integrable_mul (hg n j))]
  have heq := sub_eq_zero.mp (tendsto_nhds_unique h (ht.congr hstage))
  rw [splitL _ _ (fun j ↦ (hl j).2.1.integrable (by norm_num)),
    splitR _ _ _ (fun j ↦ (hT j).2.1.integrable_mul (hG j))]
  exact heq

end CriticalPoint
