module

public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Actual weak subsequences in scalar L3/2

For a separable measure, every uniformly norm-bounded sequence of real L3/2
functions has a strict subsequence and an actual L3/2 limit whose integrals
against every real L3 test converge. The measure need not be finite, and no
common support, supplied weak limit, or reflexivity certificate is assumed.

The key representation step is proved here rather than assumed: every continuous
real linear functional on L3 is integration against an actual L3/2 function.
The scalar cubic Clarkson inequality passes to L3 by integration. Applied to
`F(f) = ‖f‖³ - L(f)`, it bounds the cubed distance between two points by their
energy excess above the midpoint. Thus a sequence approaching the infimum is
Cauchy; completeness and continuity produce a minimizer. Differentiating the
actual cubic integral along every L3 direction is justified by the integrable
bound `3 (|f| + |ψ|)³`. Vanishing of this derivative identifies the functional
with integration against `3 |f| f`, which lies in L3/2 by Hölder.

Finally, the actual Hölder pairings of the bounded input sequence lie in a
bounded closed ball of the weak dual of separable L3. Sequential Banach–Alaoglu
extracts a strict subsequence. The preceding representation supplies its actual
L3/2 limit, and continuous evaluation gives convergence of all required test
integrals. Private exponent certificates install the ordinary Lp norm topology
and the exact Hölder conjugate pair throughout.

Source role: weak extraction of the coordinate gradients bounded in L3/2 in
Gu–Yau, Proposition 4.5 (`critical-points.pdf`, pp. 14–15). This reusable
functional-analytic result supplies genuine representatives for the geometric
weak-gradient transfer; the manifold localization and integration-by-parts
argument remain in their respective modules.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace CriticalPoint

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private instance lpWeakSubsequence_three_ge_one : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
private instance lpWeakSubsequence_three_ne_top : Fact ((3 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
private instance lpWeakSubsequence_threeHalves_ge_one : Fact ((1 : ℝ≥0∞) ≤ 3 / 2) := ⟨by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num⟩
private instance lpWeakSubsequence_three_three_threeHalves : ENNReal.HolderTriple 3 3 (3 / 2) := by
  apply ENNReal.HolderTriple.of_toReal
  norm_num [ENNReal.toReal_div, Real.holderTriple_iff]
private instance lpWeakSubsequence_threeHalves_three_conjugate : ENNReal.HolderConjugate (3 / 2) 3 := by
  rw [ENNReal.holderConjugate_iff,
    ENNReal.inv_div (by norm_num) (by norm_num), ← one_div, ← ENNReal.add_div]
  norm_num [ENNReal.div_self]

private lemma scalar_clarkson_cubic (x y : ℝ) :
    |x + y| ^ 3 + |x - y| ^ 3 ≤ 4 * (|x| ^ 3 + |y| ^ 3) := by
  have h₁ := mul_nonneg (show 0 ≤ |x| + 2 * |y| by positivity) (sq_nonneg (x - y))
  have h₂ := mul_nonneg (show 0 ≤ |x| + 2 * |y| by positivity) (sq_nonneg (x + y))
  have h₃ := mul_nonneg (show 0 ≤ |y| + 2 * |x| by positivity) (sq_nonneg (x - y))
  have h₄ := mul_nonneg (show 0 ≤ |y| + 2 * |x| by positivity) (sq_nonneg (x + y))
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  all_goals
    rcases le_total 0 (x + y) with hplus | hplus <;>
      rcases le_total 0 (x - y) with hminus | hminus
    all_goals
      simp only [abs_of_nonneg, abs_of_nonpos, *] at *
      nlinarith

private lemma integrable_cube (f : Lp ℝ 3 μ) : Integrable (fun a ↦ |f a| ^ 3) μ := by
  simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
    (Lp.memLp f).integrable_norm_rpow (by norm_num) (by simp)

private lemma integral_cube (f : Lp ℝ 3 μ) :
    ∫ a, |f a| ^ 3 ∂μ = ‖f‖ ^ 3 := by
  have hi : 0 ≤ ∫ a, |f a| ^ 3 ∂μ := integral_nonneg (fun _ ↦ by positivity)
  have hnorm : ‖f‖ = (∫ a, |f a| ^ 3 ∂μ) ^ ((3 : ℝ)⁻¹) := by
    rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) (Lp.memLp f)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _)]
  rw [hnorm, ← Real.rpow_ofNat, Real.rpow_inv_rpow hi (by norm_num)]

private lemma lp_clarkson_cubic (f g : Lp ℝ 3 μ) :
    ‖f + g‖ ^ 3 + ‖f - g‖ ^ 3 ≤ 4 * (‖f‖ ^ 3 + ‖g‖ ^ 3) := by
  have hplus : Integrable (fun a ↦ |f a + g a| ^ 3) μ := by
    apply (integrable_cube (f + g)).congr
    filter_upwards [Lp.coeFn_add f g] with a ha
    simpa only [Pi.add_apply, Pi.sub_apply] using congrArg (fun r : ℝ ↦ |r| ^ 3) ha
  have hminus : Integrable (fun a ↦ |f a - g a| ^ 3) μ := by
    apply (integrable_cube (f - g)).congr
    filter_upwards [Lp.coeFn_sub f g] with a ha
    simpa only [Pi.add_apply, Pi.sub_apply] using congrArg (fun r : ℝ ↦ |r| ^ 3) ha
  have hI := integral_mono (hplus.add hminus)
    (((integrable_cube f).add (integrable_cube g)).const_mul 4)
    (fun a ↦ scalar_clarkson_cubic (f a) (g a))
  change (∫ a, |f a + g a| ^ 3 + |f a - g a| ^ 3 ∂μ) ≤
    ∫ a, 4 * (|f a| ^ 3 + |g a| ^ 3) ∂μ at hI
  rw [integral_add hplus hminus, integral_const_mul,
    integral_add (integrable_cube f) (integrable_cube g), integral_cube, integral_cube] at hI
  have hIp : (∫ a, |f a + g a| ^ 3 ∂μ) = ‖f + g‖ ^ 3 := by
    rw [← integral_cube]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with a ha
    simpa only [Pi.add_apply] using congrArg (fun r : ℝ ↦ |r| ^ 3) ha.symm
  have hIm : (∫ a, |f a - g a| ^ 3 ∂μ) = ‖f - g‖ ^ 3 := by
    rw [← integral_cube]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub f g] with a ha
    simpa only [Pi.sub_apply] using congrArg (fun r : ℝ ↦ |r| ^ 3) ha.symm
  rwa [hIp, hIm] at hI

private lemma cubic_energy_bddBelow (L : StrongDual ℝ (Lp ℝ 3 μ)) :
    BddBelow (range (fun f : Lp ℝ 3 μ ↦ ‖f‖ ^ 3 - L f)) := by
  refine ⟨-(‖L‖ + 1) ^ 2, ?_⟩
  rintro _ ⟨f, rfl⟩
  have hL : L f ≤ ‖L‖ * ‖f‖ := (le_abs_self _).trans (L.le_opNorm f)
  have hr := norm_nonneg f
  have hA := norm_nonneg L
  by_cases h : ‖f‖ ≤ ‖L‖ + 1
  · have hmul := mul_le_mul_of_nonneg_left h hA
    have hp : 0 ≤ ‖f‖ ^ 3 := by positivity
    nlinarith
  · have hsq : ‖L‖ ≤ ‖f‖ ^ 2 := by nlinarith [sq_nonneg ‖f‖, sq_nonneg ‖L‖]
    have hprod := mul_nonneg hr (sub_nonneg.mpr hsq)
    nlinarith [sq_nonneg (‖L‖ + 1)]

private lemma cubic_energy_midpoint (L : StrongDual ℝ (Lp ℝ 3 μ)) (f g : Lp ℝ 3 μ) :
    ‖f - g‖ ^ 3 ≤ 4 * ((‖f‖ ^ 3 - L f) + (‖g‖ ^ 3 - L g) -
      2 * (‖(1 / 2 : ℝ) • (f + g)‖ ^ 3 - L ((1 / 2 : ℝ) • (f + g)))) := by
  have h := lp_clarkson_cubic f g
  rw [map_smul, map_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    smul_eq_mul]
  nlinarith

private lemma exists_cubic_energy_min (L : StrongDual ℝ (Lp ℝ 3 μ)) :
    ∃ f : Lp ℝ 3 μ, ∀ g : Lp ℝ 3 μ, ‖f‖ ^ 3 - L f ≤ ‖g‖ ^ 3 - L g := by
  let F : Lp ℝ 3 μ → ℝ := fun f ↦ ‖f‖ ^ 3 - L f
  let m : ℝ := sInf (range F)
  have hb : BddBelow (range F) := cubic_energy_bddBelow L
  have hmin (f : Lp ℝ 3 μ) : m ≤ F f := csInf_le hb (mem_range_self f)
  obtain ⟨a, _ha, hat, har⟩ := exists_seq_tendsto_sInf (range_nonempty F) hb
  choose f hf using har
  have ht : Tendsto (fun n ↦ F (f n)) atTop (𝓝 m) := by simpa only [hf] using hat
  have hc : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have he : 0 < ε ^ 3 / 16 := by positivity
    have hev : ∀ᶠ n in atTop, F (f n) < m + ε ^ 3 / 16 :=
      ht.eventually (eventually_lt_nhds (by linarith : m < m + ε ^ 3 / 16))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hgap := cubic_energy_midpoint L (f j) (f k)
    have hmid := hmin ((1 / 2 : ℝ) • (f j + f k))
    have hj' := hN j hj
    have hk' := hN k hk
    change _ ≤ 4 * (F (f j) + F (f k) - 2 * F _) at hgap
    have hcube : ‖f j - f k‖ ^ 3 < ε ^ 3 := by nlinarith
    rw [dist_eq_norm]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by norm_num : (3 : ℕ) ≠ 0)).mp hcube
  obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete hc
  have hF : Continuous F := (continuous_norm.pow 3).sub L.continuous
  have hEq : F f₀ = m := tendsto_nhds_unique (hF.continuousAt.tendsto.comp hf₀) ht
  exact ⟨f₀, fun g ↦ hEq.trans_le (hmin g)⟩

private lemma hasDerivAt_cubic_line (f g : Lp ℝ 3 μ) :
    HasDerivAt (fun t : ℝ ↦ ‖f + t • g‖ ^ 3)
      (3 * ∫ a, |f a| * f a * g a ∂μ) 0 := by
  let s : α → ℝ := fun a ↦ |f a| + |g a|
  have hsLp : MemLp s 3 μ := (Lp.memLp f).norm.add (Lp.memLp g).norm
  have hs : Integrable (fun a ↦ s a ^ 3) μ := by
    have h := hsLp.integrable_norm_rpow (by norm_num) (by simp)
    have habs (a : α) : |s a| = s a := abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, habs] using h
  have hdiff (a : α) (t : ℝ) :
      HasDerivAt (fun t : ℝ ↦ |f a + t * g a| ^ 3)
        (3 * |f a + t * g a| * (f a + t * g a) * g a) t := by
    convert (hasDerivAt_abs_rpow (f a + t * g a) (p := 3) (by norm_num)).comp t
      (((hasDerivAt_id t).mul_const (g a)).const_add (f a)) using 1 <;>
      norm_num [Real.rpow_ofNat, Function.comp_def]
  have hbound : ∀ᵐ a ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖3 * |f a + t * g a| * (f a + t * g a) * g a‖ ≤ 3 * s a ^ 3 := by
    filter_upwards [] with a
    intro t ht
    have ht' : |t| ≤ 1 := (show |t| < 1 by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht).le
    have hA : |f a + t * g a| ≤ s a := by
      calc
        _ ≤ |f a| + |t * g a| := abs_add_le _ _
        _ ≤ s a := by
          simp only [s, abs_mul]
          have hmul := mul_le_mul_of_nonneg_right ht' (abs_nonneg (g a))
          linarith
    calc
      ‖3 * |f a + t * g a| * (f a + t * g a) * g a‖ =
          3 * |f a + t * g a| ^ 2 * |g a| := by
        simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        ring
      _ ≤ 3 * s a ^ 2 * s a := by
        gcongr
        exact le_add_of_nonneg_left (abs_nonneg (f a))
      _ = 3 * s a ^ 3 := by ring
  have hfm : ∀ᶠ t : ℝ in 𝓝 0,
      AEStronglyMeasurable (fun a ↦ |f a + t * g a| ^ 3) μ := by
    exact .of_forall (fun t ↦ ((Lp.aestronglyMeasurable f).add
      ((Lp.aestronglyMeasurable g).const_mul t)).norm.pow 3)
  have h0i : Integrable (fun a ↦ |f a + (0 : ℝ) * g a| ^ 3) μ := by
    simpa only [zero_mul, add_zero] using integrable_cube f
  have h0m : AEStronglyMeasurable
      (fun a ↦ 3 * |f a + (0 : ℝ) * g a| * (f a + 0 * g a) * g a) μ := by
    have h : AEStronglyMeasurable (fun a ↦ 3 * ‖f a‖ * f a * g a) μ :=
      (((Lp.aestronglyMeasurable f).norm.const_mul 3).mul
        (Lp.aestronglyMeasurable f)).mul (Lp.aestronglyMeasurable g)
    simpa only [zero_mul, add_zero, Real.norm_eq_abs] using h
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 (by norm_num)) hfm h0i h0m hbound (hs.const_mul 3)
    (Filter.Eventually.of_forall fun a t _ ↦ hdiff a t)).2
  have hfun (t : ℝ) : ‖f + t • g‖ ^ 3 = ∫ a, |f a + t * g a| ^ 3 ∂μ := by
    rw [← integral_cube]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f (t • g), Lp.coeFn_smul t g] with a ha hb
    simp only [ha, Pi.add_apply, hb, Pi.smul_apply, smul_eq_mul]
  convert hD using 1
  · exact funext hfun
  · simp only [zero_mul, add_zero]
    rw [← integral_const_mul]
    congr 1
    funext a
    ring

private lemma exists_cubic_dual_representation (L : StrongDual ℝ (Lp ℝ 3 μ)) :
    ∃ G : α → ℝ, MemLp G (3 / 2) μ ∧
      ∀ ψ : Lp ℝ 3 μ, L ψ = ∫ a, G a * ψ a ∂μ := by
  obtain ⟨f, hf⟩ := exists_cubic_energy_min L
  let G : α → ℝ := fun a ↦ 3 * |f a| * f a
  have hprod : MemLp (fun a ↦ ‖f a‖ * f a) (3 / 2) μ :=
    (Lp.memLp f).norm.mul (Lp.memLp f)
  have hG : MemLp G (3 / 2) μ := by
    have h : MemLp (fun a ↦ 3 * (‖f a‖ * f a)) (3 / 2) μ := hprod.const_mul 3
    apply MemLp.ae_eq (hf_Lp := h)
    filter_upwards [] with a
    simp only [G, Real.norm_eq_abs]
    ring
  refine ⟨G, hG, fun ψ ↦ ?_⟩
  have hfun : HasDerivAt (fun t : ℝ ↦ L (f + t • ψ)) (L ψ) 0 := by
    have heq : (fun t : ℝ ↦ L (f + t • ψ)) = (fun t ↦ L f + t * L ψ) := by
      funext t
      simp only [map_add, map_smul, smul_eq_mul]
    rw [heq]
    convert ((hasDerivAt_id (0 : ℝ)).mul_const (L ψ)).const_add (L f) using 1 <;> simp
  have hmin : IsLocalMin (fun t : ℝ ↦ ‖f + t • ψ‖ ^ 3 - L (f + t • ψ)) 0 := by
    apply IsMinOn.isLocalMin (s := univ) _ (by simp)
    intro t _
    simpa only [zero_smul, add_zero, Set.mem_ofPred_eq] using hf (f + t • ψ)
  have heq := hmin.hasDerivAt_eq_zero ((hasDerivAt_cubic_line f ψ).sub hfun)
  have hI : 3 * (∫ a, |f a| * f a * ψ a ∂μ) = ∫ a, G a * ψ a ∂μ := by
    rw [← integral_const_mul]
    congr 1
    funext a
    dsimp [G]
    ring
  linarith

/-- Every uniformly bounded sequence in real L3/2 for a separable measure has a
strict subsequence converging against every actual real L3 test to an actual
L3/2 function. No finite-measure or supplied dual-representation hypothesis is needed. -/
theorem exists_weakLp_threeHalves_subsequence [MeasureTheory.IsSeparable μ]
    (G : ℕ → Lp ℝ (3 / 2) μ) {C : ℝ} (hbound : ∀ n, ‖G n‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Glim : Lp ℝ (3 / 2) μ,
      ∀ ψ : Lp ℝ 3 μ,
        Tendsto (fun n ↦ ∫ a, ψ a * G (φ n) a ∂μ) atTop
          (𝓝 (∫ a, ψ a * Glim a ∂μ)) := by
  let B : Lp ℝ (3 / 2) μ →L[ℝ] StrongDual ℝ (Lp ℝ 3 μ) :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (3 / 2) 3
  let D : ℕ → WeakDual ℝ (Lp ℝ 3 μ) := fun n ↦ StrongDual.toWeakDual (B (G n))
  have hD (n : ℕ) : D n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 3 μ)) (‖B‖ * C) := by
    change dist (B (G n)) 0 ≤ ‖B‖ * C
    rw [dist_zero_right]
    exact (B.le_opNorm (G n)).trans (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg B))
  obtain ⟨L, _hL, φ, hφ, hφlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 3 μ)
      (0 : StrongDual ℝ (Lp ℝ 3 μ)) (‖B‖ * C)).subseq_of_frequently_in
      (Filter.Eventually.frequently (Filter.Eventually.of_forall hD))
  obtain ⟨w, hw, hwL⟩ := exists_cubic_dual_representation (WeakDual.toStrongDual L)
  refine ⟨φ, hφ, hw.toLp w, fun ψ ↦ ?_⟩
  have hpair (n : ℕ) : D n ψ = ∫ a, ψ a * G n a ∂μ := by
    change B (G n) ψ = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun a ↦ mul_comm _ _
  have hrepr : L ψ = ∫ a, ψ a * hw.toLp w a ∂μ := by
    rw [← WeakDual.toStrongDual_apply, hwL]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp] with a ha
    rw [ha, mul_comm]
  have he := (WeakDual.eval_continuous ψ).continuousAt.tendsto.comp hφlim
  simpa only [Function.comp_def, hpair, hrepr] using he

end CriticalPoint
