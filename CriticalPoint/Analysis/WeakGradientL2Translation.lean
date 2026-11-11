module

public import CriticalPoint.Analysis.CompactH1TestDensity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp L2 translations from genuine compact weak gradients

On the actual Lebesgue space of a finite-dimensional real inner product space,
a compactly supported L2 scalar function with genuine L2 weak gradient satisfies
the sharp translation bound with constant one. The weak gradient is specified by
native compact scalar tests in every constant direction. No classical derivative,
Sobolev approximation, or translation estimate is assumed.

For genuine C1 data, the fundamental theorem of calculus on each unit segment
and interval Cauchy–Schwarz give a pointwise squared-norm estimate. Fubini and
translation invariance give its global sharp L2 bound. Actual compact H1 test
density then supplies simultaneous L2 approximations to the original scalar and
weak gradient. A triangle estimate and the actual L2 convergence transfer the
sharp bound to the original data.

This is the standard weak Sobolev translation estimate used to bound the source
pairing in interior elliptic finite-difference tests, a prerequisite to geometric
elliptic regularity behind Gu–Yau, `critical-points.pdf`, Theorem 1.2. The L1
counterpart is proved in `WeakGradientTranslation`; the present proof uses genuine
L2 density and preserves the exact L2 constant.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CriticalPoint

private theorem integral_sq_le_on_unit_interval {a : ℝ → ℝ} (ha : Continuous a)
    (hna : ∀ t, 0 ≤ a t) :
    (∫ t in Ioc (0 : ℝ) 1, a t) ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1, a t ^ 2 := by
  have hmem : MemLp a 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
      ha.continuousOn |>.exists_ge 0
    apply MemLp.of_bound ha.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    simpa only [Real.norm_of_nonneg (hna x)] using hC.2 _ (Set.mem_image_of_mem a hx')
  have hc : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (f := a) (g := fun _ ↦ (1 : ℝ))
    Real.HolderConjugate.two_two (ae_of_all _ hna) (by filter_upwards [] with x; norm_num)
    (by simpa using hmem) (by simpa using hc)
  simp only [mul_one, Real.rpow_two, one_pow, integral_const, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul] at h
  norm_num only [ENNReal.toReal_ofReal, Real.one_rpow, mul_one] at h
  have hnonneg : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, a t := integral_nonneg hna
  have hsq : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, a t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hsqrt : (∫ t in Ioc (0 : ℝ) 1, a t ^ 2) ^ (1 / 2 : ℝ) =
      Real.sqrt (∫ t in Ioc (0 : ℝ) 1, a t ^ 2) := (Real.sqrt_eq_rpow _).symm
  rw [hsqrt] at h
  nlinarith [Real.sq_sqrt hsq, Real.sqrt_nonneg (∫ t in Ioc (0 : ℝ) 1, a t ^ 2)]

private theorem smooth_segment_sq_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E → ℝ}
    (hw : ContDiff ℝ 1 w) (x h : E) :
    ‖w (x + h) - w x‖ ^ 2 ≤
      ‖h‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • h)‖ ^ 2 := by
  have hd := hw.continuous_fderiv (by simp)
  have hp : Continuous (fun t : ℝ ↦ x + t • h) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hi : Continuous (fun t : ℝ ↦ fderiv ℝ w (x + t • h) h) :=
    (hd.comp hp).clm_apply continuous_const
  have hpath (t : ℝ) : HasDerivAt (fun s : ℝ ↦ w (x + s • h))
      (fderiv ℝ w (x + t • h) h) t := by
    simpa only [one_smul, zero_add, Function.comp_def, Pi.add_apply, id_eq] using
      (hw.differentiable (by simp) (x + t • h)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const h))
  have hFTC : (∫ t in (0 : ℝ)..1, fderiv ℝ w (x + t • h) h) =
      w (x + h) - w x := by
    simpa only [one_smul, zero_smul, add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hpath t) (hi.intervalIntegrable 0 1)
  have hnorm : ‖w (x + h) - w x‖ ≤
      ‖h‖ * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • h)‖ := by
    calc
      _ = ‖∫ t in Ioc (0 : ℝ) 1, fderiv ℝ w (x + t • h) h‖ := by
        rw [← intervalIntegral.integral_of_le zero_le_one, hFTC]
      _ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • h) h‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖h‖ * ‖fderiv ℝ w (x + t • h)‖ := by
        apply integral_mono (hi.norm.intervalIntegrable 0 1).1
          (((hd.comp hp).norm.const_mul ‖h‖).intervalIntegrable 0 1).1
        intro t
        simpa only [mul_comm, Function.comp_apply] using (fderiv ℝ w (x + t • h)).le_opNorm h
      _ = _ := integral_const_mul _ _
  have hmean := integral_sq_le_on_unit_interval (hd.comp hp).norm (fun _ ↦ norm_nonneg _)
  calc
    _ ≤ (‖h‖ * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • h)‖) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = ‖h‖ ^ 2 * (∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • h)‖) ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmean (sq_nonneg ‖h‖)

private theorem smooth_L2_translation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {w : E → ℝ}
    (hw : ContDiff ℝ 1 w) (hw2 : MemLp w 2 volume)
    (hdw2 : MemLp (fderiv ℝ w) 2 volume) (h : E) :
    (∫ x : E, ‖w (x + h) - w x‖ ^ 2) ≤
      ‖h‖ ^ 2 * ∫ x : E, ‖fderiv ℝ w x‖ ^ 2 := by
  have hd := hw.continuous_fderiv (by simp)
  have hc : Continuous (fun p : ℝ × E ↦ ‖fderiv ℝ w (p.2 + p.1 • h)‖ ^ 2) :=
    (hd.norm.comp (continuous_snd.add (continuous_fst.smul continuous_const))).pow 2
  have hp : Integrable (fun p : ℝ × E ↦ ‖fderiv ℝ w (p.2 + p.1 • h)‖ ^ 2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun t ↦ hdw2.integrable_norm_pow (by norm_num) |>.comp_add_right (t • h)
    · have hshift (t : ℝ) : (∫ x : E, ‖fderiv ℝ w (x + t • h)‖ ^ 2) =
          ∫ x : E, ‖fderiv ℝ w x‖ ^ 2 :=
        integral_add_right_eq_self (μ := (volume : Measure E))
          (fun x : E ↦ ‖fderiv ℝ w x‖ ^ 2) (t • h)
      simpa only [Real.norm_of_nonneg (sq_nonneg _), hshift, IntegrableOn] using
        ((continuous_const : Continuous (fun _ : ℝ ↦ ∫ x : E, ‖fderiv ℝ w x‖ ^ 2)).intervalIntegrable
          (μ := volume) 0 1).1
  have hshiftw : MemLp (fun x : E ↦ w (x + h)) 2 volume := by
    exact hw2.comp_measurePreserving (measurePreserving_add_right volume h)
  have herr : Integrable (fun x : E ↦ ‖w (x + h) - w x‖ ^ 2) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Pi.sub_apply] using
      (hshiftw.sub hw2).integrable_norm_pow (by norm_num)
  calc
    _ ≤ ∫ x : E, ‖h‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • h)‖ ^ 2 := by
      apply integral_mono herr (hp.integral_prod_right.const_mul (‖h‖ ^ 2))
      exact fun x ↦ smooth_segment_sq_bound hw x h
    _ = ‖h‖ ^ 2 * ∫ x : E, ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • h)‖ ^ 2 :=
      integral_const_mul _ _
    _ = ‖h‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ∫ x : E, ‖fderiv ℝ w (x + t • h)‖ ^ 2 := by
      rw [← integral_integral_swap hp]
    _ = _ := by
      simp_rw [integral_add_right_eq_self (fun x : E ↦ ‖fderiv ℝ w x‖ ^ 2)]
      norm_num

private theorem smooth_L2_translation_eLpNorm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {w : E → ℝ}
    (hw : ContDiff ℝ 1 w) (hw2 : MemLp w 2 volume)
    (hdw2 : MemLp (fderiv ℝ w) 2 volume) (h : E) :
    eLpNorm (fun x ↦ w (x + h) - w x) 2 volume ≤
      ENNReal.ofReal ‖h‖ * eLpNorm (fderiv ℝ w) 2 volume := by
  have ht := hw2.comp_measurePreserving (measurePreserving_add_right volume h)
  have herr : MemLp (fun x ↦ w (x + h) - w x) 2 volume := by
    simpa only [Function.comp_def, Pi.sub_def] using ht.sub hw2
  rw [herr.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    hdw2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← ENNReal.ofReal_mul (norm_nonneg h)]
  apply ENNReal.ofReal_le_ofReal
  have hb := smooth_L2_translation hw hw2 hdw2 h
  calc
    _ ≤ (‖h‖ ^ 2 * ∫ x : E, ‖fderiv ℝ w x‖ ^ 2) ^ (2 : ℝ)⁻¹ :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hb (by positivity)
    _ = ‖h‖ * (∫ x : E, ‖fderiv ℝ w x‖ ^ 2) ^ (2 : ℝ)⁻¹ := by
      rw [← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow]

private theorem compact_test_translation_eLpNorm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤) (h : E) :
    eLpNorm (fun x ↦ ψ (x + h) - ψ x) 2 volume ≤
      ENNReal.ofReal ‖h‖ * eLpNorm
        (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))
        2 volume := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (ψ : E → ℝ)) :=
    ψ.contDiff.fderiv_right (by simp)
  have hd2 : MemLp (fderiv ℝ (ψ : E → ℝ)) 2 volume :=
    hd.continuous.memLp_of_hasCompactSupport (ψ.hasCompactSupport.fderiv ℝ)
  have hg := (InnerProductSpace.toDual ℝ E).symm.continuous.comp hd.continuous
  have heq : eLpNorm (fderiv ℝ (ψ : E → ℝ)) 2 volume =
      eLpNorm (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))
        2 volume := by
    apply eLpNorm_congr_norm_ae hd.continuous.aestronglyMeasurable hg.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x ↦ ((InnerProductSpace.toDual ℝ E).symm.norm_map _).symm
  rw [← heq]
  exact smooth_L2_translation_eLpNorm (ψ.contDiff.of_le (by simp))
    (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport) hd2 h

private theorem translation_compare
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {w z : E → ℝ}
    (hw : MemLp w 2 volume) (hz : MemLp z 2 volume) (h : E) :
    eLpNorm (fun x ↦ w (x + h) - w x) 2 volume ≤
      eLpNorm (fun x ↦ z (x + h) - z x) 2 volume + 2 * eLpNorm (z - w) 2 volume := by
  have heq : (fun x ↦ w (x + h) - w x) =
      (fun x ↦ z (x + h) - z x) +
        ((fun x ↦ (w - z) (x + h)) - (w - z)) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [heq]
  apply (eLpNorm_add_le (by norm_num)).trans
  have ht : eLpNorm (fun x ↦ (w - z) (x + h)) 2 volume = eLpNorm (w - z) 2 volume :=
    eLpNorm_comp_measurePreserving (hw.sub hz).aestronglyMeasurable
      (measurePreserving_add_right volume h)
  have hb := eLpNorm_sub_le (p := (2 : ℝ≥0∞)) (μ := volume)
    (f := fun x ↦ (w - z) (x + h)) (g := w - z) (by norm_num)
  rw [ht] at hb
  have he : eLpNorm (w - z) 2 volume = eLpNorm (z - w) 2 volume := eLpNorm_sub_comm w z 2 volume
  rw [he] at hb
  simpa only [two_mul] using add_le_add le_rfl hb

/-- The sharp L2 translation estimate from actual compact weak-gradient data. -/
theorem eLpNorm_translate_sub_le_of_compact_weak_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} {w : E → ℝ} {G : E → E}
    (hK : IsCompact K) (hw : MemLp w 2 volume) (hG : MemLp G 2 volume)
    (hws : ∀ᵐ x ∂volume, x ∉ K → w x = 0)
    (hGs : ∀ᵐ x ∂volume, x ∉ K → G x = 0)
    (hgrad : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x, w x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x, inner ℝ (G x) v * ψ x)) (h : E) :
    eLpNorm (fun x ↦ w (x + h) - w x) 2 volume ≤
      ENNReal.ofReal ‖h‖ * eLpNorm G 2 volume := by
  obtain ⟨ψ, hwlim, hGlim⟩ := exists_testFunction_L2_approx_of_compact_weak_gradient
    (Ω := ⊤) hK (by simp) hw hG hws hGs hgrad
  let P : ℕ → E → E := fun n x ↦
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ n : E → ℝ) x)
  have hb (n : ℕ) : eLpNorm (fun x ↦ w (x + h) - w x) 2 volume ≤
      ENNReal.ofReal ‖h‖ * (eLpNorm G 2 volume + eLpNorm (P n - G) 2 volume) +
        2 * eLpNorm ((ψ n : E → ℝ) - w) 2 volume := by
    apply (translation_compare hw
      ((ψ n).continuous.memLp_of_hasCompactSupport (ψ n).hasCompactSupport) h).trans
    apply add_le_add ((compact_test_translation_eLpNorm (ψ n) h).trans ?_) le_rfl
    apply mul_le_mul_right
    change eLpNorm (P n) 2 volume ≤ _
    have heq : P n = G + (P n - G) := by abel
    conv_lhs => rw [heq]
    exact eLpNorm_add_le (by norm_num)
  have hGlim' : Filter.Tendsto (fun n ↦ eLpNorm (P n - G) 2 volume) Filter.atTop (𝓝 0) := hGlim
  have he1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖h‖)
    ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ eLpNorm G 2 volume)
      Filter.atTop (𝓝 (eLpNorm G 2 volume))).add hGlim') (Or.inr ENNReal.ofReal_ne_top)
  have he2 := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) hwlim (Or.inr (by norm_num))
  have he := he1.add he2
  simp only [add_zero, mul_zero] at he
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds he hb

end CriticalPoint
