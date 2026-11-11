module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-! Testing planar mollifications against a fixed function of conjugate exponent. -/

public section
open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Topology Convolution ENNReal

namespace CriticalPoint

theorem continuous_integral_translate_of_holder
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {f g : ℂ → ℝ}
    (hf : MemLp f p volume) (hg : MemLp g q volume) (hq : q ≠ ⊤) :
    Continuous (fun y : ℂ ↦ ∫ x : ℂ, f x * g (x + y)) := by
  let : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let τ : C(ℂ, C(ℂ, ℂ)) :=
    (ContinuousMap.mk (fun t : ℂ × ℂ ↦ t.2 + t.1) (continuous_snd.add continuous_fst)).curry
  have hτ (y : ℂ) : MeasurePreserving (τ y) volume volume :=
    measurePreserving_add_right volume y
  let T (y : ℂ) := Lp.compMeasurePreserving (τ y) (hτ y) (hg.toLp g)
  have hT : Continuous T := continuous_const.compMeasurePreservingLp τ.continuous hτ hq
  let L := (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume p q (hf.toLp f)
  apply (L.continuous.comp hT).congr
  intro y
  change (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume p q (hf.toLp f) (T y) = _
  rw [lpPairing_eq_integral]
  apply integral_congr_ae
  have hcomp := (hτ y).quasiMeasurePreserving.ae hg.coeFn_toLp
  filter_upwards [hf.coeFn_toLp, Lp.coeFn_compMeasurePreserving (hg.toLp g) (hτ y),
    hcomp] with x hx hy hz
  change (hf.toLp f) x * (T y) x = f x * g (x + y)
  change (T y) x = (hg.toLp g) (τ y x) at hy
  rw [hx, hy, hz]
  rfl

private theorem integrable_holder_convolution_integrand
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {f g κ : ℂ → ℝ}
    (hf : MemLp f p volume) (hg : MemLp g q volume) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hκ : Integrable κ volume) :
    Integrable (fun z : ℂ × ℂ ↦ f z.1 * (κ z.2 * g (z.1 - z.2)))
      (volume.prod volume) := by
  have hconj := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hf' := (hf.integrable_norm_rpow (ENNReal.HolderConjugate.ne_zero p q) hp).div_const p.toReal
  have hg' := (hg.integrable_norm_rpow (ENNReal.HolderConjugate.ne_zero q p) hq).div_const q.toReal
  have hi₁ := hf'.mul_prod hκ.norm
  have hi₂ := hκ.norm.convolution_integrand (lsmul ℝ ℝ) hg'
  apply (hi₁.add hi₂).mono' _ ?_
  · exact hf.aestronglyMeasurable.comp_fst.mul (hκ.aestronglyMeasurable.comp_snd.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)))
  · filter_upwards with z
    change ‖f z.1 * (κ z.2 * g (z.1 - z.2))‖ ≤
      ‖f z.1‖^p.toReal / p.toReal * ‖κ z.2‖ + ‖κ z.2‖ * (‖g (z.1 - z.2)‖^q.toReal / q.toReal)
    simp only [norm_mul]
    calc
      _ = ‖κ z.2‖ * (‖f z.1‖ * ‖g (z.1-z.2)‖) := by ring
      _ ≤ _ := by
        simpa only [mul_add, mul_comm (‖f z.1‖^p.toReal / p.toReal)] using
          mul_le_mul_of_nonneg_left (Real.young_inequality_of_nonneg
            (norm_nonneg (f z.1)) (norm_nonneg (g (z.1 - z.2))) hconj) (norm_nonneg (κ z.2))

/-- Pairing with a convolution averages the translated pairings with the same kernel. -/
theorem integral_pairing_convolution_of_holder
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {f g κ : ℂ → ℝ}
    (hf : MemLp f p volume) (hg : MemLp g q volume) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hκ : Integrable κ volume) :
    (∫ x, f x * (g ⋆[lsmul ℝ ℝ, volume] κ) x) =
      (κ ⋆[lsmul ℝ ℝ, volume] (fun h : ℂ ↦ ∫ x, f x * g (x + h))) 0 := by
  have hi := integrable_holder_convolution_integrand hf hg hp hq hκ
  have hcomm : g ⋆[lsmul ℝ ℝ, volume] κ = κ ⋆[lsmul ℝ ℝ, volume] g :=
    convolution_symm (lsmul ℝ ℝ) (by ext; simp)
  rw [hcomm]
  calc
    _ = ∫ x : ℂ, ∫ y : ℂ, f x * (κ y * g (x - y)) := by
      simp only [convolution_lsmul, smul_eq_mul, integral_const_mul]
    _ = ∫ y : ℂ, ∫ x : ℂ, f x * (κ y * g (x - y)) := integral_integral_swap hi
    _ = _ := by
      simp only [convolution_lsmul, smul_eq_mul, zero_sub]
      apply integral_congr_ae
      filter_upwards with y
      simp_rw [show ∀ x : ℂ, f x * (κ y * g (x - y)) = κ y * (f x * g (x + -y)) by
        intro x; simp only [sub_eq_add_neg]; ring]
      rw [integral_const_mul]

/-- A shrinking normalized bump preserves pairings in the limit for any finite
conjugate exponents. The convolution acts on the second member of the pair. -/
theorem tendsto_pairing_mollifier_of_holder
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {f g : ℂ → ℝ}
    (hf : MemLp f p volume) (hg : MemLp g q volume) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (φ : ℕ → ContDiffBump (0 : ℂ)) (hr : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f x * (g ⋆[lsmul ℝ ℝ, volume] (φ n).normed volume) x)
      atTop (𝓝 (∫ x, f x * g x)) := by
  let C := fun y : ℂ ↦ ∫ x : ℂ, f x * g (x + y)
  have hlim := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hr
    (continuous_integral_translate_of_holder hf hg hq) (0 : ℂ)
  have hlim' : Tendsto (fun n ↦ ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] C) 0)
      atTop (𝓝 (∫ x, f x * g x)) := by simpa only [C, add_zero] using hlim
  apply hlim'.congr
  intro n
  exact (integral_pairing_convolution_of_holder hf hg hp hq (φ n).integrable_normed).symm

private instance : ENNReal.HolderConjugate (3 : ℝ≥0∞) (3/2) := by
  rw [ENNReal.holderConjugate_iff,
    ENNReal.inv_div (by norm_num) (by norm_num), ← one_div, ← ENNReal.add_div]
  norm_num [ENNReal.div_self]

theorem tendsto_pairing_mollifier_three {f g : ℂ → ℝ}
    (hf : MemLp f (3/2) volume) (hg : MemLp g 3 volume)
    (φ : ℕ → ContDiffBump (0 : ℂ)) (hr : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f x * (g ⋆[lsmul ℝ ℝ, volume] (φ n).normed volume) x)
      atTop (𝓝 (∫ x, f x * g x)) :=
  tendsto_pairing_mollifier_of_holder hf hg (by finiteness) (by norm_num) φ hr

theorem tendsto_pairing_mollifier_threeHalves {f g : ℂ → ℝ}
    (hf : MemLp f 3 volume) (hg : MemLp g (3/2) volume)
    (φ : ℕ → ContDiffBump (0 : ℂ)) (hr : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f x * (g ⋆[lsmul ℝ ℝ, volume] (φ n).normed volume) x)
      atTop (𝓝 (∫ x, f x * g x)) :=
  tendsto_pairing_mollifier_of_holder hf hg (by norm_num) (by finiteness) φ hr

end CriticalPoint
