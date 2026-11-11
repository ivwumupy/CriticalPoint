module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted norm absorption for every exponent below two

This finite-measure estimate supplies the analytic absorption step in Gu–Yau,
`critical-points.pdf`, p. 5, Proposition 2.4, for every `1 ≤ p < 2`, including
`p = 1`. Its inputs are the actual finite Lp norms, a Sobolev bound with exponent
`p* = 2*p/(2-p)`, and the weighted L2 bound at `R = 4*pi*C₀*S^2`.

The proof establishes Hölder at `(2,p*,p)` from the reciprocal-exponent identity,
bounds `sqrt(R^2+v^2)` by `R+|v|`, and uses the Lp triangle inequality. The
weighted bound gives a coefficient `1/(2*S)`, so half the unknown norm can be
absorbed. Conversion from extended norms to real norms uses explicit finiteness
guards. The geometric weighted identity and surface Sobolev inequality are
constructed separately by the consumer; no geometric definitions are changed.
-/

open MeasureTheory
open scoped ENNReal

namespace CriticalPoint

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem absorption_lp_holderTriple {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2) :
    ENNReal.HolderTriple 2 (ENNReal.ofReal (2 * p / (2 - p))) (ENNReal.ofReal p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hden : 0 < 2 - p := sub_pos.mpr hp2
  have hstar : 0 < 2 * p / (2 - p) := by positivity
  apply ENNReal.HolderTriple.of_toReal
  rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hstar.le]
  norm_num only [ENNReal.toReal_ofNat]
  refine ⟨?_, by norm_num, hstar⟩
  field_simp
  ring

private theorem absorption_lpNorm_two {B : α → ℝ} (hB : MemLp B 2 μ) :
    lpNorm B 2 μ = Real.sqrt (∫ x, B x ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hB.aestronglyMeasurable]
  simp [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]

private theorem absorption_lp_radius_norm [IsFiniteMeasure μ]
    {r : ℝ} (hr : 1 ≤ r) {v : α → ℝ} (hv : MemLp v (ENNReal.ofReal r) μ)
    {R : ℝ} (hR : 0 ≤ R) :
    MemLp (fun x ↦ Real.sqrt (R ^ 2 + v x ^ 2)) (ENNReal.ofReal r) μ ∧
      lpNorm (fun x ↦ Real.sqrt (R ^ 2 + v x ^ 2)) (ENNReal.ofReal r) μ ≤
        R * μ.real Set.univ ^ (1 / r) + lpNorm v (ENNReal.ofReal r) μ := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hsum : MemLp (fun x ↦ R + |v x|) (ENNReal.ofReal r) μ := by
    simpa only [Pi.add_def, Real.norm_eq_abs] using (memLp_const R).add hv.norm
  have hbound (x : α) : ‖Real.sqrt (R ^ 2 + v x ^ 2)‖ ≤ R + |v x| := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_abs (v x), mul_nonneg hR (abs_nonneg (v x))]
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.sqrt (R ^ 2 + v x ^ 2)) μ := by
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (hv.aestronglyMeasurable.pow 2))
  refine ⟨hsum.mono' hmeas (Filter.Eventually.of_forall hbound), ?_⟩
  calc
    lpNorm (fun x ↦ Real.sqrt (R ^ 2 + v x ^ 2)) (ENNReal.ofReal r) μ ≤
        lpNorm (fun x ↦ R + |v x|) (ENNReal.ofReal r) μ := lpNorm_mono_real hsum hbound
    _ ≤ lpNorm (fun _ : α ↦ R) (ENNReal.ofReal r) μ +
        lpNorm (fun x ↦ |v x|) (ENNReal.ofReal r) μ := by
      exact lpNorm_add_le (memLp_const R) (by simpa using ENNReal.ofReal_le_ofReal hr)
    _ = R * μ.real Set.univ ^ (1 / r) + lpNorm v (ENNReal.ofReal r) μ := by
      rw [lpNorm_const' (by positivity) (by simp), lpNorm_fun_abs hv.aestronglyMeasurable]
      simp [Real.norm_eq_abs, abs_of_nonneg hR, ENNReal.toReal_ofReal hr0.le, one_div]

/-- The weighted gradient absorption from Gu–Yau, Proposition 2.4, for every
`1 ≤ p < 2`, with the literal radius and both quantitative norm bounds. -/
public theorem weighted_gradient_absorption_lp (μ : Measure α) [IsFiniteMeasure μ]
    (p : ℝ) (hp : 1 ≤ p) (hp2 : p < 2)
    (A v : α → ℝ) (C₀ S : ℝ) (hC₀ : 0 < C₀) (hS : 0 < S)
    (hA : MemLp A (ENNReal.ofReal p) μ)
    (hv : MemLp v (ENNReal.ofReal (2 * p / (2 - p))) μ)
    (hSob : lpNorm v (ENNReal.ofReal (2 * p / (2 - p))) μ ≤
      S * lpNorm A (ENNReal.ofReal p) μ) :
    let R : ℝ := 4 * Real.pi * C₀ * S ^ 2
    let B : α → ℝ := fun x ↦ A x / Real.sqrt (R ^ 2 + v x ^ 2)
    MemLp B 2 μ → (∫ x, B x ^ 2 ∂μ) ≤ C₀ * Real.pi / R →
      lpNorm A (ENNReal.ofReal p) μ ≤
          4 * Real.pi * C₀ * S * μ.real Set.univ ^ (1 / (2 * p / (2 - p))) ∧
        lpNorm v (ENNReal.ofReal (2 * p / (2 - p))) μ ≤
          4 * Real.pi * C₀ * S ^ 2 * μ.real Set.univ ^ (1 / (2 * p / (2 - p))) := by
  intro R B hB hweight
  let r : ℝ := 2 * p / (2 - p)
  have hr : 1 ≤ r := (le_div_iff₀ (sub_pos.mpr hp2)).mpr (by linarith)
  let D : α → ℝ := fun x ↦ Real.sqrt (R ^ 2 + v x ^ 2)
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨hD, hDnorm⟩ := absorption_lp_radius_norm hr hv hR.le
  have hfactor : A = fun x ↦ B x * D x := by
    funext x
    have hDx : D x ≠ 0 := ne_of_gt <| Real.sqrt_pos.mpr <|
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg (v x))
    dsimp [B, D] at hDx ⊢
    rw [div_mul_cancel₀ _ hDx]
  let : ENNReal.HolderTriple 2 (ENNReal.ofReal r) (ENNReal.ofReal p) :=
    absorption_lp_holderTriple hp hp2
  have heHolder : eLpNorm A (ENNReal.ofReal p) μ ≤
      eLpNorm B 2 μ * eLpNorm D (ENNReal.ofReal r) μ := by
    calc
      eLpNorm A (ENNReal.ofReal p) μ = eLpNorm (B • D) (ENNReal.ofReal p) μ := by
        rw [hfactor]; rfl
      _ ≤ eLpNorm B 2 μ * eLpNorm D (ENNReal.ofReal r) μ :=
        eLpNorm_smul_le_mul_eLpNorm hB.aestronglyMeasurable hD.aestronglyMeasurable
  have hHolder : lpNorm A (ENNReal.ofReal p) μ ≤
      lpNorm B 2 μ * lpNorm D (ENNReal.ofReal r) μ := by
    simpa only [ENNReal.toReal_mul, toReal_eLpNorm] using
      (ENNReal.toReal_le_toReal hA.eLpNorm_ne_top
        (ENNReal.mul_ne_top hB.eLpNorm_ne_top hD.eLpNorm_ne_top)).mpr heHolder
  have hcoefficient : C₀ * Real.pi / R = (1 / (2 * S)) ^ 2 := by
    dsimp [R]
    field_simp
    ring
  have hBnorm : lpNorm B 2 μ ≤ 1 / (2 * S) := by
    rw [absorption_lpNorm_two hB]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, hweight.trans hcoefficient.le⟩
  have hpre : lpNorm A (ENNReal.ofReal p) μ ≤
      (1 / (2 * S)) * (R * μ.real Set.univ ^ (1 / r) +
        S * lpNorm A (ENNReal.ofReal p) μ) := by
    calc
      lpNorm A (ENNReal.ofReal p) μ ≤ lpNorm B 2 μ * lpNorm D (ENNReal.ofReal r) μ := hHolder
      _ ≤ (1 / (2 * S)) *
          (R * μ.real Set.univ ^ (1 / r) + lpNorm v (ENNReal.ofReal r) μ) :=
        mul_le_mul hBnorm hDnorm lpNorm_nonneg (by positivity)
      _ ≤ (1 / (2 * S)) *
          (R * μ.real Set.univ ^ (1 / r) + S * lpNorm A (ENNReal.ofReal p) μ) := by
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hSob) (by positivity)
  have hpre' := mul_le_mul_of_nonneg_left hpre (show 0 ≤ 2 * S by positivity)
  have hcancel : (2 * S) * (1 / (2 * S)) = 1 := by field_simp
  rw [← mul_assoc, hcancel, one_mul] at hpre'
  have hSX : S * lpNorm A (ENNReal.ofReal p) μ ≤ R * μ.real Set.univ ^ (1 / r) := by
    linarith
  have hX : lpNorm A (ENNReal.ofReal p) μ ≤
      4 * Real.pi * C₀ * S * μ.real Set.univ ^ (1 / r) := by
    apply (mul_le_mul_iff_right₀ hS).mp
    calc
      S * lpNorm A (ENNReal.ofReal p) μ ≤ R * μ.real Set.univ ^ (1 / r) := hSX
      _ = S * (4 * Real.pi * C₀ * S * μ.real Set.univ ^ (1 / r)) := by
        dsimp [R]
        ring
  refine ⟨hX, ?_⟩
  calc
    lpNorm v (ENNReal.ofReal r) μ ≤ S * lpNorm A (ENNReal.ofReal p) μ := hSob
    _ ≤ S * (4 * Real.pi * C₀ * S * μ.real Set.univ ^ (1 / r)) :=
      mul_le_mul_of_nonneg_left hX hS.le
    _ = 4 * Real.pi * C₀ * S ^ 2 * μ.real Set.univ ^ (1 / r) := by ring

end CriticalPoint
