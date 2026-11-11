module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted norm absorption at the exponents 12/7 and 12

This scalar finite-measure estimate is the quantitative absorption step in
Gu–Yau, Proposition 2.4. It retains the actual finite Lp norms and the weighted
L2 bound as hypotheses. Hölder at (2,12,12/7), the pointwise estimate
`sqrt(R^2+v^2) ≤ R+|v|`, and the choice `R=4*pi*C₀*S^2` give a coefficient
one half. Absorption is performed on real norms only after finite-norm guards.
The geometric weighted identity and surface Sobolev inequality are separate.
-/

open MeasureTheory
open scoped ENNReal

namespace CriticalPoint

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem absorption_holderTriple : ENNReal.HolderTriple (2 : ℝ≥0∞) 12 (12 / 7) := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness)
    (by norm_num [ENNReal.inv_ne_top, ENNReal.div_eq_zero_iff])).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_div]

private theorem absorption_lpNorm_two {B : α → ℝ} (hB : MemLp B 2 μ) :
    lpNorm B 2 μ = Real.sqrt (∫ x, B x ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hB.aestronglyMeasurable]
  simp [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]

private theorem absorption_radius_norm [IsFiniteMeasure μ]
    {v : α → ℝ} (hv : MemLp v 12 μ) {R : ℝ} (hR : 0 ≤ R) :
    MemLp (fun x ↦ Real.sqrt (R ^ 2 + v x ^ 2)) 12 μ ∧
      lpNorm (fun x ↦ Real.sqrt (R ^ 2 + v x ^ 2)) 12 μ ≤
        R * μ.real Set.univ ^ (1 / 12 : ℝ) + lpNorm v 12 μ := by
  have hsum : MemLp (fun x ↦ R + |v x|) 12 μ := by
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
    lpNorm (fun x ↦ Real.sqrt (R ^ 2 + v x ^ 2)) 12 μ ≤
        lpNorm (fun x ↦ R + |v x|) 12 μ := lpNorm_mono_real hsum hbound
    _ ≤ lpNorm (fun _ : α ↦ R) 12 μ + lpNorm (fun x ↦ |v x|) 12 μ := by
      exact lpNorm_add_le (memLp_const R) (by norm_num)
    _ = R * μ.real Set.univ ^ (1 / 12 : ℝ) + lpNorm v 12 μ := by
      rw [lpNorm_const' (by norm_num) (by norm_num), lpNorm_fun_abs hv.aestronglyMeasurable]
      simp [Real.norm_eq_abs, abs_of_nonneg hR]

/-- The source's exact finite-norm absorption with p=12/7 and Sobolev exponent12.
The radius and weighted function are the literal Gu–Yau choices. -/
public theorem weighted_gradient_absorption_twelve (μ : Measure α) [IsFiniteMeasure μ]
    (A v : α → ℝ) (C₀ S : ℝ) (hC₀ : 0 < C₀) (hS : 0 < S)
    (hA : MemLp A (12 / 7) μ) (hv : MemLp v 12 μ)
    (hSob : lpNorm v 12 μ ≤ S * lpNorm A (12 / 7) μ) :
    let R : ℝ := 4 * Real.pi * C₀ * S ^ 2
    let B : α → ℝ := fun x ↦ A x / Real.sqrt (R ^ 2 + v x ^ 2)
    MemLp B 2 μ → (∫ x, B x ^ 2 ∂μ) ≤ C₀ * Real.pi / R →
      lpNorm A (12 / 7) μ ≤ 4 * Real.pi * C₀ * S * μ.real Set.univ ^ (1 / 12 : ℝ) ∧
        lpNorm v 12 μ ≤ 4 * Real.pi * C₀ * S ^ 2 * μ.real Set.univ ^ (1 / 12 : ℝ) := by
  intro R B hB hweight
  let D : α → ℝ := fun x ↦ Real.sqrt (R ^ 2 + v x ^ 2)
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨hD, hDnorm⟩ := absorption_radius_norm hv hR.le
  have hfactor : A = fun x ↦ B x * D x := by
    funext x
    have hDx : D x ≠ 0 := ne_of_gt <| Real.sqrt_pos.mpr <|
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg (v x))
    dsimp [B, D] at hDx ⊢
    rw [div_mul_cancel₀ _ hDx]
  let : ENNReal.HolderTriple (2 : ℝ≥0∞) 12 (12 / 7) := absorption_holderTriple
  have heHolder : eLpNorm A (12 / 7) μ ≤ eLpNorm B 2 μ * eLpNorm D 12 μ := by
    calc
      eLpNorm A (12 / 7) μ = eLpNorm (B • D) (12 / 7) μ := by rw [hfactor]; rfl
      _ ≤ eLpNorm B 2 μ * eLpNorm D 12 μ :=
        eLpNorm_smul_le_mul_eLpNorm hB.aestronglyMeasurable hD.aestronglyMeasurable
  have hHolder : lpNorm A (12 / 7) μ ≤ lpNorm B 2 μ * lpNorm D 12 μ := by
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
  have hpre : lpNorm A (12 / 7) μ ≤
      (1 / (2 * S)) * (R * μ.real Set.univ ^ (1 / 12 : ℝ) + S * lpNorm A (12 / 7) μ) := by
    calc
      lpNorm A (12 / 7) μ ≤ lpNorm B 2 μ * lpNorm D 12 μ := hHolder
      _ ≤ (1 / (2 * S)) *
          (R * μ.real Set.univ ^ (1 / 12 : ℝ) + lpNorm v 12 μ) :=
        mul_le_mul hBnorm hDnorm lpNorm_nonneg (by positivity)
      _ ≤ (1 / (2 * S)) *
          (R * μ.real Set.univ ^ (1 / 12 : ℝ) + S * lpNorm A (12 / 7) μ) := by
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hSob) (by positivity)
  have hpre' := mul_le_mul_of_nonneg_left hpre (show 0 ≤ 2 * S by positivity)
  have hcancel : (2 * S) * (1 / (2 * S)) = 1 := by field_simp
  rw [← mul_assoc, hcancel, one_mul] at hpre'
  have hSX : S * lpNorm A (12 / 7) μ ≤ R * μ.real Set.univ ^ (1 / 12 : ℝ) := by
    linarith
  have hX : lpNorm A (12 / 7) μ ≤
      4 * Real.pi * C₀ * S * μ.real Set.univ ^ (1 / 12 : ℝ) := by
    apply (mul_le_mul_iff_right₀ hS).mp
    calc
      S * lpNorm A (12 / 7) μ ≤ R * μ.real Set.univ ^ (1 / 12 : ℝ) := hSX
      _ = S * (4 * Real.pi * C₀ * S * μ.real Set.univ ^ (1 / 12 : ℝ)) := by
        dsimp [R]
        ring
  refine ⟨hX, ?_⟩
  calc
    lpNorm v 12 μ ≤ S * lpNorm A (12 / 7) μ := hSob
    _ ≤ S * (4 * Real.pi * C₀ * S * μ.real Set.univ ^ (1 / 12 : ℝ)) :=
      mul_le_mul_of_nonneg_left hX hS.le
    _ = 4 * Real.pi * C₀ * S ^ 2 * μ.real Set.univ ^ (1 / 12 : ℝ) := by ring

end CriticalPoint
