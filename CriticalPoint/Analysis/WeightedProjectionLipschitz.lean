module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Lipschitz extension of the numerator of the weighted tensor in Proposition 6.8. -/

@[expose] public noncomputable section
open InnerProductSpace
namespace CriticalPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def normalizedRankOne (v : E) := ‖v‖⁻¹ • rankOne ℝ v v

private theorem normalizedRankOne_norm (v : E) : ‖normalizedRankOne v‖ = ‖v‖ := by
  by_cases h : v = 0
  · simp [h, normalizedRankOne]
  · have hv := norm_ne_zero_iff.mpr h
    simp [normalizedRankOne, norm_smul, hv]

private theorem norm_smul_normalizedRankOne (v : E) :
    ‖v‖ • normalizedRankOne v = rankOne ℝ v v := by
  by_cases h : v = 0
  · simp [h, normalizedRankOne]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

private theorem scaled_rankOne_difference (v w : E) (hw : ‖w‖ ≤ ‖v‖) :
    ‖normalizedRankOne v - normalizedRankOne w‖ ≤ 3 * ‖v - w‖ := by
  by_cases hz : v = 0
  · subst v
    have h := norm_eq_zero.mp (show ‖w‖ = 0 by simpa using hw)
    simp [h]
  have hv := norm_pos_iff.mpr hz
  have hdiff : ‖v‖ • (normalizedRankOne v - normalizedRankOne w) =
      (rankOne ℝ (v - w) v + rankOne ℝ w (v - w)) +
        (‖w‖ - ‖v‖) • normalizedRankOne w := by
    rw [smul_sub, sub_smul, norm_smul_normalizedRankOne, norm_smul_normalizedRankOne,
      map_sub, sub_apply, map_sub]
    abel
  have hle : ‖‖v‖ • (normalizedRankOne v - normalizedRankOne w)‖ ≤
      ‖v - w‖ * ‖v‖ + ‖w‖ * ‖v - w‖ + |‖w‖ - ‖v‖| * ‖w‖ := by
    rw [hdiff]
    calc
      _ ≤ ‖rankOne ℝ (v-w) v + rankOne ℝ w (v-w)‖ +
          ‖(‖w‖ - ‖v‖) • normalizedRankOne w‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, normalizedRankOne_norm]
        gcongr
        simpa only [norm_rankOne] using norm_add_le (rankOne ℝ (v-w) v) (rankOne ℝ w (v-w))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)] at hle
  have hrev : |‖w‖ - ‖v‖| ≤ ‖v - w‖ := by
    simpa [abs_sub_comm] using abs_norm_sub_norm_le v w
  apply le_of_mul_le_mul_left (a := ‖v‖) _ hv
  nlinarith [mul_le_mul_of_nonneg_right hrev (norm_nonneg w),
    mul_le_mul_of_nonneg_right hw (norm_nonneg (v-w))]

/-- The map `v ↦ |v| I − (v ⊗ v)/|v|` is globally Lipschitz with its value
at zero set to zero. In particular the gradient need not have isolated zeros. -/
theorem lipschitzWith_weighted_complementary_projection :
    LipschitzWith 4 (fun v : E ↦ ‖v‖ • ContinuousLinearMap.id ℝ E -
      ‖v‖⁻¹ • rankOne ℝ v v) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  have hN : ‖normalizedRankOne v - normalizedRankOne w‖ ≤ 3 * ‖v-w‖ := by
    rcases le_total ‖w‖ ‖v‖ with h | h
    · exact scaled_rankOne_difference v w h
    · simpa only [norm_sub_rev (normalizedRankOne w), norm_sub_rev w] using
        scaled_rankOne_difference w v h
  have hI : ‖(‖v‖ - ‖w‖) • ContinuousLinearMap.id ℝ E‖ ≤ ‖v-w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (abs_norm_sub_norm_le v w)
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(‖v‖ • _ - normalizedRankOne v) - (‖w‖ • _ - normalizedRankOne w)‖ ≤ _
  rw [show (‖v‖ • ContinuousLinearMap.id ℝ E - normalizedRankOne v) -
      (‖w‖ • ContinuousLinearMap.id ℝ E - normalizedRankOne w) =
      (‖v‖ - ‖w‖) • ContinuousLinearMap.id ℝ E - (normalizedRankOne v - normalizedRankOne w)
    by rw [sub_smul]; abel]
  exact (norm_sub_le ..).trans (by norm_num; linarith)

end CriticalPoint
