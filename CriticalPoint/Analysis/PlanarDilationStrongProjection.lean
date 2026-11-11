module

public import CriticalPoint.Analysis.PlanarGradientProjection
public import CriticalPoint.Analysis.PlanarDilationDeterminant
public import CriticalPoint.Analysis.BoundedEntryConvergence
import CriticalPoint.Analysis.DeterminantProjectionLimit
import Mathlib.Tactic

/-! Removing the speed ratio in Proposition 4.3 on a fixed dilation disk. -/

public noncomputable section
open MeasureTheory Filter Set Matrix
open scoped ENNReal Topology ContDiff
namespace CriticalPoint

/-- Weak convergence of the weighted complements to the complementary rank-one
projection gives strong convergence of the actual gradient projections in every
finite exponent on the disk. -/
theorem planarDilation_strong_projection (n : ℕ) (u : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hu : ∀ l, ContDiff ℝ ∞ (u l))
    (hreg : ∀ l, ∀ᵐ z ∂dilationDiskMeasure n, fderiv ℝ (u l) z ≠ 0)
    (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n))
    (hA : ∀ i j (ψ : Lp ℝ 2 (dilationDiskMeasure n)),
      Tendsto (fun l ↦ ∫ z, planarWeightedComplementEntry (u l) (R l) i j z * ψ z
        ∂dilationDiskMeasure n) atTop (𝓝 (∫ z, A i j z * ψ z ∂dilationDiskMeasure n)))
    (hproj : ∀ᵐ z ∂dilationDiskMeasure n, let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      1 - (Real.pi/2) • (show Matrix (Fin 2) (Fin 2) ℝ from fun i j ↦ A i j z)
      Q.IsSymm ∧ Q.trace = 1 ∧ Q * Q = Q)
    (hsmall : ∀ η > 0, ∃ δ > 0, ∀ᶠ l in atTop, (dilationDiskMeasure n).real
      {z | ‖fderiv ℝ (u l) z‖ / Real.sqrt ((R l)^2*(u l z)^2 + ‖fderiv ℝ (u l) z‖^2) < δ} < η) :
    let Q (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := 1 - (Real.pi/2) •
      (show Matrix (Fin 2) (Fin 2) ℝ from fun i j ↦ A i j z)
    ∀ i j (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ → Tendsto (fun l ↦ eLpNorm
      (fun z ↦ planarGradientProjectionEntry (u l) i j z - Q z i j) p (dilationDiskMeasure n))
      atTop (𝓝 0) := by
  intro Q
  let μ := dilationDiskMeasure n
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let P (l : ℕ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ planarGradientProjectionEntry (u l) i j z
  let W (l : ℕ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ planarWeightedComplementEntry (u l) (R l) i j z
  let S (l : ℕ) (z : ℂ) := ‖fderiv ℝ (u l) z‖ / Real.sqrt ((R l)^2*(u l z)^2 + ‖fderiv ℝ (u l) z‖^2)
  let d (l : ℕ) (z : ℂ) := frobeniusSq (P l z - Q z)
  have he (l z) : W l z = S l z • (1 - P l z) := by
    ext i j
    change S l z * ((if i = j then 1 else 0) - P l z i j) = S l z * ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j - P l z i j)
    rw [Matrix.one_apply]
  have hQm (i j : Fin 2) : AEStronglyMeasurable (fun z ↦ Q z i j) μ :=
    aestronglyMeasurable_const.sub ((Lp.memLp (A i j)).aestronglyMeasurable.const_mul _)
  have hQb (i j : Fin 2) : ∀ᵐ z ∂μ, |Q z i j| ≤ 1 := hproj.mono fun z hz ↦
    projection_frobenius_entry_bounds (Q z) hz.1 hz.2.1 hz.2.2 i j
  have hQ (i j : Fin 2) : MemLp (fun z ↦ Q z i j) 2 μ := MemLp.of_bound (hQm ..) 1 (hQb ..)
  have hW (l : ℕ) (i j : Fin 2) : MemLp (fun z ↦ W l z i j) 2 μ := MemLp.of_bound
    (planarWeightedComplementEntry_measurable (hu l) ..).aestronglyMeasurable 2
    (.of_forall fun z ↦ planarWeightedComplementEntry_abs_le _ _ _ _ z)
  have hp (l i j) : AEStronglyMeasurable (fun z ↦ P l z i j) μ :=
    (planarGradientProjectionEntry_measurable (hu l) i j).aestronglyMeasurable
  have hSm (l) : Measurable (S l) := by
    have h := ((hu l).continuous_fderiv (by simp)).norm.measurable
    exact h.div (Real.continuous_sqrt.measurable.comp
      ((measurable_const.mul ((hu l).continuous.measurable.pow_const 2)).add (h.pow_const 2)))
  have hSmul (l) : ∀ᵐ z ∂μ, S l z * d l z = 2 * (W l z * Q z).trace := by
    filter_upwards [hreg l, hproj] with z hreg' hq
    obtain ⟨hs,ht,hi⟩ := planarGradientProjection_matrix hreg'
    change S l z * frobeniusSq (P l z - Q z) = _
    rw [frobeniusSq_sub_projections _ _ hs hq.1 hi hq.2.2 ht hq.2.1, he,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  have hQzero (z : ℂ) (hz : Q z * Q z = Q z) :
      ((show Matrix (Fin 2) (Fin 2) ℝ from fun i j ↦ A i j z) * Q z).trace = 0 := by
    let T : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ A i j z
    have hh : (Real.pi/2) • (T * Q z) = 0 := by
      change (1 - (Real.pi/2) • T) * Q z = Q z at hz
      rwa [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_eq_self] at hz
    have ht : T * Q z = 0 := (smul_eq_zero.mp hh).resolve_left (by positivity)
    rw [show (fun i j ↦ A i j z) = T from rfl, ht, Matrix.trace_zero]
  have hpair (i j : Fin 2) : Tendsto (fun l ↦ ∫ z, W l z i j * Q z j i ∂μ)
      atTop (𝓝 (∫ z, A i j z * Q z j i ∂μ)) := by
    let t := fun z ↦ Q z j i
    have h (f : ℂ → ℝ) : (∫ z, f z * ((hQ j i).toLp t) z ∂μ) = ∫ z, f z * t z ∂μ :=
      integral_congr_ae (EventuallyEq.rfl.mul (hQ j i).coeFn_toLp)
    rw [← h (fun z ↦ A i j z)]
    exact (hA i j ((hQ j i).toLp t)).congr (fun l ↦ h (fun z ↦ W l z i j))
  have tr_int (T : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
      (hT : ∀ i j, MemLp (fun z ↦ T z i j) 2 μ) :
      (∫ z, (T z * Q z).trace ∂μ) = ∑ i, ∑ j, ∫ z, T z i j * Q z j i ∂μ := by
    have hi (i j) : Integrable (fun z ↦ T z i j * Q z j i) μ := (hT i j).integrable_mul (hQ j i)
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ (fun j _ ↦ hi i j)
  have hzero : (∑ i, ∑ j, ∫ z, A i j z * Q z j i ∂μ) = 0 := by
    rw [← tr_int (fun z i j ↦ A i j z) (fun i j ↦ Lp.memLp _)]
    exact integral_eq_zero_of_ae (hproj.mono fun z hz ↦ hQzero z hz.2.2)
  have hlim0 := tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ hpair i j
  rw [hzero] at hlim0
  have hlim : Tendsto (fun l ↦ ∫ z, S l z * d l z ∂μ) atTop (𝓝 0) := by
    apply (show Tendsto (fun l ↦ 2 * ∑ i, ∑ j, ∫ z, W l z i j * Q z j i ∂μ) atTop (𝓝 0) by
      simpa using hlim0.const_mul 2).congr
    intro l
    rw [integral_congr_ae (hSmul l), integral_const_mul, tr_int _ (hW l)]
  have hfm (l) : AEStronglyMeasurable (d l) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      ((hp l i j).sub (hQm i j)).pow 2
  have hfb (l) : ∀ᵐ z ∂μ, 0 ≤ d l z ∧ d l z ≤ 16 := by
    filter_upwards [hproj] with z hz
    have hval (i j) : (P l z i j - Q z i j)^2 ≤ 4 := by
      have h := (abs_sub _ _).trans (add_le_add (planarGradientProjectionEntry_abs_le (u l) i j z)
        (projection_frobenius_entry_bounds (Q z) hz.1 hz.2.1 hz.2.2 i j))
      nlinarith [sq_abs (P l z i j - Q z i j), abs_nonneg (P l z i j - Q z i j)]
    simp only [d,frobeniusSq,Fin.sum_univ_two, Matrix.sub_apply]
    exact ⟨by positivity,by linarith [hval 0 0,hval 0 1,hval 1 0,hval 1 1]⟩
  have hdi (l) : Integrable (d l) μ :=
    (MemLp.of_bound (p := 1) (hfm l) 16 ((hfb l).mono fun z hz ↦ by simpa [abs_of_nonneg hz.1] using hz.2)).integrable le_rfl
  have hsi (l) : Integrable (fun z ↦ S l z * d l z) μ := by
    have hi (i j : Fin 2) : Integrable (fun z ↦ W l z i j * Q z j i) μ := (hW l i j).integrable_mul (hQ j i)
    have ht : Integrable (fun z ↦ (W l z * Q z).trace) μ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))
    exact (ht.const_mul 2).congr ((hSmul l).mono fun _ hz ↦ hz.symm)
  have hD := integral_tendsto_zero_of_weighted_error μ S d 16 (by norm_num) hSm
    (fun l ↦ .of_forall fun z ↦ show 0 ≤ S l z by dsimp [S]; positivity) hdi hfb hsi hlim hsmall
  intro i j p₀ hp₀ hp₁
  let f (l : ℕ) (z : ℂ) := P l z i j - Q z i j
  have hf (l) : AEStronglyMeasurable (f l) μ := (hp l i j).sub (hQm i j)
  have hb (l) : ∀ᵐ z ∂μ, ‖f l z‖ ≤ 2 := (hQb i j).mono (fun z hz ↦
    (abs_sub _ _).trans ((add_le_add (planarGradientProjectionEntry_abs_le (u l) i j z) hz).trans_eq (by norm_num)))
  apply tendsto_eLpNorm_of_bounded_integral_sq hf hb _ hp₀ hp₁
  apply squeeze_zero (fun l ↦ integral_nonneg (fun _ ↦ sq_nonneg _)) _ hD
  intro l
  have hh (z) : ‖f l z‖^2 ≤ d l z := by
    rw [Real.norm_eq_abs,sq_abs]
    exact (Finset.single_le_sum (f := fun k ↦ (P l z i k - Q z i k)^2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (fun k _ ↦
        Finset.sum_nonneg (f := fun l' ↦ (P l z k l' - Q z k l')^2) (fun _ _ ↦ sq_nonneg _))
        (Finset.mem_univ i))
  have hi := (MemLp.of_bound (p := 2) (hf l) 2 (hb l)).integrable_norm_pow (by norm_num)
  exact integral_mono hi (hdi l) hh

end CriticalPoint
