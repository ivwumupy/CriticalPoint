module

public import CriticalPoint.Analysis.WeakGradientL1Compactness
import CriticalPoint.Analysis.WeakGradientCutoff
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic

/-! Local strong compactness of the logarithmic energies on a disk (§6.2). -/

public section
open Filter MeasureTheory Metric Set
open scoped Topology
namespace CriticalPoint

/-- Uniform `W¹,¹` bounds on a disk give strong `L¹` subsequential convergence
on every strictly smaller concentric disk. -/
theorem exists_subseq_tendsto_L1_on_inner_disk
    (w : ℕ → ℂ → ℝ) (G : ℕ → ℂ → ℂ) {r R A B : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hw : ∀ n, IntegrableOn (w n) (ball 0 R) volume)
    (hG : ∀ n, IntegrableOn (G n) (ball 0 R) volume)
    (hgrad : ∀ (n : ℕ) (v : ℂ)
      (ψ : TestFunction (⟨ball 0 R, isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ x in ball 0 R, w n x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in ball 0 R, inner ℝ (G n x) v * ψ x))
    (hA : ∀ n, (∫ x in ball 0 R, ‖w n x‖) ≤ A)
    (hB : ∀ n, (∫ x in ball 0 R, ‖G n x‖) ≤ B) :
    ∃ (φ : ℕ → ℕ) (u : ℂ → ℝ), StrictMono φ ∧ IntegrableOn u (ball 0 r) volume ∧
      Tendsto (fun n ↦ eLpNorm (w (φ n) - u) 1 (volume.restrict (ball 0 r)))
        atTop (𝓝 0) := by
  classical
  let U : TopologicalSpace.Opens ℂ := ⟨ball 0 R, isOpen_ball⟩
  let b : ContDiffBump (0 : ℂ) := ⟨r, (r+R)/2, hr, by linarith⟩
  let χ : TestFunction U ℝ ⊤ := ⟨b, b.contDiff, b.hasCompactSupport, by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [b]; linarith)⟩
  let F (n : ℕ) := (U : Set ℂ).indicator (w n)
  let V (n : ℕ) := (U : Set ℂ).indicator (G n)
  let dχ (x : ℂ) := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (χ : ℂ → ℝ) x)
  let W (n : ℕ) (x : ℂ) := χ x * F n x
  let H (n : ℕ) (x : ℂ) := χ x • V n x + F n x • dχ x
  have weak (n : ℕ) := integrable_weakGradient_cutoff (hw n) (hG n) (hgrad n) χ
  have hχ (x : ℂ) : ‖χ x‖ ≤ 1 := by
    change |b x| ≤ 1
    simpa only [abs_of_nonneg b.nonneg] using (b.le_one (x := x))
  have hd : Continuous dχ := (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
    (χ.contDiff.continuous_fderiv (by simp))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hd.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self (hr.trans hrR).le))
  have hF (n : ℕ) : Integrable (F n) volume := (hw n).integrable_indicator U.isOpen.measurableSet
  have hV (n : ℕ) : Integrable (V n) volume := (hG n).integrable_indicator U.isOpen.measurableSet
  have normInt {T : Type} [NormedAddCommGroup T] (f : ℂ → T) :
      (∫ x, ‖(U : Set ℂ).indicator f x‖) = ∫ x in (U : Set ℂ), ‖f x‖ := by
    rw [← integral_indicator U.isOpen.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ (U : Set ℂ) <;> simp [hx]
  have hwBound (n : ℕ) : (∫ x, ‖W n x‖) ≤ A := by
    calc
      _ ≤ ∫ x, ‖F n x‖ := integral_mono (weak n).1.norm (hF n).norm (fun x ↦ by
        change ‖χ x * F n x‖ ≤ ‖F n x‖
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ x) (norm_nonneg (F n x)))
      _ ≤ A := (normInt (w n)).trans_le (hA n)
  have hGBound (n : ℕ) : (∫ x, ‖H n x‖) ≤ B + A * C := by
    calc
      _ ≤ ∫ x, (‖V n x‖ + ‖F n x‖ * C) := by
        apply integral_mono (weak n).2.1.norm ((hV n).norm.add ((hF n).norm.mul_const C))
        intro x
        apply (norm_add_le _ _).trans
        simp only [norm_smul]
        apply add_le_add
        · simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ x) (norm_nonneg (V n x))
        · by_cases hx : x ∈ (U : Set ℂ)
          · exact mul_le_mul_of_nonneg_left (hC x (ball_subset_closedBall hx)) (norm_nonneg _)
          · change ‖F n x‖ * ‖dχ x‖ ≤ ‖F n x‖ * C
            simp only [F, indicator_of_notMem hx, norm_zero, zero_mul, le_refl]
      _ ≤ _ := by
        rw [integral_add (hV n).norm ((hF n).norm.mul_const C), integral_mul_const,
          show (∫ x, ‖V n x‖) = _ from normInt (G n),
          show (∫ x, ‖F n x‖) = _ from normInt (w n)]
        exact add_le_add (hB n) (mul_le_mul_of_nonneg_right (hA n) hC₀)
  obtain ⟨u, hu, φ, hφ, ht⟩ := exists_subseq_tendsto_L1_of_weak_gradient W H
    (fun n ↦ (weak n).1) (fun n ↦ (weak n).2.1) (fun n ↦ (weak n).2.2)
    (a := 0) (R := R) (fun n ↦ Eventually.of_forall fun x hx ↦ by
      have hx' : x ∉ (U : Set ℂ) := fun h ↦ hx (ball_subset_closedBall h)
      simp [W, F, hx']) hwBound hGBound
  refine ⟨φ, u, hφ, hu.integrableOn, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ bot_le)
  intro n
  have heq : w (φ n) =ᵐ[volume.restrict (ball 0 r)] W (φ n) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0 : ℂ)) (ε := r))]
      with x hx
    have hxU : x ∈ (U : Set ℂ) := (ball_subset_ball hrR.le) hx
    change w (φ n) x = b x * (U : Set ℂ).indicator (w (φ n)) x
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul, indicator_of_mem hxU]
  exact (eLpNorm_congr_ae (p := 1) (heq.sub (EventuallyEq.rfl (f := u)))).trans_le
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

end CriticalPoint
