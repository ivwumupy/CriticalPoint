module

public import CriticalPoint.Analysis.PlanarDilationWeakGradient
public import CriticalPoint.Analysis.PlanarDilationGradientGluing
public import CriticalPoint.Analysis.PlanarDilationTruncatedLimit
import Mathlib.Tactic

/-! The weak gradient and its truncated Dirichlet integral on the dilation disks. -/

public section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace CriticalPoint

/-- Weak compactness on the disk exhaustion gives a single representative of
the gradient that inherits the same bound on each strict sublevel disk. -/
theorem exists_planar_dilation_gradient_limit
    (f : ℕ → ℂ → ℝ) (H : ℕ → ℂ → ℂ) (w : ℂ → ℝ)
    (hfm : ∀ j, Measurable (f j))
    (hf : ∀ n j : ℕ, Integrable (f j) (dilationDiskMeasure n))
    (hw : ∀ n : ℕ, Integrable w (dilationDiskMeasure n))
    (hlim : ∀ n : ℕ, Tendsto (fun j ↦ eLpNorm (f j - w) 1 (dilationDiskMeasure n)) atTop (𝓝 0))
    (hB : ∀ n : ℕ, ∃ B : ℝ, ∀ j, eLpNorm (H j) (3/2) (dilationDiskMeasure n) ≤ ENNReal.ofReal B)
    (hd : ∀ n j : ℕ, HasLogEndWeakGradient (dilationDiskOpen n) (f j) (H j))
    {C : ℝ} (hC : 0 ≤ C) (henergy : ∀ j (t : ℝ), 0 < t →
      IntegrableOn (fun z ↦ ‖H j z‖ ^ 2) {z | |f j z| ≤ t} ∧
        (∫ z in {z | |f j z| ≤ t}, ‖H j z‖ ^ 2) ≤ C * t) :
    ∃ (k : ℕ → ℕ) (G : ℂ → ℂ), StrictMono k ∧
      (∀ r : ℝ, HasLogEndWeakGradient ⟨ball 0 r,isOpen_ball⟩ w G) ∧
      (∀ n : ℕ, MemLp G (3/2) (dilationDiskMeasure n) ∧
        ∀ (v : ℂ) (ψ : ℂ → ℝ), MemLp ψ 3 (dilationDiskMeasure n) →
          Tendsto (fun j ↦ ∫ z, inner ℝ (H (k j) z) v * ψ z ∂dilationDiskMeasure n) atTop
            (𝓝 (∫ z, inner ℝ (G z) v * ψ z ∂dilationDiskMeasure n))) ∧
      ∀ r t : ℝ, 0 < t →
        IntegrableOn (fun z ↦ ‖G z‖^2) (ball 0 r ∩ {z | |w z| < t}) ∧
          (∫ z in ball 0 r ∩ {z | |w z| < t}, ‖G z‖^2) ≤ C*t := by
  obtain ⟨k,d,hk,h⟩ := exists_dilation_disk_weak_gradients f H w hf hw hlim hB hd
  let (n : ℕ) : IsFiniteMeasure (dilationDiskMeasure n) := ⟨by
    simp only [dilationDiskMeasure, Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hp : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨G, _, hG⟩ := exists_glued_dilation_gradient d
    (fun n ↦ (h n).1.integrable hp) (fun n ↦ (h n).2.1)
  have he (n : ℕ) : MemLp G (3/2) (dilationDiskMeasure n) ∧
      ∀ (v : ℂ) (ψ : ℂ → ℝ), MemLp ψ 3 (dilationDiskMeasure n) →
          Tendsto (fun j ↦ ∫ z, inner ℝ (H (k j) z) v * ψ z ∂dilationDiskMeasure n) atTop
            (𝓝 (∫ z, inner ℝ (G z) v * ψ z ∂dilationDiskMeasure n)) := by
    refine ⟨(h n).1.ae_eq (hG n).symm,fun v ψ hψ ↦ ?_⟩
    rw [integral_congr_ae ((hG n).mono fun z hz ↦ show inner ℝ (G z) v * ψ z =
      inner ℝ (d n z) v * ψ z by rw [hz])]
    exact (h n).2.2 v ψ hψ
  refine ⟨k,G,hk,hasLogEndWeakGradient_of_dilation_disks (fun n ↦ (h n).2.1) hG,he,?_⟩
  intro r t ht
  obtain ⟨n,hn⟩ := exists_nat_ge r
  let D := ball (0 : ℂ) (n + 1 : ℝ)
  let μ := dilationDiskMeasure n
  obtain ⟨B,hbound⟩ := hB n
  have hEn (j : ℕ) (L : ℝ) (hL : 0 < L) :
      IntegrableOn (fun z ↦ ‖H (k j) z‖^2) {z | |f (k j) z| ≤ L} μ ∧
      (∫ z in {z | |f (k j) z| ≤ L}, ‖H (k j) z‖^2 ∂μ) ≤ C*L := by
    obtain ⟨hi,hb⟩ := henergy (k j) L hL
    have hm : μ.restrict {z | |f (k j) z| ≤ L} ≤ volume.restrict {z | |f (k j) z| ≤ L} :=
      Measure.restrict_mono Subset.rfl Measure.restrict_le_self
    exact ⟨(show Integrable _ _ from hi).mono_measure hm,(integral_mono_measure hm (.of_forall fun _ ↦ sq_nonneg _) hi).trans hb⟩
  have htr := planar_truncated_energy_of_L1_weak_gradient (f ∘ k) w (H ∘ k) G
    (fun j ↦ hfm _) (hw n).aestronglyMeasurable (fun j ↦ (hbound (k j)).trans_lt ENNReal.ofReal_lt_top)
    (he n).1 ((hlim n).comp hk.tendsto_atTop) (fun j ↦ hbound (k j)) (he n).2 hC hEn t ht
  change Integrable (fun z ↦ ‖G z‖^2) ((volume.restrict D).restrict {z | |w z| < t}) ∧
    (∫ z, ‖G z‖^2 ∂(volume.restrict D).restrict {z | |w z| < t}) ≤ _ at htr
  rw [Measure.restrict_restrict' measurableSet_ball,inter_comm] at htr
  have hsub : (ball (0 : ℂ) r ∩ {z | |w z| < t}) ⊆ D ∩ {z | |w z| < t} :=
    inter_subset_inter_left _ (ball_subset_ball (hn.trans (le_add_of_nonneg_right zero_le_one)))
  exact ⟨htr.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    (setIntegral_mono_set htr.1 (.of_forall fun _ ↦ sq_nonneg _) (.of_forall hsub)).trans htr.2⟩
end CriticalPoint
