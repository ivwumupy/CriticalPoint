module

public import CriticalPoint.Analysis.CompensatedDeterminantAverage
import Mathlib.Tactic

/-! Continuity of planar determinant pairings under the translation estimate of Proposition A.13. -/

public section
open MeasureTheory Set Metric ContinuousLinearMap Filter
open scoped Convolution Topology ENNReal

namespace CriticalPoint

private theorem abs_convolution_le_kernel_bound {g κ : ℂ → ℝ} (hg : Integrable g)
    (hc : HasCompactSupport κ) (hκ : Continuous κ) {B : ℝ} (hb : ∀ x, |κ x| ≤ B)
    (x : ℂ) : |(g ⋆[lsmul ℝ ℝ, volume] κ) x| ≤ (∫ y, |g y|) * B := by
  have hi := hc.convolutionExists_right (lsmul ℝ ℝ) hg.locallyIntegrable hκ x
  calc
    _ ≤ ∫ y, ‖g y * κ (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖g y‖ * B := integral_mono hi.norm (hg.norm.mul_const B) fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    _ = _ := integral_mul_const ..

private theorem tendsto_pairing_fixed_kernel
    {f g : ℕ → ℂ → ℝ} {a b W κ : ℂ → ℝ} (hw : Integrable W)
    (hf : ∀ n, AEStronglyMeasurable (f n) volume) (hg : ∀ n, AEStronglyMeasurable (g n) volume)
    (hs : ∀ n, ∀ᵐ x ∂volume, |f n x| ≤ W x) (ht : ∀ n, ∀ᵐ x ∂volume, |g n x| ≤ W x)
    (hb : Integrable b)
    (hweakf : ∀ ψ : ℂ → ℝ, Continuous ψ → (∃ B, ∀ x, |ψ x| ≤ B) →
      Tendsto (fun n ↦ ∫ x, f n x * ψ x) atTop (𝓝 (∫ x, a x * ψ x)))
    (hweakg : ∀ ψ : ℂ → ℝ, Continuous ψ → (∃ B, ∀ x, |ψ x| ≤ B) →
      Tendsto (fun n ↦ ∫ x, g n x * ψ x) atTop (𝓝 (∫ x, b x * ψ x)))
    (hc : HasCompactSupport κ) (hκ : Continuous κ) :
    Tendsto (fun n ↦ ∫ x, f n x * (g n ⋆[lsmul ℝ ℝ, volume] κ) x) atTop
      (𝓝 (∫ x, a x * (b ⋆[lsmul ℝ ℝ, volume] κ) x)) := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hκ
  have hB0 : 0 ≤ B := (norm_nonneg (κ 0)).trans (hB 0)
  let G (n : ℕ) := g n ⋆[lsmul ℝ ℝ, volume] κ
  let H := b ⋆[lsmul ℝ ℝ, volume] κ
  have hgi (n : ℕ) : Integrable (g n) := hw.mono' (hg n) (ht n)
  have hcG (n : ℕ) : Continuous (G n) :=
    hc.continuous_convolution_right _ (hgi n).locallyIntegrable hκ
  have hcH : Continuous H := hc.continuous_convolution_right _ hb.locallyIntegrable hκ
  have hlim (x : ℂ) : Tendsto (fun n ↦ G n x) atTop (𝓝 (H x)) :=
    hweakg (fun y ↦ κ (x-y)) (hκ.comp (continuous_const.sub continuous_id)) ⟨B,fun _ ↦ hB _⟩
  let K := ((∫ y, W y) + ∫ y, |b y|) * B
  have hG (n : ℕ) (x : ℂ) : |G n x| ≤ (∫ y, W y) * B :=
    (abs_convolution_le_kernel_bound (hgi n) hc hκ hB x).trans
      (mul_le_mul_of_nonneg_right (integral_mono_ae (hgi n).norm hw (ht n)) hB0)
  have hH (x : ℂ) : |H x| ≤ (∫ y, |b y|) * B := abs_convolution_le_kernel_bound hb hc hκ hB x
  have hdiff (n : ℕ) (x : ℂ) : |G n x - H x| ≤ K :=
    (abs_sub ..).trans ((add_le_add (hG n x) (hH x)).trans_eq (add_mul ..).symm)
  have hme (n : ℕ) : AEStronglyMeasurable (fun x ↦ f n x * (G n x - H x)) volume :=
    (hf n).mul ((hcG n).sub hcH).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ x ∂volume, ‖f n x * (G n x - H x)‖ ≤ W x * K := by
    filter_upwards [hs n] with x hx
    rw [norm_mul]
    exact mul_le_mul hx (hdiff n x) (norm_nonneg _) ((abs_nonneg _).trans hx)
  have hzero : Tendsto (fun n ↦ ∫ x, f n x * (G n x - H x)) atTop (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ := (volume : Measure ℂ)) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun x ↦ W x * K) hme (hw.mul_const _) hdom
    filter_upwards [ae_all_iff.mpr hs] with x hx
    apply squeeze_zero_norm (fun n ↦ (norm_mul ..).le.trans
      (mul_le_mul_of_nonneg_right (hx n) (norm_nonneg _)))
    simpa using (((hlim x).sub_const (H x)).norm.const_mul (W x))
  have hiH (n : ℕ) : Integrable (fun x ↦ f n x * H x) := by
    apply (hw.mul_const ((∫ y, |b y|) * B)).mono' ((hf n).mul hcH.aestronglyMeasurable)
    filter_upwards [hs n] with x hx
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul hx (hH x) (norm_nonneg _) ((abs_nonneg _).trans hx)
  have htend := hzero.add (hweakf H hcH ⟨_,hH⟩)
  simp only [zero_add] at htend
  apply htend.congr
  intro n
  rw [← integral_add ((hw.mul_const K).mono' (hme n) (hdom n)) (hiH n)]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [Pi.add_apply, G, H]; ring)

/-- For locally bounded rows localized by test functions, a uniform translation
estimate on their determinants upgrades weak convergence of the entries to
convergence of the determinant pairing. -/
theorem tendsto_integral_det_of_translation_bound
    (F : Fin 2 → Fin 2 → ℕ → ℂ → ℝ) (A : Fin 2 → Fin 2 → ℂ → ℝ)
    {W : ℂ → ℝ} (hW : Integrable W) (hF : ∀ i j n, MemLp (F i j n) 2 volume)
    (hA : ∀ i j, MemLp (A i j) 2 volume ∧ Integrable (A i j))
    (hdom : ∀ i j n, ∀ᵐ x ∂volume, |F i j n x| ≤ W x)
    (hweak : ∀ i j (ψ : ℂ → ℝ), Continuous ψ → (∃ B : ℝ, ∀ x, |ψ x| ≤ B) →
      Tendsto (fun n ↦ ∫ x, F i j n x * ψ x) atTop (𝓝 (∫ x, A i j x * ψ x)))
    {C : ℝ} (hC : 0 ≤ C)
    (htranslate : ∀ n h, |(∫ x, F 0 0 n x * F 1 1 n (x+h) - F 0 1 n x * F 1 0 n (x+h)) -
      (∫ x, F 0 0 n x * F 1 1 n x - F 0 1 n x * F 1 0 n x)| ≤ C * ‖h‖) :
    Tendsto (fun n ↦ ∫ x, F 0 0 n x * F 1 1 n x - F 0 1 n x * F 1 0 n x) atTop
      (𝓝 (∫ x, A 0 0 x * A 1 1 x - A 0 1 x * A 1 0 x)) := by
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
    ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hr : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let pairing (t : ℕ) (f g : ℂ → ℝ) := ∫ x, f x * (g ⋆[lsmul ℝ ℝ, volume] (φ t).normed volume) x
  let D (X : Fin 2 → Fin 2 → ℂ → ℝ) := ∫ x, X 0 0 x * X 1 1 x - X 0 1 x * X 1 0 x
  let S (t : ℕ) (X : Fin 2 → Fin 2 → ℂ → ℝ) := pairing t (X 0 0) (X 1 1) - pairing t (X 0 1) (X 1 0)
  let X (n : ℕ) (i j : Fin 2) := F i j n
  have hlim (t : ℕ) : Tendsto (fun n ↦ S t (X n)) atTop (𝓝 (S t A)) := by
    have H (i j k l : Fin 2) : Tendsto (fun n ↦ pairing t (F i j n) (F k l n)) atTop
        (𝓝 (pairing t (A i j) (A k l))) :=
      tendsto_pairing_fixed_kernel hW (fun n ↦ (hF i j n).aestronglyMeasurable)
        (fun n ↦ (hF k l n).aestronglyMeasurable) (hdom i j) (hdom k l)
        (hA k l).2 (hweak i j) (hweak k l) (φ t).hasCompactSupport_normed
        ((φ t).contDiff_normed (n := ⊤)).continuous
    exact (H 0 0 1 1).sub (H 0 1 1 0)
  have herr (n t : ℕ) : dist (D (X n)) (S t (X n)) ≤ C * (φ t).rOut := by
    rw [dist_comm, Real.dist_eq]
    exact abs_mollified_det_sub_le _ _ _ _ (hF 0 0 n) (hF 0 1 n) (hF 1 0 n) (hF 1 1 n)
      hC (htranslate n) (φ t)
  have htarget : Tendsto (fun t ↦ S t A) atTop (𝓝 (D A)) := by
    have H (i j k l : Fin 2) : Tendsto (fun t ↦ pairing t (A i j) (A k l)) atTop
        (𝓝 (∫ x, A i j x * A k l x)) :=
      tendsto_pairing_mollifier_of_holder (hA i j).1 (hA k l).1 (by norm_num) (by norm_num) φ hr
    have hD : D A = (∫ x, A 0 0 x * A 1 1 x) - ∫ x, A 0 1 x * A 1 0 x :=
      integral_sub ((hA 0 0).1.integrable_mul (hA 1 1).1) ((hA 0 1).1.integrable_mul (hA 1 0).1)
    rw [hD]
    exact (H 0 0 1 1).sub (H 0 1 1 0)
  change Tendsto (fun n ↦ D (X n)) atTop (𝓝 (D A))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  have hc : Tendsto (fun t ↦ C * (φ t).rOut) atTop (𝓝 0) := by simpa using hr.const_mul C
  obtain ⟨t,ht,ht'⟩ := ((hc.eventually (gt_mem_nhds hε')).and
    ((Metric.tendsto_nhds.mp htarget) _ hε')).exists
  filter_upwards [(Metric.tendsto_nhds.mp (hlim t)) _ hε'] with n hn
  have h := dist_triangle4 (D (X n)) (S t (X n)) (S t A) (D A)
  change C * (φ t).rOut < ε / 3 at ht
  change dist (S t A) (D A) < ε / 3 at ht'
  change dist (S t (X n)) (S t A) < ε / 3 at hn
  linarith [herr n t]

end CriticalPoint
