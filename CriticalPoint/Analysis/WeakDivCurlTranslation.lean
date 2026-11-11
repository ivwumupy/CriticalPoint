module

public import CriticalPoint.Analysis.PlanarDivCurlTranslation
public import CriticalPoint.Analysis.PlanarDivergenceMollification
import Mathlib.Tactic

/-! The determinant translation estimate for bounded rows with integrable weak divergence. -/

public section
open MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace CriticalPoint

private theorem integral_mul_translate_tendsto
    {F G : ℕ → ℂ → ℝ} {f g : ℂ → ℝ} {B : ℝ}
    (hF : ∀ n, Integrable (F n)) (hG : ∀ n, Integrable (G n))
    (hf : Integrable f) (hg : Integrable g)
    (hfB : ∀ᵐ x ∂volume, |f x| ≤ B) (hGB : ∀ n x, |G n x| ≤ B)
    (hFl : Tendsto (fun n ↦ eLpNorm (F n - f) 1 volume) atTop (𝓝 0))
    (hGl : Tendsto (fun n ↦ eLpNorm (G n - g) 1 volume) atTop (𝓝 0)) (h : ℂ) :
    Tendsto (fun n ↦ ∫ x, F n x * G n (x+h)) atTop (𝓝 (∫ x, f x * g (x+h))) := by
  let S := fun x : ℂ ↦ x + h
  have hs : MeasurePreserving S volume volume := measurePreserving_add_right volume h
  have hmaj : Tendsto (fun n ↦ ENNReal.ofReal B *
      (eLpNorm (F n - f) 1 volume + eLpNorm (G n - g) 1 volume)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B)
      (hFl.add hGl) (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_integral_of_L1' _ (.of_forall fun n ↦ (hF n).mul_bdd
    (hs.integrable_comp_of_integrable (hG n)).aestronglyMeasurable (.of_forall fun x ↦ hGB n (S x)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj (fun _ ↦ bot_le)
  intro n
  let X := F n - f
  let Y := (G n - g) ∘ S
  let Z := (fun x ↦ ‖X x‖) + (fun x ↦ ‖Y x‖)
  have hXm : AEStronglyMeasurable X volume := ((hF n).sub hf).aestronglyMeasurable
  have hYm : AEStronglyMeasurable Y volume :=
    (hs.integrable_comp_of_integrable ((hG n).sub hg)).aestronglyMeasurable
  have hZ := eLpNorm_add_le (μ := (volume : Measure ℂ))
    (f := fun x ↦ ‖X x‖) (g := fun x ↦ ‖Y x‖) (le_rfl : (1 : ℝ≥0∞) ≤ 1)
  rw [eLpNorm_norm X hXm, eLpNorm_norm Y hYm,
    eLpNorm_comp_measurePreserving ((hG n).sub hg).aestronglyMeasurable hs] at hZ
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := Z) (c := B)
    (((hF n).aestronglyMeasurable.mul (hs.integrable_comp_of_integrable (hG n)).aestronglyMeasurable).sub
      (hf.aestronglyMeasurable.mul (hs.integrable_comp_of_integrable hg).aestronglyMeasurable)) ?_ 1)
    (mul_le_mul_right hZ _)
  filter_upwards [hfB] with x hx
  change ‖F n x * G n (S x) - f x * g (S x)‖ ≤
    B * ‖‖F n x - f x‖ + ‖G n (S x) - g (S x)‖‖
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_add]
  calc
    _ = ‖G n (S x) * (F n x - f x) + f x * (G n (S x) - g (S x))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le ..).trans (by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hGB n _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))

/-- Translation of one row in the determinant changes its integral by at most
the translation length times a bound on the entries and the divergence masses. -/
theorem abs_integral_det_translate_sub_le_of_weak_divergence {p q a b d e : ℂ → ℝ}
    (hp : Integrable p) (hq : Integrable q) (ha : Integrable a) (hb : Integrable b)
    (hd : Integrable d) (he : Integrable e)
    (hpc : HasCompactSupport p) (hqc : HasCompactSupport q)
    (hac : HasCompactSupport a) (hbc : HasCompactSupport b)
    {B : ℝ} (hB : ∀ᵐ x ∂volume, |p x| ≤ B ∧ |q x| ≤ B ∧ |a x| ≤ B ∧ |b x| ≤ B)
    (hdiv₁ : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤,
      (∫ x, p x * fderiv ℝ (ψ : ℂ → ℝ) x 1 + q x * fderiv ℝ (ψ : ℂ → ℝ) x Complex.I) =
        -(∫ x, d x * ψ x))
    (hdiv₂ : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤,
      (∫ x, a x * fderiv ℝ (ψ : ℂ → ℝ) x 1 + b x * fderiv ℝ (ψ : ℂ → ℝ) x Complex.I) =
        -(∫ x, e x * ψ x)) (h : ℂ) :
    |(∫ x, p x * b (x+h) - q x * a (x+h)) - (∫ x, p x * b x - q x * a x)| ≤
      2 * B * ‖h‖ * ((∫ x, |d x|) + ∫ x, |e x|) := by
  obtain ⟨P,Q,hPQ,hP,hQ⟩ := exists_smooth_rows_of_weak_divergence hp hq hd hpc hqc
    (hB.mono fun _ H ↦ H.1) (hB.mono fun _ H ↦ H.2.1) hdiv₁
  obtain ⟨A,C,hAC,hA,hC⟩ := exists_smooth_rows_of_weak_divergence ha hb he hac hbc
    (hB.mono fun _ H ↦ H.2.2.1) (hB.mono fun _ H ↦ H.2.2.2) hdiv₂
  have hPi (n) : Integrable (P n) := (hPQ n).1.continuous.integrable_of_hasCompactSupport (hPQ n).2.2.1
  have hQi (n) : Integrable (Q n) := (hPQ n).2.1.continuous.integrable_of_hasCompactSupport (hPQ n).2.2.2.1
  have hAi (n) : Integrable (A n) := (hAC n).1.continuous.integrable_of_hasCompactSupport (hAC n).2.2.1
  have hCi (n) : Integrable (C n) := (hAC n).2.1.continuous.integrable_of_hasCompactSupport (hAC n).2.2.2.1
  have HB : 0 ≤ B := by obtain ⟨x,hx⟩ := hB.exists; exact (abs_nonneg _).trans hx.1
  have hlim (v : ℂ) : Tendsto (fun n ↦ ∫ x, P n x * C n (x+v) - Q n x * A n (x+v))
      atTop (𝓝 (∫ x, p x * b (x+v) - q x * a (x+v))) := by
    let S := fun x : ℂ ↦ x+v
    have hs : MeasurePreserving S volume volume := measurePreserving_add_right volume v
    have hc (n x) := ((hAC n).2.2.2.2.1 x).2
    have haz (n x) := ((hAC n).2.2.2.2.1 x).1
    have h₁ := integral_mul_translate_tendsto hPi hCi hp hb (hB.mono fun _ H ↦ H.1) hc hP hC v
    have h₂ := integral_mul_translate_tendsto hQi hAi hq ha (hB.mono fun _ H ↦ H.2.1) haz hQ hA v
    change Tendsto _ _ (𝓝 (∫ x, p x * (b ∘ S) x - q x * (a ∘ S) x))
    rw [integral_sub (hp.mul_bdd (hs.integrable_comp_of_integrable hb).aestronglyMeasurable
        (hs.quasiMeasurePreserving.ae (hB.mono fun _ H ↦ H.2.2.2)))
      (hq.mul_bdd (hs.integrable_comp_of_integrable ha).aestronglyMeasurable
        (hs.quasiMeasurePreserving.ae (hB.mono fun _ H ↦ H.2.2.1)))]
    exact (h₁.sub h₂).congr (fun n ↦ (integral_sub
      ((hPi n).mul_bdd (hs.integrable_comp_of_integrable (hCi n)).aestronglyMeasurable (.of_forall fun x ↦ hc n (S x)))
      ((hQi n).mul_bdd (hs.integrable_comp_of_integrable (hAi n)).aestronglyMeasurable (.of_forall fun x ↦ haz n (S x)))).symm)
  apply le_of_tendsto' (((hlim h).sub (by simpa using hlim 0)).abs)
  intro n
  have H := abs_integral_det_translate_sub_le (hPQ n).1 (hPQ n).2.1 (hAC n).1 (hAC n).2.1
    (hPQ n).2.2.1 (hPQ n).2.2.2.1 (hAC n).2.2.1 (hAC n).2.2.2.1
    (fun x ↦ ⟨((hPQ n).2.2.2.2.1 x).1, ((hPQ n).2.2.2.2.1 x).2, (hAC n).2.2.2.2.1 x⟩) h
  exact H.trans (mul_le_mul_of_nonneg_left (add_le_add (hPQ n).2.2.2.2.2 (hAC n).2.2.2.2.2)
    (by positivity))

end CriticalPoint
