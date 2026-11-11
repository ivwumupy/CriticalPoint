module

public import CriticalPoint.Analysis.PlanarDilationDeterminant
public import CriticalPoint.Analysis.WeakLogEndSystem
import CriticalPoint.Analysis.LpWeakSubsequence
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Tactic

/-! Local weak compactness of the gradients of the centered dilations in Proposition 6.8. -/

public noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace CriticalPoint

private instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
private instance : Fact ((3 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
private instance : Fact ((1 : ℝ≥0∞) ≤ 3 / 2) := ⟨by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num⟩
private instance : ENNReal.HolderConjugate (3 / 2) 3 := by
  rw [ENNReal.holderConjugate_iff,
    ENNReal.inv_div (by norm_num) (by norm_num), ← one_div, ← ENNReal.add_div]
  norm_num [ENNReal.div_self]

/-- Simultaneous weak extraction of the real components on the increasing disks. -/
private theorem disk_weak_components
    (F : ℕ → Fin 2 → ℕ → ℂ → ℝ)
    (hB : ∀ n : ℕ, ∃ B : ℝ, ∀ i j, eLpNorm (F n i j) (3/2) (dilationDiskMeasure n)
      ≤ ENNReal.ofReal B) :
    ∃ (k : ℕ → ℕ) (g : ℕ → Fin 2 → ℂ → ℝ), StrictMono k ∧
      ∀ n i, MemLp (g n i) (3/2) (dilationDiskMeasure n) ∧
      ∀ ψ : ℂ → ℝ, MemLp ψ 3 (dilationDiskMeasure n) → Tendsto
        (fun j ↦ ∫ z, F n i (k j) z * ψ z ∂dilationDiskMeasure n) atTop
        (𝓝 (∫ z, g n i z * ψ z ∂dilationDiskMeasure n)) := by
  choose B hB using hB
  let T := ℕ × Fin 2
  let μ (t : T) := dilationDiskMeasure t.1
  let V (t : T) := Lp ℝ 3 (μ t)
  let W (t : T) := Lp ℝ (3/2) (μ t)
  let P (t : T) : W t →L[ℝ] StrongDual ℝ (V t) :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (μ t) (3/2) 3
  have hf (t : T) (j : ℕ) : MemLp (F t.1 t.2 j) (3/2) (μ t) :=
    (hB _ _ _).trans_lt ENNReal.ofReal_lt_top
  let f (t : T) (j : ℕ) : W t := (hf t j).toLp (F t.1 t.2 j)
  let C (t : T) := (ENNReal.ofReal (B t.1)).toReal
  have hnorm (t : T) (j : ℕ) : ‖f t j‖ ≤ C t := by
    exact (Lp.norm_toLp ..).le.trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB _ _ _))
  let S (t : T) : Set (WeakDual ℝ (V t)) :=
    WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ (V t)) (‖P t‖ * C t)
  have hc (t : T) : IsCompact (S t) := WeakDual.isCompact_closedBall ..
  let (t : T) : CompactSpace (S t) := isCompact_iff_compactSpace.mp (hc t)
  let (t : T) : TopologicalSpace.MetrizableSpace (S t) :=
    WeakDual.metrizable_of_isCompact ℝ (V t) (S t) (hc t)
  let a (j : ℕ) (t : T) : S t := ⟨StrongDual.toWeakDual (P t (f t j)), by
    change dist (P t (f t j)) 0 ≤ _
    rw [dist_zero_right]
    exact ((P t).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hnorm t j) (norm_nonneg _))⟩
  obtain ⟨l, k, hk, hkl⟩ := CompactSpace.tendsto_subseq a
  have hev (t : T) (ψ : V t) : Tendsto (fun j ↦ ∫ z, f t (k j) z * ψ z ∂μ t)
      atTop (𝓝 ((l t).val ψ)) := by
    have hl := (continuous_subtype_val.tendsto _).comp (((continuous_apply t).tendsto _).comp hkl)
    have h := ((WeakDual.eval_continuous ψ).tendsto _).comp hl
    apply h.congr
    intro j
    change P t (f t (k j)) ψ = _
    rw [show P t = (ContinuousLinearMap.mul ℝ ℝ).lpPairing (μ t) (3/2) 3 from rfl,
      ContinuousLinearMap.lpPairing_eq_integral]
    rfl
  have hrep (t : T) : ∃ G : W t, ∀ ψ : V t, (l t).val ψ = ∫ z, G z * ψ z ∂μ t := by
    obtain ⟨p,hp,G,hG⟩ := exists_weakLp_threeHalves_subsequence (f t ∘ k) (fun j ↦ hnorm t _)
    refine ⟨G,fun ψ ↦ tendsto_nhds_unique ((hev t ψ).comp hp.tendsto_atTop) ?_⟩
    simpa only [Function.comp_def, mul_comm] using hG ψ
  choose G hG using hrep
  refine ⟨k,fun n i ↦ G (n,i),hk,fun n i ↦ ⟨Lp.memLp _, fun ψ hψ ↦ ?_⟩⟩
  let t : T := (n,i)
  let q : V t := hψ.toLp ψ
  have h := hev t q
  rw [hG] at h
  have hl : (∫ z, G t z * q z ∂μ t) = ∫ z, G t z * ψ z ∂μ t :=
    integral_congr_ae (EventuallyEq.rfl.mul hψ.coeFn_toLp)
  rw [hl] at h
  exact h.congr (fun j ↦ integral_congr_ae ((hf t (k j)).coeFn_toLp.mul hψ.coeFn_toLp))

private theorem tendsto_scalar_test {μ : Measure ℂ} {f : ℕ → ℂ → ℝ} {w h : ℂ → ℝ}
    (hf : ∀ j, Integrable (f j) μ) (hw : Integrable w μ)
    (hh : AEStronglyMeasurable h μ) {B : ℝ} (hb : ∀ z, ‖h z‖ ≤ B)
    (hlim : Tendsto (fun j ↦ eLpNorm (f j - w) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ z, f j z * h z ∂μ) atTop (𝓝 (∫ z, w z * h z ∂μ)) := by
  apply tendsto_integral_of_L1' _ (.of_forall fun j ↦ (hf j).mul_bdd hh (.of_forall hb))
  have hmaj : Tendsto (fun j ↦ ENNReal.ofReal B * eLpNorm (f j - w) 1 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) hlim
      (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj (fun _ ↦ bot_le)
  intro j
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (((hf j).aestronglyMeasurable.mul hh).sub (hw.aestronglyMeasurable.mul hh))
  filter_upwards with z
  change ‖f j z * h z - w z * h z‖ ≤ B * ‖f j z - w z‖
  rw [← sub_mul,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

/-- The weak gradient limit and all its pairings on each disk, extracted along a
common subsequence while preserving the original strong scalar limit. -/
theorem exists_dilation_disk_weak_gradients
    (f : ℕ → ℂ → ℝ) (H : ℕ → ℂ → ℂ) (w : ℂ → ℝ)
    (hf : ∀ n j : ℕ, Integrable (f j) (dilationDiskMeasure n))
    (hw : ∀ n : ℕ, Integrable w (dilationDiskMeasure n))
    (hlim : ∀ n : ℕ, Tendsto (fun j ↦ eLpNorm (f j - w) 1 (dilationDiskMeasure n)) atTop (𝓝 0))
    (hB : ∀ n : ℕ, ∃ B : ℝ, ∀ j, eLpNorm (H j) (3/2) (dilationDiskMeasure n) ≤ ENNReal.ofReal B)
    (hd : ∀ n j : ℕ, HasLogEndWeakGradient (dilationDiskOpen n) (f j) (H j)) :
    ∃ (k : ℕ → ℕ) (G : ℕ → ℂ → ℂ), StrictMono k ∧ ∀ n : ℕ,
      MemLp (G n) (3/2) (dilationDiskMeasure n) ∧
      HasLogEndWeakGradient (dilationDiskOpen n) w (G n) ∧
      ∀ (v : ℂ) (ψ : ℂ → ℝ), MemLp ψ 3 (dilationDiskMeasure n) →
        Tendsto (fun j ↦ ∫ z, inner ℝ (H (k j) z) v * ψ z ∂dilationDiskMeasure n) atTop
          (𝓝 (∫ z, inner ℝ (G n z) v * ψ z ∂dilationDiskMeasure n)) := by
  let L (i : Fin 2) : ℂ →L[ℝ] ℝ := if i = 0 then Complex.reCLM else Complex.imCLM
  let F (i : Fin 2) (j : ℕ) (z : ℂ) := L i (H j z)
  choose B hB using hB
  have hH (n j : ℕ) : MemLp (H j) (3/2) (dilationDiskMeasure n) :=
    (hB n j).trans_lt ENNReal.ofReal_lt_top
  have hF (n : ℕ) (i : Fin 2) (j : ℕ) : MemLp (F i j) (3/2) (dilationDiskMeasure n) :=
    (hH n j).continuousLinearMap_comp _
  have hb (n : ℕ) (i : Fin 2) (j : ℕ) :
      eLpNorm (F i j) (3/2) (dilationDiskMeasure n) ≤ ENNReal.ofReal (B n) := by
    apply le_trans _ (hB n j)
    apply eLpNorm_mono (hF n i j).aestronglyMeasurable
    intro z
    fin_cases i
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  obtain ⟨k,d,hk,h⟩ := disk_weak_components (fun _ i j ↦ F i j) (fun n ↦ ⟨B n,hb n⟩)
  let G (n : ℕ) (z : ℂ) := Complex.mk (d n 0 z) (d n 1 z)
  have he (n : ℕ) : G n = fun z ↦ Complex.ofRealCLM (d n 0 z) +
      (Complex.ofRealCLM (d n 1 z)) * Complex.I := by
    funext z
    exact (Complex.re_add_im (G n z)).symm
  have hG (n : ℕ) : MemLp (G n) (3/2) (dilationDiskMeasure n) := by
    rw [he]
    exact (((h n 0).1.continuousLinearMap_comp Complex.ofRealCLM).add
      (((h n 1).1.continuousLinearMap_comp Complex.ofRealCLM).mul_const Complex.I))
  have hpair (n : ℕ) (v : ℂ) (ψ : ℂ → ℝ) (hψ : MemLp ψ 3 (dilationDiskMeasure n)) :
      Tendsto (fun j ↦ ∫ z, inner ℝ (H (k j) z) v * ψ z ∂dilationDiskMeasure n) atTop
        (𝓝 (∫ z, inner ℝ (G n z) v * ψ z ∂dilationDiskMeasure n)) := by
    let μ := dilationDiskMeasure n
    have form (A : ℂ → ℂ) (hA : MemLp A (3/2) μ) :
        (∫ z, inner ℝ (A z) v * ψ z ∂μ) = v.re * (∫ z, (A z).re * ψ z ∂μ) +
          v.im * (∫ z, (A z).im * ψ z ∂μ) := by
      have hr := (hA.continuousLinearMap_comp Complex.reCLM).integrable_mul hψ
      have hi := (hA.continuousLinearMap_comp Complex.imCLM).integrable_mul hψ
      change Integrable (fun z ↦ (A z).re * ψ z) μ at hr
      change Integrable (fun z ↦ (A z).im * ψ z) μ at hi
      calc
        _ = ∫ z, v.re * ((A z).re * ψ z) + v.im * ((A z).im * ψ z) ∂μ := by
          apply integral_congr_ae
          filter_upwards with z
          simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        _ = _ := by rw [integral_add (hr.const_mul _) (hi.const_mul _),
                          integral_const_mul, integral_const_mul]
    have h₀ := (h n 0).2 ψ hψ
    have h₁ := (h n 1).2 ψ hψ
    rw [form _ (hG n)]
    apply ((h₀.const_mul v.re).add (h₁.const_mul v.im)).congr
    intro j
    exact (form _ (hH n (k j))).symm
  refine ⟨k,G,hk,fun n ↦ ⟨hG n,?_,hpair n⟩⟩
  intro v ψ
  let D (z : ℂ) := fderiv ℝ (ψ : ℂ → ℝ) z v
  have hDc : Continuous D := (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨A,hA⟩ := (ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v).exists_bound_of_continuous hDc
  have hl := tendsto_scalar_test (fun j ↦ hf n (k j)) (hw n) hDc.aestronglyMeasurable hA
    ((hlim n).comp hk.tendsto_atTop)
  have hr := (hpair n v ψ (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport)).neg
  exact tendsto_nhds_unique hl (hr.congr fun j ↦ (hd n (k j) v ψ).symm)

end CriticalPoint
