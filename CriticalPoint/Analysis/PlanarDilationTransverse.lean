module

public import CriticalPoint.Analysis.WeakLogEndSystem
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import CriticalPoint.Analysis.PlanarDivergenceProduct
import CriticalPoint.Analysis.LpWeakSubsequence
import CriticalPoint.Analysis.WeakLpProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic

/-! Transverse rigidity for the weighted complementary tensors on a disk, §4.3. -/

public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace CriticalPoint
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

local instance : Fact ((1 : ℝ≥0∞) ≤ 3 / 2) := ⟨by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num⟩
local instance : ENNReal.HolderConjugate (3 : ℝ≥0∞) (3 / 2) := by
  rw [ENNReal.holderConjugate_iff,
    ENNReal.inv_div (by norm_num) (by norm_num), ← one_div, ← ENNReal.add_div]
  norm_num [ENNReal.div_self]

private theorem moving_pairing
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {fseq dseq : ℕ → α → ℝ} {f d ψ : α → ℝ}
    (hψ : MemLp ψ ⊤ μ)
    (hfs : ∀ l, MemLp (fseq l) 3 μ) (hf : MemLp f 3 μ)
    (hfc : Tendsto (fun l ↦ eLpNorm (fseq l - f) 3 μ) atTop (𝓝 0))
    (hds : ∀ l, MemLp (dseq l) (3 / 2) μ) (hd : MemLp d (3 / 2) μ)
    {B : ℝ} (hb : ∀ l, eLpNorm (dseq l) (3 / 2) μ ≤ ENNReal.ofReal B)
    (hw : ∀ η : α → ℝ, MemLp η 3 μ →
      Tendsto (fun l ↦ ∫ x, η x * dseq l x ∂μ) atTop (𝓝 (∫ x, η x * d x ∂μ))) :
    Tendsto (fun l ↦ ∫ x, fseq l x * dseq l x * ψ x ∂μ) atTop
      (𝓝 (∫ x, f x * d x * ψ x ∂μ)) := by
  let a l x := fseq l x * ψ x
  let b x := f x * ψ x
  have ha l : MemLp (a l) 3 μ := (hfs l).mul hψ
  have hbm : MemLp b 3 μ := hf.mul hψ
  have hac : Tendsto (fun l ↦ eLpNorm (a l - b) 3 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun l ↦ ENNReal.ofReal (lpNorm ψ ⊤ μ) * eLpNorm (fseq l - f) 3 μ)
        atTop (𝓝 0) by simpa using
          ENNReal.Tendsto.const_mul hfc (a := ENNReal.ofReal (lpNorm ψ ⊤ μ)) (Or.inr ENNReal.ofReal_ne_top))
      (fun _ ↦ bot_le) (fun l ↦ ?_)
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((ha l).sub hbm).aestronglyMeasurable
    filter_upwards [ae_le_lpNorm_exponent_top hψ] with x hx
    change ‖fseq l x * ψ x - f x * ψ x‖ ≤ lpNorm ψ ⊤ μ * ‖fseq l x - f x‖
    rw [← sub_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let F l := (ha l).toLp (a l)
  let F₀ := hbm.toLp b
  let D l := (hds l).toLp (dseq l)
  let D₀ := hd.toLp d
  have hF : Tendsto F atTop (𝓝 F₀) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr hac
  have hlim := tendsto_integral_mul_of_strongLp_weakLp (wSeq := D) (w := D₀)
    hF (fun η ↦ ?_) (C := (ENNReal.ofReal B).toReal) (fun l ↦ ?_)
  · have eq (n : ℕ) : (∫ x, F n x * D n x ∂μ) = ∫ x, fseq n x * dseq n x * ψ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [(ha n).coeFn_toLp, (hds n).coeFn_toLp] with x h₁ h₂
      change (ha n).toLp (a n) x * (hds n).toLp (dseq n) x = _
      rw [h₁, h₂]
      dsimp only [a]
      ring
    have eq₀ : (∫ x, F₀ x * D₀ x ∂μ) = ∫ x, f x * d x * ψ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hbm.coeFn_toLp, hd.coeFn_toLp] with x h₁ h₂
      change hbm.toLp b x * hd.toLp d x = _
      rw [h₁, h₂]
      dsimp only [b]
      ring
    simpa only [eq, eq₀] using hlim
  · have eQ (g : α → ℝ) (hg : MemLp g (3/2) μ) :
        (∫ x, η x * hg.toLp g x ∂μ) = ∫ x, η x * g x ∂μ :=
      integral_congr_ae (EventuallyEq.rfl.mul hg.coeFn_toLp)
    simpa only [D, D₀, eQ] using hw η (Lp.memLp _)
  · rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb l)

/-- Uniform local norm bounds and convergence against the full dual test space. -/
structure HasBoundedWeakThreeHalvesLimit {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : ℕ → α → ℝ) (f : α → ℝ) : Prop where
  mem : ∀ l, MemLp (F l) (3/2) μ
  mem_limit : MemLp f (3/2) μ
  bound : ∃ B : ℝ, ∀ l, eLpNorm (F l) (3/2) μ ≤ ENNReal.ofReal B
  test : ∀ η : α → ℝ, MemLp η 3 μ →
    Tendsto (fun l ↦ ∫ x, η x * F l x ∂μ) atTop (𝓝 (∫ x, η x * f x ∂μ))

private theorem moving_test
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {fseq dseq : ℕ → α → ℝ} {f d ψ : α → ℝ}
    (hd : HasBoundedWeakThreeHalvesLimit μ dseq d) (hψ : MemLp ψ ⊤ μ)
    (hfs : ∀ l, MemLp (fseq l) 3 μ) (hf : MemLp f 3 μ)
    (hfc : Tendsto (fun l ↦ eLpNorm (fseq l - f) 3 μ) atTop (𝓝 0)) :
    Tendsto (fun l ↦ ∫ x, fseq l x * dseq l x * ψ x ∂μ) atTop
      (𝓝 (∫ x, f x * d x * ψ x ∂μ)) := by
  obtain ⟨B,hB⟩ := hd.bound
  exact moving_pairing hψ hfs hf hfc hd.mem hd.mem_limit hB hd.test

private theorem directional_test_top {Ω : TopologicalSpace.Opens ℂ}
    (v : ℂ) (ψ : TestFunction Ω ℝ ⊤) :
    MemLp (fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z v) ⊤ (volume.restrict (Ω : Set ℂ)) := by
  let δ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ v ψ
  have he : (δ : ℂ → ℝ) = fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z v := by
    ext z
    simp only [δ, TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)]
  rw [← he]
  exact δ.memLp_top

/-- Passage to the limit in the two products in (4.7). The sequence index is
shared by the unweighted complements, the weighted rows and their divergences. -/
theorem planar_complement_product_test_limit
    {Ω : TopologicalSpace.Opens ℂ} (e : Fin 2 → ℂ)
    {Vs : ℕ → ℂ → ℝ} {V : ℂ → ℝ}
    {Ps Ws : ℕ → Fin 2 → Fin 2 → ℂ → ℝ} {P W : Fin 2 → Fin 2 → ℂ → ℝ}
    {Ds : ℕ → Fin 2 → ℂ → ℝ} {D : Fin 2 → ℂ → ℝ}
    (hVs : ∀ l, MemLp (Vs l) 3 (volume.restrict (Ω : Set ℂ)))
    (hV : MemLp V 3 (volume.restrict (Ω : Set ℂ)))
    (hVc : Tendsto (fun l ↦ eLpNorm (Vs l - V) 3 (volume.restrict (Ω : Set ℂ))) atTop (𝓝 0))
    (hPs : ∀ l i j, MemLp (Ps l i j) 3 (volume.restrict (Ω : Set ℂ)))
    (hP : ∀ i j, MemLp (P i j) 3 (volume.restrict (Ω : Set ℂ)))
    (hPc : ∀ i j, Tendsto (fun l ↦ eLpNorm (Ps l i j - P i j) 3
      (volume.restrict (Ω : Set ℂ))) atTop (𝓝 0))
    (hWc : ∀ i j, HasBoundedWeakThreeHalvesLimit (volume.restrict (Ω : Set ℂ))
      (fun l ↦ Ws l i j) (W i j))
    (hDc : ∀ j, HasBoundedWeakThreeHalvesLimit (volume.restrict (Ω : Set ℂ))
      (fun l ↦ Ds l j) (D j))
    (hprod : ∀ l i (ψ : TestFunction Ω ℝ ⊤),
      (∑ j, ∫ z in (Ω : Set ℂ), Vs l z * Ws l i j z * fderiv ℝ (ψ : ℂ → ℝ) z (e j)) =
        -(∫ z in (Ω : Set ℂ), Vs l z * Ds l i z * ψ z) +
          2 * ∑ j, ∫ z in (Ω : Set ℂ), Ps l i j z * Ds l j z * ψ z) :
    ∀ i (ψ : TestFunction Ω ℝ ⊤),
      (∑ j, ∫ z in (Ω : Set ℂ), V z * W i j z * fderiv ℝ (ψ : ℂ → ℝ) z (e j)) =
        -(∫ z in (Ω : Set ℂ), V z * D i z * ψ z) +
          2 * ∑ j, ∫ z in (Ω : Set ℂ), P i j z * D j z * ψ z := by
  intro i ψ
  have hL := tendsto_finsetSum Finset.univ fun j _ ↦ moving_test (hWc i j)
    (directional_test_top (e j) ψ) hVs hV hVc
  have hmain := moving_test (hDc i) ψ.memLp_top hVs hV hVc
  have herr := tendsto_finsetSum Finset.univ fun j _ ↦ moving_test (hDc j)
    ψ.memLp_top (fun l ↦ hPs l i j) (hP i j) (hPc i j)
  exact tendsto_nhds_unique hL ((hmain.neg.add (herr.const_mul 2)).congr (fun l ↦ (hprod l i ψ).symm))

/-- For a uniformly bounded tensor entry on a disk, the weak Hilbert-space
tests also give the weak pairings at the divergence exponent. -/
theorem boundedWeakThreeHalvesLimit_of_bounded_weakL2
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {F : ℕ → α → ℝ} {f : α → ℝ} {B : ℝ} (hm : ∀ l, AEStronglyMeasurable (F l) μ)
    (hb : ∀ l, ∀ᵐ x ∂μ, ‖F l x‖ ≤ B) (hf : MemLp f 2 μ)
    (hweak : ∀ ψ : Lp ℝ 2 μ, Tendsto (fun l ↦ ∫ x, F l x * ψ x ∂μ) atTop
      (𝓝 (∫ x, f x * ψ x ∂μ))) : HasBoundedWeakThreeHalvesLimit μ F f := by
  have hp : (3/2 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  have hm' l : MemLp (F l) (3/2) μ := MemLp.of_bound (hm l) _ (hb l)
  refine ⟨hm',hf.mono_exponent hp,?_,?_⟩
  · let A := eLpNorm (fun _ : α ↦ B) (3/2) μ
    refine ⟨A.toReal, fun l ↦ ?_⟩
    rw [ENNReal.ofReal_toReal (show A ≠ ⊤ from (memLp_const B).eLpNorm_ne_top)]
    apply eLpNorm_mono_ae (hm l)
    exact (hb l).mono fun _ hx ↦ hx.trans (le_abs_self B)
  · intro η hη
    have hη₂ := hη.mono_exponent (show (2 : ℝ≥0∞) ≤ 3 by norm_num)
    have h (g : α → ℝ) : (∫ x, g x * hη₂.toLp η x ∂μ) = ∫ x, η x * g x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hη₂.coeFn_toLp] with x hx
      rw [hx,mul_comm]
    simpa only [h] using hweak (hη₂.toLp η)

/-- On a fixed disk both rows of the divergences can be extracted along the
same subsequence, preserving all convergence already obtained there. -/
theorem exists_planar_divergence_weak_subsequence
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [MeasureTheory.IsSeparable μ]
    {D : ℕ → Fin 2 → α → ℝ}
    (hm : ∀ l j, MemLp (D l j) (3/2) μ)
    {B : ℝ} (hb : ∀ l j, eLpNorm (D l j) (3/2) μ ≤ ENNReal.ofReal B) :
    ∃ (k : ℕ → ℕ) (d : Fin 2 → α → ℝ), StrictMono k ∧
      ∀ j, HasBoundedWeakThreeHalvesLimit μ (fun l ↦ D (k l) j) (d j) := by
  let V (j : Fin 2) (l : ℕ) := (hm l j).toLp (D l j)
  have hn (j l) : ‖V j l‖ ≤ (ENNReal.ofReal B).toReal := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb ..)
  obtain ⟨k, hk, a, ha⟩ := exists_weakLp_threeHalves_subsequence (V 0) (hn 0)
  obtain ⟨q, hq, b, hb'⟩ := exists_weakLp_threeHalves_subsequence (V 1 ∘ k)
    (fun l ↦ hn 1 (k l))
  let C : Fin 2 → Lp ℝ (3/2) μ := ![a,b]
  refine ⟨k ∘ q, fun j ↦ C j, hk.comp hq, fun j ↦ ⟨fun l ↦ hm _ _,Lp.memLp _,
    ⟨B,fun _ ↦ hb _ _⟩,?_⟩⟩
  intro η hη
  have h (ψ : Lp ℝ 3 μ) : Tendsto (fun l ↦ ∫ x, ψ x * V j (k (q l)) x ∂μ) atTop
      (𝓝 (∫ x, ψ x * C j x ∂μ)) := by
    fin_cases j
    · exact (ha ψ).comp hq.tendsto_atTop
    · exact hb' ψ
  have h₀ (l : ℕ) : (∫ x, (hη.toLp η) x * V j l x ∂μ) = ∫ x, η x * D l j x ∂μ :=
    integral_congr_ae (hη.coeFn_toLp.mul (hm l j).coeFn_toLp)
  have h₁ : (∫ x, (hη.toLp η) x * C j x ∂μ) = ∫ x, η x * C j x ∂μ :=
    integral_congr_ae (hη.coeFn_toLp.mul EventuallyEq.rfl)
  simpa only [h₀,h₁,Function.comp_apply] using h (hη.toLp η)

private theorem ae_zero_of_planar_tests
    {Ω : TopologicalSpace.Opens ℂ} {f : ℂ → ℝ}
    (hi : IntegrableOn f (Ω : Set ℂ)) (h : ∀ ψ : TestFunction Ω ℝ ⊤,
      (∫ x in (Ω : Set ℂ), f x * ψ x) = 0) : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), f x = 0 := by
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
  apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
  intro ψ hψ hc hs
  let t : TestFunction Ω ℝ ⊤ := ⟨ψ,hψ,hc,hs⟩
  change (∫ x, ψ x * f x) = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set ℂ))
    (fun x hx ↦ show ψ x * f x = 0 by rw [show ψ x = 0 from t.zero_on_compl hx, zero_mul])]
  have ht := h t
  change (∫ x in (Ω : Set ℂ), f x * ψ x) = 0 at ht
  simpa only [mul_comm] using ht

private theorem tested_row_integral {Ω : TopologicalSpace.Opens ℂ}
    {A : Fin 2 → ℂ → ℝ} (hA : ∀ j, IntegrableOn (A j) (Ω : Set ℂ))
    (ψ : TestFunction Ω ℝ ⊤) :
    (∫ x in (Ω : Set ℂ), (∑ j, A j x) * ψ x) =
      ∑ j, ∫ x in (Ω : Set ℂ), A j x * ψ x := by
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum _ (fun j _ ↦ (hA j).mul_of_top_left ψ.memLp_top)

private theorem row_ae_iff_tested
    {Ω : TopologicalSpace.Opens ℂ} {A B : Fin 2 → ℂ → ℝ}
    (hA : ∀ j, IntegrableOn (A j) (Ω : Set ℂ))
    (hB : ∀ j, IntegrableOn (B j) (Ω : Set ℂ)) :
    (∀ᵐ x ∂volume.restrict (Ω : Set ℂ), (∑ j, A j x) = -2 * ∑ j, B j x) ↔
      ∀ ψ : TestFunction Ω ℝ ⊤,
        (∑ j, ∫ x in (Ω : Set ℂ), A j x * ψ x) =
          -2 * ∑ j, ∫ x in (Ω : Set ℂ), B j x * ψ x := by
  let f (x : ℂ) := ∑ j, A j x
  let g (x : ℂ) := ∑ j, B j x
  have hf : IntegrableOn f (Ω : Set ℂ) := integrable_finsetSum _ (fun j _ ↦ hA j)
  have hg : IntegrableOn g (Ω : Set ℂ) := integrable_finsetSum _ (fun j _ ↦ hB j)
  constructor
  · intro h ψ
    rw [← tested_row_integral hA ψ, ← tested_row_integral hB ψ, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx,mul_assoc]
  · intro h
    have H := ae_zero_of_planar_tests (hf.add (hg.const_mul 2)) (fun ψ ↦ ?_)
    · filter_upwards [H] with x hx
      change f x + 2 * g x = 0 at hx
      change f x = -2 * g x
      linarith
    have k := h ψ
    rw [← tested_row_integral hA ψ, ← tested_row_integral hB ψ] at k
    change (∫ x in (Ω : Set ℂ), (f x + 2 * g x) * ψ x) = 0
    simp_rw [add_mul,mul_assoc (2 : ℝ)]
    have h₁ : IntegrableOn (fun x ↦ f x * ψ x) (Ω : Set ℂ) := hf.mul_of_top_left ψ.memLp_top
    have h₂ : IntegrableOn (fun x ↦ g x * ψ x) (Ω : Set ℂ) := hg.mul_of_top_left ψ.memLp_top
    rw [integral_add h₁ (h₂.const_mul 2),
      integral_const_mul]
    change (∫ x in (Ω : Set ℂ), f x * ψ x) = -2 * (∫ x in (Ω : Set ℂ), g x * ψ x) at k
    linarith

/-- For a row with an actual weak divergence, (4.7) is equivalent to its
integrated product identity. This applies to both the dilations and their
weak limit. -/
theorem planar_transverse_iff_product_tests
    {Ω : TopologicalSpace.Opens ℂ} [IsFiniteMeasure (volume.restrict (Ω : Set ℂ))]
    (e : Fin 2 → ℂ) {v d : ℂ → ℝ} {G : ℂ → ℂ}
    {P W D : Fin 2 → ℂ → ℝ}
    (hv : MemLp v 3 (volume.restrict (Ω : Set ℂ)))
    (hG : MemLp G (3/2) (volume.restrict (Ω : Set ℂ)))
    (hW : ∀ j, MemLp (W j) ⊤ (volume.restrict (Ω : Set ℂ)))
    (hP : ∀ j, MemLp (P j) 3 (volume.restrict (Ω : Set ℂ)))
    (hD : ∀ j, MemLp (D j) (3/2) (volume.restrict (Ω : Set ℂ)))
    (hd : MemLp d (3/2) (volume.restrict (Ω : Set ℂ)))
    (hgrad : HasLogEndWeakGradient Ω v G)
    (hdiv : ∀ η : TestFunction Ω ℝ ⊤, (∑ j, ∫ z in (Ω : Set ℂ),
      W j z * fderiv ℝ (η : ℂ → ℝ) z (e j)) = -(∫ z in (Ω : Set ℂ), d z * η z)) :
    (∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      (∑ j, W j z * inner ℝ (G z) (e j)) = -2 * ∑ j, P j z * D j z) ↔
      ∀ ψ : TestFunction Ω ℝ ⊤,
        (∑ j, ∫ z in (Ω : Set ℂ), v z * W j z * fderiv ℝ (ψ : ℂ → ℝ) z (e j)) =
          -(∫ z in (Ω : Set ℂ), v z * d z * ψ z) +
            2 * ∑ j, ∫ z in (Ω : Set ℂ), P j z * D j z * ψ z := by
  let μ := volume.restrict (Ω : Set ℂ)
  let A (j : Fin 2) (z : ℂ) := W j z * inner ℝ (G z) (e j)
  let B (j : Fin 2) (z : ℂ) := P j z * D j z
  have ha (j : Fin 2) : Integrable (A j) μ := by
    have h := ((innerSL ℝ (e j)).comp_memLp' hG).integrable (Fact.out : (1 : ℝ≥0∞) ≤ 3/2)
    have hi : Integrable (fun z ↦ inner ℝ (G z) (e j)) μ := by
      simpa only [Function.comp_def, coe_innerSL_apply, real_inner_comm (e j)] using h
    exact hi.mul_of_top_right (hW j)
  have hb (j : Fin 2) : Integrable (B j) μ := (hP j).integrable_mul (hD j)
  rw [row_ae_iff_tested (A := A) (B := B) ha hb]
  apply forall_congr' (fun ψ ↦ ?_)
  rw [planar_divergence_scalar_product e W hv hG hW hd hgrad hdiv ψ]
  change ((∑ j, ∫ z in (Ω : Set ℂ), A j z * ψ z) = -2 * ∑ j, ∫ z in (Ω : Set ℂ), B j z * ψ z) ↔
    -(∫ z in (Ω : Set ℂ), v z * d z * ψ z) - (∑ j, ∫ z in (Ω : Set ℂ), A j z * ψ z) =
    -(∫ z in (Ω : Set ℂ), v z * d z * ψ z) + 2 * ∑ j, ∫ z in (Ω : Set ℂ), B j z * ψ z
  constructor <;> intro H <;> linarith

/-- The weak limits of a tensor row and its divergence satisfy the same row tests. -/
theorem planar_row_divergence_weak_limit
    {Ω : TopologicalSpace.Opens ℂ} [IsFiniteMeasure (volume.restrict (Ω : Set ℂ))]
    (e : Fin 2 → ℂ) {Ws : ℕ → Fin 2 → Fin 2 → ℂ → ℝ} {W : Fin 2 → Fin 2 → ℂ → ℝ}
    {Ds : ℕ → Fin 2 → ℂ → ℝ} {D : Fin 2 → ℂ → ℝ}
    (hWc : ∀ i j, HasBoundedWeakThreeHalvesLimit (volume.restrict (Ω : Set ℂ))
      (fun l ↦ Ws l i j) (W i j))
    (hDc : ∀ j, HasBoundedWeakThreeHalvesLimit (volume.restrict (Ω : Set ℂ))
      (fun l ↦ Ds l j) (D j))
    (hdiv : ∀ l i (ψ : TestFunction Ω ℝ ⊤),
      (∑ j, ∫ z in (Ω : Set ℂ), Ws l i j z * fderiv ℝ (ψ : ℂ → ℝ) z (e j)) =
        -(∫ z in (Ω : Set ℂ), Ds l i z * ψ z))
    (i : Fin 2) (ψ : TestFunction Ω ℝ ⊤) :
    (∑ j, ∫ z in (Ω : Set ℂ), W i j z * fderiv ℝ (ψ : ℂ → ℝ) z (e j)) =
      -(∫ z in (Ω : Set ℂ), D i z * ψ z) := by
  let a (j : Fin 2) (z : ℂ) := fderiv ℝ (ψ : ℂ → ℝ) z (e j)
  have hL := tendsto_finsetSum Finset.univ fun j _ ↦ (hWc i j).test (a j)
    ((directional_test_top (e j) ψ).mono_exponent le_top)
  have hR := ((hDc i).test (ψ : ℂ → ℝ) (ψ.memLp_top.mono_exponent le_top)).neg
  have H := tendsto_nhds_unique hL (hR.congr fun l ↦ ?_)
  · simpa only [a,mul_comm] using H
  simpa only [a,mul_comm] using (hdiv l i ψ).symm

/-- If the finite-stage divergences and both tensor limits are known, the
pointwise projected divergence identity survives in the limit. -/
theorem planar_transverse_limit
    {Ω : TopologicalSpace.Opens ℂ} [IsFiniteMeasure (volume.restrict (Ω : Set ℂ))]
    (e : Fin 2 → ℂ) {Vs : ℕ → ℂ → ℝ} {V : ℂ → ℝ} {Gs : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    {Ps Ws : ℕ → Fin 2 → Fin 2 → ℂ → ℝ} {P W : Fin 2 → Fin 2 → ℂ → ℝ}
    {Ds : ℕ → Fin 2 → ℂ → ℝ} {D : Fin 2 → ℂ → ℝ}
    (hVs : ∀ l, MemLp (Vs l) 3 (volume.restrict (Ω : Set ℂ)))
    (hV : MemLp V 3 (volume.restrict (Ω : Set ℂ)))
    (hVc : Tendsto (fun l ↦ eLpNorm (Vs l - V) 3 (volume.restrict (Ω : Set ℂ))) atTop (𝓝 0))
    (hGs : ∀ l, MemLp (Gs l) (3/2) (volume.restrict (Ω : Set ℂ)))
    (hG : MemLp G (3/2) (volume.restrict (Ω : Set ℂ)))
    (hgs : ∀ l, HasLogEndWeakGradient Ω (Vs l) (Gs l))
    (hg : HasLogEndWeakGradient Ω V G)
    (hPs : ∀ l i j, MemLp (Ps l i j) 3 (volume.restrict (Ω : Set ℂ)))
    (hP : ∀ i j, MemLp (P i j) 3 (volume.restrict (Ω : Set ℂ)))
    (hPc : ∀ i j, Tendsto (fun l ↦ eLpNorm (Ps l i j - P i j) 3
      (volume.restrict (Ω : Set ℂ))) atTop (𝓝 0))
    (hWs : ∀ l i j, MemLp (Ws l i j) ⊤ (volume.restrict (Ω : Set ℂ)))
    (hW : ∀ i j, MemLp (W i j) ⊤ (volume.restrict (Ω : Set ℂ)))
    (hWc : ∀ i j, HasBoundedWeakThreeHalvesLimit (volume.restrict (Ω : Set ℂ))
      (fun l ↦ Ws l i j) (W i j))
    (hDc : ∀ j, HasBoundedWeakThreeHalvesLimit (volume.restrict (Ω : Set ℂ))
      (fun l ↦ Ds l j) (D j))
    (hdiv : ∀ l i (ψ : TestFunction Ω ℝ ⊤),
      (∑ j, ∫ z in (Ω : Set ℂ), Ws l i j z * fderiv ℝ (ψ : ℂ → ℝ) z (e j)) =
        -(∫ z in (Ω : Set ℂ), Ds l i z * ψ z))
    (hfinite : ∀ l i, ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      (∑ j, Ws l i j z * inner ℝ (Gs l z) (e j)) = -2 * ∑ j, Ps l i j z * Ds l j z) :
    ∀ i, ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      (∑ j, W i j z * inner ℝ (G z) (e j)) = -2 * ∑ j, P i j z * D j z := by
  let μ := volume.restrict (Ω : Set ℂ)
  have hdiv₀ := planar_row_divergence_weak_limit e hWc hDc hdiv
  have ht := planar_complement_product_test_limit e hVs hV hVc hPs hP hPc hWc hDc
    (fun l i ↦ (planar_transverse_iff_product_tests e (hVs l) (hGs l) (hWs l i) (hPs l i)
      (fun j ↦ (hDc j).mem l) ((hDc i).mem l) (hgs l) (hdiv l i)).mp (hfinite l i))
  exact fun i ↦ (planar_transverse_iff_product_tests e hV hG (hW i) (hP i)
    (fun j ↦ (hDc j).mem_limit) ((hDc i).mem_limit) hg (hdiv₀ i)).mpr (ht i)

end CriticalPoint
