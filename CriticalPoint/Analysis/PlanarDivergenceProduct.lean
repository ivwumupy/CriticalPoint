module

public import CriticalPoint.Analysis.WeakLogEndSystem
public import CriticalPoint.Analysis.WeakGradientConvolution
import CriticalPoint.Analysis.HolderMollifierPairing
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic

/-! The distributional divergence of a bounded planar row multiplied by a Sobolev scalar. -/

public noncomputable section
open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped ENNReal Convolution Topology ContDiff
namespace CriticalPoint

private theorem product_one_le_threeHalves' : (1 : ℝ≥0∞) ≤ 3 / 2 := by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num

private theorem integral_extended_pair (Ω : TopologicalSpace.Opens ℂ) (f g : ℂ → ℝ) :
    (∫ x, (Ω : Set ℂ).indicator f x * g x) = ∫ x in (Ω : Set ℂ), f x * g x := by
  rw [← integral_indicator Ω.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ (Ω : Set ℂ) <;> simp [hx]

private theorem inner_mollifier {G : ℂ → ℂ} {κ : ℂ → ℝ} (hi : Integrable G)
    (hc : HasCompactSupport κ) (hκ : Continuous κ) (x v : ℂ) :
    inner ℝ ((κ ⋆[lsmul ℝ ℝ, volume] G) x) v =
      ((fun y ↦ inner ℝ (G y) v) ⋆[lsmul ℝ ℝ, volume] κ) x := by
  have he : (fun y ↦ inner ℝ (G y) v) ⋆[lsmul ℝ ℝ, volume] κ =
      κ ⋆[lsmul ℝ ℝ, volume] (fun y ↦ inner ℝ (G y) v) :=
    convolution_symm _ (by ext; simp)
  rw [he]
  have h := hc.convolutionExists_left (lsmul ℝ ℝ) hκ hi.locallyIntegrable x
  change inner ℝ (∫ y, κ y • G (x - y)) v = ∫ y, κ y * inner ℝ (G (x - y)) v
  calc
    _ = inner ℝ v (∫ y, κ y • G (x - y)) := real_inner_comm _ _
    _ = ∫ y, inner ℝ v (κ y • G (x - y)) :=
      ((innerSL ℝ v).integral_comp_comm h).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp [real_inner_comm]; ring

/-- Test the weak row divergence against a mollified scalar times the test
function, then pass both Hölder pairings to the limit. -/
theorem planar_divergence_scalar_product
    {Ω : TopologicalSpace.Opens ℂ} [IsFiniteMeasure (volume.restrict (Ω : Set ℂ))]
    {v d : ℂ → ℝ} {G : ℂ → ℂ} (e : Fin 2 → ℂ) (W : Fin 2 → ℂ → ℝ)
    (hv : MemLp v 3 (volume.restrict (Ω : Set ℂ)))
    (hG : MemLp G (3/2) (volume.restrict (Ω : Set ℂ)))
    (hW : ∀ j, MemLp (W j) ⊤ (volume.restrict (Ω : Set ℂ)))
    (hd : MemLp d (3/2) (volume.restrict (Ω : Set ℂ)))
    (hgrad : HasLogEndWeakGradient Ω v G)
    (hdiv : ∀ η : TestFunction Ω ℝ ⊤,
      (∑ j, ∫ x in (Ω : Set ℂ), W j x * fderiv ℝ (η : ℂ → ℝ) x (e j)) =
        -(∫ x in (Ω : Set ℂ), d x * η x))
    (ψ : TestFunction Ω ℝ ⊤) :
    (∑ j, ∫ x in (Ω : Set ℂ), v x * W j x * fderiv ℝ (ψ : ℂ → ℝ) x (e j)) =
      -(∫ x in (Ω : Set ℂ), v x * d x * ψ x) -
        ∑ j, ∫ x in (Ω : Set ℂ), W j x * inner ℝ (G x) (e j) * ψ x := by
  classical
  let μ := volume.restrict (Ω : Set ℂ)
  let ext₀ (f : ℂ → ℝ) := (Ω : Set ℂ).indicator f
  let L (i : Fin 2) (x : ℂ) := fderiv ℝ (ψ : ℂ → ℝ) x (e i)
  let g (i : Fin 2) (x : ℂ) := inner ℝ (G x) (e i)
  have hext {p : ℝ≥0∞} {f : ℂ → ℝ} (hf : MemLp f p μ) : MemLp (ext₀ f) p volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hf
  have heq (f : ℂ → ℝ) : ext₀ f =ᵐ[μ] f := indicator_ae_eq_restrict Ω.isOpen.measurableSet.nullMeasurableSet
  have hg (i : Fin 2) : MemLp (g i) (3/2) μ := by
    have hh := (innerSL ℝ (e i)).comp_memLp' hG
    convert hh using 1
    funext x
    simp [g, real_inner_comm]
  have hL (i : Fin 2) : MemLp (L i) ⊤ μ := by
    have H := (TestFunction.lineDerivCLM ℝ (e i) ψ : TestFunction Ω ℝ ⊤).memLp_top (μ := μ)
    have he : ((TestFunction.lineDerivCLM ℝ (e i) ψ : TestFunction Ω ℝ ⊤) : ℂ → ℝ) =
        fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x (e i) := by
      funext x
      simp only [TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)]
    rw [he] at H
    exact H
  have hvi : IntegrableOn v (Ω : Set ℂ) := hv.integrable (by norm_num)
  have hGi : IntegrableOn G (Ω : Set ℂ) := hG.integrable product_one_le_threeHalves'
  obtain ⟨δ, hδ, hδΩ⟩ := ψ.hasCompactSupport.exists_cthickening_subset_open
    Ω.isOpen ψ.tsupport_subset
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
    ⟨(δ / ((n : ℝ) + 1)) / 2, δ / ((n : ℝ) + 1),
      half_pos (div_pos hδ (by positivity)), half_lt_self (div_pos hδ (by positivity))⟩
  let κ (n : ℕ) := (φ n).normed volume
  let u (n : ℕ) := ext₀ v ⋆[lsmul ℝ ℝ, volume] κ n
  let B (n : ℕ) (i : Fin 2) := ext₀ (g i) ⋆[lsmul ℝ ℝ, volume] κ n
  have hr : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 1)) atTop (𝓝 0)
    simpa only [div_eq_mul_inv, mul_zero, one_mul] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  have localPair {p q : ℝ≥0∞} (hpq : (p = 3/2 ∧ q = 3) ∨ (p = 3 ∧ q = 3/2))
      {a b : ℂ → ℝ} (ha : MemLp a p μ) (hb : MemLp b q μ) :
      Tendsto (fun n ↦ ∫ x, a x * (ext₀ b ⋆[lsmul ℝ ℝ, volume] κ n) x ∂μ) atTop
        (𝓝 (∫ x, a x * b x ∂μ)) := by
    have h : Tendsto (fun n ↦ ∫ x, ext₀ a x * (ext₀ b ⋆[lsmul ℝ ℝ, volume] κ n) x)
        atTop (𝓝 (∫ x, ext₀ a x * ext₀ b x)) := by
      rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact tendsto_pairing_mollifier_three (hext ha) (hext hb) φ hr
      · exact tendsto_pairing_mollifier_threeHalves (hext ha) (hext hb) φ hr
    simp only [ext₀, integral_extended_pair] at h
    convert h using 2
    exact (integral_congr_ae (EventuallyEq.rfl.mul (heq b))).symm
  have hu (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (u n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ)
      (hvi.integrable_indicator Ω.isOpen.measurableSet).locallyIntegrable (φ n).contDiff_normed
  have hB (n : ℕ) (i : Fin 2) (x : ℂ) (hx : x ∈ tsupport ψ) :
      fderiv ℝ (u n) x (e i) = B n i x := by
    have hball : closedBall x (φ n).rOut ⊆ (Ω : Set ℂ) := by
      apply (closedBall_subset_cthickening hx _).trans
      apply Subset.trans _ hδΩ
      apply cthickening_mono
      change δ / ((n : ℝ) + 1) ≤ δ
      exact div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hh := hasFDerivAt_convolution_of_weak_gradient (κ := κ n) hvi hGi hgrad
      (φ n).contDiff_normed (φ n).hasCompactSupport_normed (φ n).tsupport_normed_eq.le hball
    change fderiv ℝ (((Ω : Set ℂ).indicator v) ⋆[lsmul ℝ ℝ, volume] κ n) x (e i) = _
    rw [hh.fderiv, InnerProductSpace.toDual_apply_apply,
      inner_mollifier (hGi.integrable_indicator Ω.isOpen.measurableSet)
        (φ n).hasCompactSupport_normed ((φ n).contDiff_normed (n := ⊤)).continuous]
    congr 2
    funext y
    by_cases hy : y ∈ (Ω : Set ℂ) <;> simp [ext₀, g, hy]
  let η (n : ℕ) : TestFunction Ω ℝ ⊤ := ⟨fun x ↦ u n x * ψ x, (hu n).mul ψ.contDiff,
    ψ.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans ψ.tsupport_subset⟩
  have dη (n : ℕ) (i : Fin 2) (x : ℂ) :
      fderiv ℝ (η n : ℂ → ℝ) x (e i) = u n x * L i x + ψ x * B n i x := by
    change fderiv ℝ ((u n) * (ψ : ℂ → ℝ)) x (e i) = _
    rw [fderiv_mul ((hu n).differentiable (by simp) x) (ψ.contDiff.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, L]
    by_cases hx : x ∈ tsupport ψ
    · rw [hB n i x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have ulim {f : ℂ → ℝ} (hf : MemLp f (3/2) μ) :
      Tendsto (fun n ↦ ∫ x, f x * u n x ∂μ) atTop (𝓝 (∫ x, f x * v x ∂μ)) :=
    localPair (Or.inl ⟨rfl, rfl⟩) hf hv
  have blim (i : Fin 2) {f : ℂ → ℝ} (hf : MemLp f 3 μ) :
      Tendsto (fun n ↦ ∫ x, f x * B n i x ∂μ) atTop (𝓝 (∫ x, f x * g i x ∂μ)) :=
    localPair (Or.inr ⟨rfl, rfl⟩) hf (hg i)
  let a (i : Fin 2) (x : ℂ) := W i x * L i x
  let b (i : Fin 2) (x : ℂ) := W i x * ψ x
  let c (x : ℂ) := d x * ψ x
  have hLtest (i : Fin 2) : Continuous (L i) ∧ HasCompactSupport (L i) :=
    ⟨(ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const,
     ψ.hasCompactSupport.fderiv_apply ℝ (e i)⟩
  have ht (n : ℕ) (i : Fin 2) : Integrable (fun x ↦ a i x * u n x) μ := by
    have hc : Continuous (fun x ↦ L i x * u n x) := (hLtest i).1.mul (hu n).continuous
    have hx : HasCompactSupport (fun x ↦ L i x * u n x) := (hLtest i).2.mul_right
    simpa only [a, mul_assoc, Pi.mul_def] using
      (hc.integrable_of_hasCompactSupport hx).integrableOn.mul_of_top_right (hW i)
  have hb (n : ℕ) (i : Fin 2) : Integrable (fun x ↦ b i x * B n i x) μ := by
    have hc : Continuous (B n i) :=
      (φ n).hasCompactSupport_normed.continuous_convolution_right (lsmul ℝ ℝ)
        ((IntegrableOn.integrable_indicator ((hg i).integrable product_one_le_threeHalves')
          Ω.isOpen.measurableSet).locallyIntegrable) ((φ n).contDiff_normed (n := ⊤)).continuous
    simpa only [b, mul_assoc, Pi.mul_def] using
      ((ψ.continuous.mul hc).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right).integrableOn.mul_of_top_right (hW i)
  have hstage (n : ℕ) :
      (∑ i, ∫ x, a i x * u n x ∂μ) + (∑ i, ∫ x, b i x * B n i x ∂μ) =
      -(∫ x, c x * u n x ∂μ) := by
    have h := hdiv (η n)
    simp_rw [dη] at h
    change (∑ i, ∫ x, W i x * (u n x * L i x + ψ x * B n i x) ∂μ) =
      -(∫ x, d x * (u n x * ψ x) ∂μ) at h
    have ha (i : Fin 2) (x : ℂ) :
        W i x * (u n x * L i x + ψ x * B n i x) =
        a i x * u n x + b i x * B n i x := by dsimp [a,b]; ring
    simp_rw [ha, integral_add (ht n _) (hb n _)] at h
    rw [Finset.sum_add_distrib] at h
    simpa only [c, mul_assoc, mul_comm (ψ _)] using h
  have haLim := tendsto_finsetSum Finset.univ (fun i _ ↦
    ulim (f := a i) (((hW i).mul (hL i) : MemLp (a i) ⊤ μ).mono_exponent le_top))
  have hbLim := tendsto_finsetSum Finset.univ (fun i _ ↦
    blim i (f := b i) (((hW i).mul ψ.memLp_top : MemLp (b i) ⊤ μ).mono_exponent le_top))
  have hcLim := (ulim (f := c) (hd.mul ψ.memLp_top)).neg
  have H := tendsto_nhds_unique (haLim.add hbLim) (hcLim.congr (fun n ↦ (hstage n).symm))
  change (∑ j, ∫ x, v x * W j x * L j x ∂μ) = _
  simpa only [a,b,c,g,mul_comm,mul_left_comm,mul_assoc] using (eq_sub_of_add_eq H)

end CriticalPoint
