module

public import CriticalPoint.Analysis.WeakGradientConvolution
import CriticalPoint.Analysis.MollifierL1Convergence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# H1 cutoffs of the genuine weak projection system

On a finite-volume open planar domain, let the real scalar `w` and its genuine
weak gradient `G` be integrable. Let measurable real projection coefficients
`a,b` satisfy `a²+b²=1` almost everywhere and the actual weak equations
`grad a = 2b iG`, `grad b = -2a iG`. For a smooth compact scalar cutoff `χ`
supported in `[-R,R]`, an L2 bound for `G` on `|w|≤R` implies that `χ(w)a`
and `χ(w)b` and their explicit weak gradients belong to L2. Both weak gradient
identities are proved from the original compact-test equations.

The chain/product step mollifies only the zero extension of `w`. On the
compact support of each test, genuine weak convolution differentiation
identifies the derivatives of these smooth approximations. Test the original
coefficient equations with `χ(wε)` times the test. An almost-everywhere
convergent subsequence of the scalar approximations and strong L1 convergence
of the convolved gradient then pass the classical chain rule to the limit.
The bounded coefficient factors allow dominated convergence, without
multiplying two weakly convergent derivatives. Finally the unit relation,
boundedness of `χ,χ′`, and their vanishing outside `[-R,R]` give all four
L2 bounds from the truncated gradient bound. The bounded-coefficient weak
chain/product rule is also public: the earlier projection-limit product step in
Proposition 4.4 can use it with truncated scalar functions and pass to the limit,
without duplicating mollification infrastructure.

Source: Gu–Yau, `critical-points.pdf`, Proposition 5.2 and Theorem 5.4,
pp. 18–19. This theorem supplies the genuine H1 derivatives consumed by the
weak Jacobian cutoff identity; the Jacobian identity is a separate result.
-/

@[expose] public section

open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution ENNReal
noncomputable section
namespace CriticalPoint

private theorem inner_convolution_scalar {κ : ℂ → ℝ} {G : ℂ → ℂ}
    (hG : Integrable G volume) (hκcompact : HasCompactSupport κ)
    (hκcont : Continuous κ) (x v : ℂ) :
    inner ℝ ((κ ⋆[lsmul ℝ ℝ, volume] G) x) v =
      ((fun y ↦ inner ℝ (G y) v) ⋆[lsmul ℝ ℝ, volume] κ) x := by
  have hint : Integrable (fun y : ℂ ↦ κ y • G (x - y)) volume :=
    hκcompact.convolutionExists_left (lsmul ℝ ℝ) hκcont hG.locallyIntegrable x
  have hcomm : (fun y ↦ inner ℝ (G y) v) ⋆[lsmul ℝ ℝ, volume] κ =
      κ ⋆[lsmul ℝ ℝ, volume] (fun y ↦ inner ℝ (G y) v) :=
    convolution_symm (lsmul ℝ ℝ) (by ext; simp)
  rw [hcomm]
  change inner ℝ (∫ y, κ y • G (x - y)) v =
    ∫ y, κ y * inner ℝ (G (x - y)) v
  calc
    _ = inner ℝ v (∫ y, κ y • G (x - y)) := real_inner_comm _ _
    _ = ∫ y, inner ℝ v (κ y • G (x - y)) :=
      ((innerSL ℝ v).integral_comp_comm hint).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [inner_smul_right, real_inner_comm v (G (x - y))]

private theorem scalar_mollifier_error_tendsto
    {w : ℂ → ℝ} {u : ℕ → ℂ → ℝ} (hw : Integrable w volume)
    (hu : ∀ n, Integrable (u n) volume)
    (he : Tendsto (fun n ↦ eLpNorm (u n - w) 1 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x : ℂ, ‖u n x - w x‖) atTop (𝓝 0) := by
  have heq (n : ℕ) : (eLpNorm (u n - w) 1 volume).toReal =
      ∫ x : ℂ, ‖u n x - w x‖ := by
    rw [eLpNorm_one_eq_lintegral_enorm ((hu n).sub hw).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hu n).sub hw),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ norm_nonneg _)]
    simp only [Pi.sub_apply]
  have ht := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp he
  simpa only [Function.comp_def, heq, ENNReal.toReal_zero] using ht

private theorem cutoff_composite_test_derivative {Ω : TopologicalSpace.Opens ℂ}
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (u : ℂ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (ψ : TestFunction Ω ℝ ⊤) (x v : ℂ) :
    fderiv ℝ (fun y ↦ χ (u y) * ψ y) x v =
      χ (u x) * fderiv ℝ (ψ : ℂ → ℝ) x v +
      deriv χ (u x) * fderiv ℝ u x v * ψ x := by
  have hd := ((hχ.differentiable (by simp) (u x)).hasDerivAt.comp_hasFDerivAt x
    (hu.differentiable (by simp) x).hasFDerivAt).mul
      (ψ.contDiff.differentiable (by simp) x).hasFDerivAt
  have heq := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hd.fderiv
  simpa only [add_apply, smul_apply, smul_eq_mul, mul_comm,
    mul_left_comm, mul_assoc, Function.comp_apply, Pi.mul_apply, Pi.mul_def,
    Function.comp_def] using heq
private theorem bounded_pairing_tendsto
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℕ → α → ℝ} {q₀ f : α → ℝ} {fₙ : ℕ → α → ℝ} {C : ℝ}
    (hq : ∀ n, AEStronglyMeasurable (q n) μ)
    (hqb : ∀ n, ∀ᵐ x ∂μ, ‖q n x‖ ≤ C)
    (hqlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ q n x) atTop (𝓝 (q₀ x)))
    (hf : Integrable f μ) (hfn : ∀ n, Integrable (fₙ n) μ)
    (hfe : Tendsto (fun n ↦ ∫ x, ‖fₙ n x - f x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, q n x * fₙ n x ∂μ) atTop
      (𝓝 (∫ x, q₀ x * f x ∂μ)) := by
  have hqt (n : ℕ) : MemLp (q n) ⊤ μ := memLp_top_of_bound (hq n) C (hqb n)
  have hprod (n : ℕ) : Integrable (fun x ↦ q n x * fₙ n x) μ :=
    (hfn n).mul_of_top_right (hqt n)
  have hprod₀ (n : ℕ) : Integrable (fun x ↦ q n x * f x) μ :=
    hf.mul_of_top_right (hqt n)
  have hfixed : Tendsto (fun n ↦ ∫ x, q n x * f x ∂μ) atTop
      (𝓝 (∫ x, q₀ x * f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ C * ‖f x‖)
      (fun n ↦ (hprod₀ n).aestronglyMeasurable) (hf.norm.const_mul C)
    · intro n
      filter_upwards [hqb n] with x hx
      simpa only [norm_mul] using mul_le_mul_of_nonneg_right hx (norm_nonneg (f x))
    · filter_upwards [hqlim] with x hx
      exact hx.mul tendsto_const_nhds
  have herr : Tendsto (fun n ↦ (∫ x, q n x * fₙ n x ∂μ) -
      ∫ x, q n x * f x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (by simpa using hfe.const_mul C)
    intro n
    rw [← integral_sub (hprod n) (hprod₀ n)]
    calc
      _ ≤ ∫ x, ‖q n x * fₙ n x - q n x * f x‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, C * ‖fₙ n x - f x‖ ∂μ := by
        apply integral_mono_ae ((hprod n).sub (hprod₀ n)).norm
          (((hfn n).sub hf).norm.const_mul C)
        filter_upwards [hqb n] with x hx
        simp only [Pi.sub_apply]
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = C * ∫ x, ‖fₙ n x - f x‖ ∂μ := integral_const_mul _ _
  simpa only [zero_add, sub_add_cancel] using herr.add hfixed

/-- Genuine weak chain/product rule for a bounded weak coefficient and a smooth
scalar function with bounded value and derivative. The weak derivatives of both
original factors are inputs; the derivative of their product is proved. -/
theorem weak_chain_product_of_bounded
    {Ω : TopologicalSpace.Opens ℂ} {w a : ℂ → ℝ} {G H : ℂ → ℂ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (ha : IntegrableOn a (Ω : Set ℂ) volume)
    (hH : IntegrableOn H (Ω : Set ℂ) volume)
    (hgradw : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    (hgrada : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (H x) v * ψ x))
    {C : ℝ} (hC : 0 ≤ C) (hab : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), ‖a x‖ ≤ C)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {D E : ℝ} (hE : 0 ≤ E)
    (hχb : ∀ t, ‖χ t‖ ≤ D) (hχdb : ∀ t, ‖deriv χ t‖ ≤ E) :
    ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), χ (w x) * a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ
          ((deriv χ (w x) * a x) • G x + χ (w x) • H x) v * ψ x) := by
  classical
  intro v ψ
  let μ := volume.restrict (Ω : Set ℂ)
  let w₀ := (Ω : Set ℂ).indicator w
  let G₀ := (Ω : Set ℂ).indicator G
  let g₀ : ℂ → ℝ := fun x ↦ inner ℝ (G₀ x) v
  have hw₀ : Integrable w₀ volume := hw.integrable_indicator Ω.isOpen.measurableSet
  have hG₀ : Integrable G₀ volume := hG.integrable_indicator Ω.isOpen.measurableSet
  have hg₀ : Integrable g₀ volume := hG₀.inner_const v
  obtain ⟨δ, hδ, hδΩ⟩ := ψ.hasCompactSupport.exists_cthickening_subset_open
    Ω.isOpen ψ.tsupport_subset
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
    ⟨(δ / ((n : ℝ) + 1)) / 2, δ / ((n : ℝ) + 1),
      half_pos (div_pos hδ (by positivity)),
      half_lt_self (div_pos hδ (by positivity))⟩
  let κ : ℕ → ℂ → ℝ := fun n ↦ (φ n).normed volume
  let u : ℕ → ℂ → ℝ := fun n ↦ w₀ ⋆[lsmul ℝ ℝ, volume] κ n
  let g : ℕ → ℂ → ℝ := fun n ↦ g₀ ⋆[lsmul ℝ ℝ, volume] κ n
  have hκsmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (κ n) := (φ n).contDiff_normed
  have hκcompact (n : ℕ) : HasCompactSupport (κ n) := (φ n).hasCompactSupport_normed
  have hrad : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 1)) atTop (𝓝 0)
    simpa only [div_eq_mul_inv, mul_zero, one_mul] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  have happ (f : ℂ → ℝ) (hf : Integrable f volume) :
      (∀ n, Integrable (f ⋆[lsmul ℝ ℝ, volume] κ n) volume) ∧
      Tendsto (fun n ↦ eLpNorm ((f ⋆[lsmul ℝ ℝ, volume] κ n) - f) 1 volume)
        atTop (𝓝 0) :=
    integrable_convolution_and_tendsto_eLpNorm_one hf hκsmooth hκcompact
      (fun n ↦ (φ n).nonneg_normed) (fun n ↦ (φ n).integral_normed)
      (fun n ↦ (φ n).tsupport_normed_eq.le) (fun n ↦ (φ n).rOut_pos) hrad
  obtain ⟨huL1, hulim⟩ := happ w₀ hw₀
  obtain ⟨hgL1, hglim⟩ := happ g₀ hg₀
  obtain ⟨ns, hns, huae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by simp : (1 : ℝ≥0∞) ≠ 0) hulim).exists_seq_tendsto_ae
  have huaeμ : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u (ns n) x) atTop (𝓝 (w x)) := by
    filter_upwards [ae_restrict_of_ae huae,
      (ae_restrict_mem Ω.isOpen.measurableSet : ∀ᵐ x ∂μ, x ∈ (Ω : Set ℂ))] with x hx hxΩ
    simpa only [w₀, indicator_of_mem hxΩ] using hx
  have hgerr : Tendsto (fun n ↦ ∫ x, ‖g (ns n) x - g₀ x‖) atTop (𝓝 0) :=
    (scalar_mollifier_error_tendsto hg₀ hgL1 hglim).comp hns.tendsto_atTop
  have hgerrμ : Tendsto (fun n ↦ ∫ x, ‖g (ns n) x - g₀ x‖ ∂μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgerr
    · intro n
      exact integral_nonneg fun _ ↦ norm_nonneg _
    · intro n
      exact setIntegral_le_integral ((hgL1 (ns n)).sub hg₀).norm
        (Eventually.of_forall fun x ↦ norm_nonneg _)
  have husmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (u n) :=
    (hκcompact n).contDiff_convolution_right (lsmul ℝ ℝ) hw₀.locallyIntegrable (hκsmooth n)
  have hd (n : ℕ) (x : ℂ) (hx : x ∈ tsupport ψ) :
      fderiv ℝ (u n) x v = g n x := by
    have hball : closedBall x (φ n).rOut ⊆ (Ω : Set ℂ) := by
      apply Subset.trans (closedBall_subset_cthickening hx _)
      apply Subset.trans _ hδΩ
      apply cthickening_mono
      change δ / ((n : ℝ) + 1) ≤ δ
      exact div_le_self hδ.le (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith)
    have hh := hasFDerivAt_convolution_of_weak_gradient hw hG hgradw
      (hκsmooth n) (hκcompact n) (φ n).tsupport_normed_eq.le hball
    rw [hh.fderiv, InnerProductSpace.toDual_apply_apply]
    exact inner_convolution_scalar hG₀ (hκcompact n) (hκsmooth n).continuous x v
  -- The only unbounded approximation factor is the strongly L1-convergent gradient.
  obtain ⟨P, hP⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  have hP0 : 0 ≤ P := (norm_nonneg (ψ 0)).trans (hP 0)
  have hq (n : ℕ) : AEStronglyMeasurable
      (fun x ↦ a x * deriv χ (u (ns n) x) * ψ x) μ :=
    (ha.aestronglyMeasurable.mul
      ((hχ.continuous_deriv (by simp)).comp (husmooth (ns n)).continuous).aestronglyMeasurable).mul
        ψ.continuous.aestronglyMeasurable
  have hqb (n : ℕ) : ∀ᵐ x ∂μ,
      ‖a x * deriv χ (u (ns n) x) * ψ x‖ ≤ C * E * P := by
    filter_upwards [hab] with x hx
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul hx (hχdb _) (norm_nonneg _) hC)
      (hP _) (norm_nonneg _) (mul_nonneg hC hE)
  have hqlim : ∀ᵐ x ∂μ, Tendsto
      (fun n ↦ a x * deriv χ (u (ns n) x) * ψ x) atTop
      (𝓝 (a x * deriv χ (w x) * ψ x)) := by
    filter_upwards [huaeμ] with x hx
    exact (tendsto_const_nhds.mul ((hχ.continuous_deriv (by simp)).tendsto _ |>.comp hx)).mul
      tendsto_const_nhds
  have hchainlim := bounded_pairing_tendsto hq hqb hqlim hg₀.integrableOn
    (fun n ↦ (hgL1 (ns n)).integrableOn) hgerrμ
  have hχmeas (n : ℕ) : AEStronglyMeasurable (fun x ↦ χ (u (ns n) x)) μ :=
    (hχ.continuous.comp (husmooth (ns n)).continuous).aestronglyMeasurable
  have hχlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ χ (u (ns n) x)) atTop (𝓝 (χ (w x))) := by
    filter_upwards [huaeμ] with x hx
    exact (hχ.continuous.tendsto _).comp hx
  have hχbd (n : ℕ) : ∀ᵐ x ∂μ, ‖χ (u (ns n) x)‖ ≤ D :=
    Eventually.of_forall fun x ↦ hχb _
  have hdψ : MemLp (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) ⊤ μ := by
    let dψ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ v ψ
    have heq : (dψ : ℂ → ℝ) = fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v := by
      funext x
      simp only [dψ, TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)]
    rw [← heq]
    exact dψ.memLp_top
  have hleftint : Integrable (fun x ↦ a x * fderiv ℝ (ψ : ℂ → ℝ) x v) μ :=
    ha.mul_of_top_left hdψ
  have hrightint : Integrable (fun x ↦ inner ℝ (H x) v * ψ x) μ :=
    (hH.inner_const v).mul_of_top_left ψ.memLp_top
  have hleftlim := bounded_pairing_tendsto hχmeas hχbd hχlim hleftint
    (fun _ ↦ hleftint) (by simp)
  have hrightlim := bounded_pairing_tendsto hχmeas hχbd hχlim hrightint
    (fun _ ↦ hrightint) (by simp)
  -- Each approximating test is genuine and compactly supported in Ω.
  have hidentity (n : ℕ) :
      (∫ x, χ (u (ns n) x) * (a x * fderiv ℝ (ψ : ℂ → ℝ) x v) ∂μ) +
      (∫ x, (a x * deriv χ (u (ns n) x) * ψ x) * g (ns n) x ∂μ) =
      -(∫ x, χ (u (ns n) x) * (inner ℝ (H x) v * ψ x) ∂μ) := by
    let η : TestFunction Ω ℝ ⊤ :=
      ⟨fun x ↦ χ (u (ns n) x) * ψ x, (hχ.comp (husmooth (ns n))).mul ψ.contDiff,
        ψ.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans ψ.tsupport_subset⟩
    have heq := hgrada v η
    have heqL : (∫ x, a x * fderiv ℝ (η : ℂ → ℝ) x v ∂μ) =
        (∫ x, χ (u (ns n) x) * (a x * fderiv ℝ (ψ : ℂ → ℝ) x v) ∂μ) +
        ∫ x, (a x * deriv χ (u (ns n) x) * ψ x) * g (ns n) x ∂μ := by
      have h₁ : Integrable (fun x ↦ χ (u (ns n) x) *
          (a x * fderiv ℝ (ψ : ℂ → ℝ) x v)) μ :=
        hleftint.mul_of_top_right (memLp_top_of_bound (hχmeas n) D (hχbd n))
      have h₂ : Integrable (fun x ↦ (a x * deriv χ (u (ns n) x) * ψ x) *
          g (ns n) x) μ :=
        (hgL1 (ns n)).integrableOn.mul_of_top_right
          (memLp_top_of_bound (hq n) (C * E * P) (hqb n))
      rw [← integral_add h₁ h₂]
      apply integral_congr_ae
      filter_upwards with x
      change a x * fderiv ℝ (fun y ↦ χ (u (ns n) y) * ψ y) x v = _
      rw [cutoff_composite_test_derivative χ hχ _ (husmooth _) ψ]
      by_cases hx : x ∈ tsupport ψ
      · rw [hd (ns n) x hx]
        ring
      · have hzero : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp only [hzero, mul_zero, add_zero]
        ring
    rw [heqL] at heq
    convert heq using 1
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    change χ (u (ns n) x) * (inner ℝ (H x) v * ψ x) =
      inner ℝ (H x) v * (χ (u (ns n) x) * ψ x)
    ring
  have hlimit := tendsto_nhds_unique (hleftlim.add hchainlim)
    (hrightlim.neg.congr' (Eventually.of_forall fun n ↦ (hidentity n).symm))
  have hg₀eq : ∀ᵐ x ∂μ, g₀ x = inner ℝ (G x) v := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simp only [g₀, G₀, indicator_of_mem hx]
  have hchainint : Integrable
      (fun x ↦ (a x * deriv χ (w x) * ψ x) * g₀ x) μ := by
    have hq₀ : MemLp (fun x ↦ a x * deriv χ (w x) * ψ x) ⊤ μ := by
      refine memLp_top_of_bound ?_ (C * E * P) ?_
      · exact (ha.aestronglyMeasurable.mul
          ((hχ.continuous_deriv (by simp)).comp_aestronglyMeasurable hw.aestronglyMeasurable)).mul
            ψ.continuous.aestronglyMeasurable
      · filter_upwards [hab] with x hx
        simp only [norm_mul]
        exact mul_le_mul (mul_le_mul hx (hχdb _) (norm_nonneg _) hC)
          (hP _) (norm_nonneg _) (mul_nonneg hC hE)
    exact hg₀.integrableOn.mul_of_top_right hq₀
  have hχw : MemLp (fun x ↦ χ (w x)) ⊤ μ :=
    memLp_top_of_bound (hχ.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable) D
      (Eventually.of_forall fun x ↦ hχb _)
  have hHχint := hrightint.mul_of_top_right hχw
  change _ = -(∫ x, inner ℝ ((deriv χ (w x) * a x) • G x + χ (w x) • H x) v * ψ x ∂μ)
  have hsum : (∫ x, χ (w x) * (a x * fderiv ℝ (ψ : ℂ → ℝ) x v) ∂μ) =
      -(∫ x, χ (w x) * (inner ℝ (H x) v * ψ x) ∂μ) -
        ∫ x, (a x * deriv χ (w x) * ψ x) * g₀ x ∂μ := by linarith
  have hHχint' : Integrable (fun x ↦ χ (w x) * (inner ℝ (H x) v * ψ x)) μ := hHχint
  rw [sub_eq_add_neg, ← neg_add, ← integral_add hHχint' hchainint] at hsum
  convert hsum using 1
  · apply integral_congr_ae
    filter_upwards with x
    ring
  · congr 1
    apply integral_congr_ae
    filter_upwards [hg₀eq] with x hx
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx]
    ring

/-- The original projection equations imply the literal weak derivatives of
both cutoff coefficients. -/
private theorem projection_cutoff_weak_gradients
    {Ω : TopologicalSpace.Opens ℂ}
    (hΩ : volume (Ω : Set ℂ) < ⊤)
    {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ω : Set ℂ)))
    (hunit : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hgradw : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    (hgrada : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((2 * b x) • (Complex.I * G x)) v * ψ x))
    (hgradb : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (-((2 * a x) • (Complex.I * G x))) v * ψ x))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχK : HasCompactSupport χ) :
    (∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), χ (w x) * a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ
          ((deriv χ (w x) * a x) • G x + (2 * χ (w x) * b x) • (Complex.I * G x)) v * ψ x)) ∧
    (∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), χ (w x) * b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ
          ((deriv χ (w x) * b x) • G x - (2 * χ (w x) * a x) • (Complex.I * G x)) v * ψ x)) := by
  let μ := volume.restrict (Ω : Set ℂ)
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using hΩ⟩
  have haB : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1 := by
    filter_upwards [hunit] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (b x)]
  have hbB : ∀ᵐ x ∂μ, ‖b x‖ ≤ 1 := by
    filter_upwards [hunit] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (a x)]
  have haTop : MemLp a ⊤ μ := memLp_top_of_bound ha 1 haB
  have hbTop : MemLp b ⊤ μ := memLp_top_of_bound hb 1 hbB
  have haL1 : Integrable a μ := (MemLp.of_bound ha 1 haB : MemLp a 1 μ).integrable (by simp)
  have hbL1 : Integrable b μ := (MemLp.of_bound hb 1 hbB : MemLp b 1 μ).integrable (by simp)
  have hIG : Integrable (fun x ↦ Complex.I * G x) μ := hG.const_mul Complex.I
  have hHa : Integrable (fun x ↦ (2 * b x) • (Complex.I * G x)) μ :=
    hIG.smul_of_top_right (hbTop.const_mul 2)
  have hHb : Integrable (fun x ↦ -((2 * a x) • (Complex.I * G x))) μ :=
    (hIG.smul_of_top_right (haTop.const_mul 2)).neg
  obtain ⟨D, hD⟩ := hχ.continuous.bounded_above_of_compact_support hχK
  obtain ⟨E, hE⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support hχK.deriv
  have hE0 : 0 ≤ E := (norm_nonneg (deriv χ 0)).trans (hE 0)
  have hA := weak_chain_product_of_bounded hw hG haL1 hHa hgradw hgrada (by norm_num) haB χ hχ hE0 hD hE
  have hB := weak_chain_product_of_bounded hw hG hbL1 hHb hgradw hgradb (by norm_num) hbB χ hχ hE0 hD hE
  have hfa (x : ℂ) : χ (w x) • ((2 * b x) • (Complex.I * G x)) =
      (2 * χ (w x) * b x) • (Complex.I * G x) := by
    rw [smul_smul]
    congr 1
    ring
  have hfb (x : ℂ) : χ (w x) • -((2 * a x) • (Complex.I * G x)) =
      -((2 * χ (w x) * a x) • (Complex.I * G x)) := by
    rw [smul_neg, smul_smul]
    congr 1
    congr 1
    ring
  exact ⟨by simpa only [hfa] using hA, by simpa only [hfb, sub_eq_add_neg] using hB⟩

private theorem projection_cutoff_memLp
    {Ω : TopologicalSpace.Opens ℂ} {w a b : ℂ → ℝ} {G : ℂ → ℂ} {χ : ℝ → ℝ} {R : ℝ}
    (hΩ : volume (Ω : Set ℂ) < ⊤)
    (hw : AEStronglyMeasurable w (volume.restrict (Ω : Set ℂ)))
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ω : Set ℂ)))
    (hab : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχcompact : HasCompactSupport χ)
    (hχsupport : tsupport χ ⊆ Icc (-R) R)
    (htrunc : MemLp ({x | |w x| ≤ R}.indicator G) 2 (volume.restrict (Ω : Set ℂ))) :
    MemLp (fun x ↦ χ (w x) * a x) 2 (volume.restrict (Ω : Set ℂ)) ∧
    MemLp (fun x ↦ χ (w x) * b x) 2 (volume.restrict (Ω : Set ℂ)) ∧
    MemLp (fun x ↦ (deriv χ (w x) * a x) • G x +
      (2 * χ (w x) * b x) • (Complex.I * G x)) 2 (volume.restrict (Ω : Set ℂ)) ∧
    MemLp (fun x ↦ (deriv χ (w x) * b x) • G x -
      (2 * χ (w x) * a x) • (Complex.I * G x)) 2 (volume.restrict (Ω : Set ℂ)) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set ℂ)) := ⟨by simpa using hΩ⟩
  have ha1 : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), ‖a x‖ ≤ 1 := by
    filter_upwards [hab] with x hx
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (b x)], by nlinarith [sq_nonneg (b x)]⟩
  have hb1 : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), ‖b x‖ ≤ 1 := by
    filter_upwards [hab] with x hx
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a x)], by nlinarith [sq_nonneg (a x)]⟩
  have haT : MemLp a ⊤ (volume.restrict (Ω : Set ℂ)) := memLp_top_of_bound ha 1 ha1
  have hbT : MemLp b ⊤ (volume.restrict (Ω : Set ℂ)) := memLp_top_of_bound hb 1 hb1
  have hχT : MemLp (fun x ↦ χ (w x)) ⊤ (volume.restrict (Ω : Set ℂ)) := by
    obtain ⟨C, hC⟩ := (hχcompact.isCompact_range hχ.continuous).isBounded |>.exists_norm_le
    exact memLp_top_of_bound (hχ.continuous.comp_aestronglyMeasurable hw) C
      (Eventually.of_forall fun x ↦ hC _ (mem_range_self _))
  have hdχcont : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hdχcompact : HasCompactSupport (deriv χ) := hχcompact.deriv
  have hdχT : MemLp (fun x ↦ deriv χ (w x)) ⊤ (volume.restrict (Ω : Set ℂ)) := by
    obtain ⟨C, hC⟩ := (hdχcompact.isCompact_range hdχcont).isBounded |>.exists_norm_le
    exact memLp_top_of_bound (hdχcont.comp_aestronglyMeasurable hw) C
      (Eventually.of_forall fun x ↦ hC _ (mem_range_self _))
  have hχoff (x : ℂ) (hx : ¬ |w x| ≤ R) : χ (w x) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have h := hχsupport hs
    exact hx (abs_le.mpr h)
  have hdχoff (x : ℂ) (hx : ¬ |w x| ≤ R) : deriv χ (w x) = 0 := by
    apply deriv_of_notMem_tsupport
    intro hs
    exact hx (abs_le.mpr (hχsupport hs))
  have hχG : MemLp (fun x ↦ χ (w x) • G x) 2 (volume.restrict (Ω : Set ℂ)) := by
    apply (hχT.smul (r := 2) htrunc).ae_eq
    filter_upwards [] with x
    by_cases hx : |w x| ≤ R
    · simp [hx]
    · simp [hx, hχoff x hx]
  have hdχG : MemLp (fun x ↦ deriv χ (w x) • G x) 2 (volume.restrict (Ω : Set ℂ)) := by
    apply (hdχT.smul (r := 2) htrunc).ae_eq
    filter_upwards [] with x
    by_cases hx : |w x| ≤ R
    · simp [hx]
    · simp [hx, hdχoff x hx]
  have hIχG : MemLp (fun x ↦ χ (w x) • (Complex.I * G x)) 2
      (volume.restrict (Ω : Set ℂ)) := by
    have h := hχG.const_mul Complex.I
    convert h using 1
    ext x
    simp only [Complex.real_smul]
    ring
  have ha2 : MemLp a 2 (volume.restrict (Ω : Set ℂ)) := haT.mono_exponent (by simp)
  have hb2 : MemLp b 2 (volume.restrict (Ω : Set ℂ)) := hbT.mono_exponent (by simp)
  refine ⟨hχT.mul ha2, hχT.mul hb2, ?_, ?_⟩
  · have h₁ : MemLp (fun x ↦ a x • (deriv χ (w x) • G x)) 2
        (volume.restrict (Ω : Set ℂ)) := haT.smul hdχG
    have h₂ : MemLp (fun x ↦ (2 : ℝ) • (b x • (χ (w x) • (Complex.I * G x)))) 2
        (volume.restrict (Ω : Set ℂ)) := (hbT.smul (r := 2) hIχG).const_smul (2 : ℝ)
    apply (h₁.add h₂).ae_eq
    filter_upwards [] with x
    change a x • (deriv χ (w x) • G x) +
      (2 : ℝ) • (b x • (χ (w x) • (Complex.I * G x))) = _
    simp only [smul_smul]
    congr 1 <;> congr 1 <;> ring
  · have h₁ : MemLp (fun x ↦ b x • (deriv χ (w x) • G x)) 2
        (volume.restrict (Ω : Set ℂ)) := hbT.smul hdχG
    have h₂ : MemLp (fun x ↦ (2 : ℝ) • (a x • (χ (w x) • (Complex.I * G x)))) 2
        (volume.restrict (Ω : Set ℂ)) := (haT.smul (r := 2) hIχG).const_smul (2 : ℝ)
    apply (h₁.sub h₂).ae_eq
    filter_upwards [] with x
    change b x • (deriv χ (w x) • G x) -
      (2 : ℝ) • (a x • (χ (w x) • (Complex.I * G x))) = _
    simp only [smul_smul]
    congr 1 <;> congr 1 <;> ring

/-- Smooth scalar cutoffs of the genuine weak projection system belong to H1,
with the literal weak gradients required by the Jacobian identity. -/
theorem memLp_weakGradients_projection_cutoff
    {Ω : TopologicalSpace.Opens ℂ}
    (hΩ : volume (Ω : Set ℂ) < ⊤)
    {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ω : Set ℂ)))
    (hunit : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hgradw : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    (hgrada : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((2 * b x) • (Complex.I * G x)) v * ψ x))
    (hgradb : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (-((2 * a x) • (Complex.I * G x))) v * ψ x))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχK : HasCompactSupport χ)
    {R : ℝ} (hχsupport : tsupport χ ⊆ Icc (-R) R)
    (htrunc : MemLp ({x | |w x| ≤ R}.indicator G) 2 (volume.restrict (Ω : Set ℂ))) :
    MemLp (fun x ↦ χ (w x) * a x) 2 (volume.restrict (Ω : Set ℂ)) ∧
    MemLp (fun x ↦ χ (w x) * b x) 2 (volume.restrict (Ω : Set ℂ)) ∧
    MemLp (fun x ↦ (deriv χ (w x) * a x) • G x +
      (2 * χ (w x) * b x) • (Complex.I * G x)) 2 (volume.restrict (Ω : Set ℂ)) ∧
    MemLp (fun x ↦ (deriv χ (w x) * b x) • G x -
      (2 * χ (w x) * a x) • (Complex.I * G x)) 2 (volume.restrict (Ω : Set ℂ)) ∧
    (∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), χ (w x) * a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ
          ((deriv χ (w x) * a x) • G x + (2 * χ (w x) * b x) • (Complex.I * G x)) v * ψ x)) ∧
    (∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), χ (w x) * b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ
          ((deriv χ (w x) * b x) • G x - (2 * χ (w x) * a x) • (Complex.I * G x)) v * ψ x)) := by
  obtain ⟨hA, hB, hα, hβ⟩ := projection_cutoff_memLp hΩ hw.aestronglyMeasurable ha hb
    hunit hχ hχK hχsupport htrunc
  obtain ⟨hgradA, hgradB⟩ := projection_cutoff_weak_gradients hΩ hw hG ha hb hunit
    hgradw hgrada hgradb χ hχ hχK
  exact ⟨hA, hB, hα, hβ, hgradA, hgradB⟩

end CriticalPoint
