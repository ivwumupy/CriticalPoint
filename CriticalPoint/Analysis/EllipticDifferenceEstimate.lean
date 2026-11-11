module

public import CriticalPoint.Analysis.WeakGradientL2Translation
public import CriticalPoint.Analysis.WeakGradientCutoffDifference
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Quantitative interior difference quotients for elliptic weak equations

For an actual compact L2 scalar/weak-gradient pair and an L2 source satisfying a
native divergence-form weak equation on a convex open set, the original weak
gradient has uniformly bounded genuine L2 difference quotients on any inner open
set selected by a smooth compact cutoff. The coefficient is C1 only on the outer
open set. Explicit constants record its ellipticity lower bound, operator bound,
first-derivative bound, cutoff derivative bound, and original data norms. The
geometric shift margin is retained explicitly. No derivative of the source,
pre-existing H2 regularity, supplied approximation, or admissibility assumption
for the rough energy test occurs in the public theorem.

The actual compact H1 test density extends the weak equation to compact weak H1
pairs. Translation invariance gives the shifted equation. The actual sharp weak
L2 translation estimate bounds its L2 source term without differentiating the
source. The genuine cutoff-difference calculus supplies the admissible squared-
cutoff difference test. Exact coefficient-flux algebra, integrated coercivity,
Cauchy–Schwarz, and quadratic absorption yield the bound. Coefficient and source
indicator extensions, the global L2 flux, and the coefficient difference bound
from the mean-value theorem are derived internally from the original local data.

This is the difference-quotient energy argument for interior elliptic H2 gain,
needed by the geometric local elliptic regularity in Gu–Yau,
`critical-points.pdf`, Theorem 1.2. Separate actual L2 derivative extraction turns
this quotient estimate into an L2 Hessian; compact localization supplies its
hypotheses from original local chart data.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CriticalPoint



private theorem tendsto_integral_inner_of_eLpNorm_sub
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : X → E} {V : ℕ → X → E} {W : X → E}
    (hF : MemLp F 2 μ) (hV : ∀ n, MemLp (V n) 2 μ) (hW : MemLp W 2 μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (V n - W) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, inner ℝ (F x) (V n x) ∂μ) atTop
      (𝓝 (∫ x, inner ℝ (F x) (W x) ∂μ)) := by
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' V hV W hW).mpr hlim
  have hi := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ hF.toLp F) atTop
    (𝓝 (hF.toLp F))).inner (𝕜 := ℝ) ht
  have heq (n : ℕ) : inner ℝ (hF.toLp F) ((hV n).toLp (V n)) =
      ∫ x, inner ℝ (F x) (V n x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, (hV n).coeFn_toLp] with x hx hy
    rw [hx, hy]
  have heq' : inner ℝ (hF.toLp F) (hW.toLp W) =
      ∫ x, inner ℝ (F x) (W x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hW.coeFn_toLp] with x hx hy
    rw [hx, hy]
  simpa only [heq, heq'] using hi

private theorem compact_weak_gradient_test_extension
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : TopologicalSpace.Opens E} {K : Set E} {w f : E → ℝ} {G F : E → E}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set E))
    (hw : MemLp w 2 volume) (hG : MemLp G 2 volume)
    (hf : MemLp f 2 volume) (hF : MemLp F 2 volume)
    (hws : ∀ᵐ x ∂volume, x ∉ K → w x = 0)
    (hGs : ∀ᵐ x ∂volume, x ∉ K → G x = 0)
    (hgrad : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x, w x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x, inner ℝ (G x) v * ψ x))
    (hweak : ∀ ψ : TestFunction Ω ℝ ⊤,
      (∫ x, inner ℝ (F x)
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x, f x * ψ x) :
    (∫ x, inner ℝ (F x) (G x)) = ∫ x, f x * w x := by
  obtain ⟨ψ, hwlim, hGlim⟩ := exists_testFunction_L2_approx_of_compact_weak_gradient
    hK hKΩ hw hG hws hGs hgrad
  let P : ℕ → E → E := fun n x ↦
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ n : E → ℝ) x)
  have hψ (n : ℕ) : MemLp (ψ n : E → ℝ) 2 volume :=
    (ψ n).continuous.memLp_of_hasCompactSupport (ψ n).hasCompactSupport
  have hP (n : ℕ) : MemLp (P n) 2 volume := by
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (ψ n : E → ℝ)) :=
      (ψ n).contDiff.fderiv_right (by simp)
    have hm : MemLp (fderiv ℝ (ψ n : E → ℝ)) 2 volume :=
      hd.continuous.memLp_of_hasCompactSupport ((ψ n).hasCompactSupport.fderiv ℝ)
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hm
  have hlimF := tendsto_integral_inner_of_eLpNorm_sub hF hP hG hGlim
  have hlimf : Tendsto (fun n ↦ ∫ x, f x * ψ n x) atTop (𝓝 (∫ x, f x * w x)) := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      tendsto_integral_inner_of_eLpNorm_sub hf hψ hw hwlim
  have hfun : (fun n ↦ ∫ x, inner ℝ (F x) (P n x)) =
      (fun n ↦ ∫ x, f x * ψ n x) := by
    funext n
    exact hweak (ψ n)
  rw [hfun] at hlimF
  exact tendsto_nhds_unique hlimF hlimf



private theorem integrable_inner_of_memLp_two
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F G : X → E} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun x ↦ inner ℝ (F x) (G x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hF.toLp F) (hG.toLp G)).congr
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem finite_difference_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {F ψ : E → ℝ} (h : E)
    (h₁ : Integrable (fun x ↦ F (x + h) * ψ x) volume)
    (h₂ : Integrable (fun x ↦ F x * ψ x) volume) :
    (∫ x : E, (F (x + h) - F x) * ψ x) =
      -(∫ x : E, F x * (ψ x - ψ (x - h))) := by
  have htr := integral_add_right_eq_self (μ := (volume : Measure E))
    (fun x : E ↦ F x * ψ (x - h)) h
  have hi : Integrable (fun x : E ↦ F x * ψ (x - h)) volume := by
    have hj : Integrable (fun x : E ↦ F ((x - h) + h) * ψ (x - h)) volume :=
      h₁.comp_sub_right h
    simpa only [sub_add_cancel] using hj
  simp only [add_sub_cancel_right] at htr
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub h₁ h₂, integral_sub h₂ hi]
  rw [htr]
  ring

private theorem shifted_weak_equation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : TopologicalSpace.Opens E}
    {F : E → E} {f : E → ℝ} (hF : MemLp F 2 volume) (hf : MemLp f 2 volume)
    (hweak : ∀ ψ : TestFunction Ω ℝ ⊤,
      (∫ x, inner ℝ (F x)
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x, f x * ψ x)
    (ψ : TestFunction Ω ℝ ⊤) (h : E)
    (hs : tsupport (fun x ↦ ψ (x - h)) ⊆ (Ω : Set E)) :
    (∫ x, inner ℝ (F (x + h) - F x)
      ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
        -(∫ x, f x * (ψ x - ψ (x - h))) := by
  let φ : TestFunction Ω ℝ ⊤ :=
    ⟨fun x ↦ ψ (x - h), ψ.contDiff.comp (contDiff_id.sub contDiff_const),
      ψ.hasCompactSupport.comp_isClosedEmbedding (Homeomorph.subRight h).isClosedEmbedding, hs⟩
  have hd (x : E) : fderiv ℝ (φ : E → ℝ) x = fderiv ℝ (ψ : E → ℝ) (x - h) := by
    have hh : HasFDerivAt (fun y : E ↦ y - h) (ContinuousLinearMap.id ℝ E) x := by
      simpa only [id_eq] using (hasFDerivAt_id x).sub_const h
    have he := ((ψ.contDiff.differentiable (by simp) (x - h)).hasFDerivAt.comp x hh).fderiv
    change fderiv ℝ (fun x ↦ ψ (x - h)) x = _
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using he
  let P : E → E := fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x)
  have htrans : (∫ x, inner ℝ (F (x + h)) (P x)) = ∫ x, f (x + h) * ψ x := by
    have he := hweak φ
    simp only [hd] at he
    change (∫ x, inner ℝ (F x) (P (x - h))) = ∫ x, f x * ψ (x - h) at he
    have hl := integral_add_right_eq_self (μ := (volume : Measure E))
      (fun x ↦ inner ℝ (F x) (P (x - h))) h
    have hr := integral_add_right_eq_self (μ := (volume : Measure E))
      (fun x ↦ f x * ψ (x - h)) h
    simp only [add_sub_cancel_right] at hl hr
    exact hl.trans (he.trans hr.symm)
  have hψ : MemLp (ψ : E → ℝ) 2 volume :=
    ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hP : MemLp P 2 volume := by
    have hdψ : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (ψ : E → ℝ)) := ψ.contDiff.fderiv_right (by simp)
    have hm : MemLp (fderiv ℝ (ψ : E → ℝ)) 2 volume :=
      hdψ.continuous.memLp_of_hasCompactSupport (ψ.hasCompactSupport.fderiv ℝ)
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hm
  have hFshift : MemLp (fun x ↦ F (x + h)) 2 volume :=
    hF.comp_measurePreserving (measurePreserving_add_right volume h)
  have hfshift : MemLp (fun x ↦ f (x + h)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume h)
  have hi1 : Integrable (fun x ↦ f (x + h) * ψ x) volume := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      integrable_inner_of_memLp_two hfshift hψ
  have hi2 : Integrable (fun x ↦ f x * ψ x) volume := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      integrable_inner_of_memLp_two hf hψ
  change (∫ x, inner ℝ (F (x + h) - F x) (P x)) = _
  simp_rw [inner_sub_left]
  rw [integral_sub (integrable_inner_of_memLp_two hFshift hP)
    (integrable_inner_of_memLp_two hF hP), htrans]
  have he := hweak ψ
  change (∫ x, inner ℝ (F x) (P x)) = ∫ x, f x * ψ x at he
  rw [he]
  rw [← integral_sub hi1 hi2]
  simpa only [sub_mul] using finite_difference_integration_by_parts h hi1 hi2

private theorem difference_weak_equation_on_interior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U V : TopologicalSpace.Opens E}
    {F : E → E} {f : E → ℝ} (hF : MemLp F 2 volume) (hf : MemLp f 2 volume)
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x, inner ℝ (F x)
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x, f x * ψ x)
    (h : E) (hVU : (V : Set E) ⊆ (U : Set E))
    (hshift : ∀ x ∈ (V : Set E), x + h ∈ (U : Set E)) :
    ∀ ψ : TestFunction V ℝ ⊤,
      (∫ x, inner ℝ (F (x + h) - F x)
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x, (f (x + h) - f x) * ψ x := by
  intro ψ
  let ψU : TestFunction U ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hVU⟩
  have hs : tsupport (fun x ↦ ψU (x - h)) ⊆ (U : Set E) := by
    intro x hx
    have hx' : x - h ∈ tsupport (ψ : E → ℝ) := by
      have he := tsupport_comp_eq_preimage (ψ : E → ℝ) (Homeomorph.subRight h)
      change x ∈ tsupport ((ψ : E → ℝ) ∘ Homeomorph.subRight h) at hx
      rw [he] at hx
      exact hx
    have hm := hshift (x - h) (ψ.tsupport_subset hx')
    simpa only [sub_add_cancel] using hm
  have hid := shifted_weak_equation hF hf hweak ψU h hs
  have hψ : MemLp (ψ : E → ℝ) 2 volume :=
    ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hfshift : MemLp (fun x ↦ f (x + h)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume h)
  have hi1 : Integrable (fun x ↦ f (x + h) * ψ x) volume := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      integrable_inner_of_memLp_two hfshift hψ
  have hi2 : Integrable (fun x ↦ f x * ψ x) volume := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      integrable_inner_of_memLp_two hf hψ
  exact hid.trans (finite_difference_integration_by_parts h hi1 hi2).symm



private theorem integral_norm_sq_eq_norm_toLp_sq
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : X → E} (hF : MemLp F 2 μ) :
    (∫ x, ‖F x‖ ^ 2 ∂μ) = ‖hF.toLp F‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem integral_inner_le_norm_toLp_mul
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F G : X → E} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    |∫ x, inner ℝ (F x) (G x) ∂μ| ≤ ‖hF.toLp F‖ * ‖hG.toLp G‖ := by
  have he : (∫ x, inner ℝ (F x) (G x) ∂μ) =
      inner ℝ (hF.toLp F) (hG.toLp G) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hx hy
    rw [hx, hy]
  rw [he]
  exact abs_real_inner_le_norm _ _

private theorem memLp_two_integrable_inner
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F G : X → E} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun x ↦ inner ℝ (F x) (G x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hF.toLp F) (hG.toLp G)).congr
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem integrated_coercivity
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P AP : X → E} {c : ℝ}
    (hP : MemLp P 2 μ) (hAP : MemLp AP 2 μ)
    (hcoercive : ∀ᵐ x ∂μ, c * ‖P x‖ ^ 2 ≤ inner ℝ (AP x) (P x)) :
    c * ‖hP.toLp P‖ ^ 2 ≤ ∫ x, inner ℝ (AP x) (P x) ∂μ := by
  rw [← integral_norm_sq_eq_norm_toLp_sq hP, ← integral_const_mul]
  apply integral_mono_ae
    ((hP.integrable_norm_pow (by norm_num)).const_mul c)
    (memLp_two_integrable_inner hAP hP) hcoercive

private theorem L2_energy_bound
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P Q B AP : X → E} {c L S R : ℝ}
    (hR : 0 ≤ R)
    (hP : MemLp P 2 μ) (hQ : MemLp Q 2 μ)
    (hB : MemLp B 2 μ) (hAP : MemLp AP 2 μ)
    (hcoercive : ∀ᵐ x ∂μ, c * ‖P x‖ ^ 2 ≤ inner ℝ (AP x) (P x))
    (hboundAP : ‖hAP.toLp AP‖ ≤ L * ‖hP.toLp P‖)
    (hboundB : ‖hB.toLp B‖ ≤ R)
    (hweak : |∫ x, inner ℝ (AP x + B x) (P x + Q x) ∂μ| ≤
      S * (‖hP.toLp P‖ + ‖hQ.toLp Q‖)) :
    c * ‖hP.toLp P‖ ^ 2 ≤
      (L * ‖hQ.toLp Q‖ + R + S) * ‖hP.toLp P‖ +
        (R + S) * ‖hQ.toLp Q‖ := by
  have hPQ := hP.add hQ
  have hBpair := integral_inner_le_norm_toLp_mul hB hPQ
  have hAPQ := integral_inner_le_norm_toLp_mul hAP hQ
  have hsum : ‖hPQ.toLp (P + Q)‖ ≤ ‖hP.toLp P‖ + ‖hQ.toLp Q‖ := by
    rw [MemLp.toLp_add]
    exact norm_add_le _ _
  have hBpair' : |∫ x, inner ℝ (B x) (P x + Q x) ∂μ| ≤
      R * (‖hP.toLp P‖ + ‖hQ.toLp Q‖) := by
    apply hBpair.trans
    exact mul_le_mul hboundB hsum (norm_nonneg _) hR
  have hAPQ' : |∫ x, inner ℝ (AP x) (Q x) ∂μ| ≤
      L * ‖hP.toLp P‖ * ‖hQ.toLp Q‖ := by
    exact hAPQ.trans (mul_le_mul_of_nonneg_right hboundAP (norm_nonneg _))
  have hid : (∫ x, inner ℝ (AP x + B x) (P x + Q x) ∂μ) =
      (∫ x, inner ℝ (AP x) (P x) ∂μ) +
        (∫ x, inner ℝ (AP x) (Q x) ∂μ) +
        (∫ x, inner ℝ (B x) (P x + Q x) ∂μ) := by
    have hiAP : Integrable (fun x ↦ inner ℝ (AP x) (P x + Q x)) μ :=
      memLp_two_integrable_inner hAP hPQ
    have hiB : Integrable (fun x ↦ inner ℝ (B x) (P x + Q x)) μ :=
      memLp_two_integrable_inner hB hPQ
    simp_rw [inner_add_left]
    rw [integral_add hiAP hiB]
    simp_rw [inner_add_right]
    rw [integral_add (memLp_two_integrable_inner hAP hP) (memLp_two_integrable_inner hAP hQ)]
  have hmain := integrated_coercivity hP hAP hcoercive
  have hnegB := neg_le_abs (∫ x, inner ℝ (B x) (P x + Q x) ∂μ)
  have hnegA := neg_le_abs (∫ x, inner ℝ (AP x) (Q x) ∂μ)
  have hpos := le_abs_self (∫ x, inner ℝ (AP x + B x) (P x + Q x) ∂μ)
  rw [hid] at hweak hpos
  nlinarith


private theorem compact_weak_test_source_difference_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} {w f : E → ℝ} {W : E → E}
    (hK : IsCompact K) (hw : MemLp w 2 volume) (hW : MemLp W 2 volume)
    (hf : MemLp f 2 volume)
    (hws : ∀ᵐ x ∂volume, x ∉ K → w x = 0)
    (hWs : ∀ᵐ x ∂volume, x ∉ K → W x = 0)
    (hgrad : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x, w x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x, inner ℝ (W x) v * ψ x)) (h : E) :
    |∫ x, (f (x + h) - f x) * w x| ≤
      ‖h‖ * ‖hf.toLp f‖ * ‖hW.toLp W‖ := by
  let Z : E → ℝ := fun x ↦ w x - w (x + -h)
  have hwshift : MemLp (fun x ↦ w (x + -h)) 2 volume :=
    hw.comp_measurePreserving (measurePreserving_add_right volume (-h))
  have hZ : MemLp Z 2 volume := hw.sub hwshift
  have ht := eLpNorm_translate_sub_le_of_compact_weak_gradient hK hw hW hws hWs hgrad (-h)
  have hzeq : eLpNorm Z 2 volume = eLpNorm (fun x ↦ w (x + -h) - w x) 2 volume := by
    exact eLpNorm_sub_comm w (fun x ↦ w (x + -h)) 2 volume
  rw [← hzeq, norm_neg] at ht
  have hnorm : ‖hZ.toLp Z‖ ≤ ‖h‖ * ‖hW.toLp W‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW.eLpNorm_ne_top) ht
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg h)] using hb
  have hfshift : MemLp (fun x ↦ f (x + h)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume h)
  have hi1 : Integrable (fun x ↦ f (x + h) * w x) volume := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      integrable_inner_of_memLp_two hfshift hw
  have hi2 : Integrable (fun x ↦ f x * w x) volume := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      integrable_inner_of_memLp_two hf hw
  rw [finite_difference_integration_by_parts h hi1 hi2, abs_neg]
  have he : (∫ x, f x * (w x - w (x - h))) = ∫ x, inner ℝ (f x) (Z x) := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Z, sub_eq_add_neg, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [he]
  apply (integral_inner_le_norm_toLp_mul hf hZ).trans
  nlinarith [mul_le_mul_of_nonneg_left hnorm (norm_nonneg (hf.toLp f))]

private theorem difference_flux_pairing_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U V : TopologicalSpace.Opens E}
    {K : Set E} {w f : E → ℝ} {W F : E → E}
    (hK : IsCompact K) (hKV : K ⊆ (V : Set E))
    (hw : MemLp w 2 volume) (hW : MemLp W 2 volume)
    (hf : MemLp f 2 volume) (hF : MemLp F 2 volume)
    (hws : ∀ᵐ x ∂volume, x ∉ K → w x = 0)
    (hWs : ∀ᵐ x ∂volume, x ∉ K → W x = 0)
    (hgrad : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x, w x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x, inner ℝ (W x) v * ψ x))
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x, inner ℝ (F x)
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x, f x * ψ x)
    (h : E) (hVU : (V : Set E) ⊆ (U : Set E))
    (hshift : ∀ x ∈ (V : Set E), x + h ∈ (U : Set E)) :
    |∫ x, inner ℝ (F (x + h) - F x) (W x)| ≤
      ‖h‖ * ‖hf.toLp f‖ * ‖hW.toLp W‖ := by
  have hFdiff : MemLp (fun x ↦ F (x + h) - F x) 2 volume :=
    (hF.comp_measurePreserving (measurePreserving_add_right volume h)).sub hF
  have hfdiff : MemLp (fun x ↦ f (x + h) - f x) 2 volume :=
    (hf.comp_measurePreserving (measurePreserving_add_right volume h)).sub hf
  have he := compact_weak_gradient_test_extension hK hKV hw hW hfdiff hFdiff hws hWs hgrad
    (difference_weak_equation_on_interior hF hf hweak h hVU hshift)
  rw [he]
  exact compact_weak_test_source_difference_bound hK hw hW hf hws hWs hgrad h

private theorem norm_toLp_le_of_pointwise_bound
    {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {P : X → E} {Q : X → F} {C : ℝ}
    (hP : MemLp P 2 μ) (hQ : MemLp Q 2 μ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂μ, ‖Q x‖ ≤ C * ‖P x‖) :
    ‖hQ.toLp Q‖ ≤ C * ‖hP.toLp P‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hQ.aestronglyMeasurable hbound 2
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP.eLpNorm_ne_top) hle
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using he

private theorem scaled_difference_flux_pairing_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U V : TopologicalSpace.Opens E}
    {K : Set E} {w f : E → ℝ} {W F : E → E}
    (hK : IsCompact K) (hKV : K ⊆ (V : Set E))
    (hw : MemLp w 2 volume) (hW : MemLp W 2 volume)
    (hf : MemLp f 2 volume) (hF : MemLp F 2 volume)
    (hws : ∀ᵐ x ∂volume, x ∉ K → w x = 0)
    (hWs : ∀ᵐ x ∂volume, x ∉ K → W x = 0)
    (hgrad : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x, w x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x, inner ℝ (W x) v * ψ x))
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x, inner ℝ (F x)
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x, f x * ψ x)
    (h : E) (t : ℝ) (hVU : (V : Set E) ⊆ (U : Set E))
    (hshift : ∀ x ∈ (V : Set E), x + h ∈ (U : Set E)) :
    |∫ x, inner ℝ (t⁻¹ • (F (x + h) - F x)) (W x)| ≤
      |t⁻¹| * ‖h‖ * ‖hf.toLp f‖ * ‖hW.toLp W‖ := by
  simp_rw [real_inner_smul_left]
  rw [integral_const_mul, abs_mul]
  have hb := difference_flux_pairing_bound hK hKV hw hW hf hF hws hWs hgrad hweak h hVU hshift
  nlinarith [mul_le_mul_of_nonneg_left hb (abs_nonneg t⁻¹)]

private theorem cutoff_difference_flux_pairing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B : E →L[ℝ] E) (G H N : E) (a χ d : ℝ) :
    inner ℝ (a • (A H - B G))
      (χ ^ 2 • (a • (H - G)) + (2 * χ * d) • N) =
    inner ℝ (A (χ • (a • (H - G))) + χ • (a • ((A - B) G)))
      (χ • (a • (H - G)) + (2 * d) • N) := by
  have hc : a • (A H - B G) = A (a • (H - G)) + a • ((A - B) G) := by
    simp only [map_sub, map_smul, sub_apply, smul_sub]
    abel
  rw [hc]
  simp only [map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

private theorem cutoff_energy_from_scaled_difference_equation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U V : TopologicalSpace.Opens E}
    {K : Set E} {w f χ : E → ℝ} {W F P Q B AP : E → E}
    {c L R : ℝ}
    (hK : IsCompact K) (hKV : K ⊆ (V : Set E))
    (hw : MemLp w 2 volume) (hW : MemLp W 2 volume)
    (hf : MemLp f 2 volume) (hF : MemLp F 2 volume)
    (hP : MemLp P 2 volume) (hQ : MemLp Q 2 volume)
    (hB : MemLp B 2 volume) (hAP : MemLp AP 2 volume)
    (hR : 0 ≤ R) (hχ : ∀ᵐ x ∂volume, |χ x| ≤ 1)
    (hWformula : ∀ᵐ x ∂volume, W x = χ x • (P x + Q x))
    (hcoercive : ∀ᵐ x ∂volume, c * ‖P x‖ ^ 2 ≤ inner ℝ (AP x) (P x))
    (hboundAP : ‖hAP.toLp AP‖ ≤ L * ‖hP.toLp P‖)
    (hboundB : ‖hB.toLp B‖ ≤ R)
    (hws : ∀ᵐ x ∂volume, x ∉ K → w x = 0)
    (hWs : ∀ᵐ x ∂volume, x ∉ K → W x = 0)
    (hgrad : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x, w x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x, inner ℝ (W x) v * ψ x))
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x, inner ℝ (F x)
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x, f x * ψ x)
    (h : E) (t : ℝ) (hVU : (V : Set E) ⊆ (U : Set E))
    (hshift : ∀ x ∈ (V : Set E), x + h ∈ (U : Set E))
    (hflux : ∀ᵐ x ∂volume,
      inner ℝ (AP x + B x) (P x + Q x) =
        inner ℝ (t⁻¹ • (F (x + h) - F x)) (W x)) :
    c * ‖hP.toLp P‖ ^ 2 ≤
      (L * ‖hQ.toLp Q‖ + R + |t⁻¹| * ‖h‖ * ‖hf.toLp f‖) * ‖hP.toLp P‖ +
        (R + |t⁻¹| * ‖h‖ * ‖hf.toLp f‖) * ‖hQ.toLp Q‖ := by
  have hPQ := hP.add hQ
  have hWnorm : ‖hW.toLp W‖ ≤ ‖hP.toLp P‖ + ‖hQ.toLp Q‖ := by
    have hb : ‖hW.toLp W‖ ≤ 1 * ‖hPQ.toLp (P + Q)‖ := by
      apply norm_toLp_le_of_pointwise_bound hPQ hW zero_le_one
      filter_upwards [hWformula, hχ] with x hx hc
      rw [hx, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    rw [one_mul, MemLp.toLp_add hP hQ] at hb
    exact hb.trans (norm_add_le _ _)
  have hsource := scaled_difference_flux_pairing_bound hK hKV hw hW hf hF
    hws hWs hgrad hweak h t hVU hshift
  have hid : (∫ x, inner ℝ (AP x + B x) (P x + Q x)) =
      ∫ x, inner ℝ (t⁻¹ • (F (x + h) - F x)) (W x) := integral_congr_ae hflux
  have htest : |∫ x, inner ℝ (AP x + B x) (P x + Q x)| ≤
      (|t⁻¹| * ‖h‖ * ‖hf.toLp f‖) * (‖hP.toLp P‖ + ‖hQ.toLp Q‖) := by
    rw [hid]
    apply hsource.trans
    exact mul_le_mul_of_nonneg_left hWnorm (by positivity)
  exact L2_energy_bound hR hP hQ hB hAP hcoercive hboundAP hboundB htest

private theorem weak_gradient_quotient_norm_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} {u : E → ℝ} {G : E → E}
    (hK : IsCompact K) (hu : MemLp u 2 volume) (hG : MemLp G 2 volume)
    (hus : ∀ᵐ x ∂volume, x ∉ K → u x = 0)
    (hGs : ∀ᵐ x ∂volume, x ∉ K → G x = 0)
    (hgrad : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x, inner ℝ (G x) v * ψ x)) (h : E) (t : ℝ) :
    let q : E → ℝ := fun x ↦ t⁻¹ * (u (x + h) - u x)
    ∃ hq : MemLp q 2 volume,
      ‖hq.toLp q‖ ≤ |t⁻¹| * ‖h‖ * ‖hG.toLp G‖ := by
  let q : E → ℝ := fun x ↦ t⁻¹ * (u (x + h) - u x)
  have hdiff : MemLp (fun x ↦ u (x + h) - u x) 2 volume :=
    (hu.comp_measurePreserving (measurePreserving_add_right volume h)).sub hu
  have hq : MemLp q 2 volume := by
    simpa only [q, Pi.smul_def, smul_eq_mul] using hdiff.const_smul t⁻¹
  refine ⟨hq, ?_⟩
  have he : hq.toLp q = t⁻¹ • hdiff.toLp (fun x ↦ u (x + h) - u x) := by
    simpa only [q, Pi.smul_def, smul_eq_mul] using MemLp.toLp_const_smul t⁻¹ hdiff
  rw [he, norm_smul, Real.norm_eq_abs, Lp.norm_toLp, Lp.norm_toLp]
  have hb := eLpNorm_translate_sub_le_of_compact_weak_gradient hK hu hG hus hGs hgrad h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg h)] at hr
  nlinarith [mul_le_mul_of_nonneg_left hr (abs_nonneg t⁻¹)]

private theorem inverse_step_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : E) (t : ℝ) (ht : t ≠ 0) : |t⁻¹| * ‖t • v‖ = ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]

private theorem cutoff_operator_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E}
    {P : E → E} {A : E → (E →L[ℝ] E)} {L : ℝ}
    (hP : MemLp P 2 μ) (hAP : AEStronglyMeasurable (fun x ↦ A x (P x)) μ)
    (hL : 0 ≤ L) (hA : ∀ᵐ x ∂μ, P x ≠ 0 → ‖A x‖ ≤ L) :
    ∃ hmem : MemLp (fun x ↦ A x (P x)) 2 μ,
      ‖hmem.toLp (fun x ↦ A x (P x))‖ ≤ L * ‖hP.toLp P‖ := by
  have hbound : ∀ᵐ x ∂μ, ‖A x (P x)‖ ≤ L * ‖P x‖ := by
    filter_upwards [hA] with x hx
    by_cases hzero : P x = 0
    · simp only [hzero, map_zero, norm_zero, mul_zero, le_refl]
    · exact (A x).le_opNorm (P x) |>.trans
        (mul_le_mul_of_nonneg_right (hx hzero) (norm_nonneg _))
  have hm := hP.of_le_mul hAP hbound
  exact ⟨hm, norm_toLp_le_of_pointwise_bound hP hm hL hbound⟩

private theorem cutoff_commutator_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {G : E → E}
    {A : E → (E →L[ℝ] E)} {χ : E → ℝ} {D : ℝ}
    (hG : MemLp G 2 volume) (h : E) (t : ℝ) (hD : 0 ≤ D)
    (hBmeas : AEStronglyMeasurable
      (fun x ↦ χ x • (t⁻¹ • ((A (x + h) - A x) (G x)))) volume)
    (hχ : ∀ᵐ x ∂volume, |χ x| ≤ 1)
    (hA : ∀ᵐ x ∂volume, χ x ≠ 0 → ‖A (x + h) - A x‖ ≤ D * ‖h‖) :
    ∃ hB : MemLp (fun x ↦ χ x • (t⁻¹ • ((A (x + h) - A x) (G x)))) 2 volume,
      ‖hB.toLp (fun x ↦ χ x • (t⁻¹ • ((A (x + h) - A x) (G x))))‖ ≤
        (D * (|t⁻¹| * ‖h‖)) * ‖hG.toLp G‖ := by
  let B : E → E := fun x ↦ χ x • (t⁻¹ • ((A (x + h) - A x) (G x)))
  have hbound : ∀ᵐ x ∂volume, ‖B x‖ ≤ (D * (|t⁻¹| * ‖h‖)) * ‖G x‖ := by
    filter_upwards [hχ, hA] with x hc ha
    by_cases hz : χ x = 0
    · simp only [B, hz, zero_smul, norm_zero]
      positivity
    · have hop := (A (x + h) - A x).le_opNorm (G x)
      have hcoef := ha hz
      dsimp only [B]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc
        |χ x| * (|t⁻¹| * ‖(A (x + h) - A x) (G x)‖) ≤
            1 * (|t⁻¹| * ((D * ‖h‖) * ‖G x‖)) := by
          exact mul_le_mul hc (mul_le_mul_of_nonneg_left
            (hop.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))) (abs_nonneg _))
            (by positivity) zero_le_one
        _ = _ := by ring
  have hm : MemLp B 2 volume := hG.of_le_mul hBmeas hbound
  exact ⟨hm, norm_toLp_le_of_pointwise_bound hG hm (by positivity) hbound⟩

private theorem quadratic_absorption {c X R S : ℝ} (hc : 0 < c)
    (h : c * X ^ 2 ≤ R * X + S) :
    X ^ 2 ≤ R ^ 2 / c ^ 2 + 2 * S / c := by
  have hs := sq_nonneg (c * X - R)
  have hc0 := hc.ne'
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have he : R ^ 2 / c ^ 2 + 2 * S / c = (R ^ 2 + 2 * S * c) / c ^ 2 := by
    field_simp
  rw [he]
  apply (le_div_iff₀ hc2).mpr
  nlinarith [mul_le_mul_of_nonneg_left h hc.le]

private theorem cutoff_difference_norm_sq_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U V : TopologicalSpace.Opens E}
    {K : Set E} {u f : E → ℝ} {G : E → E} {A : E → (E →L[ℝ] E)}
    (hK : IsCompact K) (hu : MemLp u 2 volume) (hG : MemLp G 2 volume)
    (hf : MemLp f 2 volume) (hF : MemLp (fun x ↦ A x (G x)) 2 volume)
    (hAm : AEStronglyMeasurable A volume)
    (hus : ∀ᵐ x ∂volume, x ∉ K → u x = 0)
    (hGs : ∀ᵐ x ∂volume, x ∉ K → G x = 0)
    (hgrad : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x, inner ℝ (G x) v * ψ x))
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x, inner ℝ (A x (G x))
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x, f x * ψ x)
    (χ : E → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχV : tsupport χ ⊆ (V : Set E)) (hχ1 : ∀ x, |χ x| ≤ 1)
    {c L D B : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hχD : ∀ x, ‖fderiv ℝ χ x‖ ≤ B)
    (h : E) (t : ℝ) (ht : t ≠ 0)
    (hVU : (V : Set E) ⊆ (U : Set E))
    (hshift : ∀ x ∈ (V : Set E), x + h ∈ (U : Set E))
    (hAop : ∀ x ∈ tsupport χ, ‖A (x + h)‖ ≤ L)
    (hAc : ∀ x ∈ tsupport χ, ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A (x + h) v) v)
    (hAdiff : ∀ x ∈ tsupport χ, ‖A (x + h) - A x‖ ≤ D * ‖h‖) :
    let P : E → E := fun x ↦ χ x • (t⁻¹ • (G (x + h) - G x))
    let M := |t⁻¹| * ‖h‖ * ‖hG.toLp G‖
    let R := D * M
    let S := |t⁻¹| * ‖h‖ * ‖hf.toLp f‖
    let Q := 2 * B * M
    ∃ hP : MemLp P 2 volume,
      ‖hP.toLp P‖ ^ 2 ≤ (L * Q + R + S) ^ 2 / c ^ 2 + 2 * ((R + S) * Q) / c := by
  dsimp only
  let q : E → ℝ := fun x ↦ (u (x + h) - u x) / t
  let δG : E → E := fun x ↦ t⁻¹ • (G (x + h) - G x)
  let N : E → E := fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x)
  let P : E → E := fun x ↦ χ x • δG x
  let Q : E → E := fun x ↦ (2 * q x) • N x
  let AP : E → E := fun x ↦ A (x + h) (P x)
  let Bf : E → E := fun x ↦ χ x • (t⁻¹ • ((A (x + h) - A x) (G x)))
  let w : E → ℝ := fun x ↦ χ x ^ 2 * q x
  let W : E → E := fun x ↦ χ x ^ 2 • δG x + (2 * χ x * q x) • N x
  let M := |t⁻¹| * ‖h‖ * ‖hG.toLp G‖
  let R := D * M
  let S := |t⁻¹| * ‖h‖ * ‖hf.toLp f‖
  let Q₀ := 2 * B * M
  have hδG : MemLp δG 2 volume := by
    simpa only [δG, Function.comp_def, Pi.sub_def, Pi.smul_def] using
      ((hG.comp_measurePreserving (measurePreserving_add_right volume h)).sub hG).const_smul t⁻¹
  have hPmeas : AEStronglyMeasurable P volume :=
    hχ.continuous.aestronglyMeasurable.smul hδG.aestronglyMeasurable
  have hP : MemLp P 2 volume := hδG.of_le_mul hPmeas (Filter.Eventually.of_forall fun x ↦ by
    change ‖χ x • δG x‖ ≤ 1 * ‖δG x‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hχ1 x) (norm_nonneg _))
  have hAmh := hAm.comp_measurePreserving (measurePreserving_add_right volume h)
  have hAPm : AEStronglyMeasurable AP volume :=
    (ContinuousLinearMap.apply ℝ E).flip.continuous₂.comp_aestronglyMeasurable₂ hAmh hPmeas
  obtain ⟨hAP, hAPnorm⟩ := cutoff_operator_bound hP hAPm hL (Filter.Eventually.of_forall fun x hx ↦ by
    apply hAop x
    apply subset_tsupport χ
    intro hz
    apply hx
    simp only [P, hz, zero_smul])
  have hNcont : Continuous N :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hχ.fderiv_right (by simp) : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ χ)).continuous)
  obtain ⟨hq', hqnorm'⟩ := weak_gradient_quotient_norm_bound hK hu hG hus hGs hgrad h t
  have hq : MemLp q 2 volume := by
    simpa only [q, div_eq_mul_inv, mul_comm] using hq'
  have hqnorm : ‖hq.toLp q‖ ≤ M := by
    simpa only [q, M, div_eq_mul_inv, mul_comm] using hqnorm'
  have hQm : AEStronglyMeasurable Q volume :=
    (hq.aestronglyMeasurable.const_mul 2).smul hNcont.aestronglyMeasurable
  have hQbound : ∀ᵐ x ∂volume, ‖Q x‖ ≤ (2 * B) * ‖q x‖ := Filter.Eventually.of_forall fun x ↦ by
    dsimp only [Q]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hn : ‖N x‖ ≤ B := by
      rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
      exact hχD x
    rw [Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hn (abs_nonneg (q x))]
  have hQ : MemLp Q 2 volume := hq.of_le_mul hQm hQbound
  have hQnorm : ‖hQ.toLp Q‖ ≤ Q₀ :=
    (norm_toLp_le_of_pointwise_bound hq hQ (by positivity) hQbound).trans
      (mul_le_mul_of_nonneg_left hqnorm (by positivity))
  have hBfm : AEStronglyMeasurable Bf volume := by
    exact hχ.continuous.aestronglyMeasurable.smul
      ((((ContinuousLinearMap.apply ℝ E).flip.continuous₂.comp_aestronglyMeasurable₂
        (hAmh.sub hAm) hG.aestronglyMeasurable).const_smul t⁻¹))
  obtain ⟨hBf, hBfnorm⟩ := cutoff_commutator_bound hG h t hD hBfm
    (Filter.Eventually.of_forall hχ1) (Filter.Eventually.of_forall fun x hx ↦
      hAdiff x (subset_tsupport χ hx))
  have hBfnorm' : ‖hBf.toLp Bf‖ ≤ R := by simpa only [R, M, mul_assoc] using hBfnorm
  have hu_top : MemLp u 2 (volume.restrict (⊤ : TopologicalSpace.Opens E)) := by simpa using hu
  have hG_top : MemLp G 2 (volume.restrict (⊤ : TopologicalSpace.Opens E)) := by simpa using hG
  have hg_top : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x in (⊤ : TopologicalSpace.Opens E), u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in (⊤ : TopologicalSpace.Opens E), inner ℝ (G x) v * ψ x) := by simpa using hgrad
  obtain ⟨hw, hW, hws, hWs, hgw⟩ := compact_cutoff_difference_weak_gradient
    hu_top hG_top hg_top χ hχ hχc (by simp) h (by simp) t ht
  have hWform : ∀ᵐ x ∂volume, W x = χ x • (P x + Q x) := Filter.Eventually.of_forall fun x ↦ by
    dsimp only [W, P, Q]
    simp only [smul_add, smul_smul, pow_two]
    module
  have hcoercive : ∀ᵐ x ∂volume, c * ‖P x‖ ^ 2 ≤ inner ℝ (AP x) (P x) :=
    Filter.Eventually.of_forall fun x ↦ by
      by_cases hz : χ x = 0
      · simp only [AP, P, hz, zero_smul, map_zero, inner_zero_left, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, le_refl]
      · exact hAc x (subset_tsupport χ hz) (P x)
  have hflux : ∀ᵐ x ∂volume, inner ℝ (AP x + Bf x) (P x + Q x) =
      inner ℝ (t⁻¹ • (A (x + h) (G (x + h)) - A x (G x))) (W x) :=
    Filter.Eventually.of_forall fun x ↦
      (cutoff_difference_flux_pairing (A (x + h)) (A x) (G x) (G (x + h)) (N x) t⁻¹ (χ x) (q x)).symm
  have he := cutoff_energy_from_scaled_difference_equation hχc hχV hw hW hf hF
    hP hQ hBf hAP (by dsimp [R, M]; positivity) (Filter.Eventually.of_forall hχ1)
    hWform hcoercive hAPnorm hBfnorm' hws hWs hgw hweak h t hVU hshift hflux
  have he' : c * ‖hP.toLp P‖ ^ 2 ≤
      (L * Q₀ + R + S) * ‖hP.toLp P‖ + (R + S) * Q₀ := by
    have hR : 0 ≤ R := by dsimp [R, M]; positivity
    have hS : 0 ≤ S := by dsimp [S]; positivity
    have hb1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQnorm hL) (norm_nonneg (hP.toLp P))
    have hb2 := mul_le_mul_of_nonneg_left hQnorm (add_nonneg hR hS)
    dsimp only [S] at *
    nlinarith
  exact ⟨hP, quadratic_absorption hc he'⟩

private theorem eLpNorm_le_ofReal_sqrt_of_norm_sq_le
    {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
    {P : X → E} (hP : MemLp P 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ‖hP.toLp P‖ ^ 2 ≤ C) :
    eLpNorm P 2 μ ≤ ENNReal.ofReal (Real.sqrt C) := by
  have hn : ‖hP.toLp P‖ ≤ Real.sqrt C := (Real.le_sqrt (norm_nonneg _) hC).mpr hb
  rw [Lp.norm_toLp] at hn
  have he : eLpNorm P 2 μ = ENNReal.ofReal (eLpNorm P 2 μ).toReal :=
    (ENNReal.ofReal_toReal hP.eLpNorm_ne_top).symm
  rw [he]
  exact ENNReal.ofReal_le_ofReal hn

/-- Uniform genuine interior gradient difference quotients from the original weak elliptic equation. -/
theorem eLpNorm_gradient_difference_le_of_elliptic_weak_equation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U V Ω : TopologicalSpace.Opens E}
    {K : Set E} {u f : E → ℝ} {G : E → E} {A : E → (E →L[ℝ] E)}
    (hK : IsCompact K) (hu : MemLp u 2 volume) (hG : MemLp G 2 volume)
    (hf : MemLp f 2 volume)
    (hus : ∀ᵐ x ∂volume, x ∉ K → u x = 0)
    (hGs : ∀ᵐ x ∂volume, x ∉ K → G x = 0)
    (hgrad : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x, inner ℝ (G x) v * ψ x))
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, inner ℝ (A x (G x))
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x in U, f x * ψ x)
    (hA : ContDiffOn ℝ 1 A U) (hU : Convex ℝ (U : Set E))
    (χ : E → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχV : tsupport χ ⊆ (V : Set E)) (hχ1 : ∀ x, |χ x| ≤ 1)
    (hχΩ : ∀ x ∈ (Ω : Set E), χ x = 1)
    {c L D B ε : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hχD : ∀ x, ‖fderiv ℝ χ x‖ ≤ B)
    (hVU : (V : Set E) ⊆ (U : Set E))
    (hshift : ∀ (v : E), ‖v‖ = 1 → ∀ t : ℝ, 0 < t → t < ε →
      ∀ x ∈ (V : Set E), x + t • v ∈ (U : Set E))
    (hAop : ∀ x ∈ (U : Set E), ‖A x‖ ≤ L)
    (hAc : ∀ x ∈ (U : Set E), ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v)
    (hAD : ∀ x ∈ (U : Set E), ‖fderiv ℝ A x‖ ≤ D) :
    let g := ‖hG.toLp G‖
    let z := ‖hf.toLp f‖
    let C := Real.sqrt ((L * (2 * B * g) + D * g + z) ^ 2 / c ^ 2 +
      2 * ((D * g + z) * (2 * B * g)) / c)
    ∀ (v : E), ‖v‖ = 1 → ∀ t : ℝ, 0 < t → t < ε →
      eLpNorm (fun x ↦ t⁻¹ • (G (x + t • v) - G x)) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal C := by
  dsimp only
  let A₀ : E → (E →L[ℝ] E) := (U : Set E).indicator A
  let f₀ : E → ℝ := (U : Set E).indicator f
  have hA₀m : AEStronglyMeasurable A₀ volume :=
    (aestronglyMeasurable_indicator_iff U.isOpen.measurableSet).mpr
      (hA.continuousOn.aestronglyMeasurable U.isOpen.measurableSet)
  have hF₀m : AEStronglyMeasurable (fun x ↦ A₀ x (G x)) volume :=
    (ContinuousLinearMap.apply ℝ E).flip.continuous₂.comp_aestronglyMeasurable₂ hA₀m hG.aestronglyMeasurable
  have hF₀ : MemLp (fun x ↦ A₀ x (G x)) 2 volume := by
    apply hG.of_le_mul hF₀m
    filter_upwards [] with x
    by_cases hx : x ∈ (U : Set E)
    · rw [show A₀ x = A x by simp only [A₀, Set.indicator_of_mem hx]]
      exact ((A x).le_opNorm (G x)).trans
        (mul_le_mul_of_nonneg_right (hAop x hx) (norm_nonneg _))
    · simp only [A₀, Set.indicator_of_notMem hx, zero_apply, norm_zero]
      positivity
  have hf₀ : MemLp f₀ 2 volume := hf.indicator U.isOpen.measurableSet.nullMeasurableSet
  have hfnorm : ‖hf₀.toLp f₀‖ ≤ ‖hf.toLp f‖ := by
    have hb : ∀ᵐ x ∂volume, ‖f₀ x‖ ≤ 1 * ‖f x‖ := Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ (U : Set E) <;> simp [f₀, hx]
    simpa only [one_mul] using norm_toLp_le_of_pointwise_bound hf hf₀ zero_le_one hb
  have hweak₀ : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x, inner ℝ (A₀ x (G x))
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x, f₀ x * ψ x := by
    intro ψ
    rw [show (fun x ↦ inner ℝ (A₀ x (G x))
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
        (U : Set E).indicator (fun x ↦ inner ℝ (A x (G x))
          ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) by
      funext x; by_cases hx : x ∈ (U : Set E) <;> simp [A₀, hx],
      show (fun x ↦ f₀ x * ψ x) = (U : Set E).indicator (fun x ↦ f x * ψ x) by
        funext x; by_cases hx : x ∈ (U : Set E) <;> simp [f₀, hx],
      integral_indicator U.isOpen.measurableSet, integral_indicator U.isOpen.measurableSet]
    exact hweak ψ
  intro v hv t ht htε
  have htn := ne_of_gt ht
  have hratio : |t⁻¹| * ‖t • v‖ = 1 := by rw [inverse_step_norm v t htn, hv]
  have hAe (x : E) (hx : x ∈ tsupport χ) : A₀ (x + t • v) = A (x + t • v) := by
    simp only [A₀, Set.indicator_of_mem (hshift v hv t ht htε x (hχV hx))]
  have hAe₀ (x : E) (hx : x ∈ tsupport χ) : A₀ x = A x := by
    simp only [A₀, Set.indicator_of_mem (hVU (hχV hx))]
  have hdiff : ∀ x ∈ tsupport χ, ‖A₀ (x + t • v) - A₀ x‖ ≤ D * ‖t • v‖ := by
    intro x hx
    rw [hAe x hx, hAe₀ x hx]
    have hAd (y : E) (hy : y ∈ (U : Set E)) : DifferentiableAt ℝ A y :=
      (hA.differentiableOn (by norm_num) y hy).differentiableAt (U.isOpen.mem_nhds hy)
    have hb := hU.norm_image_sub_le_of_norm_fderiv_le hAd hAD
      (hVU (hχV hx)) (hshift v hv t ht htε x (hχV hx))
    simpa only [add_sub_cancel_left] using hb
  obtain ⟨hP, hPbound⟩ := cutoff_difference_norm_sq_bound hK hu hG hf₀ hF₀ hA₀m hus hGs hgrad hweak₀
    χ hχ hχc hχV hχ1 hc hL hD hB hχD (t • v) t htn hVU (hshift v hv t ht htε)
    (fun x hx ↦ by rw [hAe x hx]; exact hAop _ (hshift v hv t ht htε x (hχV hx)))
    (fun x hx w ↦ by rw [hAe x hx]; exact hAc _ (hshift v hv t ht htε x (hχV hx)) w) hdiff
  rw [hratio] at hPbound
  simp only [one_mul] at hPbound
  let g := ‖hG.toLp G‖
  let z := ‖hf.toLp f‖
  let C₂ := (L * (2 * B * g) + D * g + z) ^ 2 / c ^ 2 +
      2 * ((D * g + z) * (2 * B * g)) / c
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂, g, z]; positivity
  have hPbound' : ‖hP.toLp (fun x ↦ χ x • (t⁻¹ • (G (x + t • v) - G x)))‖ ^ 2 ≤ C₂ := by
    apply hPbound.trans
    dsimp only [C₂, g, z]
    apply add_le_add
    · apply div_le_div_of_nonneg_right _ (sq_nonneg c)
      apply pow_le_pow_left₀ (by positivity)
      exact add_le_add le_rfl hfnorm
    · apply div_le_div_of_nonneg_right _ hc.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl hfnorm) (by positivity)) (by norm_num)
  have hnorm := eLpNorm_le_ofReal_sqrt_of_norm_sq_le hP hC₂ hPbound'
  have hrestrict := eLpNorm_mono_measure (f := fun x ↦ χ x • (t⁻¹ • (G (x + t • v) - G x)))
    (p := (2 : ℝ≥0∞)) (μ := volume) (ν := volume.restrict (Ω : Set E)) Measure.restrict_le_self
  have heq : eLpNorm (fun x ↦ χ x • (t⁻¹ • (G (x + t • v) - G x))) 2 (volume.restrict Ω) =
      eLpNorm (fun x ↦ t⁻¹ • (G (x + t • v) - G x)) 2 (volume.restrict Ω) := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [hχΩ x hx, one_smul]
  rw [heq] at hrestrict
  exact hrestrict.trans hnorm


end CriticalPoint
