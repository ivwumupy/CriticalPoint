module

public import CriticalPoint.Analysis.MollifierL2Convergence
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Smooth test density for genuine compact H1 weak-gradient pairs

Let `w` and `G` belong to the actual Lebesgue L2 spaces on a finite-dimensional
real inner product space. Suppose both vanish almost everywhere outside a compact
set `K` contained in an open set `Ω`, and genuine global compact smooth scalar
tests identify `G` as the weak gradient of `w`. Then there are native
`TestFunction Ω ℝ ⊤` approximating `w` in L2 whose actual Riesz gradients
approximate `G` in L2. No classical derivative of `w`, pre-existing smooth
approximation, or extension of the weak equation to H1 tests is assumed.

Replace the functions by their compactly supported indicator representatives.
Normalized smooth compact kernels with radii tending to zero stay within a fixed
compact neighbourhood of `K` inside `Ω`. Native convolution support and smoothness
results produce the genuine tests. A reflected kernel test proves that their
actual Fréchet derivatives are the Riesz functionals of the mollified weak
gradient. Genuine vector-valued L2 mollifier convergence applies to the scalar
and gradient representatives; the L2 membership of every convolution follows
from smoothness and compact support, rather than being assumed.

This is the standard compact H1 test-density argument needed to justify
cutoff finite-difference tests in the local elliptic H2 estimate, part of the
geometric elliptic realization behind Gu–Yau, `critical-points.pdf`, Theorem 1.2.
The reflected-kernel argument follows the genuine local scalar-test calculation
in `WeakGradientConvolution`, generalized here to the actual finite-dimensional
domain used by the local elliptic consumer.
-/

@[expose] public section

open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution Pointwise

noncomputable section
namespace CriticalPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem global_convolution_gradient
    {w κ : E → ℝ} {G : E → E}
    (hw : Integrable w volume) (hG : Integrable G volume)
    (hgrad : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ y, w y * fderiv ℝ (ψ : E → ℝ) y v) =
        -(∫ y, inner ℝ (G y) v * ψ y))
    (hκsmooth : ContDiff ℝ (⊤ : ℕ∞) κ) (hκcompact : HasCompactSupport κ)
    (x : E) :
    HasFDerivAt (w ⋆[lsmul ℝ ℝ, volume] κ)
      ((InnerProductSpace.toDual ℝ E) ((κ ⋆[lsmul ℝ ℝ, volume] G) x)) x := by
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤ :=
    ⟨fun y ↦ κ (x - y), hκsmooth.comp (contDiff_const.sub contDiff_id),
      hκcompact.comp_homeomorph (Homeomorph.subLeft x), by simp⟩
  have hdκ : Differentiable ℝ κ := hκsmooth.differentiable (by simp)
  have hreflect (y v : E) : fderiv ℝ (fun z ↦ κ (x - z)) y v =
      -(fderiv ℝ κ (x - y) v) := by
    have h := (hdκ (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
    simpa [Function.comp_def] using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h.fderiv
  have hpair (v : E) : (∫ y, w y * fderiv ℝ κ (x - y) v) =
      ∫ y, inner ℝ (G y) v * κ (x - y) := by
    apply neg_inj.mp
    have h := hgrad v ψ
    change (∫ y, w y * fderiv ℝ (fun z ↦ κ (x - z)) y v) =
      -(∫ y, inner ℝ (G y) v * κ (x - y)) at h
    simpa only [hreflect, mul_neg, integral_neg] using h
  have hdiff := hκcompact.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    hw.locallyIntegrable (hκsmooth.of_le (by simp)) x
  refine hdiff.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  rw [convolution_precompR_apply (lsmul ℝ ℝ) hw.locallyIntegrable (hκcompact.fderiv ℝ)
    (hκsmooth.continuous_fderiv (by simp)) x v, InnerProductSpace.toDual_apply_apply]
  change (∫ y, w y * fderiv ℝ κ (x - y) v) = _
  rw [hpair]
  have hint : Integrable (fun y ↦ κ y • G (x - y)) volume :=
    hκcompact.convolutionExists_left (lsmul ℝ ℝ) hκsmooth.continuous hG.locallyIntegrable x
  have hcomm : (fun y ↦ inner ℝ (G y) v) ⋆[lsmul ℝ ℝ, volume] κ =
      κ ⋆[lsmul ℝ ℝ, volume] (fun y ↦ inner ℝ (G y) v) :=
    convolution_symm (lsmul ℝ ℝ) (by ext; simp)
  change ((fun y ↦ inner ℝ (G y) v) ⋆[lsmul ℝ ℝ, volume] κ) x = _
  rw [hcomm]
  change (∫ y, κ y * inner ℝ (G (x - y)) v) = inner ℝ (∫ y, κ y • G (x - y)) v
  calc
    _ = ∫ y, inner ℝ v (κ y • G (x - y)) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [inner_smul_right, real_inner_comm v (G (x - y))]
    _ = inner ℝ v (∫ y, κ y • G (x - y)) :=
      (innerSL ℝ v).integral_comp_comm hint
    _ = _ := real_inner_comm _ _

private theorem compact_support_convolution_subset
    {K : Set E} (hK : IsCompact K) {w : E → ℝ} {κ : E → ℝ} {r : ℝ}
    (hw : Function.support w ⊆ K) (hκ : tsupport κ ⊆ closedBall (0 : E) r) :
    tsupport (w ⋆[lsmul ℝ ℝ, volume] κ) ⊆ K + closedBall (0 : E) r := by
  apply closure_minimal
  · exact (support_convolution_subset (lsmul ℝ ℝ)).trans
      (add_subset_add hw ((subset_tsupport κ).trans hκ))
  · exact (hK.add (isCompact_closedBall 0 r)).isClosed

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem add_closedBall_subset_cthickening {K : Set E} {r : ℝ} :
    K + closedBall (0 : E) r ⊆ cthickening r K := by
  rintro x ⟨y, hy, z, hz, rfl⟩
  apply closedBall_subset_cthickening hy r
  simpa only [mem_closedBall, dist_zero_right, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz

private theorem memLp_indicator_integrable {F' : Type*} [NormedAddCommGroup F']
    {w : E → F'} (hw : MemLp w 2 volume) {K : Set E} (hK : IsCompact K) :
    Integrable (K.indicator w) volume := by
  have hwK : MemLp (K.indicator w) 2 volume := hw.indicator hK.measurableSet.nullMeasurableSet
  apply (integrableOn_iff_integrable_of_support_subset (support_indicator_subset ..)).mp
  exact (hwK.locallyIntegrable (by norm_num)).integrableOn_isCompact hK

/-- A genuine compact L2 weak-gradient pair is approximated in both L2 seminorms
by actual smooth compact tests in any open neighbourhood of its support. -/
theorem exists_testFunction_L2_approx_of_compact_weak_gradient
    {Ω : TopologicalSpace.Opens E} {K : Set E} {w : E → ℝ} {G : E → E}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set E))
    (hw : MemLp w 2 volume) (hG : MemLp G 2 volume)
    (hws : ∀ᵐ x ∂volume, x ∉ K → w x = 0)
    (hGs : ∀ᵐ x ∂volume, x ∉ K → G x = 0)
    (hgrad : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x, w x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x, inner ℝ (G x) v * ψ x)) :
    ∃ ψ : ℕ → TestFunction Ω ℝ ⊤,
      Tendsto (fun n ↦ eLpNorm ((ψ n : E → ℝ) - w) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm
        (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ n : E → ℝ) x) - G x)
        2 volume) atTop (𝓝 0) := by
  classical
  let w₀ : E → ℝ := K.indicator w
  let G₀ : E → E := K.indicator G
  have hweq : w₀ =ᵐ[volume] w := by
    filter_upwards [hws] with x hx
    by_cases hxK : x ∈ K
    · simp [w₀, hxK]
    · simp [w₀, hxK, hx hxK]
  have hGeq : G₀ =ᵐ[volume] G := by
    filter_upwards [hGs] with x hx
    by_cases hxK : x ∈ K
    · simp [G₀, hxK]
    · simp [G₀, hxK, hx hxK]
  have hw₀ : MemLp w₀ 2 volume := hw.indicator hK.measurableSet.nullMeasurableSet
  have hG₀ : MemLp G₀ 2 volume := hG.indicator hK.measurableSet.nullMeasurableSet
  have hwi : Integrable w₀ volume := memLp_indicator_integrable hw hK
  have hGi : Integrable G₀ volume := memLp_indicator_integrable hG hK
  have hwc : HasCompactSupport w₀ :=
    HasCompactSupport.intro hK (fun x hx ↦ by simp [w₀, hx])
  have hGc : HasCompactSupport G₀ :=
    HasCompactSupport.intro hK (fun x hx ↦ by simp [G₀, hx])
  have hgrad₀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤) :
      (∫ x, w₀ x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x, inner ℝ (G₀ x) v * ψ x) := by
    calc
      _ = ∫ x, w x * fderiv ℝ (ψ : E → ℝ) x v := by
        apply integral_congr_ae
        filter_upwards [hweq] with x hx
        rw [hx]
      _ = _ := hgrad v ψ
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hGeq] with x hx
        rw [hx]
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  let σ : ℕ → ContDiffBump (0 : E) := fun n ↦
    ⟨(δ / ((n : ℝ) + 1)) / 2, δ / ((n : ℝ) + 1),
      half_pos (div_pos hδ (by positivity)),
      half_lt_self (div_pos hδ (by positivity))⟩
  let κ : ℕ → E → ℝ := fun n ↦ (σ n).normed volume
  let u : ℕ → E → ℝ := fun n ↦ w₀ ⋆[lsmul ℝ ℝ, volume] κ n
  let V : ℕ → E → E := fun n ↦ κ n ⋆[lsmul ℝ ℝ, volume] G₀
  have hκd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (κ n) := (σ n).contDiff_normed
  have hκc (n : ℕ) : HasCompactSupport (κ n) := (σ n).hasCompactSupport_normed
  have hu (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (u n) :=
    (hκc n).contDiff_convolution_right (lsmul ℝ ℝ) hwi.locallyIntegrable (hκd n)
  have huc (n : ℕ) : HasCompactSupport (u n) := hwc.convolution (lsmul ℝ ℝ) (hκc n)
  have hV (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (V n) :=
    (hκc n).contDiff_convolution_left (lsmul ℝ ℝ) (hκd n) hGi.locallyIntegrable
  have hVc (n : ℕ) : HasCompactSupport (V n) := (hκc n).convolution (lsmul ℝ ℝ) hGc
  have hus (n : ℕ) : tsupport (u n) ⊆ (Ω : Set E) := by
    apply (compact_support_convolution_subset hK (support_indicator_subset ..)
      (σ n).tsupport_normed_eq.le).trans
    apply add_closedBall_subset_cthickening.trans
    apply Subset.trans _ hδΩ
    apply cthickening_mono
    change δ / ((n : ℝ) + 1) ≤ δ
    exact div_le_self hδ.le (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith)
  let ψ : ℕ → TestFunction Ω ℝ ⊤ := fun n ↦ ⟨u n, hu n, huc n, hus n⟩
  have hud (n : ℕ) (x : E) :
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (u n) x) = V n x := by
    rw [(global_convolution_gradient hwi hGi hgrad₀ (hκd n) (hκc n) x).fderiv]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply _
  have hr : Tendsto (fun n ↦ (σ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 1)) atTop (𝓝 0)
    simpa only [div_eq_mul_inv, mul_zero, one_mul] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  have hulim : Tendsto (fun n ↦ eLpNorm (u n - w₀) 2 volume) atTop (𝓝 0) := by
    have hcomm (n : ℕ) : κ n ⋆[lsmul ℝ ℝ, volume] w₀ = u n :=
      convolution_symm (lsmul ℝ ℝ) (by ext; simp)
    simpa only [hcomm] using
      tendsto_eLpNorm_convolution_two_of_compact hwi hw₀
        (fun n ↦ (hκd n).continuous) hκc (fun n ↦ (σ n).nonneg_normed)
        (fun n ↦ (σ n).integral_normed) (fun n ↦ (σ n).tsupport_normed_eq.le)
        (fun n ↦ (σ n).rOut_pos) hr
        (fun n ↦ by rw [hcomm]; exact (hu n).continuous.memLp_of_hasCompactSupport (huc n))
  have hVlim : Tendsto (fun n ↦ eLpNorm (V n - G₀) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_convolution_two_of_compact hGi hG₀
      (fun n ↦ (hκd n).continuous) hκc (fun n ↦ (σ n).nonneg_normed)
      (fun n ↦ (σ n).integral_normed) (fun n ↦ (σ n).tsupport_normed_eq.le)
      (fun n ↦ (σ n).rOut_pos) hr
      (fun n ↦ (hV n).continuous.memLp_of_hasCompactSupport (hVc n))
  refine ⟨ψ, ?_, ?_⟩
  · convert hulim using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [hweq] with x hx
    change u n x - w x = u n x - w₀ x
    rw [hx]
  · convert hVlim using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [hGeq] with x hx
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (u n) x) - G x = V n x - G₀ x
    rw [hud, hx]

end CriticalPoint
