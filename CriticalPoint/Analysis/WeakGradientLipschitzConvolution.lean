module

public import CriticalPoint.Analysis.WeakGradientConvolution
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Lipschitz mollification from an actual bounded weak gradient

Let real `w` and planar `G` be genuinely L1 on an open set Ω, with the actual
constant-direction weak-gradient test identities and `‖G‖ ≤ L` almost everywhere,
where `L ≥ 0`. A nonnegative smooth compact kernel of integral one produces an
`L`-Lipschitz convolution of the zero extension of `w` on any convex set with
the required closed-ball kernel margin inside Ω. No original continuity,
assumed derivative, convolved bound, or positivity of the support radius is used.

The zero extension of `G` is genuinely L1 and retains its norm bound globally.
Canonical Lebesgue translation/reflection transfers that a.e. bound to `G(x-y)`.
The actual vector convolution is integrable, so nonnegativity and mass one of
the kernel bound its norm by `L`. The proved weak-gradient convolution theorem
identifies the genuine derivative with the real Riesz functional of this vector.
Its operator norm is the vector norm; the convex mean-value theorem gives the
claimed Lipschitz constant, including non-open or empty convex sets.

Source: the bounded-weak-gradient regularity bootstrap following Gu–Yau,
Theorem 5.4, p. 19. This is regularity of actual mollifications, not a claim of
sequence compactness or of either final surface theorem.
-/

public section

open MeasureTheory Set Metric ContinuousLinearMap
open scoped Convolution Topology

namespace CriticalPoint

private theorem norm_convolution_le_of_ae_bound
    {κ : ℂ → ℝ} {G : ℂ → ℂ} {L : ℝ}
    (hG : Integrable G volume)
    (hbound : ∀ᵐ y ∂volume, ‖G y‖ ≤ L)
    (hκcont : Continuous κ) (hκcompact : HasCompactSupport κ)
    (hκnonneg : ∀ y, 0 ≤ κ y) (hκmass : ∫ y, κ y ∂volume = 1) (x : ℂ) :
    ‖(κ ⋆[lsmul ℝ ℝ, volume] G) x‖ ≤ L := by
  have hκint : Integrable κ volume := hκcont.integrable_of_hasCompactSupport hκcompact
  have hint : Integrable (fun y ↦ κ y • G (x - y)) volume :=
    hκcompact.convolutionExists_left (lsmul ℝ ℝ) hκcont hG.locallyIntegrable x
  have hshift : ∀ᵐ y ∂volume, ‖G (x - y)‖ ≤ L :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hbound
  change ‖∫ y, κ y • G (x - y) ∂volume‖ ≤ L
  calc
    _ ≤ ∫ y, ‖κ y • G (x - y)‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ y, κ y * L ∂volume := by
      apply integral_mono_ae hint.norm (hκint.mul_const L)
      filter_upwards [hshift] with y hy
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hκnonneg y)]
      exact mul_le_mul_of_nonneg_left hy (hκnonneg y)
    _ = L := by rw [integral_mul_const, hκmass, one_mul]

/-- A normalized nonnegative compact-kernel convolution is Lipschitz with the
actual a.e. weak-gradient bound on every convex set with a kernel margin. -/
theorem lipschitzOnWith_convolution_of_bounded_weak_gradient
    {Ω : TopologicalSpace.Opens ℂ} {w κ : ℂ → ℝ} {G : ℂ → ℂ}
    {U : Set ℂ} {ε L : ℝ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ y in (Ω : Set ℂ), w y * fderiv ℝ (ψ : ℂ → ℝ) y v) =
        -(∫ y in (Ω : Set ℂ), inner ℝ (G y) v * ψ y))
    (hL : 0 ≤ L) (hbound : ∀ᵐ y ∂volume.restrict (Ω : Set ℂ), ‖G y‖ ≤ L)
    (hκsmooth : ContDiff ℝ (⊤ : ℕ∞) κ) (hκcompact : HasCompactSupport κ)
    (hκnonneg : ∀ y, 0 ≤ κ y) (hκmass : ∫ y, κ y ∂volume = 1)
    (hκsupport : tsupport κ ⊆ closedBall (0 : ℂ) ε)
    (hU : Convex ℝ U) (hclosed : ∀ x ∈ U, closedBall x ε ⊆ (Ω : Set ℂ)) :
    LipschitzOnWith (NNReal.mk L hL) (((Ω : Set ℂ).indicator w) ⋆[lsmul ℝ ℝ, volume] κ) U := by
  have hG₀ : Integrable ((Ω : Set ℂ).indicator G) volume :=
    hG.integrable_indicator Ω.isOpen.measurableSet
  have hG₀bound : ∀ᵐ y ∂volume, ‖((Ω : Set ℂ).indicator G) y‖ ≤ L := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hbound] with y hy
    by_cases hyΩ : y ∈ (Ω : Set ℂ)
    · simpa only [indicator_of_mem hyΩ] using hy hyΩ
    · simpa only [indicator_of_notMem hyΩ, norm_zero] using hL
  apply hU.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun x hx ↦ (hasFDerivAt_convolution_of_weak_gradient
      hw hG hgrad hκsmooth hκcompact hκsupport (hclosed x hx)).hasFDerivWithinAt)
  intro x _
  change ‖(InnerProductSpace.toDual ℝ ℂ)
    ((κ ⋆[lsmul ℝ ℝ, volume] ((Ω : Set ℂ).indicator G)) x)‖ ≤ L
  rw [LinearIsometryEquiv.norm_map]
  exact norm_convolution_le_of_ae_bound hG₀ hG₀bound hκsmooth.continuous hκcompact
    hκnonneg hκmass x

end CriticalPoint
