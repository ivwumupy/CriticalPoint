module

public import CriticalPoint.Analysis.HarmonicConvolution
public import CriticalPoint.Analysis.HarmonicKernel
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Weyl regularity from actual weak Laplacian tests

An actual L1 real function on an open planar set, whose pairings with the
Laplacians of all genuine C∞ compactly supported tests vanish, admits a smooth
harmonic representative on each smaller disk. The larger closed disk of radius
2R supplies the localization margin. The representative is globally C∞ and
agrees with the original function almost everywhere on the radius-R disk;
no differentiability or pointwise regularity of the original function is assumed.

Choose the proved explicit radial reproducing kernel κ of radius R/2 and set
u = κ ⋆ w₀, where w₀ is the zero extension. Arbitrary normalized shrinking
bumps σₙ with radius ratio two give vₙ = σₙ ⋆ w₀. The actual weak-convolution
theorem proves harmonicity of u and vₙ on the radius-3R/2 disk. Every radius-R/2
closed disk about a point of the radius-R disk lies there, so the genuine mean
value kernel gives κ ⋆ vₙ = vₙ locally. Justified scalar convolution associativity
and commutativity give κ ⋆ vₙ = σₙ ⋆ u. The required norm-convolution integrability
follows from compact continuous kernels and the actual L1 zero extension.

The existing a.e. approximate-identity theorem gives vₙ → w₀ almost everywhere;
continuous approximation gives σₙ ⋆ u → u everywhere. Uniqueness of limits
therefore proves the local a.e. equality. Harmonicity of u was proved directly,
not inferred from an unproved regularity-of-limits principle. Only κ uses the
explicit radial construction; arbitrary `ContDiffBump` functions are not
assumed radial.

Source: Gu–Yau, Theorem 5.4, p. 19, the Weyl invocation at source extraction
line 1035. The preceding weak-gradient/divergence-to-test-Laplacian transfer
and the production of those identities from the sequence are separate results.
This is genuine local Weyl regularity, not either final surface theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section
open MeasureTheory Set Metric ContinuousLinearMap Filter
open scoped Convolution Topology

namespace CriticalPoint

private theorem weyl_convolution_comm (f g : ℂ → ℝ) : f ⋆ g = g ⋆ f :=
  convolution_symm (lsmul ℝ ℝ) (by ext; simp)

private theorem weyl_convolution_assoc {f g w : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : Continuous f)
    (hgc : HasCompactSupport g) (hg : Continuous g)
    (hw : Integrable w volume) : (f ⋆ g) ⋆ w = f ⋆ (g ⋆ w) := by
  have hgi : Integrable g volume := hg.integrable_of_hasCompactSupport hgc
  have hmid : Integrable
      ((fun y ↦ ‖g y‖) ⋆[mul ℝ ℝ, volume] (fun y ↦ ‖w y‖)) volume :=
    Integrable.integrable_convolution (L := mul ℝ ℝ) hgi.norm hw.norm
  have hfg : ConvolutionExists f g (lsmul ℝ ℝ) volume :=
    hgc.convolutionExists_right (lsmul ℝ ℝ) hf.locallyIntegrable hg
  have hgk := hgc.norm.convolutionExists_left (mul ℝ ℝ) hg.norm hw.norm.locallyIntegrable
  have hfgk := hfc.norm.convolutionExists_left (mul ℝ ℝ) hf.norm hmid.locallyIntegrable
  funext x
  exact convolution_assoc (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ)
    (fun a b c ↦ mul_assoc a b c) hf.aestronglyMeasurable hg.aestronglyMeasurable
    hw.aestronglyMeasurable (Eventually.of_forall hfg) (Eventually.of_forall hgk) (hfgk x)

private theorem weyl_swap_convolutions {f g w : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : Continuous f)
    (hgc : HasCompactSupport g) (hg : Continuous g)
    (hw : Integrable w volume) : f ⋆ (g ⋆ w) = g ⋆ (f ⋆ w) := by
  rw [← weyl_convolution_assoc hfc hf hgc hg hw,
    weyl_convolution_comm f g, weyl_convolution_assoc hgc hg hfc hf hw]

private theorem weyl_shrinking_bumps {R : ℝ} (hR : 0 < R) :
    ∃ σ : ℕ → ContDiffBump (0 : ℂ),
      (∀ n, (σ n).rOut ≤ R / 2) ∧
      Tendsto (fun n ↦ (σ n).rOut) atTop (𝓝 0) ∧
      (∀ n, (σ n).rOut ≤ 2 * (σ n).rIn) := by
  let ρ (n : ℕ) : ℝ := (R / 2) / ((n : ℝ) + 1)
  have hρ (n : ℕ) : 0 < ρ n := div_pos (half_pos hR) (by positivity)
  let σ (n : ℕ) : ContDiffBump (0 : ℂ) :=
    ⟨ρ n / 2, ρ n, half_pos (hρ n), half_lt_self (hρ n)⟩
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro n
    change ρ n ≤ R / 2
    exact div_le_self (half_pos hR).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · change Tendsto ρ atTop (𝓝 0)
    simpa [ρ, div_eq_mul_inv] using
      (tendsto_const_nhds (x := R / 2)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro n
    change ρ n ≤ 2 * (ρ n / 2)
    linarith

/-- A genuine weakly harmonic L1 function has a smooth harmonic representative on
an interior disk, with almost-everywhere equality to the original function. -/
theorem exists_smooth_harmonicOn_ball_ae_eq_of_weak_laplacian
    {Ω : TopologicalSpace.Opens ℂ} {w : ℂ → ℝ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hweak : ∀ φ : TestFunction Ω ℝ ⊤,
      (∫ x in (Ω : Set ℂ), w x * (Laplacian.laplacian (φ : ℂ → ℝ)) x) = 0)
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hclosed : closedBall c (2 * R) ⊆ (Ω : Set ℂ)) :
    ∃ u : ℂ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) u ∧
      InnerProductSpace.HarmonicOnNhd u (ball c R) ∧
      u =ᵐ[volume.restrict (ball c R)] w := by
  classical
  let w₀ : ℂ → ℝ := (Ω : Set ℂ).indicator w
  have hw₀ : Integrable w₀ volume := hw.integrable_indicator Ω.isOpen.measurableSet
  have hmargin : closedBall c (3 * R / 2 + R / 2) ⊆ (Ω : Set ℂ) := by
    simpa only [show 3 * R / 2 + R / 2 = 2 * R by ring] using hclosed
  have hhar (τ : ℂ → ℝ) (hτsmooth : ContDiff ℝ (⊤ : ℕ∞) τ)
      (hτcompact : HasCompactSupport τ)
      (hτsupport : tsupport τ ⊆ closedBall (0 : ℂ) (R / 2)) :
      InnerProductSpace.HarmonicOnNhd (τ ⋆ w₀) (ball c (3 * R / 2)) := by
    rw [weyl_convolution_comm τ w₀]
    exact harmonicOnNhd_convolution_of_weak_laplacian
      hw hweak hτsmooth hτcompact hτsupport hmargin
  obtain ⟨κ, hκsmooth, hκcompact, hκsupport, _, _, hκreproduce⟩ :=
    exists_smooth_harmonic_reproducing_kernel (half_pos hR)
  let u : ℂ → ℝ := κ ⋆ w₀
  have husmooth : ContDiff ℝ (⊤ : ℕ∞) u :=
    hκcompact.contDiff_convolution_left (lsmul ℝ ℝ) hκsmooth hw₀.locallyIntegrable
  have huharmonic : InnerProductSpace.HarmonicOnNhd u (ball c (3 * R / 2)) :=
    hhar κ hκsmooth hκcompact hκsupport
  obtain ⟨σ, hσbound, hσtends, hσratio⟩ := weyl_shrinking_bumps hR
  let v (n : ℕ) : ℂ → ℝ := (σ n).normed volume ⋆ w₀
  have hvsmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v n) :=
    (σ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (σ n).contDiff_normed hw₀.locallyIntegrable
  have hvharmonic (n : ℕ) : InnerProductSpace.HarmonicOnNhd (v n) (ball c (3 * R / 2)) := by
    refine hhar ((σ n).normed volume) (σ n).contDiff_normed
      (σ n).hasCompactSupport_normed ?_
    rw [(σ n).tsupport_normed_eq]
    exact closedBall_subset_closedBall (hσbound n)
  have hinside (x : ℂ) (hx : x ∈ ball c R) :
      closedBall x (R / 2) ⊆ ball c (3 * R / 2) := by
    intro y hy
    apply mem_ball.mpr
    calc
      dist y c ≤ dist y x + dist x c := dist_triangle y x c
      _ < R / 2 + R := add_lt_add_of_le_of_lt (mem_closedBall.mp hy) (mem_ball.mp hx)
      _ = 3 * R / 2 := by ring
  have hseq (n : ℕ) (x : ℂ) (hx : x ∈ ball c R) :
      v n x = ((σ n).normed volume ⋆ u) x := by
    calc
      v n x = (κ ⋆ v n) x :=
        (hκreproduce (v n) x (hvsmooth n).continuous
          ((hvharmonic n).mono (hinside x hx))).symm
      _ = ((σ n).normed volume ⋆ u) x :=
        congr_fun (weyl_swap_convolutions (f := κ) (g := (σ n).normed volume) (w := w₀)
          hκcompact hκsmooth.continuous (σ n).hasCompactSupport_normed
          (σ n).continuous_normed hw₀) x
  have hvlimit : ∀ᵐ x ∂volume,
      Tendsto (fun n ↦ v n x) atTop (𝓝 (w₀ x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := volume) (φ := σ) (g := w₀) (K := 2) hσtends
      (Eventually.of_forall hσratio) hw₀.locallyIntegrable
  have hulimit (x : ℂ) :
      Tendsto (fun n ↦ ((σ n).normed volume ⋆ u) x) atTop (𝓝 (u x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := volume) (φ := σ) (g := u) hσtends husmooth.continuous x
  refine ⟨u, husmooth, huharmonic.mono (ball_subset_ball (by linarith)), ?_⟩
  change ∀ᵐ x ∂volume.restrict (ball c R), u x = w x
  rw [ae_restrict_iff' isOpen_ball.measurableSet]
  filter_upwards [hvlimit] with x hxlimit hx
  have hulimit' : Tendsto (fun n ↦ v n x) atTop (𝓝 (u x)) := by
    have hfun : (fun n ↦ v n x) = fun n ↦ ((σ n).normed volume ⋆ u) x :=
      funext (fun n ↦ hseq n x hx)
    rw [hfun]
    exact hulimit x
  have hxΩ : x ∈ (Ω : Set ℂ) := by
    apply hclosed
    apply mem_closedBall.mpr
    linarith [mem_ball.mp hx]
  calc
    u x = w₀ x := (tendsto_nhds_unique hxlimit hulimit').symm
    _ = w x := Set.indicator_of_mem hxΩ w

end CriticalPoint
