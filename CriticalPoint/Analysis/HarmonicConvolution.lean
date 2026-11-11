module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Harmonic convolutions of an actual weakly harmonic function

An L1 real function on an open planar set is weakly harmonic here in the
literal sense that its integral against the actual Laplacian of every smooth
compactly supported `TestFunction` is zero. No differentiability of that
function is assumed. Its zero extension convolved with a C∞ compact scalar
kernel is harmonic on any ball whose support-radius enlargement lies in the
open set.

The proof differentiates the convolution twice on the compact kernel side.
Compact support and continuity of its derivatives justify the genuine
convolution derivative formulas. Summing the second derivatives in the 1 and
I directions gives the actual planar Laplacian. For an interior point x, the
reflected kernel y ↦ κ(x-y) is packaged as a `TestFunction` using the radius
margin. Translation invariance and the factor (-1)^2 under reflection identify
its Laplacian with the reflected kernel Laplacian. The weak-test identity
therefore forces the convolution Laplacian to vanish. Global convolution
smoothness and the open ball then give `InnerProductSpace.HarmonicOnNhd`.

This is the mollification prerequisite for genuine local Weyl regularity,
not Weyl's lemma itself and not either final surface theorem. A separate
explicit radial reproducing kernel and approximate-identity argument recover
the original function almost everywhere. Arbitrary `ContDiffBump` functions
are not assumed radial.

Source: Gu–Yau, Theorem 5.4, p. 19, the Weyl invocation following the kernel
argument (source extraction line 1035). The standard proof of that invoked
regularity theorem is decomposed into these actual analytic transfers.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section
open MeasureTheory Set Metric ContinuousLinearMap Laplacian
open scoped Convolution Topology

namespace CriticalPoint

private noncomputable def harmonicConvolution_dir (v : ℂ) (f : ℂ → ℝ) : ℂ → ℝ :=
  fun x ↦ fderiv ℝ f x v

private theorem harmonicConvolution_dir_smooth {f : ℂ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (harmonicConvolution_dir v f) := by
  have hf' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact hf'.clm_apply contDiff_const

private theorem harmonicConvolution_dir_compact {f : ℂ → ℝ}
    (hf : HasCompactSupport f) (v : ℂ) :
    HasCompactSupport (harmonicConvolution_dir v f) :=
  hf.fderiv_apply ℝ v

private theorem harmonicConvolution_dir_convolution {f κ : ℂ → ℝ}
    (hf : LocallyIntegrable f volume) (hκcompact : HasCompactSupport κ)
    (hκsmooth : ContDiff ℝ (⊤ : ℕ∞) κ) (v : ℂ) :
    harmonicConvolution_dir v (f ⋆ κ) = f ⋆ harmonicConvolution_dir v κ := by
  ext x
  change fderiv ℝ (f ⋆ κ) x v = (f ⋆ harmonicConvolution_dir v κ) x
  rw [(hκcompact.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf
    (hκsmooth.of_le (by simp)) x).fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ) hf (hκcompact.fderiv ℝ)
    (hκsmooth.continuous_fderiv (by simp)) x v

private theorem harmonicConvolution_laplacian_dirs {f : ℂ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Δ f = fun x ↦
      harmonicConvolution_dir 1 (harmonicConvolution_dir 1 f) x +
      harmonicConvolution_dir Complex.I (harmonicConvolution_dir Complex.I f) x := by
  have hf' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hfd : Differentiable ℝ (fderiv ℝ f) := hf'.differentiable (by simp)
  ext x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  change iteratedFDeriv ℝ 2 f x ![1, 1] +
      iteratedFDeriv ℝ 2 f x ![Complex.I, Complex.I] =
    fderiv ℝ (fun y ↦ fderiv ℝ f y 1) x 1 +
      fderiv ℝ (fun y ↦ fderiv ℝ f y Complex.I) x Complex.I
  simp [iteratedFDeriv_two_apply,
    fderiv_clm_apply (hfd x) (differentiableAt_const (1 : ℂ)),
    fderiv_clm_apply (hfd x) (differentiableAt_const Complex.I)]

private theorem harmonicConvolution_laplacian_convolution {f κ : ℂ → ℝ}
    (hf : LocallyIntegrable f volume) (hκcompact : HasCompactSupport κ)
    (hκsmooth : ContDiff ℝ (⊤ : ℕ∞) κ) :
    Δ (f ⋆ κ) = f ⋆ Δ κ := by
  have hconv : ContDiff ℝ (⊤ : ℕ∞) (f ⋆ κ) :=
    hκcompact.contDiff_convolution_right (lsmul ℝ ℝ) hf hκsmooth
  have h1c := harmonicConvolution_dir_compact hκcompact 1
  have hIc := harmonicConvolution_dir_compact hκcompact Complex.I
  have h1s := harmonicConvolution_dir_smooth hκsmooth 1
  have hIs := harmonicConvolution_dir_smooth hκsmooth Complex.I
  have h11c := harmonicConvolution_dir_compact h1c 1
  have hIIc := harmonicConvolution_dir_compact hIc Complex.I
  have h11s := harmonicConvolution_dir_smooth h1s 1
  have hIIs := harmonicConvolution_dir_smooth hIs Complex.I
  rw [harmonicConvolution_laplacian_dirs hconv, harmonicConvolution_laplacian_dirs hκsmooth,
    harmonicConvolution_dir_convolution hf hκcompact hκsmooth 1,
    harmonicConvolution_dir_convolution hf h1c h1s 1,
    harmonicConvolution_dir_convolution hf hκcompact hκsmooth Complex.I,
    harmonicConvolution_dir_convolution hf hIc hIs Complex.I]
  ext x
  exact ((h11c.convolutionExists_right (lsmul ℝ ℝ) hf h11s.continuous x).distrib_add
    (hIIc.convolutionExists_right (lsmul ℝ ℝ) hf hIIs.continuous x)).symm

private theorem harmonicConvolution_laplacian_reflect {κ : ℂ → ℝ}
    (hκ : ContDiff ℝ 2 κ) (x : ℂ) :
    Δ (fun y ↦ κ (x - y)) = fun y ↦ Δ κ (x - y) := by
  have hneg : iteratedFDeriv ℝ 2 (fun y : ℂ ↦ κ (-y)) =
      fun y ↦ iteratedFDeriv ℝ 2 κ (-y) := by
    simpa using iteratedFDeriv_comp_const_smul (-1 : ℝ) hκ
  have hiter (y : ℂ) : iteratedFDeriv ℝ 2 (fun z ↦ κ (x - z)) y =
      iteratedFDeriv ℝ 2 κ (x - y) := by
    have heq : (fun z : ℂ ↦ κ (x - z)) = fun z ↦ κ (-(z - x)) := by
      ext z
      simp
    rw [heq, iteratedFDeriv_comp_sub (f := fun z : ℂ ↦ κ (-z)), hneg]
    simp
  ext y
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, hiter]

private theorem harmonicConvolution_reflect_support {κ : ℂ → ℝ} {ρ : ℝ}
    (hκsupport : tsupport κ ⊆ closedBall (0 : ℂ) ρ) (x : ℂ) :
    tsupport (fun y ↦ κ (x - y)) ⊆ closedBall x ρ := by
  intro y hy
  have hy' : x - y ∈ tsupport κ :=
    tsupport_comp_subset_preimage κ
      (show Continuous (fun y : ℂ ↦ x - y) from continuous_const.sub continuous_id) hy
  have hnorm : ‖x - y‖ ≤ ρ := by
    simpa only [mem_closedBall, dist_zero_right] using hκsupport hy'
  change dist y x ≤ ρ
  rw [dist_comm y x, dist_eq_norm]
  exact hnorm

private theorem harmonicConvolution_reflect_inside {Ω : TopologicalSpace.Opens ℂ}
    {κ : ℂ → ℝ} {c x : ℂ} {R ρ : ℝ}
    (hκsupport : tsupport κ ⊆ closedBall (0 : ℂ) ρ)
    (hmargin : closedBall c (R + ρ) ⊆ (Ω : Set ℂ)) (hx : x ∈ ball c R) :
    tsupport (fun y ↦ κ (x - y)) ⊆ (Ω : Set ℂ) := by
  intro y hy
  apply hmargin
  have hy' := mem_closedBall.mp (harmonicConvolution_reflect_support hκsupport x hy)
  have hx' := (mem_ball.mp hx).le
  apply mem_closedBall.mpr
  calc
    dist y c ≤ dist y x + dist x c := dist_triangle y x c
    _ ≤ ρ + R := add_le_add hy' hx'
    _ = R + ρ := add_comm _ _

/-- A genuine weakly harmonic L1 function has harmonic compact-kernel convolutions
on every ball with enough room for the kernel's support. -/
theorem harmonicOnNhd_convolution_of_weak_laplacian
    {Ω : TopologicalSpace.Opens ℂ} {w κ : ℂ → ℝ} {c : ℂ} {R ρ : ℝ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hweak : ∀ φ : TestFunction Ω ℝ ⊤,
      (∫ x in (Ω : Set ℂ), w x * (Laplacian.laplacian (φ : ℂ → ℝ)) x) = 0)
    (hκsmooth : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hκcompact : HasCompactSupport κ)
    (hκsupport : tsupport κ ⊆ closedBall (0 : ℂ) ρ)
    (hmargin : closedBall c (R + ρ) ⊆ (Ω : Set ℂ)) :
    InnerProductSpace.HarmonicOnNhd
      (((Ω : Set ℂ).indicator w) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] κ)
      (ball c R) := by
  classical
  let w₀ : ℂ → ℝ := (Ω : Set ℂ).indicator w
  have hw₀ : Integrable w₀ volume := hw.integrable_indicator Ω.isOpen.measurableSet
  have hlocal := hw₀.locallyIntegrable
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (w₀ ⋆ κ) :=
    hκcompact.contDiff_convolution_right (lsmul ℝ ℝ) hlocal hκsmooth
  have hzero (x : ℂ) (hx : x ∈ ball c R) : Δ (w₀ ⋆ κ) x = 0 := by
    let φ : TestFunction Ω ℝ ⊤ :=
      ⟨fun y ↦ κ (x - y), hκsmooth.comp (contDiff_const.sub contDiff_id),
        (isCompact_closedBall x ρ).of_isClosed_subset (isClosed_tsupport _)
          (harmonicConvolution_reflect_support hκsupport x),
        harmonicConvolution_reflect_inside hκsupport hmargin hx⟩
    have htest := hweak φ
    change (∫ y in (Ω : Set ℂ), w y * Δ (fun z ↦ κ (x - z)) y) = 0 at htest
    rw [harmonicConvolution_laplacian_reflect (hκsmooth.of_le (by simp)) x] at htest
    rw [harmonicConvolution_laplacian_convolution hlocal hκcompact hκsmooth]
    change (∫ y, ((Ω : Set ℂ).indicator w) y * Δ κ (x - y)) = 0
    simp_rw [← Set.indicator_mul_left (Ω : Set ℂ) w (fun y ↦ Δ κ (x - y))]
    rw [integral_indicator Ω.isOpen.measurableSet]
    exact htest
  intro x hx
  refine ⟨(hsmooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt, ?_⟩
  exact Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) (fun y hy ↦ hzero y hy)

end CriticalPoint
