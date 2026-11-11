module

public import CriticalPoint.Analysis.LaplacianSobolevGain
public import CriticalPoint.Analysis.WeakL2Jet
public import CriticalPoint.Analysis.SobolevSmoothRepresentative
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth representatives from actual local L2 weak derivatives of every order

The principal theorem `exists_local_smooth_ae_eq_of_all_weakJet` constructs an
actual smooth real representative near each point of an open Euclidean domain.
Its input consists of the native finite-order L2 weak jets of the original
scalar function, defined by compact smooth tests and the standard orthonormal
basis. No distributional identity or Sobolev membership is supplied.

A genuine compact smooth cutoff turns each local weak jet into a global one.
The ordinary weak product rule gives the cutoff derivatives and their L2
membership. Native compact-test uniqueness propagates compact support to each
weak derivative. Another cutoff allows arbitrary Schwartz tests, and real and
imaginary parts identify the genuine complex tempered derivative of the actual
L2 scalar. Induction on even orders identifies the Euclidean Laplacian as the
sum of the actual second basis weak derivatives. The native Laplacian Sobolev
gain then gives every Sobolev order, and the Fourier smooth-representative
theorem gives one actual smooth function with the original almost-everywhere
values. Taking its real part yields the asserted real representative.

This is the local Sobolev embedding step of interior elliptic regularity used
for the geometric smooth eigenfunctions underlying Gu–Yau,
`critical-points.pdf`, Theorem 1.2. The genuine elliptic bootstrap that produces
the weak jets and the manifold gluing of their smooth representatives are
separate results. The Sobolev gain and Fourier embedding are provided by
`LaplacianSobolevGain` and `SobolevSmoothRepresentative` respectively.
-/

public section

open Set Filter MeasureTheory LineDeriv
open scoped Topology SchwartzMap ContDiff Laplacian

noncomputable section
namespace CriticalPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def realL2Tempered {u : E → ℝ} (hu : MemLp u 2 (volume : Measure E)) :
    𝓢'(E, ℂ) := (((hu.ofReal (K := ℂ)).toLp (fun x ↦ (u x : ℂ))) : 𝓢'(E, ℂ))

private theorem compact_weakDerivative_smoothTest
    {u d : E → ℝ} {v : E} {K : Set E}
    (hK : IsCompact K)
    (hs : ∀ᵐ x ∂(volume : Measure E), x ∉ K → u x = 0 ∧ d x = 0)
    (hweak : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤,
      (∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v) = -(∫ x, d x * ψ x))
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, u x * fderiv ℝ φ x v) = -(∫ x, d x * φ x) := by
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_ball (0 : E)
  let R := max 1 R₀
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hKR : K ⊆ Metric.ball (0 : E) R :=
    hKR₀.trans (Metric.ball_subset_ball (le_max_right _ _))
  let η : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤ :=
    ⟨fun x ↦ η x * φ x, η.contDiff.mul hφ, η.hasCompactSupport.mul_right,
      subset_univ _⟩
  have hη (x : E) (hx : x ∈ K) : (η : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (hKR hx)] with y hy
    exact η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hderiv : (fun x ↦ u x * fderiv ℝ (ψ : E → ℝ) x v) =ᵐ[volume]
      fun x ↦ u x * fderiv ℝ φ x v := by
    filter_upwards [hs] with x hx
    by_cases hxK : x ∈ K
    · have heq : (ψ : E → ℝ) =ᶠ[𝓝 x] φ := by
        filter_upwards [hη x hxK] with y hy
        change η y * φ y = φ y
        rw [hy, one_mul]
      rw [heq.fderiv_eq (𝕜 := ℝ)]
    · rw [(hx hxK).1, zero_mul, zero_mul]
  have hvalue : (fun x ↦ d x * ψ x) =ᵐ[volume] fun x ↦ d x * φ x := by
    filter_upwards [hs] with x hx
    by_cases hxK : x ∈ K
    · change d x * (η x * φ x) = d x * φ x
      rw [(hη x hxK).eq_of_nhds, one_mul]
    · rw [(hx hxK).2, zero_mul, zero_mul]
  rw [← integral_congr_ae hderiv, ← integral_congr_ae hvalue]
  exact hweak ψ

private theorem compact_weakDerivative_schwartzTest
    {u d : E → ℝ} {v : E} {K : Set E}
    (hu : MemLp u 2 (volume : Measure E)) (hd : MemLp d 2 (volume : Measure E))
    (hK : IsCompact K)
    (hs : ∀ᵐ x ∂(volume : Measure E), x ∉ K → u x = 0 ∧ d x = 0)
    (hweak : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤,
      (∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v) = -(∫ x, d x * ψ x))
    (φ : 𝓢(E, ℂ)) :
    (∫ x, fderiv ℝ (φ : E → ℂ) x v * (u x : ℂ)) =
      -(∫ x, φ x * (d x : ℂ)) := by
  have hφd : MemLp (fun x ↦ fderiv ℝ (φ : E → ℂ) x v) 2 (volume : Measure E) := by
    exact ((lineDerivOp v φ).memLp 2 volume).ae_eq
      (Filter.Eventually.of_forall fun x ↦ SchwartzMap.lineDerivOp_apply_eq_fderiv v φ x)
  have hleft : Integrable (fun x ↦ fderiv ℝ (φ : E → ℂ) x v * (u x : ℂ)) :=
    hφd.integrable_mul (hu.ofReal (K := ℂ))
  have hright : Integrable (fun x ↦ φ x * (d x : ℂ)) :=
    (φ.memLp 2 volume).integrable_mul (hd.ofReal (K := ℂ))
  have hre : ContDiff ℝ ∞ (fun x ↦ (φ x).re) :=
    Complex.reCLM.contDiff.comp (φ.smooth ⊤)
  have him : ContDiff ℝ ∞ (fun x ↦ (φ x).im) :=
    Complex.imCLM.contDiff.comp (φ.smooth ⊤)
  have hreD (x : E) : fderiv ℝ (fun x ↦ (φ x).re) x v =
      (fderiv ℝ (φ : E → ℂ) x v).re := by
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
      ((Complex.reCLM.hasFDerivAt.comp x (φ.hasFDerivAt x)).fderiv)
  have himD (x : E) : fderiv ℝ (fun x ↦ (φ x).im) x v =
      (fderiv ℝ (φ : E → ℂ) x v).im := by
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
      ((Complex.imCLM.hasFDerivAt.comp x (φ.hasFDerivAt x)).fderiv)
  apply Complex.ext
  · have h := compact_weakDerivative_smoothTest hK hs hweak (fun x ↦ (φ x).re) hre
    have hL := Complex.reCLM.integral_comp_comm hleft
    have hR := Complex.reCLM.integral_comp_comm hright
    simp only [Complex.reCLM_apply] at hL hR
    rw [← hL, Complex.neg_re, ← hR]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, sub_zero, hreD, mul_comm] using h
  · have h := compact_weakDerivative_smoothTest hK hs hweak (fun x ↦ (φ x).im) him
    have hL := Complex.imCLM.integral_comp_comm hleft
    have hR := Complex.imCLM.integral_comp_comm hright
    simp only [Complex.imCLM_apply] at hL hR
    rw [← hL, Complex.neg_im, ← hR]
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, zero_add, add_zero, himD, mul_comm] using h

private theorem weakDerivative_support
    {u d : E → ℝ} {v : E} {K : Set E}
    (hd : MemLp d 2 (volume : Measure E)) (hK : IsClosed K)
    (hs : ∀ᵐ x ∂(volume : Measure E), x ∉ K → u x = 0)
    (hweak : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤,
      (∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v) = -(∫ x, d x * ψ x)) :
    ∀ᵐ x ∂(volume : Measure E), x ∉ K → d x = 0 := by
  apply hK.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hd.locallyIntegrable (by norm_num)).locallyIntegrableOn Kᶜ)
  intro φ hφ hφc hφs
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤ :=
    ⟨φ, hφ, hφc, subset_univ _⟩
  have hzero : (fun x ↦ u x * fderiv ℝ φ x v) =ᵐ[volume] 0 := by
    filter_upwards [hs] with x hx
    by_cases hxK : x ∈ K
    · have hxs : x ∉ tsupport φ := fun h ↦ hφs h hxK
      simp only [fderiv_of_notMem_tsupport ℝ hxs, zero_apply, mul_zero, Pi.zero_apply]
    · simp only [hx hxK, zero_mul, Pi.zero_apply]
  have h := hweak ψ
  change (∫ x, u x * fderiv ℝ φ x v) = -(∫ x, d x * φ x) at h
  simp only [integral_congr_ae hzero, Pi.zero_apply, integral_zero] at h
  have hi : (∫ x, d x * φ x) = 0 := neg_eq_zero.mp h.symm
  simpa only [smul_eq_mul, mul_comm] using hi

private theorem compact_weakDerivative_tempered
    {u d : E → ℝ} {v : E} {K : Set E}
    (hu : MemLp u 2 (volume : Measure E)) (hd : MemLp d 2 (volume : Measure E))
    (hK : IsCompact K)
    (hs : ∀ᵐ x ∂(volume : Measure E), x ∉ K → u x = 0 ∧ d x = 0)
    (hweak : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤,
      (∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v) = -(∫ x, d x * ψ x)) :
    ∂_{v} (((hu.ofReal (K := ℂ)).toLp (fun x ↦ (u x : ℂ))) : 𝓢'(E, ℂ)) =
      (((hd.ofReal (K := ℂ)).toLp (fun x ↦ (d x : ℂ))) : 𝓢'(E, ℂ)) := by
  ext φ
  rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  simp only [neg_apply, smul_eq_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    neg_mul, integral_neg]
  have hucoe := (hu.ofReal (K := ℂ)).coeFn_toLp
  have hdcoe := (hd.ofReal (K := ℂ)).coeFn_toLp
  calc
    _ = -(∫ x, fderiv ℝ (φ : E → ℂ) x v * (u x : ℂ)) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hucoe] with x hx
      exact congrArg (fun c : ℂ ↦ fderiv ℝ (φ : E → ℂ) x v * c) hx
    _ = ∫ x, φ x * (d x : ℂ) := by
      have h := compact_weakDerivative_schwartzTest hu hd hK hs hweak φ
      rw [h, neg_neg]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hdcoe] with x hx
      exact congrArg (fun c : ℂ ↦ φ x * c) hx.symm

private theorem cutoff_mul_memLp {U : TopologicalSpace.Opens E} {u η : E → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) (hη : Continuous η)
    (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ (U : Set E)) :
    MemLp (fun x ↦ η x * u x) 2 (volume : Measure E) := by
  have hu₀ : MemLp ((U : Set E).indicator u) 2 (volume : Measure E) :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).mpr hu
  have hηtop : MemLp η ⊤ (volume : Measure E) := hη.memLp_of_hasCompactSupport hηc
  apply (hηtop.mul hu₀).ae_eq
  filter_upwards with x
  change η x * (U : Set E).indicator u x = η x * u x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
  · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hηU h))
    rw [hηx, zero_mul, zero_mul]

private theorem cutoff_weakDerivative {U : TopologicalSpace.Opens E}
    {u d η : E → ℝ} (hu : MemLp u 2 (volume.restrict U))
    (hd : MemLp d 2 (volume.restrict U)) (v : E)
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) = -(∫ x in U, d x * ψ x))
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ (U : Set E)) :
    ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤,
      (∫ x, (η x * u x) * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x, (η x * d x + fderiv ℝ η x v * u x) * ψ x) := by
  intro ψ
  let Φ : TestFunction U ℝ ⊤ := ⟨fun x ↦ η x * ψ x,
    hη.mul ψ.contDiff, hηc.mul_right, (tsupport_mul_subset_left (f := η) (g := (ψ : E → ℝ))).trans hηU⟩
  have hηD : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ η x v) :=
    (hη.fderiv_right (by simp)).clm_apply contDiff_const
  have hηDs : tsupport (fun x ↦ fderiv ℝ η x v) ⊆ tsupport η :=
    (tsupport_comp_subset (g := fun L : E →L[ℝ] ℝ ↦ L v) (by simp)
      (fderiv ℝ η)).trans (tsupport_fderiv_subset ℝ)
  have hηDc : HasCompactSupport (fun x ↦ fderiv ℝ η x v) :=
    hηc.mono' ((subset_tsupport _).trans hηDs)
  have hηu := cutoff_mul_memLp hu hη.continuous hηc hηU
  have hηd := cutoff_mul_memLp hd hη.continuous hηc hηU
  have hηDu := cutoff_mul_memLp hu hηD.continuous hηDc (hηDs.trans hηU)
  have hψ : MemLp (ψ : E → ℝ) 2 (volume : Measure E) :=
    ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hDψ : MemLp (fun x ↦ fderiv ℝ (ψ : E → ℝ) x v) 2 (volume : Measure E) := by
    have hdc : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (ψ : E → ℝ) x v) :=
      (ψ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
    apply hdc.continuous.memLp_of_hasCompactSupport
    exact (ψ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L v) (by simp)
  have hI₁ : Integrable (fun x ↦ (η x * u x) * fderiv ℝ (ψ : E → ℝ) x v) :=
    hηu.integrable_mul hDψ
  have hI₂ : Integrable (fun x ↦ (fderiv ℝ η x v * u x) * ψ x) :=
    hηDu.integrable_mul hψ
  have hI₃ : Integrable (fun x ↦ (η x * d x) * ψ x) :=
    hηd.integrable_mul hψ
  have hΦD (x : E) : fderiv ℝ (Φ : E → ℝ) x v =
      η x * fderiv ℝ (ψ : E → ℝ) x v + fderiv ℝ η x v * ψ x := by
    change fderiv ℝ (fun x ↦ η x * ψ x) x v = _
    simpa only [Pi.mul_def, add_apply, smul_apply, smul_eq_mul, mul_comm] using
      congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
        (((hη.differentiable (by simp) x).hasFDerivAt.mul
          ((ψ.contDiff.differentiable (by simp) x).hasFDerivAt)).fderiv)
  have h := hweak Φ
  have hL : (∫ x in U, u x * fderiv ℝ (Φ : E → ℝ) x v) =
      ∫ x, u x * fderiv ℝ (Φ : E → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [fderiv_of_notMem_tsupport ℝ (fun ht ↦ hx (Φ.tsupport_subset ht)),
      zero_apply, mul_zero]
  have hR : (∫ x in U, d x * Φ x) = ∫ x, d x * Φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [Φ.zero_on_compl hx, Pi.zero_apply, mul_zero]
  rw [hL, hR] at h
  have hLe : (∫ x, u x * fderiv ℝ (Φ : E → ℝ) x v) =
      (∫ x, (η x * u x) * fderiv ℝ (ψ : E → ℝ) x v) +
        ∫ x, (fderiv ℝ η x v * u x) * ψ x := by
    rw [← integral_add hI₁ hI₂]
    apply integral_congr_ae
    filter_upwards with x
    rw [hΦD x]
    ring
  have hRe : (∫ x, d x * Φ x) = ∫ x, (η x * d x) * ψ x := by
    congr 1
    funext x
    change d x * (η x * ψ x) = _
    ring
  rw [hLe, hRe] at h
  simp only [add_mul]
  rw [integral_add hI₃ hI₂]
  linarith

private theorem cutoff_hasL2WeakJet {U : TopologicalSpace.Opens E} {n : ℕ}
    {u η : E → ℝ} {C : ℝ} (hjet : HasL2WeakJet U n u C)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ (U : Set E)) :
    ∃ D : ℝ, HasL2WeakJet (⊤ : TopologicalSpace.Opens E) n (fun x ↦ η x * u x) D := by
  induction n generalizing u C η with
  | zero =>
    have hu := cutoff_mul_memLp hjet.memLp hη.continuous hηc hηU
    refine ⟨(eLpNorm (fun x ↦ η x * u x) 2 volume).toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
    · simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hu
    · simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ,
        ENNReal.ofReal_toReal hu.eLpNorm_ne_top, le_refl]
  | succ n ih =>
    have hjet₀ := hjet.down (show n ≤ n + 1 by omega)
    obtain ⟨_hC, hu, _hunorm, d, hd, hid⟩ := hjet
    have hηu := cutoff_mul_memLp hu hη.continuous hηc hηU
    have hηD (i : Fin (Module.finrank ℝ E)) :
        ContDiff ℝ ∞ (fun x ↦ fderiv ℝ η x (stdOrthonormalBasis ℝ E i)) :=
      (hη.fderiv_right (by simp)).clm_apply contDiff_const
    have hηDs (i : Fin (Module.finrank ℝ E)) :
        tsupport (fun x ↦ fderiv ℝ η x (stdOrthonormalBasis ℝ E i)) ⊆ tsupport η :=
      (tsupport_comp_subset
        (g := fun L : E →L[ℝ] ℝ ↦ L (stdOrthonormalBasis ℝ E i)) (by simp)
        (fderiv ℝ η)).trans (tsupport_fderiv_subset ℝ)
    have hηDc (i : Fin (Module.finrank ℝ E)) :
        HasCompactSupport (fun x ↦ fderiv ℝ η x (stdOrthonormalBasis ℝ E i)) :=
      hηc.mono' ((subset_tsupport _).trans (hηDs i))
    choose a ha using fun i ↦ ih (hd i) hη hηc hηU
    choose b hb using fun i ↦ ih hjet₀ (hηD i) (hηDc i) ((hηDs i).trans hηU)
    let w : Fin (Module.finrank ℝ E) → E → ℝ := fun i x ↦
      η x * d i x + fderiv ℝ η x (stdOrthonormalBasis ℝ E i) * u x
    have hw (i : Fin (Module.finrank ℝ E)) :
        HasL2WeakJet (⊤ : TopologicalSpace.Opens E) n (w i) (a i + b i) := (ha i).add (hb i)
    let N : ℝ := (eLpNorm (fun x ↦ η x * u x) 2 volume).toReal
    let D : ℝ := N + ∑ i, (a i + b i)
    have hN : 0 ≤ N := ENNReal.toReal_nonneg
    have hfield (i : Fin (Module.finrank ℝ E)) : 0 ≤ a i + b i := (hw i).nonneg
    have hsum : 0 ≤ ∑ i, (a i + b i) := Finset.sum_nonneg (fun i _ ↦ hfield i)
    have hD : 0 ≤ D := add_nonneg hN hsum
    have hiD (i : Fin (Module.finrank ℝ E)) : a i + b i ≤ D := by
      exact (Finset.single_le_sum (fun j _ ↦ hfield j) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left hN)
    refine ⟨D, hD, ?_, ?_, w, fun i ↦ (hw i).mono (hiD i), ?_⟩
    · simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hηu
    · simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
      calc
        _ = ENNReal.ofReal N := (ENNReal.ofReal_toReal hηu.eLpNorm_ne_top).symm
        _ ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hsum)
    · intro i ψ
      simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ, w] using
        cutoff_weakDerivative hu (hd i).memLp (stdOrthonormalBasis ℝ E i) (hid i)
          hη hηc hηU ψ

private theorem memSobolev_realL2Tempered_zero
    {u : E → ℝ} (hu : MemLp u 2 (volume : Measure E)) :
    TemperedDistribution.MemSobolev 0 2 (realL2Tempered hu) := by
  exact TemperedDistribution.memSobolev_zero_iff.mpr
    ⟨(hu.ofReal (K := ℂ)).toLp (fun x ↦ (u x : ℂ)), rfl⟩

private theorem compact_weakJet_memSobolev
    (n : ℕ) {u : E → ℝ} {C : ℝ} {K : Set E}
    (hjet : HasL2WeakJet (⊤ : TopologicalSpace.Opens E) (2 * n) u C)
    (hu : MemLp u 2 (volume : Measure E)) (hK : IsCompact K)
    (hs : ∀ᵐ x ∂(volume : Measure E), x ∉ K → u x = 0) :
    TemperedDistribution.MemSobolev (2 * n : ℕ) 2 (realL2Tempered hu) := by
  induction n generalizing u C with
  | zero => simpa only [Nat.mul_zero, Nat.cast_zero] using memSobolev_realL2Tempered_zero hu
  | succ n ih =>
    have hjet₀ : HasL2WeakJet (⊤ : TopologicalSpace.Opens E) (2 * n) u C :=
      hjet.down (by omega)
    have huS := ih hjet₀ hu hs
    have hj : HasL2WeakJet (⊤ : TopologicalSpace.Opens E) (2 * n + 1 + 1) u C := by
      simpa only [Nat.mul_succ, Nat.add_assoc] using hjet
    obtain ⟨_hC, _hu, _hunorm, d, hd, hid⟩ := hj
    have hdLp (i : Fin (Module.finrank ℝ E)) : MemLp (d i) 2 (volume : Measure E) := by
      simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using (hd i).memLp
    have hid' (i : Fin (Module.finrank ℝ E)) :
        ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤,
          (∫ x, u x * fderiv ℝ (ψ : E → ℝ) x (stdOrthonormalBasis ℝ E i)) =
            -(∫ x, d i x * ψ x) := by
      simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hid i
    have hdS (i : Fin (Module.finrank ℝ E)) :
        ∀ᵐ x ∂(volume : Measure E), x ∉ K → d i x = 0 :=
      weakDerivative_support (hdLp i) hK.isClosed hs (hid' i)
    have hdT (i : Fin (Module.finrank ℝ E)) :
        ∂_{stdOrthonormalBasis ℝ E i} (realL2Tempered hu) = realL2Tempered (hdLp i) := by
      exact compact_weakDerivative_tempered hu (hdLp i) hK
        (by filter_upwards [hs, hdS i] with x hx hy hKx; exact ⟨hx hKx, hy hKx⟩) (hid' i)
    have hddS (i : Fin (Module.finrank ℝ E)) :
        TemperedDistribution.MemSobolev (2 * n : ℕ) 2
          (∂_{stdOrthonormalBasis ℝ E i} (∂_{stdOrthonormalBasis ℝ E i}
            (realL2Tempered hu))) := by
      obtain ⟨_hC, _hd, _hdnorm, dd, hdd, hidd⟩ := hd i
      have hddLp : MemLp (dd i) 2 (volume : Measure E) := by
        simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using (hdd i).memLp
      have hidd' : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤,
          (∫ x, d i x * fderiv ℝ (ψ : E → ℝ) x (stdOrthonormalBasis ℝ E i)) =
            -(∫ x, dd i x * ψ x) := by
        simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hidd i
      have hddsupport := weakDerivative_support hddLp hK.isClosed (hdS i) hidd'
      have hddT := compact_weakDerivative_tempered (hdLp i) hddLp hK
        (by filter_upwards [hdS i, hddsupport] with x hx hy hKx; exact ⟨hx hKx, hy hKx⟩) hidd'
      change ∂_{stdOrthonormalBasis ℝ E i} (realL2Tempered (hdLp i)) =
        realL2Tempered hddLp at hddT
      rw [hdT i, hddT]
      exact ih (hdd i) hddLp hddsupport
    have hsum (S : Finset (Fin (Module.finrank ℝ E))) :
        TemperedDistribution.MemSobolev (2 * n : ℕ) 2
          (∑ i ∈ S, ∂_{stdOrthonormalBasis ℝ E i}
            (∂_{stdOrthonormalBasis ℝ E i} (realL2Tempered hu))) := by
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact TemperedDistribution.memSobolev_fun_zero (E := E) (F := ℂ) (2 * n : ℕ) 2
      | @insert i S hi hS => simpa only [Finset.sum_insert hi] using (hddS i).add hS
    have hΔ : TemperedDistribution.MemSobolev (2 * n : ℕ) 2 (Δ (realL2Tempered hu)) := by
      rw [TemperedDistribution.laplacian_eq_sum (stdOrthonormalBasis ℝ E)]
      exact hsum Finset.univ
    have h := memSobolev_add_two_of_laplacian huS hΔ
    convert h using 1
    push_cast
    ring

private theorem exists_smooth_ae_eq_of_all_compact_weakJet
    {u : E → ℝ} {K : Set E}
    (hu : MemLp u 2 (volume : Measure E)) (hK : IsCompact K)
    (hs : ∀ᵐ x ∂(volume : Measure E), x ∉ K → u x = 0)
    (hjet : ∀ n : ℕ, ∃ C : ℝ, HasL2WeakJet (⊤ : TopologicalSpace.Opens E) n u C) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] u := by
  have hSobolev : ∀ s : ℝ, TemperedDistribution.MemSobolev s 2 (realL2Tempered hu) := by
    intro s
    obtain ⟨n, hn⟩ := exists_nat_gt s
    obtain ⟨C, hC⟩ := hjet (2 * n)
    apply (compact_weakJet_memSobolev n hC hu hK hs).mono
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨f, hf, heq⟩ := exists_smooth_ae_eq_of_all_memSobolev
    ((hu.ofReal (K := ℂ)).toLp (fun x ↦ (u x : ℂ))) hSobolev
  refine ⟨fun x ↦ (f x).re, Complex.reCLM.contDiff.comp hf, ?_⟩
  filter_upwards [heq, (hu.ofReal (K := ℂ)).coeFn_toLp] with x hx hy
  exact (congrArg Complex.re (hx.trans hy)).trans (Complex.ofReal_re (u x))

/-- All actual local native weak jets give a smooth representative near every
point, through a genuine compact cutoff and the native Sobolev bridge. -/
theorem exists_local_smooth_ae_eq_of_all_weakJet
    {U : TopologicalSpace.Opens E} {u : E → ℝ}
    (hjet : ∀ n : ℕ, ∃ C : ℝ, HasL2WeakJet U n u C)
    (x : E) (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (2 * r) ⊆ (U : Set E) ∧
      ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
        f =ᵐ[(volume : Measure E).restrict (Metric.ball x r)] u := by
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hx)
  let η : ContDiffBump x := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  have hηs : tsupport (η : E → ℝ) ⊆ (U : Set E) := by
    rw [η.tsupport_eq]
    exact (Metric.closedBall_subset_closedBall (by dsimp [η]; linarith)).trans hRU
  obtain ⟨C₀, hC₀⟩ := hjet 0
  have hu := cutoff_mul_memLp hC₀.memLp η.continuous η.hasCompactSupport hηs
  have hcompact : ∀ n : ℕ, ∃ D : ℝ,
      HasL2WeakJet (⊤ : TopologicalSpace.Opens E) n (fun y ↦ η y * u y) D := by
    intro n
    obtain ⟨C, hC⟩ := hjet n
    exact cutoff_hasL2WeakJet hC η.contDiff η.hasCompactSupport hηs
  obtain ⟨f, hf, heq⟩ := exists_smooth_ae_eq_of_all_compact_weakJet hu
    η.hasCompactSupport (Filter.Eventually.of_forall fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]) hcompact
  refine ⟨R / 4, by positivity, ?_, f, hf, ?_⟩
  · exact (Metric.closedBall_subset_closedBall (by linarith)).trans hRU
  · filter_upwards [ae_restrict_of_ae heq,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy hyball
    rw [hy, η.one_of_mem_closedBall
      ((Metric.closedBall_subset_closedBall (by dsimp [η]; linarith))
        (Metric.ball_subset_closedBall hyball)), one_mul]

end CriticalPoint
