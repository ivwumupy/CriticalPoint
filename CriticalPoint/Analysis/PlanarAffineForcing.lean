module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Actual scalar forcing of a planar affine elliptic correction

For an actual smooth local planar operator A, a constant affine gradient ξ, and
an original L² correction gradient G satisfying ∫ A(ξ+G)·∇ψ = 0, the principal
theorem derives the literal scalar equation ∫ AG·∇ψ = ∫ div(Aξ) ψ. It also proves
that the displayed source is smooth and gives its native finite-order L² bounds
from the positive-order iterated Fréchet derivative bounds of A. The open test
domain has finite volume; no globally smooth extension of A is required.

This supplies the genuine scalar source data for interior elliptic estimates
in the coefficient-freezing construction of a noncritical local coordinate in
Section 5 of the source paper. Shrinking-ball rescaling makes the coefficient's
positive-order jets small; the source's finite-order L² bounds then become small
without assuming an elliptic estimate, regularity, or a noncritical first jet.

The proof uses the actual local compact-test integration-by-parts identity in
the real and imaginary directions. Smoothness only on the test domain suffices
because every test and its derivative vanish off a compact subset of that
domain. The coefficient adjoint applied to the genuine test gradient is compact
and continuous, so its pairing with the original L² gradient is integrable.
For order k, native derivative evaluation contractions give
‖Dᵏ div(Aξ)‖ ≤ 2 |ξ| ‖Dᵏ⁺¹A‖; finite volume yields the stated L² estimate.
-/

@[expose] public noncomputable section
open Set MeasureTheory Complex
open scoped ContDiff Topology ENNReal

namespace CriticalPoint

private def planarAffineSource (A : ℂ → (ℂ →L[ℝ] ℂ)) (ξ : ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ A z 1 ξ).re + (fderiv ℝ A z I ξ).im

private theorem planarAffineSource_contDiffOn {U : Set ℂ} (hU : IsOpen U)
    {A : ℂ → (ℂ →L[ℝ] ℂ)} (hA : ContDiffOn ℝ ∞ A U) (ξ : ℂ) :
    ContDiffOn ℝ ∞ (planarAffineSource A ξ) U := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ A) U := by
    intro z hz
    exact (((hA z hz).contDiffAt (hU.mem_nhds hz)).fderiv_right (by simp)).contDiffWithinAt
  exact (reCLM.contDiff.comp_contDiffOn
    ((hd.clm_apply contDiffOn_const).clm_apply contDiffOn_const)).add
      (imCLM.contDiff.comp_contDiffOn
        ((hd.clm_apply contDiffOn_const).clm_apply contDiffOn_const))

private theorem norm_planarAffineSource_jet {U : Set ℂ} (hU : IsOpen U)
    {A : ℂ → (ℂ →L[ℝ] ℂ)} (hA : ContDiffOn ℝ ∞ A U)
    (ξ : ℂ) {z : ℂ} (hz : z ∈ U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (planarAffineSource A ξ) z‖ ≤
      2 * ‖ξ‖ * ‖iteratedFDeriv ℝ (k + 1) A z‖ := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ A) z :=
    ((hA z hz).contDiffAt (hU.mem_nhds hz)).fderiv_right (by simp)
  have h1 := hd.clm_apply (contDiffAt_const (c := (1 : ℂ)))
  have hI := hd.clm_apply (contDiffAt_const (c := I))
  have h1ξ := h1.clm_apply (contDiffAt_const (c := ξ))
  have hIξ := hI.clm_apply (contDiffAt_const (c := ξ))
  have hR := reCLM.norm_iteratedFDeriv_comp_left h1ξ (n := k) (by simp)
  have hJ := imCLM.norm_iteratedFDeriv_comp_left hIξ (n := k) (by simp)
  have h1b := norm_iteratedFDeriv_clm_apply_const (c := (1 : ℂ)) hd (n := k) (by simp)
  have hIb := norm_iteratedFDeriv_clm_apply_const (c := I) hd (n := k) (by simp)
  have h1ξb := norm_iteratedFDeriv_clm_apply_const (c := ξ) h1 (n := k) (by simp)
  have hIξb := norm_iteratedFDeriv_clm_apply_const (c := ξ) hI (n := k) (by simp)
  simp only [Complex.reCLM_norm, Complex.imCLM_norm, one_mul] at hR hJ
  rw [norm_iteratedFDeriv_fderiv] at h1b hIb
  simp only [norm_one, Complex.norm_I, one_mul] at h1b hIb
  calc
    _ ≤ ‖iteratedFDeriv ℝ k (fun y ↦ (fderiv ℝ A y 1 ξ).re) z‖ +
        ‖iteratedFDeriv ℝ k (fun y ↦ (fderiv ℝ A y I ξ).im) z‖ := by
      have hX : ContDiffAt ℝ k (fun y ↦ (fderiv ℝ A y 1 ξ).re) z :=
        (reCLM.contDiff.comp_contDiffAt z h1ξ).of_le (by simp)
      have hY : ContDiffAt ℝ k (fun y ↦ (fderiv ℝ A y I ξ).im) z :=
        (imCLM.contDiff.comp_contDiffAt z hIξ).of_le (by simp)
      change ‖iteratedFDeriv ℝ k ((fun y ↦ (fderiv ℝ A y 1 ξ).re) +
        (fun y ↦ (fderiv ℝ A y I ξ).im)) z‖ ≤ _
      rw [iteratedFDeriv_add_apply hX hY]
      exact norm_add_le _ _
    _ ≤ _ := by
      have hRa : ‖iteratedFDeriv ℝ k (fun y ↦ (fderiv ℝ A y 1 ξ).re) z‖ ≤
          ‖ξ‖ * ‖iteratedFDeriv ℝ (k + 1) A z‖ := by
        exact hR.trans (h1ξb.trans (mul_le_mul_of_nonneg_left h1b (norm_nonneg ξ)))
      have hJa : ‖iteratedFDeriv ℝ k (fun y ↦ (fderiv ℝ A y I ξ).im) z‖ ≤
          ‖ξ‖ * ‖iteratedFDeriv ℝ (k + 1) A z‖ := by
        exact hJ.trans (hIξb.trans (mul_le_mul_of_nonneg_left hIb (norm_nonneg ξ)))
      linarith


private theorem continuous_mul_compact_local {U : TopologicalSpace.Opens ℂ}
    {f : ℂ → ℝ} (hf : ContinuousOn f U) {g : ℂ → ℝ} (hg : Continuous g)
    (hgs : tsupport g ⊆ U) : Continuous (fun z ↦ f z * g z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport g
  · exact ((hf z (hgs hz)).continuousAt (U.isOpen.mem_nhds (hgs hz))).mul hg.continuousAt
  · have hgz : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    have heq : (fun y ↦ f y * g y) =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) :=
      hgz.mono fun y hy ↦ by simp only [hy, Pi.zero_apply, mul_zero]
    exact continuousAt_const.congr_of_eventuallyEq heq

private theorem local_test_ibp {U : TopologicalSpace.Opens ℂ}
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (ψ : TestFunction U ℝ ⊤) (v : ℂ) :
    (∫ z : ℂ, f z * fderiv ℝ (ψ : ℂ → ℝ) z v) =
      -(∫ z : ℂ, fderiv ℝ f z v * ψ z) := by
  let dψ : ℂ → ℝ := fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z v
  have hψd : ContDiff ℝ ∞ (fderiv ℝ (ψ : ℂ → ℝ)) := ψ.contDiff.fderiv_right (by simp)
  have hdψ : Continuous dψ := hψd.continuous.clm_apply continuous_const
  have hdψs : tsupport dψ ⊆ tsupport (ψ : ℂ → ℝ) :=
    (tsupport_comp_subset (g := fun L : ℂ →L[ℝ] ℝ ↦ L v) (by simp)
      (fderiv ℝ (ψ : ℂ → ℝ))).trans (tsupport_fderiv_subset ℝ)
  have hdψc : HasCompactSupport dψ := ψ.hasCompactSupport.mono'
    ((subset_tsupport dψ).trans hdψs)
  have hdf : ContinuousOn (fun z ↦ fderiv ℝ f z v) U := by
    intro z hz
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
      ((hf z hz).contDiffAt (U.isOpen.mem_nhds hz)).fderiv_right (by simp)
    exact (hfd.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (continuous_mul_compact_local hdf ψ.continuous ψ.tsupport_subset).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_left
  · exact (continuous_mul_compact_local hf.continuousOn hdψ (hdψs.trans ψ.tsupport_subset)).integrable_of_hasCompactSupport
      hdψc.mul_left
  · exact (continuous_mul_compact_local hf.continuousOn ψ.continuous ψ.tsupport_subset).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_left
  · intro z hz
    exact ((hf z (ψ.tsupport_subset hz)).contDiffAt (U.isOpen.mem_nhds (ψ.tsupport_subset hz))).differentiableAt (by simp)
  · intro z _
    exact ψ.contDiff.differentiable (by simp) z


private theorem planar_flux_test_formula (V : ℂ) (L : ℂ →L[ℝ] ℝ) :
    inner ℝ V ((InnerProductSpace.toDual ℝ ℂ).symm L) = V.re * L 1 + V.im * L I := by
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  conv_lhs => rw [← re_add_im V]
  rw [map_add]
  have h1 := L.map_smul V.re (1 : ℂ)
  have hI := L.map_smul V.im I
  simpa only [Complex.real_smul, smul_eq_mul, mul_one] using congrArg₂ (· + ·) h1 hI

private theorem planar_affine_flux_ibp {U : TopologicalSpace.Opens ℂ}
    {A : ℂ → (ℂ →L[ℝ] ℂ)} (hA : ContDiffOn ℝ ∞ A U)
    (ξ : ℂ) (ψ : TestFunction U ℝ ⊤) :
    (∫ z : ℂ, inner ℝ (A z ξ)
      ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ : ℂ → ℝ) z))) =
        -(∫ z : ℂ, planarAffineSource A ξ z * ψ z) := by
  have hR : ContDiffOn ℝ ∞ (fun z ↦ (A z ξ).re) U :=
    reCLM.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)
  have hJ : ContDiffOn ℝ ∞ (fun z ↦ (A z ξ).im) U :=
    imCLM.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)
  have hRI := local_test_ibp hR ψ 1
  have hJI := local_test_ibp hJ ψ I
  have hder (z : ℂ) (hz : z ∈ U) (v : ℂ) :
      fderiv ℝ (fun y ↦ (A y ξ).re) z v = (fderiv ℝ A z v ξ).re ∧
        fderiv ℝ (fun y ↦ (A y ξ).im) z v = (fderiv ℝ A z v ξ).im := by
    have hd := ((hA z hz).contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp)
    have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const ξ z)
    exact ⟨by simpa only [ContinuousLinearMap.comp_apply, reCLM_apply,
        ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
        Function.comp_def] using
        congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) (reCLM.hasFDerivAt.comp z he).fderiv,
      by simpa only [ContinuousLinearMap.comp_apply, imCLM_apply,
        ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
        Function.comp_def] using
        congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) (imCLM.hasFDerivAt.comp z he).fderiv⟩
  have hRint : Integrable (fun z : ℂ ↦ (A z ξ).re * fderiv ℝ (ψ : ℂ → ℝ) z 1) := by
    let g : ℂ → ℝ := fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z 1
    have hgd : ContDiff ℝ ∞ g := (ψ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
    have hgs : tsupport g ⊆ tsupport (ψ : ℂ → ℝ) :=
      (tsupport_comp_subset (g := fun L : ℂ →L[ℝ] ℝ ↦ L 1) (by simp)
        (fderiv ℝ (ψ : ℂ → ℝ))).trans (tsupport_fderiv_subset ℝ)
    exact (continuous_mul_compact_local hR.continuousOn hgd.continuous
      (hgs.trans ψ.tsupport_subset)).integrable_of_hasCompactSupport
        (ψ.hasCompactSupport.mono' ((subset_tsupport g).trans hgs)).mul_left
  have hJint : Integrable (fun z : ℂ ↦ (A z ξ).im * fderiv ℝ (ψ : ℂ → ℝ) z I) := by
    let g : ℂ → ℝ := fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z I
    have hgd : ContDiff ℝ ∞ g := (ψ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
    have hgs : tsupport g ⊆ tsupport (ψ : ℂ → ℝ) :=
      (tsupport_comp_subset (g := fun L : ℂ →L[ℝ] ℝ ↦ L I) (by simp)
        (fderiv ℝ (ψ : ℂ → ℝ))).trans (tsupport_fderiv_subset ℝ)
    exact (continuous_mul_compact_local hJ.continuousOn hgd.continuous
      (hgs.trans ψ.tsupport_subset)).integrable_of_hasCompactSupport
        (ψ.hasCompactSupport.mono' ((subset_tsupport g).trans hgs)).mul_left
  have hRsrc : Integrable (fun z : ℂ ↦ (fderiv ℝ A z 1 ξ).re * ψ z) := by
    have hc : ContinuousOn (fun z ↦ (fderiv ℝ A z 1 ξ).re) U := by
      intro z hz
      have hd : ContDiffAt ℝ ∞ (fderiv ℝ A) z :=
        ((hA z hz).contDiffAt (U.isOpen.mem_nhds hz)).fderiv_right (by simp)
      exact (reCLM.contDiff.comp_contDiffAt z
        ((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const)).continuousAt.continuousWithinAt
    exact (continuous_mul_compact_local hc ψ.continuous ψ.tsupport_subset).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_left
  have hJsrc : Integrable (fun z : ℂ ↦ (fderiv ℝ A z I ξ).im * ψ z) := by
    have hc : ContinuousOn (fun z ↦ (fderiv ℝ A z I ξ).im) U := by
      intro z hz
      have hd : ContDiffAt ℝ ∞ (fderiv ℝ A) z :=
        ((hA z hz).contDiffAt (U.isOpen.mem_nhds hz)).fderiv_right (by simp)
      exact (imCLM.contDiff.comp_contDiffAt z
        ((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const)).continuousAt.continuousWithinAt
    exact (continuous_mul_compact_local hc ψ.continuous ψ.tsupport_subset).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_left
  have hRsource : (∫ z : ℂ, fderiv ℝ (fun y ↦ (A y ξ).re) z 1 * ψ z) =
      ∫ z : ℂ, (fderiv ℝ A z 1 ξ).re * ψ z := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ U
    · rw [(hder z hz 1).1]
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (ψ.tsupport_subset h)), mul_zero, mul_zero]
  have hJsource : (∫ z : ℂ, fderiv ℝ (fun y ↦ (A y ξ).im) z I * ψ z) =
      ∫ z : ℂ, (fderiv ℝ A z I ξ).im * ψ z := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ U
    · rw [(hder z hz I).2]
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (ψ.tsupport_subset h)), mul_zero, mul_zero]
  simp_rw [planar_flux_test_formula]
  rw [integral_add hRint hJint, hRI, hJI, hRsource, hJsource, ← neg_add]
  congr 1
  simp only [planarAffineSource, add_mul]
  exact (integral_add hRsrc hJsrc).symm

private theorem affine_correction_source_equation {U : TopologicalSpace.Opens ℂ}
    {A : ℂ → (ℂ →L[ℝ] ℂ)} (hA : ContDiffOn ℝ ∞ A U)
    (ξ : ℂ) {G : ℂ → ℂ}
    (hG : MemLp G 2 volume)
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ z : ℂ, inner ℝ (A z (ξ + G z))
        ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ : ℂ → ℝ) z))) = 0) :
    ∀ ψ : TestFunction U ℝ ⊤,
      (∫ z : ℂ, inner ℝ (A z (G z))
        ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ : ℂ → ℝ) z))) =
          ∫ z : ℂ, planarAffineSource A ξ z * ψ z := by
  intro ψ
  let dψ : ℂ → ℂ := fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ : ℂ → ℝ) z)
  have hdψ : ContDiff ℝ ∞ dψ :=
    (InnerProductSpace.toDual ℝ ℂ).symm.contDiff.comp
      (ψ.contDiff.fderiv_right (by simp))
  have hdψs : tsupport dψ ⊆ tsupport (ψ : ℂ → ℝ) :=
    (tsupport_comp_subset (g := (InnerProductSpace.toDual ℝ ℂ).symm) (by simp)
      (fderiv ℝ (ψ : ℂ → ℝ))).trans (tsupport_fderiv_subset ℝ)
  have hdψc : HasCompactSupport dψ := ψ.hasCompactSupport.mono'
    ((subset_tsupport dψ).trans hdψs)
  let W : ℂ → ℂ := fun z ↦ (A z).adjoint (dψ z)
  have hW : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ tsupport dψ
    · have ha := (hA z (ψ.tsupport_subset (hdψs hz))).continuousWithinAt.continuousAt
        (U.isOpen.mem_nhds (ψ.tsupport_subset (hdψs hz)))
      exact (ContinuousLinearMap.adjoint.continuous.continuousAt.comp ha).clm_apply
        hdψ.continuous.continuousAt
    · have he : dψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
      apply (show ContinuousAt (fun _ : ℂ ↦ (0 : ℂ)) z from continuousAt_const).congr_of_eventuallyEq
      exact he.mono fun y hy ↦ by simp only [W, hy, Pi.zero_apply, map_zero]
  have hWc : HasCompactSupport W := hdψc.mono' (fun z hz ↦ by
    apply subset_tsupport dψ
    intro h
    exact hz (by simp only [W, h, map_zero]))
  have hWlp : MemLp W 2 volume := hW.memLp_of_hasCompactSupport hWc
  have hGi : Integrable (fun z : ℂ ↦ inner ℝ (A z (G z)) (dψ z)) := by
    have hi := (hG.norm.integrable_mul hWlp.norm).mono'
      (hG.aestronglyMeasurable.inner hWlp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ norm_inner_le_norm (𝕜 := ℝ) (G z) (W z))
    convert hi using 1
    ext z
    exact ((A z).adjoint_inner_right (G z) (dψ z)).symm
  have hξi : Integrable (fun z : ℂ ↦ inner ℝ (A z ξ) (dψ z)) := by
    have hc : Continuous (fun z : ℂ ↦ inner ℝ ξ (W z)) := continuous_const.inner hW
    exact hc.integrable_of_hasCompactSupport (hWc.comp_left (by simp)) |>.congr
      (Filter.Eventually.of_forall fun z ↦ (A z).adjoint_inner_right ξ (dψ z))
  have heq := hweak ψ
  simp_rw [map_add, inner_add_left] at heq
  rw [integral_add hξi hGi, planar_affine_flux_ibp hA ξ ψ] at heq
  linarith

private theorem planarAffineSource_jet_memLp {U : TopologicalSpace.Opens ℂ}
    {A : ℂ → (ℂ →L[ℝ] ℂ)} (hA : ContDiffOn ℝ ∞ A U)
    (ξ : ℂ) (k : ℕ) {D : ℝ}
    (hD : ∀ z ∈ U, ‖iteratedFDeriv ℝ (k + 1) A z‖ ≤ D)
    (hμ : volume (U : Set ℂ) ≠ ⊤) :
    MemLp (iteratedFDeriv ℝ k (planarAffineSource A ξ)) 2 (volume.restrict U) ∧
      eLpNorm (iteratedFDeriv ℝ k (planarAffineSource A ξ)) 2 (volume.restrict U) ≤
        ENNReal.ofReal (2 * ‖ξ‖ * D) * volume (U : Set ℂ) ^ (1 / 2 : ℝ) := by
  let : IsFiniteMeasure (volume.restrict (U : Set ℂ)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hμ.lt_top⟩
  have hfs := planarAffineSource_contDiffOn U.isOpen hA ξ
  have hc : ContinuousOn (iteratedFDeriv ℝ k (planarAffineSource A ξ)) U := by
    intro z hz
    exact (((hfs z hz).contDiffAt (U.isOpen.mem_nhds hz)).continuousAt_iteratedFDeriv
      (k := k) (by simp)).continuousWithinAt
  have hm : AEStronglyMeasurable (iteratedFDeriv ℝ k (planarAffineSource A ξ))
      (volume.restrict (U : Set ℂ)) := hc.aestronglyMeasurable U.isOpen.measurableSet
  have hb : ∀ᵐ z ∂volume.restrict (U : Set ℂ),
      ‖iteratedFDeriv ℝ k (planarAffineSource A ξ) z‖ ≤ 2 * ‖ξ‖ * D := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
    exact (norm_planarAffineSource_jet U.isOpen hA ξ hz k).trans
      (mul_le_mul_of_nonneg_left (hD z hz) (by positivity))
  refine ⟨MemLp.of_bound hm _ hb, ?_⟩
  simpa only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, one_div, mul_comm] using
    eLpNorm_le_of_ae_bound (p := 2) hm hb

/-- The actual scalar forcing of an affine weak correction is smooth and its
native finite-order L² bounds follow from the positive-order coefficient jets. -/
theorem planar_affine_correction_scalar_forcing {U : TopologicalSpace.Opens ℂ}
    {A : ℂ → (ℂ →L[ℝ] ℂ)} (hA : ContDiffOn ℝ ∞ A U)
    (ξ : ℂ) {G : ℂ → ℂ} (hG : MemLp G 2 volume)
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ z : ℂ, inner ℝ (A z (ξ + G z))
        ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ : ℂ → ℝ) z))) = 0)
    (hμ : volume (U : Set ℂ) ≠ ⊤) :
    let f : ℂ → ℝ := fun z ↦ (fderiv ℝ A z 1 ξ).re + (fderiv ℝ A z I ξ).im
    ContDiffOn ℝ ∞ f U ∧
      (∀ ψ : TestFunction U ℝ ⊤,
        (∫ z in U, inner ℝ (A z (G z))
          ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ : ℂ → ℝ) z))) =
            ∫ z in U, f z * ψ z) ∧
      (∀ k : ℕ, ∀ D : ℝ, (∀ z ∈ U, ‖iteratedFDeriv ℝ (k + 1) A z‖ ≤ D) →
        MemLp (iteratedFDeriv ℝ k f) 2 (volume.restrict U) ∧
          eLpNorm (iteratedFDeriv ℝ k f) 2 (volume.restrict U) ≤
            ENNReal.ofReal (2 * ‖ξ‖ * D) * volume (U : Set ℂ) ^ (1 / 2 : ℝ)) := by
  change ContDiffOn ℝ ∞ (planarAffineSource A ξ) U ∧ _
  refine ⟨planarAffineSource_contDiffOn U.isOpen hA ξ, ?_, ?_⟩
  · intro ψ
    have hpde := affine_correction_source_equation hA ξ hG hweak ψ
    have heL : (∫ z in U, inner ℝ (A z (G z))
        ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ : ℂ → ℝ) z))) =
          ∫ z : ℂ, inner ℝ (A z (G z))
            ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ : ℂ → ℝ) z)) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (ψ.tsupport_subset h)),
        map_zero, inner_zero_right]
    have heR : (∫ z in U, planarAffineSource A ξ z * ψ z) =
        ∫ z : ℂ, planarAffineSource A ξ z * ψ z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (ψ.tsupport_subset h)), mul_zero]
    exact heL.trans (hpde.trans heR.symm)
  · intro k D hD
    exact planarAffineSource_jet_memLp hA ξ k hD hμ

end CriticalPoint
