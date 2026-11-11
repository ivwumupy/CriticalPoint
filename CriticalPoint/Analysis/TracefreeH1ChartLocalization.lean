module

public import CriticalPoint.Analysis.TracefreeChartRaw
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder

/-!
# Actual chart weak derivatives of the native tracefree tensor H1 completion

For an actual smooth metric, a true chart and a smooth scalar cutoff supported
inside its source, this module constructs three genuine bounded linear maps:
`tracefreeMassChart` from the native mass completion into plane L2 endomorphisms,
`tracefreeDerivativeChart` from the native LC derivative completion into plane L2
endomorphism-valued one-forms, and `tracefreeMassChartCorrection` from the mass
completion into the latter space. All codomains are Mathlib's actual Lp spaces.
The maps extend the proved literal raw fields, not an assumed identification
of completed elements with dependent measurable tangent bundle fields.

On smooth sections the maps agree almost everywhere with the true-target zero
extensions C, N and R from `TracefreeChartRaw`. There C is `χ τUτ⁻¹`, N is the
actual covariant derivative in coordinate directions, and the proved correction
is `(dχ)Craw - χ Γ Craw + χ Craw Γ`. No division by the cutoff is used. The raw
HS energy bounds respect the original seminorm kernels; native continuous
completion extension therefore produces the canonical maps. Coordinate Lp
operator norms are only bounded by the original geometric Hilbert–Schmidt
energy, never identified with that energy.

The principal `tracefreeH1Chart_weakDerivative` proves actual scalar compact-test
integration by parts for every model direction and every input/output pair.
The closely coupled functional version tests an arbitrary continuous linear
functional on the model endomorphism space, as needed by finite-dimensional
Rellich compactness. Smooth compact-test integration by parts first gives the
identity on genuine smooth sections. Scalar L2 pairing is continuous, so the
identity passes to the native H1 completion by dense smooth range. Each map
retains the same compact chart-image support almost everywhere, because the
subspace of L2 fields vanishing off that support is closed.

Source role: the actual local tensor Sobolev representation in Gu–Yau,
`critical-points.pdf`, Theorem 3.6 and the compactness step of Proposition 4.3.
No global bundle-field realization, mass-map injectivity, elliptic regularity,
or compactness theorem is asserted here; those remain separate results.
-/

@[expose] public section

open Bundle ContinuousLinearMap MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint

private def componentExtension {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : SmoothMetric M) (part : TracefreePairingPart) (L : TracefreeSmoothPart g part →ₗ[ℝ] F)
    (hL : ∃ B : ℝ, ∀ U : TracefreeSmoothPart g part, ‖L U‖ ≤ B * ‖U‖) :
    TracefreeCompletion g part →L[ℝ] F :=
  (L.mkContinuous (Classical.choose hL) (Classical.choose_spec hL)).fromCompletion

private theorem componentExtension_smooth {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : SmoothMetric M) (part : TracefreePairingPart) (L : TracefreeSmoothPart g part →ₗ[ℝ] F)
    (hL : ∃ B : ℝ, ∀ U : TracefreeSmoothPart g part, ‖L U‖ ≤ B * ‖U‖)
    (U : TracefreeSmooth g) :
    componentExtension g part L hL (tracefreeSmoothToCompletion g part U) = L ((tracefreeSmoothPartEquiv g part).symm U) := by
  change (L.mkContinuous _ _).fromCompletion
    (((tracefreeSmoothPartEquiv g part).symm U : TracefreeSmoothPart g part) :
      UniformSpace.Completion (TracefreeSmoothPart g part)) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

private def homScalarEval (a b : Plane) : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  (innerSL ℝ b).comp (ContinuousLinearMap.apply ℝ Plane a)

private theorem homScalarEval_apply (a b : Plane) (A : Plane →L[ℝ] Plane) :
    homScalarEval a b A = inner ℝ (A a) b := by
  change inner ℝ b (A a) = inner ℝ (A a) b
  exact real_inner_comm _ _

private def scalarTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F →L[ℝ] ℝ) (ψ : Lp ℝ 2 (volume : Measure Plane)) :
    Lp F 2 (volume : Measure Plane) →L[ℝ] ℝ :=
  (innerSL ℝ ψ).comp (e.compLpL 2 volume)

private theorem scalarTest_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F →L[ℝ] ℝ) (ψ : Lp ℝ 2 (volume : Measure Plane))
    (f : Lp F 2 (volume : Measure Plane)) :
    scalarTest e ψ f = ∫ x : Plane, e (f x) * ψ x := by
  change inner ℝ ψ (e.compLpL 2 volume f) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e.coeFn_compLpL f] with x hx
  simp only [hx, Real.inner_apply, mul_comm]

private theorem scalar_pair_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F →L[ℝ] ℝ) (ψ : Lp ℝ 2 (volume : Measure Plane))
    (f : Lp F 2 (volume : Measure Plane)) :
    Integrable (fun x : Plane ↦ e (f x) * ψ x) := by
  have h := L2.integrable_inner (𝕜 := ℝ) (e.compLpL 2 volume f) ψ
  apply h.congr
  filter_upwards [e.coeFn_compLpL f] with x hx
  simp only [hx, Real.inner_apply]

private theorem raw_test_identity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : Plane → F) (N R : Plane → Plane →L[ℝ] F)
    (hC : ContDiff ℝ ∞ C) (hcC : HasCompactSupport C) (hN : Continuous N) (hR : Continuous R)
    (hderiv : ∀ x, fderiv ℝ C x = N x + R x)
    (e : F →L[ℝ] ℝ) (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    (∫ x, e (C x) * fderiv ℝ (ψ : Plane → ℝ) x v) =
      -((∫ x, e (N x v) * ψ x) + ∫ x, e (R x v) * ψ x) := by
  let f := fun x ↦ e (C x)
  have hf : ContDiff ℝ ∞ f := e.contDiff.comp hC
  have hcf : HasCompactSupport f := hcC.comp_left (map_zero e)
  have hψ := ψ.contDiff
  have hdf : Continuous (fun x ↦ fderiv ℝ f x v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψ : Continuous (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    ((hdf.mul hψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left)
    ((hf.continuous.mul hdψ).integrable_of_hasCompactSupport hcf.mul_right)
    ((hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hcf.mul_right)
    (fun x _ ↦ hf.differentiable (by simp) x)
    (fun x _ ↦ hψ.differentiable (by simp) x)
  have hD (x : Plane) : fderiv ℝ f x v = e (N x v) + e (R x v) := by
    have h := e.hasFDerivAt.comp x ((hC.differentiable (by simp) x).hasFDerivAt)
    rw [hderiv] at h
    change fderiv ℝ (e ∘ C) x v = _
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, map_add]
  change (∫ x, f x * fderiv ℝ (ψ : Plane → ℝ) x v) = _
  rw [hI]
  simp_rw [hD, add_mul]
  rw [integral_add]
  · exact ((e.continuous.comp (hN.clm_apply continuous_const)).mul hψ.continuous).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_left
  · exact ((e.continuous.comp (hR.clm_apply continuous_const)).mul hψ.continuous).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_left


attribute [local instance] chartEndNormed chartEndSpace chartDerivativeEndNormed chartDerivativeEndSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private def massLpLinear (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    TracefreeSmooth g →ₗ[ℝ] Lp (Plane →L[ℝ] Plane) 2 (volume : Measure Plane) where
  toFun U := (tracefreeMassChartRaw_memLp g p χ hs U).toLp _
  map_add' U V := by
    simp only [tracefreeMassChartRaw_add]
    exact MemLp.toLp_add _ _
  map_smul' c U := by
    simp only [tracefreeMassChartRaw_smul]
    exact MemLp.toLp_const_smul _ _

private def derivativeLpLinear (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    TracefreeSmooth g →ₗ[ℝ] Lp (Plane →L[ℝ] (Plane →L[ℝ] Plane)) 2 (volume : Measure Plane) where
  toFun U := (tracefreeDerivativeChartRaw_memLp g p χ hs U).toLp _
  map_add' U V := by
    simp only [tracefreeDerivativeChartRaw_add g p χ hs]
    exact MemLp.toLp_add _ _
  map_smul' c U := by
    simp only [tracefreeDerivativeChartRaw_smul g p χ hs]
    exact MemLp.toLp_const_smul _ _

private def correctionLpLinear (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    TracefreeSmooth g →ₗ[ℝ] Lp (Plane →L[ℝ] (Plane →L[ℝ] Plane)) 2 (volume : Measure Plane) where
  toFun U := (tracefreeMassChartCorrectionRaw_memLp g p χ hs U).toLp _
  map_add' U V := by
    simp only [tracefreeMassChartCorrectionRaw_add g p χ hs]
    exact MemLp.toLp_add _ _
  map_smul' c U := by
    simp only [tracefreeMassChartCorrectionRaw_smul g p χ hs]
    exact MemLp.toLp_const_smul _ _

private def massPartLinear (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    TracefreeSmoothPart g .mass →ₗ[ℝ] Lp (Plane →L[ℝ] Plane) 2 (volume : Measure Plane) :=
  (massLpLinear g p χ hs).comp (tracefreeSmoothPartEquiv g .mass).toLinearMap

private def derivativePartLinear (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    TracefreeSmoothPart g .derivative →ₗ[ℝ] Lp (Plane →L[ℝ] (Plane →L[ℝ] Plane)) 2 (volume : Measure Plane) :=
  (derivativeLpLinear g p χ hs).comp (tracefreeSmoothPartEquiv g .derivative).toLinearMap

private def correctionPartLinear (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    TracefreeSmoothPart g .mass →ₗ[ℝ] Lp (Plane →L[ℝ] (Plane →L[ℝ] Plane)) 2 (volume : Measure Plane) :=
  (correctionLpLinear g p χ hs).comp (tracefreeSmoothPartEquiv g .mass).toLinearMap

private lemma toLp_norm_bound {F : Type*} [NormedAddCommGroup F]
    {f : Plane → F} (hf : MemLp f 2 (volume : Measure Plane)) {B n : ℝ}
    (hB : 0 ≤ B) (hn : 0 ≤ n)
    (hb : eLpNorm f 2 volume ≤ ENNReal.ofReal B * ENNReal.ofReal n) :
    ‖hf.toLp f‖ ≤ B * n := by
  rw [← ENNReal.ofReal_mul hB] at hb
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hB hn))

private lemma massPartLinear_bound (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ B : ℝ, ∀ U : TracefreeSmoothPart g .mass, ‖massPartLinear g p χ hs U‖ ≤ B * ‖U‖ := by
  obtain ⟨B,hB,h⟩ := tracefreeChartRaw_estimates g p χ hs
  refine ⟨B, fun U ↦ ?_⟩
  exact toLp_norm_bound (tracefreeMassChartRaw_memLp g p χ hs ((tracefreeSmoothPartEquiv g .mass) U)) hB (norm_nonneg _)
    (by simpa only [LinearEquiv.symm_apply_apply] using (h ((tracefreeSmoothPartEquiv g .mass) U)).1)

private lemma derivativePartLinear_bound (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ B : ℝ, ∀ U : TracefreeSmoothPart g .derivative, ‖derivativePartLinear g p χ hs U‖ ≤ B * ‖U‖ := by
  obtain ⟨B,hB,h⟩ := tracefreeChartRaw_estimates g p χ hs
  refine ⟨B, fun U ↦ ?_⟩
  exact toLp_norm_bound (tracefreeDerivativeChartRaw_memLp g p χ hs ((tracefreeSmoothPartEquiv g .derivative) U)) hB (norm_nonneg _)
    (by simpa only [LinearEquiv.symm_apply_apply] using (h ((tracefreeSmoothPartEquiv g .derivative) U)).2.1)

private lemma correctionPartLinear_bound (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ B : ℝ, ∀ U : TracefreeSmoothPart g .mass, ‖correctionPartLinear g p χ hs U‖ ≤ B * ‖U‖ := by
  obtain ⟨B,hB,h⟩ := tracefreeChartRaw_estimates g p χ hs
  refine ⟨B, fun U ↦ ?_⟩
  exact toLp_norm_bound (tracefreeMassChartCorrectionRaw_memLp g p χ hs ((tracefreeSmoothPartEquiv g .mass) U)) hB (norm_nonneg _)
    (by simpa only [LinearEquiv.symm_apply_apply] using (h ((tracefreeSmoothPartEquiv g .mass) U)).2.2)

/-- Canonical cutoff chart representative of the native tensor mass completion. -/
@[no_expose] def tracefreeMassChart (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    TracefreeCompletion g .mass →L[ℝ] Lp (Plane →L[ℝ] Plane) 2 (volume : Measure Plane) :=
  componentExtension g .mass (massPartLinear g p χ hs) (massPartLinear_bound g p χ hs)

/-- Canonical cutoff chart representative of the genuine LC derivative completion. -/
@[no_expose] def tracefreeDerivativeChart (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    TracefreeCompletion g .derivative →L[ℝ] Lp (Plane →L[ℝ] (Plane →L[ℝ] Plane)) 2 (volume : Measure Plane) :=
  componentExtension g .derivative (derivativePartLinear g p χ hs) (derivativePartLinear_bound g p χ hs)

/-- The cutoff/Christoffel correction depends continuously on the mass completion. -/
@[no_expose] def tracefreeMassChartCorrection (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    TracefreeCompletion g .mass →L[ℝ] Lp (Plane →L[ℝ] (Plane →L[ℝ] Plane)) 2 (volume : Measure Plane) :=
  componentExtension g .mass (correctionPartLinear g p χ hs) (correctionPartLinear_bound g p χ hs)

theorem tracefreeMassChart_smooth (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (U : TracefreeSmooth g) :
    tracefreeMassChart g p χ hs (tracefreeSmoothToCompletion g .mass U) =ᵐ[volume]
      tracefreeMassChartRaw g p χ U := by
  rw [tracefreeMassChart, componentExtension_smooth]
  exact (tracefreeMassChartRaw_memLp g p χ hs U).coeFn_toLp

theorem tracefreeDerivativeChart_smooth (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (U : TracefreeSmooth g) :
    tracefreeDerivativeChart g p χ hs (tracefreeSmoothToCompletion g .derivative U) =ᵐ[volume]
      tracefreeDerivativeChartRaw g p χ U := by
  rw [tracefreeDerivativeChart, componentExtension_smooth]
  exact (tracefreeDerivativeChartRaw_memLp g p χ hs U).coeFn_toLp

theorem tracefreeMassChartCorrection_smooth (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (U : TracefreeSmooth g) :
    tracefreeMassChartCorrection g p χ hs (tracefreeSmoothToCompletion g .mass U) =ᵐ[volume]
      tracefreeMassChartCorrectionRaw g p χ U := by
  rw [tracefreeMassChartCorrection, componentExtension_smooth]
  exact (tracefreeMassChartCorrectionRaw_memLp g p χ hs U).coeFn_toLp

private theorem scalarTest_toLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F →L[ℝ] ℝ) (ψ : Plane → ℝ) (hψ : MemLp ψ 2 volume)
    (f : Lp F 2 (volume : Measure Plane)) :
    scalarTest e (hψ.toLp ψ) f = ∫ x : Plane, e (f x) * ψ x := by
  rw [scalarTest_apply]
  apply integral_congr_ae
  filter_upwards [hψ.coeFn_toLp] with x hx
  rw [hx]

private theorem scalar_pair_toLp_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F →L[ℝ] ℝ) (ψ : Plane → ℝ) (hψ : MemLp ψ 2 volume)
    (f : Lp F 2 (volume : Measure Plane)) : Integrable (fun x ↦ e (f x) * ψ x) := by
  apply (scalar_pair_integrable e (hψ.toLp ψ) f).congr
  filter_upwards [hψ.coeFn_toLp] with x hx
  rw [hx]

private theorem smooth_chart_test_identity (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (v : Plane)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤)
    (hψ : MemLp (ψ : Plane → ℝ) 2 volume)
    (hdψ : MemLp (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x v) 2 volume) (U : TracefreeSmooth g) :
    scalarTest ell (hdψ.toLp _) (tracefreeMassChart g p χ hs (tracefreeSmoothToCompletion g .mass U)) =
      -(scalarTest (ell.comp (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) v)) (hψ.toLp _)
          (tracefreeDerivativeChart g p χ hs (tracefreeSmoothToCompletion g .derivative U)) +
        scalarTest (ell.comp (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) v)) (hψ.toLp _)
          (tracefreeMassChartCorrection g p χ hs (tracefreeSmoothToCompletion g .mass U))) := by
  let ev := ell.comp (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) v)
  rw [scalarTest_toLp, scalarTest_toLp, scalarTest_toLp]
  have hC : (∫ x, ell (tracefreeMassChart g p χ hs (tracefreeSmoothToCompletion g .mass U) x) *
      fderiv ℝ (ψ : Plane → ℝ) x v) =
      ∫ x, ell (tracefreeMassChartRaw g p χ U x) * fderiv ℝ (ψ : Plane → ℝ) x v := by
    apply integral_congr_ae
    filter_upwards [tracefreeMassChart_smooth g p χ hs U] with x hx
    rw [hx]
  have hN : (∫ x, ev (tracefreeDerivativeChart g p χ hs
      (tracefreeSmoothToCompletion g .derivative U) x) * ψ x) =
      ∫ x, ell (tracefreeDerivativeChartRaw g p χ U x v) * ψ x := by
    apply integral_congr_ae
    filter_upwards [tracefreeDerivativeChart_smooth g p χ hs U] with x hx
    rw [hx]
    rfl
  have hR : (∫ x, ev (tracefreeMassChartCorrection g p χ hs
      (tracefreeSmoothToCompletion g .mass U) x) * ψ x) =
      ∫ x, ell (tracefreeMassChartCorrectionRaw g p χ U x v) * ψ x := by
    apply integral_congr_ae
    filter_upwards [tracefreeMassChartCorrection_smooth g p χ hs U] with x hx
    rw [hx]
    rfl
  have hraw := raw_test_identity (tracefreeMassChartRaw g p χ U) (tracefreeDerivativeChartRaw g p χ U)
    (tracefreeMassChartCorrectionRaw g p χ U)
    (tracefreeMassChartRaw_contDiff g p χ hs U) (tracefreeMassChartRaw_hasCompactSupport g p χ hs U)
    (tracefreeDerivativeChartRaw_contDiff g p χ hs U).continuous
    (tracefreeMassChartCorrectionRaw_contDiff g p χ hs U).continuous
    (fun x ↦ congrFun (tracefreeChartRaw_fderiv g p χ U) x) ell v ψ
  exact hC.trans (hraw.trans (congrArg (fun t : ℝ ↦ -t)
    (congrArg₂ (fun a b : ℝ ↦ a+b) hN.symm hR.symm)))

/-- The actual coordinate weak derivative, tested by an arbitrary scalar functional. -/
theorem tracefreeH1Chart_weakDerivative_functional (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (z : TracefreeH1 g) (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (v : Plane)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    (∫ x, ell (tracefreeMassChart g p χ hs (tracefreeH1Mass g z) x) *
      fderiv ℝ (ψ : Plane → ℝ) x v) =
    -(∫ x, ell ((tracefreeDerivativeChart g p χ hs (tracefreeH1Derivative g z) x +
      tracefreeMassChartCorrection g p χ hs (tracefreeH1Mass g z) x) v) * ψ x) := by
  have hψ : MemLp (ψ : Plane → ℝ) 2 volume :=
    ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hdψ : MemLp (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x v) 2 volume := by
    have hd : Continuous (fun x : Plane ↦ fderiv ℝ (ψ : Plane → ℝ) x v) :=
      (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hd.memLp_of_hasCompactSupport
      ((ψ.hasCompactSupport.fderiv ℝ).comp_left (g := fun A : Plane →L[ℝ] ℝ ↦ A v) (by simp))
  let ev : (Plane →L[ℝ] (Plane →L[ℝ] Plane)) →L[ℝ] ℝ :=
    ell.comp (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) v)
  let c := scalarTest ell (hdψ.toLp _)
  let d := scalarTest ev (hψ.toLp _)
  have hclosed : IsClosed {w : TracefreeH1 g |
      c (tracefreeMassChart g p χ hs (tracefreeH1Mass g w)) =
      -(d (tracefreeDerivativeChart g p χ hs (tracefreeH1Derivative g w)) +
        d (tracefreeMassChartCorrection g p χ hs (tracefreeH1Mass g w)))} :=
    isClosed_eq
      (c.continuous.comp ((tracefreeMassChart g p χ hs).continuous.comp (tracefreeH1Mass g).continuous))
      (((d.continuous.comp ((tracefreeDerivativeChart g p χ hs).continuous.comp (tracefreeH1Derivative g).continuous)).add
        (d.continuous.comp ((tracefreeMassChartCorrection g p χ hs).continuous.comp (tracefreeH1Mass g).continuous))).neg)
  have h : c (tracefreeMassChart g p χ hs (tracefreeH1Mass g z)) =
      -(d (tracefreeDerivativeChart g p χ hs (tracefreeH1Derivative g z)) +
        d (tracefreeMassChartCorrection g p χ hs (tracefreeH1Mass g z))) := by
    refine (tracefreeSmoothToCompletion_denseRange g .h1).induction_on z hclosed ?_
    intro U
    simp only [tracefreeH1Mass, tracefreeH1Derivative, tracefreeH1ToComponent_smooth]
    exact smooth_chart_test_identity g p χ hs ell v ψ hψ hdψ U
  change scalarTest ell (hdψ.toLp _) (tracefreeMassChart g p χ hs (tracefreeH1Mass g z)) =
    -(scalarTest ev (hψ.toLp _) (tracefreeDerivativeChart g p χ hs (tracefreeH1Derivative g z)) +
      scalarTest ev (hψ.toLp _) (tracefreeMassChartCorrection g p χ hs (tracefreeH1Mass g z))) at h
  rw [scalarTest_toLp, scalarTest_toLp, scalarTest_toLp] at h
  rw [h]
  congr 1
  simp only [add_apply, map_add, add_mul]
  exact (integral_add
    (scalar_pair_toLp_integrable ev ψ hψ (tracefreeDerivativeChart g p χ hs (tracefreeH1Derivative g z)))
    (scalar_pair_toLp_integrable ev ψ hψ (tracefreeMassChartCorrection g p χ hs (tracefreeH1Mass g z)))).symm

/-- Genuine local weak LC derivative identity for the native tracefree H1 completion. -/
theorem tracefreeH1Chart_weakDerivative (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (z : TracefreeH1 g) (v a b : Plane)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    (∫ x, inner ℝ (tracefreeMassChart g p χ hs (tracefreeH1Mass g z) x a) b *
      fderiv ℝ (ψ : Plane → ℝ) x v) =
    -(∫ x, inner ℝ ((tracefreeDerivativeChart g p χ hs (tracefreeH1Derivative g z) x +
      tracefreeMassChartCorrection g p χ hs (tracefreeH1Mass g z) x) v a) b * ψ x) := by
  simpa only [homScalarEval_apply] using
    tracefreeH1Chart_weakDerivative_functional g p χ hs z (homScalarEval a b) v ψ

private theorem isClosed_ae_zero_off {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set Plane) (hK : MeasurableSet K) :
    IsClosed {f : Lp F 2 (volume : Measure Plane) | ∀ᵐ x ∂volume, x ∉ K → f x = 0} := by
  let ν := (volume : Measure Plane).restrict Kᶜ
  have hμ : ν ≤ (1 : ENNReal) • (volume : Measure Plane) := by
    simpa only [one_smul] using (Measure.restrict_le_self (μ := (volume : Measure Plane)) (s := Kᶜ))
  let T : Lp F 2 (volume : Measure Plane) →L[ℝ] Lp F 2 ν :=
    Lp.LpToLpOfMeasureLeSMul (by norm_num : (1 : ENNReal) ≠ ⊤) hμ
  have heq : {f : Lp F 2 (volume : Measure Plane) | ∀ᵐ x ∂volume, x ∉ K → f x = 0} =
      {f | T f = 0} := by
    ext f
    have hcoe := Lp.coeFn_LpToLpOfMeasureLeSMul (by norm_num : (1 : ENNReal) ≠ ⊤) hμ f
    change (∀ᵐ x ∂volume, x ∉ K → f x = 0) ↔ T f = 0
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have hm : (T f =ᵐ[ν] (0 : Plane → F)) ↔ f =ᵐ[ν] 0 := by
      exact eventually_congr (hcoe.mono fun x hx ↦ by rw [hx])
    rw [hm]
    exact (ae_restrict_iff' hK.compl).symm
  rw [heq]
  exact isClosed_eq T.continuous continuous_const

private theorem component_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SmoothMetric M) (part : TracefreePairingPart)
    (L : TracefreeCompletion g part →L[ℝ] Lp F 2 (volume : Measure Plane))
    (K : Set Plane) (hK : MeasurableSet K)
    (hL : ∀ U : TracefreeSmooth g, ∀ᵐ x ∂volume, x ∉ K → L (tracefreeSmoothToCompletion g part U) x = 0)
    (z : TracefreeCompletion g part) : ∀ᵐ x ∂volume, x ∉ K → L z x = 0 := by
  have hclosed : IsClosed {z : TracefreeCompletion g part | ∀ᵐ x ∂volume, x ∉ K → L z x = 0} :=
    (isClosed_ae_zero_off K hK).preimage L.continuous
  exact (tracefreeSmoothToCompletion_denseRange g part).induction_on z hclosed hL

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private theorem chartCutoff_image_compact (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    IsCompact ((extChartAt model p) '' tsupport (χ : M → ℝ)) :=
  (HasCompactSupport.of_compactSpace χ).image_of_continuousOn
    ((continuousOn_extChartAt (I := model) p).mono hs)

/-- The completed mass localization has the same fixed compact support as its raw cutoff. -/
theorem tracefreeMassChart_ae_eq_zero_off (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (z : TracefreeCompletion g .mass) :
    ∀ᵐ x ∂volume, x ∉ (extChartAt model p) '' tsupport (χ : M → ℝ) →
      tracefreeMassChart g p χ hs z x = 0 := by
  apply component_support g .mass (tracefreeMassChart g p χ hs) _
    (chartCutoff_image_compact p χ hs).measurableSet _ z
  intro U
  filter_upwards [tracefreeMassChart_smooth g p χ hs U] with x hx
  intro hnot
  rw [hx]
  by_contra hn
  exact hnot (tracefreeMassChartRaw_tsupport_subset g p χ hs U (subset_tsupport _ hn))

/-- The completed LC derivative localization has the same fixed compact support. -/
theorem tracefreeDerivativeChart_ae_eq_zero_off (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (z : TracefreeCompletion g .derivative) :
    ∀ᵐ x ∂volume, x ∉ (extChartAt model p) '' tsupport (χ : M → ℝ) →
      tracefreeDerivativeChart g p χ hs z x = 0 := by
  apply component_support g .derivative (tracefreeDerivativeChart g p χ hs) _
    (chartCutoff_image_compact p χ hs).measurableSet _ z
  intro U
  filter_upwards [tracefreeDerivativeChart_smooth g p χ hs U] with x hx
  intro hnot
  rw [hx]
  by_contra hn
  exact hnot (tracefreeDerivativeChartRaw_tsupport_subset g p χ hs U (subset_tsupport _ hn))

/-- The completed correction localization has the same fixed compact support. -/
theorem tracefreeMassChartCorrection_ae_eq_zero_off (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (z : TracefreeCompletion g .mass) :
    ∀ᵐ x ∂volume, x ∉ (extChartAt model p) '' tsupport (χ : M → ℝ) →
      tracefreeMassChartCorrection g p χ hs z x = 0 := by
  apply component_support g .mass (tracefreeMassChartCorrection g p χ hs) _
    (chartCutoff_image_compact p χ hs).measurableSet _ z
  intro U
  filter_upwards [tracefreeMassChartCorrection_smooth g p χ hs U] with x hx
  intro hnot
  rw [hx]
  by_contra hn
  exact hnot (tracefreeMassChartCorrectionRaw_tsupport_subset g p χ hs U (subset_tsupport _ hn))

end CriticalPoint
