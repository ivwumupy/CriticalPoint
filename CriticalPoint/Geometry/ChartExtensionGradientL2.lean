module

public import CriticalPoint.Geometry.ChartScalarExtension
public import CriticalPoint.Analysis.ChartLocalizationLp
import CriticalPoint.Geometry.ChartScalarGradientBound
import CriticalPoint.Geometry.Energy
import CriticalPoint.Geometry.Gradient
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic

/-!
# Gradient L2 bounds for compact chart extensions

A compact region in a genuine surface chart has one uniform constant converting
planar derivative L2 bounds into actual metric-gradient L2 bounds for smooth
scalar extensions supported in that region. The metric lower bound controls the
forward tangent trivialization, and the coordinate volume comparison transports
the gradient norm. This is the scale-independent estimate used for shrinking
cutoffs in the finite-singularity Stokes argument.
-/

@[expose] public section
open Bundle MeasureTheory Set Function Filter
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem reverse_gradient_bound (g : SmoothMetric M) (p : M) (K : Set Plane)
    (hK : IsCompact K) (hU : K ⊆ (extChartAt model p).target) :
    let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ B : ℝ, 0 < B ∧ ∀ (f : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
      ∀ z ∈ K, ‖gradient f ((extChartAt model p).symm z)‖ ≤
        B * ‖fderiv ℝ (chartScalarLocalization p f) z‖ := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨c, C, hc, _, hbound⟩ := exists_metricChart_uniformBounds g p K hK hU
  have hcroot : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  refine ⟨(Real.sqrt c)⁻¹, inv_pos.mpr hcroot, ?_⟩
  intro f hf z hz
  let q := (extChartAt model p).symm z
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let W := gradient f q
  let v : Plane := τ.continuousLinearMapAt ℝ q W
  have hq : q ∈ τ.baseSet := by
    simpa only [q, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target (hU hz)
  have hv : τ.symmL ℝ q v = W := τ.symmL_continuousLinearMapAt hq W
  have hquad : c * ‖v‖ ^ 2 ≤ ‖W‖ ^ 2 := by
    have h := ((hbound z hz).2.2 v).1
    change c * ‖v‖ ^ 2 ≤ inner ℝ (τ.symmL ℝ q v) (τ.symmL ℝ q v) at h
    simpa only [hv, real_inner_self_eq_norm_sq] using h
  have hcoord : Real.sqrt c * ‖v‖ ≤ ‖W‖ := by
    apply (sq_le_sq₀ (mul_nonneg hcroot.le (norm_nonneg _)) (norm_nonneg _)).mp
    simpa only [mul_pow, Real.sq_sqrt hc.le] using hquad
  have hd := (hasFDerivAt_chartScalarLocalization p f (hU hz)
    (hf.mdifferentiableAt (by simp))).fderiv
  have hpair : fderiv ℝ (chartScalarLocalization p f) z v = ‖W‖ ^ 2 := by
    rw [hd]
    change mvfderiv model f q (τ.symmL ℝ q v) = _
    rw [hv]
    have h : inner ℝ W W = mvfderiv model f q W := InnerProductSpace.toDual_symm_apply
    rw [← h, real_inner_self_eq_norm_sq]
  have hop := (fderiv ℝ (chartScalarLocalization p f) z).le_opNorm v
  rw [hpair, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hop
  change ‖W‖ ≤ (Real.sqrt c)⁻¹ * ‖fderiv ℝ (chartScalarLocalization p f) z‖
  by_cases hw : ‖W‖ = 0
  · rw [hw]
    positivity
  · have hwpos : 0 < ‖W‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    have hmul := mul_le_mul_of_nonneg_left hop hcroot.le
    have hcoord' := mul_le_mul_of_nonneg_left hcoord
      (norm_nonneg (fderiv ℝ (chartScalarLocalization p f) z))
    have hcancel : Real.sqrt c * ‖W‖ ≤ ‖fderiv ℝ (chartScalarLocalization p f) z‖ := by
      nlinarith
    exact (le_inv_mul_iff₀ hcroot).mpr hcancel

omit [IsManifold model ∞ M] in
private theorem localization_extension_germ (p : M) (φ : Plane → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p (chartScalarExtension p φ) =ᶠ[𝓝 z] φ := by
  filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
  have hon : chartScalarLocalization p (chartScalarExtension p φ) w =
      chartScalarExtension p φ ((extChartAt model p).symm w) := by
    dsimp only [chartScalarLocalization]
    exact Subtype.val_injective.extend_apply _ _ ⟨w, hw⟩
  rw [hon]
  change (extChartAt model p).source.indicator (φ ∘ extChartAt model p)
    ((extChartAt model p).symm w) = φ w
  rw [indicator_of_mem ((extChartAt model p).map_target hw)]
  simp only [Function.comp_apply, (extChartAt model p).right_inv hw]

variable [T2Space M]

omit [IsManifold model ∞ M] in
private theorem extension_image_support (p : M) (φ : Plane → ℝ) (K : Set Plane)
    (hK : IsCompact K) (hU : K ⊆ (extChartAt model p).target)
    (hs : tsupport φ ⊆ K) :
    (extChartAt model p) '' tsupport (chartScalarExtension p φ) ⊆ K := by
  let e := extChartAt model p
  have hpre : IsCompact (e.symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hU)
  have hsupp : tsupport (chartScalarExtension p φ) ⊆ e.symm '' K := by
    apply closure_minimal _ hpre.isClosed
    intro x hx
    have hxs : x ∈ e.source := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    have hφ : φ (e x) ≠ 0 := by
      change e.source.indicator (φ ∘ e) x ≠ 0 at hx
      simpa only [indicator_of_mem hxs, comp_apply] using hx
    exact ⟨e x, hs (subset_tsupport φ hφ), e.left_inv hxs⟩
  rintro z ⟨x, hx, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hsupp hx
  rwa [e.right_inv (hU hw)]

section Gradient
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

omit [T2Space M] in
private theorem gradient_norm_continuous (f : M → ℝ)
    (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f) : Continuous (fun x ↦ ‖gradient f x‖) := by
  have h := gradient_contMDiff f hf
  have hs := (h.inner_bundle h).continuous.sqrt
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using hs

omit [T2Space M] [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem gradient_norm_tsupport (u : M → ℝ) :
    tsupport (fun x ↦ ‖gradient u x‖) ⊆ tsupport u := by
  apply closure_minimal ?_ (isClosed_tsupport u)
  intro x hx
  by_contra hn
  have heq : u =ᶠ[𝓝 x] (fun _ : M ↦ (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hn
  have hd : mfderiv model 𝓘(ℝ, ℝ) u x = 0 := by
    have h := heq.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
    rw [mfderiv_const] at h
    simpa using h
  have hdv : mvfderiv model u x = 0 := by
    simp only [mvfderiv, hd, ContinuousLinearMap.comp_zero]
  apply hx
  change ‖(InnerProductSpace.toDual ℝ (TangentSpace model x)).symm
    (mvfderiv model u x)‖ = 0
  rw [(InnerProductSpace.toDual ℝ (TangentSpace model x)).symm.norm_map, hdv, norm_zero]
end Gradient

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- One finite constant transfers every planar derivative L2 bound in the fixed
compact chart region to the actual surface gradient of its scalar extension. -/
theorem exists_chartScalarExtension_gradient_l2_bound (g : SmoothMetric M) (p : M)
    (K : Set Plane) (hK : IsCompact K) (hU : K ⊆ (extChartAt model p).target) :
    let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ D : ℝ≥0∞, D ≠ (∞ : ℝ≥0∞) ∧ ∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → tsupport φ ⊆ K →
      eLpNorm (fun x ↦ ‖gradient (chartScalarExtension p φ) x‖) 2 (riemannianVolume g) ≤
        D * eLpNorm (fderiv ℝ φ) 2 volume := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨B, hB, hgrad⟩ := reverse_gradient_bound g p K hK hU
  obtain ⟨L, hL, hcompare⟩ := eLpNorm_chartScalarLocalization_compare g p K hK hU
    2 (by norm_num) (by norm_num)
  refine ⟨ENNReal.ofReal L * ENNReal.ofReal B, by finiteness, ?_⟩
  intro φ hφ hs
  let f := chartScalarExtension p φ
  have hcompact : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport φ) hs
  obtain ⟨hf, _, hfs⟩ := contMDiff_hasCompactSupport_chartScalarExtension p φ hφ hcompact (hs.trans hU)
  have hgn := gradient_norm_continuous f hf
  have hgs := gradient_norm_tsupport f
  have hgi : (extChartAt model p) '' tsupport (fun x ↦ ‖gradient f x‖) ⊆ K :=
    (Set.image_mono hgs).trans (extension_image_support p φ K hK hU hs)
  have hcomp := (hcompare _ hgn (hgs.trans hfs) hgi).1
  have hlocal : eLpNorm (chartScalarLocalization p (fun x ↦ ‖gradient f x‖)) 2 volume ≤
      ENNReal.ofReal B * eLpNorm (fderiv ℝ φ) 2 volume := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ?_
    · filter_upwards [] with z
      by_cases hz : z ∈ (extChartAt model p).target
      · have hon : chartScalarLocalization p (fun x ↦ ‖gradient f x‖) z =
            ‖gradient f ((extChartAt model p).symm z)‖ := by
          dsimp only [chartScalarLocalization]
          exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩
        rw [hon, norm_norm]
        by_cases hzK : z ∈ K
        · have h := hgrad f hf z hzK
          rwa [(localization_extension_germ p φ hz).fderiv_eq] at h
        · have hzero : gradient f ((extChartAt model p).symm z) = 0 := by
            apply (gradient_eq_zero_iff _ _).mpr
            have hn : (extChartAt model p).symm z ∉ tsupport f := by
              intro hh
              exact hzK (by simpa only [(extChartAt model p).right_inv hz] using
                extension_image_support p φ K hK hU hs ⟨_, hh, rfl⟩)
            have heq : f =ᶠ[𝓝 ((extChartAt model p).symm z)] (fun _ : M ↦ (0 : ℝ)) :=
              notMem_tsupport_iff_eventuallyEq.mp hn
            have hd := heq.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
            rw [mfderiv_const] at hd
            simpa only [ContinuousLinearMap.comp_zero] using hd
          rw [hzero, norm_zero]
          positivity
      · have hoff : chartScalarLocalization p (fun x ↦ ‖gradient f x‖) z = 0 := by
          dsimp only [chartScalarLocalization]
          refine Function.extend_apply' _ _ _ ?_
          rintro ⟨y, hy⟩
          exact hz (hy ▸ y.property)
        rw [hoff, norm_zero]
        positivity
    · let U : Set Plane := (extChartAt model p).target
      have hUmeas : MeasurableSet U := (isOpen_extChartAt_target (I := model) p).measurableSet
      have hi : Measurable (fun z : U ↦ (extChartAt model p).symm z) :=
        (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable
      exact ((MeasurableEmbedding.subtype_coe hUmeas).measurable_extend
        (hgn.measurable.comp hi) measurable_const).aestronglyMeasurable
  exact hcomp.trans (by simpa only [mul_assoc] using mul_le_mul_right hlocal (ENNReal.ofReal L))

end CriticalPoint
