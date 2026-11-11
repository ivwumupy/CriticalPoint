module

public import CriticalPoint.Spectral.H1Bounds
public import CriticalPoint.Analysis.ChartLocalizationLp
public import CriticalPoint.Geometry.ChartScalarGradientBound
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Sequences

/-!
# Actual H1 chart localization and weak gradients

For an arbitrary smooth metric on a compact Hausdorff smooth Borel surface,
localize the actual L2 representative of an element of the native Dirichlet H1
completion by a smooth cutoff supported in a genuine chart source. The resulting
zero-extended coordinate scalar is in Euclidean L2 and has an actual L2 weak
gradient against every genuine smooth compact test. No weak derivative, chart
isometry, isothermal atlas, or elliptic regularity hypothesis is supplied.

The cutoff scalar and its Euclidean differential define linear maps on the
original smooth Dirichlet space. The actual metric chart density and gradient
bounds, the cutoff product rule, and the original mass-plus-gradient H1 norm
bound these maps uniformly. Native completion extension supplies continuous H1
maps, and continuity of the genuine L2 test pairings preserves integration by
parts. To identify the extended scalar with the localized original L2
representative, choose a dense smooth sequence, extract almost-everywhere
convergent subsequences in both L2 spaces, and transfer the original metric
almost-everywhere limit through the positive actual chart density.

Source role: standard local Sobolev infrastructure for the smooth spectral
realization underlying Gu–Yau, `critical-points.pdf`, pp. 1–2, Theorem 1.2.
This module provides weak first derivatives; local elliptic gain and smoothness
remain separate theorems.
-/

public section

open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

omit [IsManifold model ∞ M] in
private theorem loc_on_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p f z = f ((extChartAt model p).symm z) := by
  dsimp only [chartScalarLocalization]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

omit [IsManifold model ∞ M] in
private theorem loc_off_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∉ (extChartAt model p).target) : chartScalarLocalization p f z = 0 := by
  dsimp only [chartScalarLocalization]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y, hy⟩
  exact hz (hy ▸ y.property)

omit [IsManifold model ∞ M] in
private theorem loc_add (p : M) (f h : M → ℝ) :
    chartScalarLocalization p (f + h) = chartScalarLocalization p f + chartScalarLocalization p h := by
  funext z
  by_cases hz : z ∈ (extChartAt model p).target
  · simp only [loc_on_target p _ hz, Pi.add_apply]
  · simp only [loc_off_target p _ hz, Pi.add_apply, zero_add]

omit [IsManifold model ∞ M] in
private theorem loc_smul (p : M) (r : ℝ) (f : M → ℝ) :
    chartScalarLocalization p (r • f) = r • chartScalarLocalization p f := by
  funext z
  by_cases hz : z ∈ (extChartAt model p).target
  · simp only [loc_on_target p _ hz, Pi.smul_apply]
  · simp only [loc_off_target p _ hz, Pi.smul_apply, smul_zero]

private def cutoffLoc (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (u : C^∞⟮model, M; ℝ⟯) : Plane → ℝ :=
  chartScalarLocalization p (fun x ↦ χ x * u x)

private theorem cutoffLoc_smooth (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hsource : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    [CompactSpace M] (u : C^∞⟮model, M; ℝ⟯) :
    ContDiff ℝ ∞ (cutoffLoc p χ u) ∧ HasCompactSupport (cutoffLoc p χ u) := by
  exact (contDiff_hasCompactSupport_chartScalarLocalization p _
    (χ.contMDiff.mul u.contMDiff) (HasCompactSupport.of_compactSpace _)
    (tsupport_mul_subset_left.trans hsource)).imp_right And.left

omit [IsManifold model ∞ M] in
private theorem cutoffLoc_add (p : M) (χ u v : C^∞⟮model, M; ℝ⟯) :
    cutoffLoc p χ (u + v) = cutoffLoc p χ u + cutoffLoc p χ v := by
  change chartScalarLocalization p (fun x ↦ χ x * (u x + v x)) = _
  simp_rw [mul_add]
  exact loc_add p _ _

omit [IsManifold model ∞ M] in
private theorem cutoffLoc_smul (p : M) (χ u : C^∞⟮model, M; ℝ⟯) (r : ℝ) :
    cutoffLoc p χ (r • u) = r • cutoffLoc p χ u := by
  change chartScalarLocalization p (fun x ↦ χ x * (r * u x)) = _
  have hfun : (fun x ↦ χ x * (r * u x)) = r • (fun x ↦ χ x * u x) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  exact loc_smul p r _

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem cutoffLoc_memLp (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hsource : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (u : C^∞⟮model, M; ℝ⟯) : MemLp (cutoffLoc p χ u) 2 :=
  (cutoffLoc_smooth p χ hsource u).1.continuous.memLp_of_hasCompactSupport
    (cutoffLoc_smooth p χ hsource u).2

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem cutoffLoc_deriv_memLp (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hsource : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (u : C^∞⟮model, M; ℝ⟯) : MemLp (fderiv ℝ (cutoffLoc p χ u)) 2 := by
  obtain ⟨hu, hc⟩ := cutoffLoc_smooth p χ hsource u
  exact (hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)

private def cutoffLocL2Linear (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hsource : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    DirichletSmooth g →ₗ[ℝ] Lp ℝ 2 (volume : Measure Plane) where
  toFun u := (cutoffLoc_memLp p χ hsource (dirichletSmoothEquiv g u)).toLp _
  map_add' u v := by
    simp only [map_add, cutoffLoc_add]
    exact MemLp.toLp_add _ _
  map_smul' r u := by
    simp only [map_smul, cutoffLoc_smul]
    exact MemLp.toLp_const_smul _ _

private def cutoffLocDerivL2Linear (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hsource : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    DirichletSmooth g →ₗ[ℝ] Lp (Plane →L[ℝ] ℝ) 2 (volume : Measure Plane) where
  toFun u := (cutoffLoc_deriv_memLp p χ hsource (dirichletSmoothEquiv g u)).toLp _
  map_add' u v := by
    have hu := (cutoffLoc_smooth p χ hsource (dirichletSmoothEquiv g u)).1.differentiable (by simp)
    have hv := (cutoffLoc_smooth p χ hsource (dirichletSmoothEquiv g v)).1.differentiable (by simp)
    simp only [map_add, cutoffLoc_add]
    have hD : fderiv ℝ (cutoffLoc p χ (dirichletSmoothEquiv g u) +
        cutoffLoc p χ (dirichletSmoothEquiv g v)) =
        fderiv ℝ (cutoffLoc p χ (dirichletSmoothEquiv g u)) +
        fderiv ℝ (cutoffLoc p χ (dirichletSmoothEquiv g v)) := by
      funext x
      exact fderiv_add (hu x) (hv x)
    simp only [hD]
    exact MemLp.toLp_add _ _
  map_smul' r u := by
    have hu := (cutoffLoc_smooth p χ hsource (dirichletSmoothEquiv g u)).1.differentiable (by simp)
    simp only [map_smul, cutoffLoc_smul]
    have hD : fderiv ℝ (r • cutoffLoc p χ (dirichletSmoothEquiv g u)) =
        r • fderiv ℝ (cutoffLoc p χ (dirichletSmoothEquiv g u)) := by
      funext x
      exact fderiv_const_smul (hu x) r
    simp only [hD]
    exact MemLp.toLp_const_smul _ _

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem gradient_norm_continuous (g : SmoothMetric M) (u : C^∞⟮model, M; ℝ⟯) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    Continuous (fun x ↦ ‖gradient u x‖) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have h := gradient_contMDiff u u.contMDiff
  have hs := (h.inner_bundle h).continuous.sqrt
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using hs

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem gradient_norm_tsupport (g : SmoothMetric M) (u : M → ℝ) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    tsupport (fun x ↦ ‖gradient u x‖) ⊆ tsupport u := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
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

omit [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem loc_tsupport_subset_image (p : M) (f : M → ℝ)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (extChartAt model p).source) :
    tsupport (chartScalarLocalization p f) ⊆ (extChartAt model p) '' tsupport f := by
  have hK : IsCompact ((extChartAt model p) '' tsupport f) :=
    hc.image_of_continuousOn ((continuousOn_extChartAt (I := model) p).mono hs)
  apply closure_minimal ?_ hK.isClosed
  intro z hz
  have hzt : z ∈ (extChartAt model p).target := by
    by_contra hn
    exact hz (loc_off_target p f hn)
  refine ⟨(extChartAt model p).symm z, ?_, (extChartAt model p).right_inv hzt⟩
  apply subset_tsupport f
  change f ((extChartAt model p).symm z) ≠ 0
  rw [← loc_on_target p f hzt]
  exact hz

private theorem cutoffLoc_gradient_bound (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ B : ℝ, 0 < B ∧ ∀ u : C^∞⟮model, M; ℝ⟯,
      eLpNorm (fderiv ℝ (cutoffLoc p χ u)) 2 volume ≤
        ENNReal.ofReal B * eLpNorm (fun x ↦ ‖gradient (fun y ↦ χ y * u y) x‖) 2
          (riemannianVolume g) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let K : Set Plane := (extChartAt model p) '' tsupport (χ : M → ℝ)
  have hK : IsCompact K := (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)).image_of_continuousOn
    ((continuousOn_extChartAt (I := model) p).mono hs)
  have hKt : K ⊆ (extChartAt model p).target := by
    rintro z ⟨x, hx, rfl⟩
    exact (extChartAt model p).map_source (hs hx)
  obtain ⟨A, hA, hmetric⟩ := exists_chartScalarLocalization_gradient_bound g p K hK hKt
  obtain ⟨C, hC, hvolume⟩ := eLpNorm_chartScalarLocalization_compare g p K hK hKt 2 (by norm_num) (by norm_num)
  refine ⟨A * C, mul_pos hA hC, ?_⟩
  intro u
  let f : C^∞⟮model, M; ℝ⟯ := χ * u
  have hfs : tsupport (f : M → ℝ) ⊆ tsupport (χ : M → ℝ) := tsupport_mul_subset_left
  have hfsource := hfs.trans hs
  have hgs : tsupport (fun x ↦ ‖gradient f x‖) ⊆ tsupport (χ : M → ℝ) :=
    (gradient_norm_tsupport g f).trans hfs
  have hD : eLpNorm (fderiv ℝ (cutoffLoc p χ u)) 2 volume ≤ ENNReal.ofReal A *
      eLpNorm (chartScalarLocalization p (fun x ↦ ‖gradient f x‖)) 2 volume := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((cutoffLoc_smooth p χ hs u).1.continuous_fderiv (by simp)).aestronglyMeasurable
    filter_upwards with z
    by_cases hz : z ∈ K
    · rw [loc_on_target p _ (hKt hz), norm_norm]
      exact hmetric f f.contMDiff z hz
    · change ‖fderiv ℝ (chartScalarLocalization p f) z‖ ≤ _
      rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz
        ((loc_tsupport_subset_image p f (HasCompactSupport.of_compactSpace _) hfsource).trans
          (image_mono hfs) h)), norm_zero]
      positivity
  have hV := (hvolume (fun x ↦ ‖gradient f x‖) (gradient_norm_continuous g f)
    (hgs.trans hs) (image_mono hgs)).2
  calc
    _ ≤ ENNReal.ofReal A * eLpNorm (chartScalarLocalization p (fun x ↦ ‖gradient f x‖)) 2 volume := hD
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal C * eLpNorm (fun x ↦ ‖gradient f x‖) 2 (riemannianVolume g)) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul hA.le, mul_assoc]; rfl

private theorem cutoff_metric_gradient_bound (g : SmoothMetric M)
    (χ : C^∞⟮model, M; ℝ⟯) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ D : ℝ, 0 < D ∧ ∀ u : C^∞⟮model, M; ℝ⟯,
      eLpNorm (fun x ↦ ‖gradient (fun y ↦ χ y * u y) x‖) 2 (riemannianVolume g) ≤
        ENNReal.ofReal D * (eLpNorm u 2 (riemannianVolume g) +
          eLpNorm (fun x ↦ ‖gradient u x‖) 2 (riemannianVolume g)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := (isCompact_range χ.contMDiff.continuous.norm).bddAbove
  obtain ⟨B, hB⟩ := (isCompact_range (gradient_norm_continuous g χ)).bddAbove
  let D : ℝ := max 1 (max A B)
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAD : A ≤ D := (le_max_left A B).trans (le_max_right _ _)
  have hBD : B ≤ D := (le_max_right A B).trans (le_max_right _ _)
  refine ⟨D, hD, ?_⟩
  intro u
  have hprod (x : M) : gradient (fun y ↦ χ y * u y) x =
      χ x • gradient u x + u x • gradient χ x := by
    apply ext_inner_right ℝ
    intro v
    have hp : inner ℝ (gradient (fun y ↦ χ y * u y) x) v =
        mvfderiv model (fun y ↦ χ y * u y) x v := InnerProductSpace.toDual_symm_apply
    have hc : inner ℝ (gradient χ x) v = mvfderiv model χ x v :=
      InnerProductSpace.toDual_symm_apply
    have hu : inner ℝ (gradient u x) v = mvfderiv model u x v :=
      InnerProductSpace.toDual_symm_apply
    rw [hp, mvfderiv_fun_mul (χ.contMDiff.mdifferentiableAt (by simp))
      (u.contMDiff.mdifferentiableAt (by simp))]
    simp only [add_apply, smul_apply, smul_eq_mul,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, hc, hu]
  have hpoint (x : M) : ‖gradient (fun y ↦ χ y * u y) x‖ ≤
      D * (‖u x‖ + ‖gradient u x‖) := by
    rw [hprod]
    calc
      ‖χ x • gradient u x + u x • gradient χ x‖ ≤
          ‖χ x‖ * ‖gradient u x‖ + ‖u x‖ * ‖gradient χ x‖ := by
        simpa only [norm_smul] using norm_add_le (χ x • gradient u x) (u x • gradient χ x)
      _ ≤ D * ‖gradient u x‖ + ‖u x‖ * D := by
        gcongr
        · exact (hA (mem_range_self x)).trans hAD
        · exact (hB (mem_range_self x)).trans hBD
      _ = D * (‖u x‖ + ‖gradient u x‖) := by ring
  have hfirst := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (μ := riemannianVolume g) (g := fun x ↦ ‖u x‖ + ‖gradient u x‖) (c := D)
    ((show Continuous (fun x ↦ ‖gradient (fun y ↦ χ y * u y) x‖) by
      convert gradient_norm_continuous g (χ * u) using 1).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      simpa only [norm_norm, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        using hpoint x) 2
  have hsum : eLpNorm (fun x ↦ ‖u x‖ + ‖gradient u x‖) 2 (riemannianVolume g) ≤
      eLpNorm u 2 (riemannianVolume g) +
        eLpNorm (fun x ↦ ‖gradient u x‖) 2 (riemannianVolume g) := by
    calc
      _ ≤ eLpNorm (fun x ↦ ‖u x‖) 2 (riemannianVolume g) +
          eLpNorm (fun x ↦ ‖gradient u x‖) 2 (riemannianVolume g) :=
        eLpNorm_add_le (by norm_num)
      _ = _ := by rw [eLpNorm_norm u u.contMDiff.continuous.aestronglyMeasurable]
  exact hfirst.trans (by gcongr)

private theorem cutoffLoc_eLpNorm_bound (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : C^∞⟮model, M; ℝ⟯,
      eLpNorm (cutoffLoc p χ u) 2 volume ≤
        ENNReal.ofReal B * ENNReal.ofReal ‖smoothToH1 g u‖ ∧
      eLpNorm (fderiv ℝ (cutoffLoc p χ u)) 2 volume ≤
        ENNReal.ofReal B * ENNReal.ofReal ‖smoothToH1 g u‖ := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let K : Set Plane := (extChartAt model p) '' tsupport (χ : M → ℝ)
  have hK : IsCompact K := (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)).image_of_continuousOn
    ((continuousOn_extChartAt (I := model) p).mono hs)
  have hKt : K ⊆ (extChartAt model p).target := by
    rintro z ⟨x, hx, rfl⟩
    exact (extChartAt model p).map_source (hs hx)
  obtain ⟨A, hA, hvolume⟩ := eLpNorm_chartScalarLocalization_compare g p K hK hKt 2 (by norm_num) (by norm_num)
  obtain ⟨C, hC, hCbound⟩ := cutoffLoc_gradient_bound g p χ hs
  obtain ⟨D, hD, hDcutoff⟩ := cutoff_metric_gradient_bound g χ
  obtain ⟨L, hL⟩ := (isCompact_range χ.contMDiff.continuous.norm).bddAbove
  let Q : ℝ := max 1 L
  have hQ : 0 < Q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let B : ℝ := max (A * Q) (2 * C * D)
  have hB : 0 < B := (mul_pos hA hQ).trans_le (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro u
  have hu := smooth_dirichlet_eLpNorm_two g u
  have hcut : eLpNorm (fun x ↦ χ x * u x) 2 (riemannianVolume g) ≤
      ENNReal.ofReal Q * eLpNorm u 2 (riemannianVolume g) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (χ.contMDiff.mul u.contMDiff).continuous.aestronglyMeasurable
    filter_upwards with x
    simp only [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hL (mem_range_self x)).trans (le_max_right _ _)) (norm_nonneg _)
  have hv : eLpNorm (cutoffLoc p χ u) 2 volume ≤
      ENNReal.ofReal (A * Q) * ENNReal.ofReal ‖smoothToH1 g u‖ := by
    calc
      _ ≤ ENNReal.ofReal A * eLpNorm (fun x ↦ χ x * u x) 2 (riemannianVolume g) :=
        (hvolume _ (χ.contMDiff.mul u.contMDiff).continuous (tsupport_mul_subset_left.trans hs)
          (image_mono tsupport_mul_subset_left)).2
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal Q * ENNReal.ofReal ‖smoothToH1 g u‖) := by gcongr; exact hcut.trans (by gcongr; exact hu.1)
      _ = _ := by rw [ENNReal.ofReal_mul hA.le, mul_assoc]
  have hderiv : eLpNorm (fderiv ℝ (cutoffLoc p χ u)) 2 volume ≤
      ENNReal.ofReal (2 * C * D) * ENNReal.ofReal ‖smoothToH1 g u‖ := by
    calc
      _ ≤ ENNReal.ofReal C * eLpNorm (fun x ↦ ‖gradient (fun y ↦ χ y * u y) x‖) 2 (riemannianVolume g) := hCbound u
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal D *
          (ENNReal.ofReal ‖smoothToH1 g u‖ + ENNReal.ofReal ‖smoothToH1 g u‖)) := by
        gcongr
        exact (hDcutoff u).trans (by gcongr; exact hu.1; exact hu.2)
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
        ring
  exact ⟨hv.trans (by gcongr; exact le_max_left _ _),
    hderiv.trans (by gcongr; exact le_max_right _ _)⟩

private theorem cutoffLocL2_bounded (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : DirichletSmooth g,
      ‖cutoffLocL2Linear g p χ hs u‖ ≤ B * ‖u‖ ∧
      ‖cutoffLocDerivL2Linear g p χ hs u‖ ≤ B * ‖u‖ := by
  obtain ⟨B, hB, hbound⟩ := cutoffLoc_eLpNorm_bound g p χ hs
  refine ⟨B, hB, ?_⟩
  intro u
  have hnorm : ‖smoothToH1 g (dirichletSmoothEquiv g u)‖ = ‖u‖ :=
    UniformSpace.Completion.norm_coe u
  have hn (f : Plane → ℝ) (hf : MemLp f 2) (hb : eLpNorm f 2 ≤ ENNReal.ofReal B * ENNReal.ofReal ‖u‖) :
      ‖hf.toLp f‖ ≤ B * ‖u‖ := by
    rw [Lp.norm_toLp]
    rw [← ENNReal.ofReal_mul hB.le] at hb
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hB.le (norm_nonneg _)))
  have hnD (f : Plane → (Plane →L[ℝ] ℝ)) (hf : MemLp f 2)
      (hb : eLpNorm f 2 ≤ ENNReal.ofReal B * ENNReal.ofReal ‖u‖) :
      ‖hf.toLp f‖ ≤ B * ‖u‖ := by
    rw [Lp.norm_toLp]
    rw [← ENNReal.ofReal_mul hB.le] at hb
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hB.le (norm_nonneg _)))
  have h := hbound (dirichletSmoothEquiv g u)
  rw [hnorm] at h
  exact ⟨hn _ (cutoffLoc_memLp p χ hs _) h.1,
    hnD _ (cutoffLoc_deriv_memLp p χ hs _) h.2⟩

private def cutoffLocL2 (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    DirichletSmooth g →L[ℝ] Lp ℝ 2 (volume : Measure Plane) :=
  (cutoffLocL2Linear g p χ hs).mkContinuous
    (Classical.choose (cutoffLocL2_bounded g p χ hs))
    (fun u ↦ (Classical.choose_spec (cutoffLocL2_bounded g p χ hs)).2 u |>.1)

private def cutoffLocDerivL2 (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    DirichletSmooth g →L[ℝ] Lp (Plane →L[ℝ] ℝ) 2 (volume : Measure Plane) :=
  (cutoffLocDerivL2Linear g p χ hs).mkContinuous
    (Classical.choose (cutoffLocL2_bounded g p χ hs))
    (fun u ↦ (Classical.choose_spec (cutoffLocL2_bounded g p χ hs)).2 u |>.2)

/-- The actual cutoff/chart localization extends to the native H1 completion. -/
def h1ChartScalar (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    H1 g →L[ℝ] Lp ℝ 2 (volume : Measure Plane) :=
  (cutoffLocL2 g p χ hs).fromCompletion

/-- The actual coordinate differential extends to the native H1 completion. -/
def h1ChartDifferential (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    H1 g →L[ℝ] Lp (Plane →L[ℝ] ℝ) 2 (volume : Measure Plane) :=
  (cutoffLocDerivL2 g p χ hs).fromCompletion

/-- The Euclidean weak gradient uses the native real Riesz map. -/
def h1ChartGradient (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    H1 g →L[ℝ] Lp Plane 2 (volume : Measure Plane) :=
  ((InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearMap.compLpL 2 volume).comp
    (h1ChartDifferential g p χ hs)

private theorem h1ChartScalar_smooth (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (u : C^∞⟮model, M; ℝ⟯) :
    h1ChartScalar g p χ hs (smoothToH1 g u) =ᵐ[volume] cutoffLoc p χ u := by
  change (cutoffLocL2 g p χ hs).fromCompletion
    ((UniformSpace.Completion.toComplL : DirichletSmooth g →L[ℝ] H1 g)
      ((dirichletSmoothEquiv g).symm u)) =ᵐ[volume] _
  change (cutoffLocL2 g p χ hs).fromCompletion
    (((dirichletSmoothEquiv g).symm u : DirichletSmooth g) : H1 g) =ᵐ[volume] _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  exact (cutoffLoc_memLp p χ hs u).coeFn_toLp

/-- On a native smooth input, the completed chart gradient is its actual
Euclidean coordinate gradient after multiplication by the original cutoff. -/
theorem h1ChartGradient_smooth (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (u : C^∞⟮model, M; ℝ⟯) :
    h1ChartGradient g p χ hs (smoothToH1 g u) =ᵐ[volume]
      fun x ↦ (InnerProductSpace.toDual ℝ Plane).symm
        (fderiv ℝ (chartScalarLocalization p (fun y ↦ χ y * u y)) x) := by
  have hD : h1ChartDifferential g p χ hs (smoothToH1 g u) =ᵐ[volume]
      fderiv ℝ (cutoffLoc p χ u) := by
    change (cutoffLocDerivL2 g p χ hs).fromCompletion
      ((UniformSpace.Completion.toComplL : DirichletSmooth g →L[ℝ] H1 g)
        ((dirichletSmoothEquiv g).symm u)) =ᵐ[volume] _
    change (cutoffLocDerivL2 g p χ hs).fromCompletion
      (((dirichletSmoothEquiv g).symm u : DirichletSmooth g) : H1 g) =ᵐ[volume] _
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    exact (cutoffLoc_deriv_memLp p χ hs u).coeFn_toLp
  exact ((InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearMap.coeFn_compLpL
    (h1ChartDifferential g p χ hs (smoothToH1 g u))).trans
      (hD.mono fun x hx ↦ congrArg _ hx)

/-- The actual H1 chart maps satisfy genuine compact-test integration by parts. -/
theorem h1ChartGradient_weakGradient (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (z : H1 g) (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    (∫ x, h1ChartScalar g p χ hs z x * fderiv ℝ (ψ : Plane → ℝ) x v) =
      -(∫ x, inner ℝ (h1ChartGradient g p χ hs z x) v * ψ x) := by
  have hd : MemLp (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x v) 2 := by
    have hdtest : (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x v) =
        (TestFunction.lineDerivCLM ℝ v ψ : TestFunction ⊤ ℝ ⊤) := by
      funext x
      symm
      rw [TestFunction.lineDerivCLM_eq_fderivCLM]
      exact congrArg (fun h : Plane → (Plane →L[ℝ] ℝ) ↦ h x v)
        (TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) (k := ⊤) ψ (by simp))
    rw [hdtest]
    exact (TestFunction.lineDerivCLM ℝ v ψ).contDiff.continuous.memLp_of_hasCompactSupport
      (TestFunction.lineDerivCLM ℝ v ψ : TestFunction ⊤ ℝ ⊤).hasCompactSupport
  have hv : MemLp (fun x ↦ ψ x • v) 2 :=
    (ψ.contDiff.continuous.smul continuous_const).memLp_of_hasCompactSupport
      ψ.hasCompactSupport.smul_right
  let dψ : Lp ℝ 2 (volume : Measure Plane) := hd.toLp _
  let vψ : Lp Plane 2 (volume : Measure Plane) := hv.toLp _
  have hscalar (b : Lp ℝ 2 (volume : Measure Plane)) :
      inner ℝ b dψ = ∫ x, b x * fderiv ℝ (ψ : Plane → ℝ) x v := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp] with x hx
    simp only [dψ, hx, Real.inner_apply]
  have hvector (b : Lp Plane 2 (volume : Measure Plane)) :
      inner ℝ b vψ = ∫ x, inner ℝ (b x) v * ψ x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    simp only [vψ, hx, inner_smul_right, mul_comm]
  rw [← hscalar, ← hvector]
  have hclosed : IsClosed {z : H1 g | inner ℝ (h1ChartScalar g p χ hs z) dψ =
      -inner ℝ (h1ChartGradient g p χ hs z) vψ} :=
    isClosed_eq ((h1ChartScalar g p χ hs).continuous.inner continuous_const)
      (((h1ChartGradient g p χ hs).continuous.inner continuous_const).neg)
  refine (smoothToH1_denseRange g).induction_on (p := fun z ↦
    inner ℝ (h1ChartScalar g p χ hs z) dψ = -inner ℝ (h1ChartGradient g p χ hs z) vψ)
    z hclosed ?_
  intro u
  rw [hscalar, hvector]
  have hval : (∫ x, h1ChartScalar g p χ hs (smoothToH1 g u) x *
        fderiv ℝ (ψ : Plane → ℝ) x v) =
      ∫ x, cutoffLoc p χ u x * fderiv ℝ (ψ : Plane → ℝ) x v := by
    apply integral_congr_ae
    filter_upwards [h1ChartScalar_smooth g p χ hs u] with x hx
    rw [hx]
  have hgrad : (∫ x, inner ℝ (h1ChartGradient g p χ hs (smoothToH1 g u) x) v * ψ x) =
      ∫ x, fderiv ℝ (cutoffLoc p χ u) x v * ψ x := by
    apply integral_congr_ae
    filter_upwards [h1ChartGradient_smooth g p χ hs u] with x hx
    rw [hx, InnerProductSpace.toDual_symm_apply]
    rfl
  rw [hval, hgrad]
  obtain ⟨hu, hc⟩ := cutoffLoc_smooth p χ hs u
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((hu.continuous_fderiv (by simp)).clm_apply continuous_const |>.mul ψ.contDiff.continuous).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_left
  · exact (hu.continuous.mul ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      hc.mul_right
  · exact (hu.continuous.mul ψ.contDiff.continuous).integrable_of_hasCompactSupport hc.mul_right
  · intro x _
    exact hu.differentiable (by simp) x
  · intro x _
    exact ψ.contDiff.differentiable (by simp) x

private theorem ae_inverse_chart_of_ae (g : SmoothMetric M) (p : M) (P : M → Prop)
    (hP : ∀ᵐ x ∂riemannianVolume g, P x) :
    ∀ᵐ z ∂(volume : Measure Plane).restrict (extChartAt model p).target,
      P ((extChartAt model p).symm z) := by
  let U : Set Plane := (extChartAt model p).target
  let ρ : Plane → ENNReal := fun z ↦ ENNReal.ofReal (metricDensity g p z)
  let ν : Measure Plane := ((volume : Measure Plane).restrict U).withDensity ρ
  have hU : MeasurableSet U := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hi : Measurable (fun z : U ↦ (extChartAt model p).symm z) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable
  have hvol : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hPc : ∀ᵐ x ∂metricChartVolume g p, P x := by
    rw [← hvol]
    exact ae_restrict_of_ae hP
  have hPi : ∀ᵐ z : U ∂ν.comap (Subtype.val : U → Plane), P ((extChartAt model p).symm z) :=
    ae_of_ae_map hi.aemeasurable hPc
  have hPν : ∀ᵐ z ∂ν, P ((extChartAt model p).symm z) := by
    have hv : ∀ᵐ z ∂ν.restrict U, P ((extChartAt model p).symm z) :=
      (ae_restrict_iff_subtype hU).2 hPi
    have hrestrict : ν.restrict U = ν := by
      dsimp only [ν]
      rw [restrict_withDensity hU, Measure.restrict_restrict_of_subset (Subset.rfl)]
    rwa [hrestrict] at hv
  have hρ : AEMeasurable ρ ((volume : Measure Plane).restrict U) :=
    aemeasurable_restrict_of_measurable_subtype hU
      (metricDensity_pos_and_contDiffOn g p).2.continuousOn.domRestrict.measurable.ennreal_ofReal
  have hρpos : ∀ᵐ z ∂(volume : Measure Plane).restrict U, ρ z ≠ 0 := by
    filter_upwards [ae_restrict_mem hU] with z hz
    exact ne_of_gt (ENNReal.ofReal_pos.mpr ((metricDensity_pos_and_contDiffOn g p).1 z hz))
  exact (withDensity_absolutelyContinuous' hρ hρpos).ae_le hPν

/-- The completed chart scalar is the actual localized original L2 representative. -/
theorem h1ChartScalar_coeFn (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (z : H1 g) :
    h1ChartScalar g p χ hs z =ᵐ[volume]
      chartScalarLocalization p (fun x ↦ χ x * h1ToL2 g z x) := by
  obtain ⟨w, hwmem, hw⟩ := mem_closure_iff_seq_limit.mp ((smoothToH1_denseRange g) z)
  choose u hu using hwmem
  have hseq : Tendsto (fun n ↦ smoothToH1 g (u n)) atTop (𝓝 z) := by
    simpa only [hu] using hw
  have hJ := (h1ToL2 g).continuous.tendsto z |>.comp hseq
  obtain ⟨φ, hφ, hφae⟩ := (tendstoInMeasure_of_tendsto_Lp hJ).exists_seq_tendsto_ae
  have hS := (h1ChartScalar g p χ hs).continuous.tendsto z |>.comp (hseq.comp hφ.tendsto_atTop)
  obtain ⟨θ, hθ, hθae⟩ := (tendstoInMeasure_of_tendsto_Lp hS).exists_seq_tendsto_ae
  have hmetric : ∀ᵐ x ∂riemannianVolume g,
      Tendsto (fun n ↦ u (φ (θ n)) x) atTop (𝓝 (h1ToL2 g z x)) := by
    have hsmooth : ∀ᵐ x ∂riemannianVolume g,
        ∀ n, h1ToL2 g (smoothToH1 g (u n)) x = u n x :=
      ae_all_iff.2 (fun n ↦ h1ToL2_coeFn g (u n))
    filter_upwards [hφae, hsmooth] with x hx hsx
    simpa only [Function.comp_def, hsx] using hx.comp hθ.tendsto_atTop
  have hlocal := ae_inverse_chart_of_ae g p _ hmetric
  have hscalar : ∀ᵐ x ∂(volume : Measure Plane),
      ∀ n, h1ChartScalar g p χ hs (smoothToH1 g (u n)) x = cutoffLoc p χ (u n) x :=
    ae_all_iff.2 (fun n ↦ h1ChartScalar_smooth g p χ hs (u n))
  have htarget : MeasurableSet (extChartAt model p).target :=
    (isOpen_extChartAt_target (I := model) p).measurableSet
  have hlocal' : ∀ᵐ x ∂(volume : Measure Plane),
      x ∈ (extChartAt model p).target →
        Tendsto (fun n ↦ u (φ (θ n)) ((extChartAt model p).symm x)) atTop
          (𝓝 (h1ToL2 g z ((extChartAt model p).symm x))) :=
    (ae_restrict_iff' htarget).1 hlocal
  filter_upwards [hθae, hscalar, hlocal'] with x hx hsx hloc
  have hxs : Tendsto (fun n ↦ cutoffLoc p χ (u (φ (θ n))) x) atTop
      (𝓝 (h1ChartScalar g p χ hs z x)) := by
    simpa only [Function.comp_apply, hsx] using hx
  by_cases hxt : x ∈ (extChartAt model p).target
  · have hxv := (tendsto_const_nhds (x := χ ((extChartAt model p).symm x))).mul (hloc hxt)
    have hxtseq : (fun n ↦ χ ((extChartAt model p).symm x) *
        u (φ (θ n)) ((extChartAt model p).symm x)) =
        fun n ↦ cutoffLoc p χ (u (φ (θ n))) x := by
      funext n
      exact (loc_on_target p (fun y ↦ χ y * u (φ (θ n)) y) hxt).symm
    rw [hxtseq] at hxv
    rw [loc_on_target p _ hxt]
    exact tendsto_nhds_unique hxs hxv
  · have hxzero : (fun n ↦ cutoffLoc p χ (u (φ (θ n))) x) = fun _ ↦ (0 : ℝ) := by
      funext n
      exact loc_off_target p _ hxt
    rw [loc_off_target p _ hxt]
    exact tendsto_nhds_unique hxs (hxzero ▸ tendsto_const_nhds)

/-- Localizing the actual H1 representative in a true chart produces a genuine
Euclidean L2 scalar with an L2 weak gradient, without any supplied weak derivative. -/
theorem exists_h1_chart_weakGradient (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (z : H1 g) :
    let w : Plane → ℝ := chartScalarLocalization p (fun x ↦ χ x * h1ToL2 g z x)
    MemLp w 2 (volume : Measure Plane) ∧ ∃ G : Lp Plane 2 (volume : Measure Plane),
      ∀ (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
        (∫ x, w x * fderiv ℝ (ψ : Plane → ℝ) x v) =
          -(∫ x, inner ℝ (G x) v * ψ x) := by
  dsimp only
  have hscalar := h1ChartScalar_coeFn g p χ hs z
  refine ⟨(Lp.memLp (h1ChartScalar g p χ hs z)).ae_eq hscalar,
    h1ChartGradient g p χ hs z, ?_⟩
  intro v ψ
  rw [← integral_congr_ae (hscalar.mono fun x hx ↦ congrArg
    (fun a : ℝ ↦ a * fderiv ℝ (ψ : Plane → ℝ) x v) hx)]
  exact h1ChartGradient_weakGradient g p χ hs z v ψ


end CriticalPoint
