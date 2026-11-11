module

public import CriticalPoint.Geometry.ChartScalarExtension
public import CriticalPoint.Geometry.ChartVectorField
public import CriticalPoint.Geometry.RiemannianVolume
public import CriticalPoint.Analysis.RadialCutoffFlux
import CriticalPoint.Geometry.ChartScalarLocalizationDerivative
import CriticalPoint.Geometry.Gradient
import CriticalPoint.Geometry.MetricChartVolumeBochner
import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Linarith

/-!
# Actual chart radial-cutoff pairing

Let X be an actual tangent section smooth outside a finite set S on a compact
Hausdorff smooth Borel surface, with p in S. The literal chart extension of
`η(‖z - chartp(p)‖²/r²)` is a valid shrinking cutoff for an actual native bump
with inner radius 1/4 and outer radius 1. For every sufficiently small positive
r, its metric-gradient pairing with X is integrable for the original metric's
Riemannian volume. Its integral equals the signed radial weighted circular flux
of the actual densitized chart field, translated to the center and transported
through a genuine real linear isometry `J : Plane ≃ₗᵢ[ℝ] ℂ`.

The theorem derives continuity on the true closed annulus and both surface and
radial integrability; it assumes no integrability or regularity of X at S, no
supplied Jacobian or support law, and no alternate measure or metric instance.
A small chart ball avoids the other marked points. Native bump constant germs
and the actual chart extension make the pairing globally smooth despite X's
singular values at S. The genuine scalar-localization derivative and canonical
inverse tangent trivialization identify the metric pairing in coordinates;
that trivialization is not assumed isometric. Actual signed chart-volume
transport, zero derivative outside closed support, translation invariance, and
isometric Haar transport reduce to the signed planar radial-cutoff theorem.
All integrability guards are established before the integral identities.

Source: the local cutoff/excision step in Gu–Yau, `critical-points.pdf`,
Proposition 2.2. Global cutoff-times-field integration, residue limits, weighted
estimates and the final Theorems 1.1/1.2 are separate results.
-/

@[expose] public section

open Bundle Filter Function MeasureTheory Set Metric TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

private def crLocal (η : ContDiffBump (0 : ℝ)) (c : Plane) (r : ℝ) : Plane → ℝ :=
  fun z ↦ η (‖z - c‖ ^ 2 / r ^ 2)

private lemma crLocal_smooth (η : ContDiffBump (0 : ℝ)) (c : Plane) (r : ℝ) :
    ContDiff ℝ ∞ (crLocal η c r) := by
  exact η.contDiff.comp (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const (r ^ 2))

private lemma crLocal_zero (η : ContDiffBump (0 : ℝ)) (hout : η.rOut = 1)
    (c : Plane) {r : ℝ} (hr : 0 < r) {z : Plane} (hz : r ≤ ‖z - c‖) :
    crLocal η c r z = 0 := by
  apply η.zero_of_le_dist
  rw [hout, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact (one_le_div (sq_pos_of_pos hr)).mpr ((sq_le_sq₀ hr.le (norm_nonneg _)).mpr hz)

private lemma crLocal_support (η : ContDiffBump (0 : ℝ)) (hout : η.rOut = 1)
    (c : Plane) {r : ℝ} (hr : 0 < r) :
    tsupport (crLocal η c r) ⊆ closedBall c r := by
  apply closure_minimal _ isClosed_closedBall
  apply Function.support_subset_iff'.mpr
  intro z hz
  exact crLocal_zero η hout c hr (le_of_lt (by
    simpa only [mem_closedBall, dist_eq_norm, not_le] using hz))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private def crChi (η : ContDiffBump (0 : ℝ)) (p : M) (r : ℝ) : M → ℝ :=
  chartScalarExtension p (crLocal η (extChartAt model p p) r)

private lemma crChi_one_germ (η : ContDiffBump (0 : ℝ))
    (hin : η.rIn = (1 : ℝ) / 4) (p : M) (r : ℝ) :
    crChi η p r =ᶠ[𝓝 p] 1 := by
  have hη : (η : ℝ → ℝ) =ᶠ[𝓝 0] 1 :=
    η.eventuallyEq_one_of_mem_ball (by simp [hin])
  have hρsmooth : ContDiff ℝ ∞
      (fun z : Plane ↦ ‖z - extChartAt model p p‖ ^ 2 / r ^ 2) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const (r ^ 2)
  have hρ : Tendsto (fun z : Plane ↦ ‖z - extChartAt model p p‖ ^ 2 / r ^ 2)
      (𝓝 (extChartAt model p p)) (𝓝 (0 : ℝ)) := by
    simpa only [ContinuousAt, sub_self, norm_zero, zero_pow two_ne_zero, zero_div] using
      hρsmooth.continuous.continuousAt (x := extChartAt model p p)
  have heq := (hη.comp_tendsto hρ).comp_tendsto (continuousAt_extChartAt (I := model) p)
  filter_upwards [heq, extChartAt_source_mem_nhds (I := model) p] with x hx hxs
  change (extChartAt model p).source.indicator
    (crLocal η (extChartAt model p p) r ∘ extChartAt model p) x = 1
  rw [indicator_of_mem hxs]
  exact hx

private lemma cr_small_ball (S : Finset M) (p : M) :
    ∃ δ > 0, closedBall (extChartAt model p p) δ ⊆ (extChartAt model p).target ∧
      ∀ q ∈ S, q ≠ p → q ∉ (extChartAt model p).symm ''
        closedBall (extChartAt model p p) δ := by
  classical
  let e := extChartAt model p
  let bad : Set Plane := e '' (((S : Set M) \ {p}) ∩ e.source)
  have hbad : bad.Finite := (S.finite_toSet.subset (by
    intro q hq
    exact hq.1.1)).image e
  have hc : e p ∉ bad := by
    rintro ⟨q, hq, heq⟩
    have hqp : q = p := e.injOn hq.2 (mem_extChartAt_source p) heq
    exact hq.1.2 (by simpa only [mem_singleton_iff] using hqp)
  have hN : e.target ∩ badᶜ ∈ 𝓝 (e p) :=
    ((isOpen_extChartAt_target (I := model) p).inter hbad.isClosed.isOpen_compl).mem_nhds
      ⟨mem_extChartAt_target p, hc⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hN
  refine ⟨δ, hδ, fun z hz ↦ (hball hz).1, ?_⟩
  intro q hq hqp
  rintro ⟨z, hz, hzq⟩
  have hzt := (hball hz).1
  have hqs : q ∈ e.source := hzq ▸ e.map_target hzt
  have hqz : e q = z := by rw [← hzq, e.right_inv hzt]
  exact (hball hz).2 ⟨q, ⟨⟨hq, by simpa only [mem_singleton_iff] using hqp⟩, hqs⟩, hqz⟩

variable [IsManifold model ∞ M] [T2Space M]

private lemma crChi_properties (η : ContDiffBump (0 : ℝ)) (hout : η.rOut = 1)
    (p : M) {r : ℝ} (hr : 0 < r)
    (htarget : closedBall (extChartAt model p p) r ⊆ (extChartAt model p).target) :
    (ContMDiff model 𝓘(ℝ, ℝ) ∞ (crChi η p r) ∧
      HasCompactSupport (crChi η p r) ∧
      tsupport (crChi η p r) ⊆ (extChartAt model p).source) ∧
    tsupport (crChi η p r) ⊆ (extChartAt model p).symm ''
      closedBall (extChartAt model p p) r := by
  have hsupport := crLocal_support η hout (extChartAt model p p) hr
  have hcompact : HasCompactSupport (crLocal η (extChartAt model p p) r) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsupport
  refine ⟨contMDiff_hasCompactSupport_chartScalarExtension p _
    (crLocal_smooth η _ r) hcompact (hsupport.trans htarget), ?_⟩
  let e := extChartAt model p
  let K : Set M := e.symm '' closedBall (e p) r
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono htarget)
  apply closure_minimal _ hK.isClosed
  apply Function.support_subset_iff'.mpr
  intro x hx
  by_cases hxs : x ∈ e.source
  · have hzero : crLocal η (e p) r (e x) = 0 := by
      by_contra hne
      exact hx ⟨e x, hsupport (subset_tsupport _ hne), e.left_inv hxs⟩
    change e.source.indicator (crLocal η (e p) r ∘ e) x = 0
    rw [indicator_of_mem hxs]
    exact hzero
  · exact indicator_of_notMem hxs _

private lemma crChi_constant_germs (S : Finset M) (p : M)
    (η : ContDiffBump (0 : ℝ)) (hin : η.rIn = (1 : ℝ) / 4) (hout : η.rOut = 1)
    {δ r : ℝ} (hr : 0 < r) (hrδ : r ≤ δ)
    (htarget : closedBall (extChartAt model p p) δ ⊆ (extChartAt model p).target)
    (havoid : ∀ q ∈ S, q ≠ p → q ∉ (extChartAt model p).symm ''
      closedBall (extChartAt model p p) δ) :
    ∀ q ∈ S, ∃ a : ℝ, crChi η p r =ᶠ[𝓝 q] fun _ ↦ a := by
  intro q hq
  by_cases hqp : q = p
  · subst q
    exact ⟨1, crChi_one_germ η hin p r⟩
  · refine ⟨0, notMem_tsupport_iff_eventuallyEq.mp ?_⟩
    intro hs
    apply havoid q hq hqp
    have hs' := (crChi_properties η hout p hr
      ((closedBall_subset_closedBall hrδ).trans htarget)).2 hs
    exact Set.image_mono (closedBall_subset_closedBall hrδ) hs'

section Riemannian
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

omit [T2Space M]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma cr_gradient_eq_zero_of_germ (f : M → ℝ) {x : M} {a : ℝ}
    (hf : f =ᶠ[𝓝 x] fun _ ↦ a) : gradient f x = 0 := by
  have hD : mfderiv model 𝓘(ℝ, ℝ) f x = 0 := by
    simpa only [mfderiv_const, ContinuousLinearMap.comp_zero] using
      hf.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
  change (InnerProductSpace.toDual ℝ (TangentSpace model x)).symm
    (mfderiv model 𝓘(ℝ, ℝ) f x) = 0
  rw [hD]
  change (InnerProductSpace.toDual ℝ (TangentSpace model x)).symm
    (0 : StrongDual ℝ (TangentSpace model x)) = 0
  exact map_zero _

private lemma cr_pairing_contMDiff (S : Finset M)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiffOn model model.tangent ∞
      (fun x ↦ (X x : TangentBundle model M)) (S : Set M)ᶜ)
    (f : M → ℝ) (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f)
    (hconst : ∀ q ∈ S, ∃ a : ℝ, f =ᶠ[𝓝 q] fun _ ↦ a) :
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun x ↦ inner ℝ (X x) (gradient f x)) := by
  intro x
  by_cases hx : x ∈ S
  · obtain ⟨a, heq⟩ := hconst x hx
    have hz : (fun y ↦ inner ℝ (X y) (gradient f y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [heq.eventuallyEq_nhds] with y hy
      rw [cr_gradient_eq_zero_of_germ f hy, inner_zero_right]
    exact contMDiffAt_const.congr_of_eventuallyEq hz
  · have hXs := (hX x hx).contMDiffAt (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hx)
    exact hXs.inner_bundle (IB := model) (gradient_contMDiff f hf x)

end Riemannian

omit [T2Space M] in
private lemma cr_field_on_target (g : SmoothMetric M) (p : M)
    (X : ∀ y : M, TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    letI _crMetric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    densitizedChartField g p X z = metricDensity g p z •
      (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z) (X ((extChartAt model p).symm z)) := by
  let _crMetric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let U : Opens Plane := ⟨(extChartAt model p).target, isOpen_extChartAt_target p⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let H : U → Plane := fun w ↦ metricDensity g p w •
    τ.continuousLinearMapAt ℝ ((extChartAt model p).symm w)
      (X ((extChartAt model p).symm w))
  change Subtype.val.extend H 0 z = H ⟨z, hz⟩
  exact Subtype.val_injective.extend_apply H 0 ⟨z, hz⟩

omit [T2Space M] in
private lemma cr_field_continuousAt (g : SmoothMetric M) (p : M)
    (X : ∀ y : M, TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hX : ContMDiffAt model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) ((extChartAt model p).symm z)) :
    ContinuousAt (densitizedChartField g p X) z := by
  let _crMetric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let e := extChartAt model p
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hbase : e.symm z ∈ τ.baseSet := by
    simpa only [e, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using e.map_target hz
  have hC := (τ.contMDiffAt_section_iff hbase).mp hX
  have hi : ContinuousAt e.symm z :=
    (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hz)
  have hA : ContinuousAt (fun w : Plane ↦
      (τ (TotalSpace.mk' Plane (e.symm w) (X (e.symm w)))).2) z :=
    hC.continuousAt.comp hi
  have hρ : ContinuousAt (metricDensity g p) z :=
    (metricDensity_pos_and_contDiffOn g p).2.continuousOn.continuousAt
      ((isOpen_extChartAt_target p).mem_nhds hz)
  apply (hρ.smul hA).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
  rw [cr_field_on_target g p X hw]
  have hwbase : e.symm w ∈ τ.baseSet := by
    simpa only [e, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using e.map_target hw
  exact congrArg (fun v : Plane ↦ metricDensity g p w • v)
    (τ.continuousLinearMapAt_apply_of_mem ℝ hwbase (X (e.symm w)))

omit [T2Space M] [IsManifold model ∞ M] in
private lemma cr_localization_extension_germ (p : M) (φ : Plane → ℝ) {z : Plane}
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

omit [T2Space M] in
private lemma cr_density_pairing (g : SmoothMetric M) (p : M)
    (X : ∀ y : M, TangentSpace model y) (φ : Plane → ℝ)
    (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ (chartScalarExtension p φ))
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    letI _crMetric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    fderiv ℝ φ z (densitizedChartField g p X z) =
      metricDensity g p z * inner ℝ (X ((extChartAt model p).symm z))
        (gradient (chartScalarExtension p φ) ((extChartAt model p).symm z)) := by
  let _crMetric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let e := extChartAt model p
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hbase : e.symm z ∈ τ.baseSet := by
    simpa only [e, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using e.map_target hz
  have hD : HasFDerivAt φ
      ((mvfderiv model (chartScalarExtension p φ) (e.symm z)).comp
        (τ.symmL ℝ (e.symm z))) z :=
    (hasFDerivAt_chartScalarLocalization p (chartScalarExtension p φ) hz
      (hχ.mdifferentiable (by simp) _)).congr_of_eventuallyEq
        (cr_localization_extension_germ p φ hz).symm
  rw [hD.fderiv, cr_field_on_target g p X hz]
  simp only [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
  rw [τ.symmL_continuousLinearMapAt hbase]
  congr 1
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply.symm

omit [T2Space M] [IsManifold model ∞ M] in
private lemma cr_annulus_points (S : Finset M) (p : M) (J : Plane ≃ₗᵢ[ℝ] ℂ)
    {δ r : ℝ} (hr : 0 < r) (hrδ : r ≤ δ)
    (htarget : closedBall (extChartAt model p p) δ ⊆ (extChartAt model p).target)
    (havoid : ∀ q ∈ S, q ≠ p → q ∉ (extChartAt model p).symm ''
      closedBall (extChartAt model p p) δ) {z : ℂ}
    (hz : r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r) :
    J.symm z + extChartAt model p p ∈ (extChartAt model p).target ∧
      (extChartAt model p).symm (J.symm z + extChartAt model p p) ∉ S := by
  let e := extChartAt model p
  have hball : J.symm z + e p ∈ closedBall (e p) δ := by
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_right, J.symm.norm_map] using
      hz.2.trans hrδ
  have ht := htarget hball
  refine ⟨ht, ?_⟩
  intro hq
  have hne : e.symm (J.symm z + e p) ≠ p := by
    intro heq
    have hcoord : J.symm z + e p = e p := (e.right_inv ht).symm.trans (congrArg e heq)
    have hzero : J.symm z = 0 := by
      simpa only [add_sub_cancel_right, sub_self] using congrArg (fun w : Plane ↦ w - e p) hcoord
    have hnorm : ‖z‖ = 0 := by
      rw [← J.symm.norm_map z, hzero, norm_zero]
    linarith [hz.1]
  exact havoid _ hq hne ⟨J.symm z + e p, hball, rfl⟩

private lemma cr_annulus_continuous (g : SmoothMetric M) (S : Finset M) (p : M)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiffOn model model.tangent ∞
      (fun x ↦ (X x : TangentBundle model M)) (S : Set M)ᶜ)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {δ r : ℝ} (hr : 0 < r) (hrδ : r ≤ δ)
    (htarget : closedBall (extChartAt model p p) δ ⊆ (extChartAt model p).target)
    (havoid : ∀ q ∈ S, q ≠ p → q ∉ (extChartAt model p).symm ''
      closedBall (extChartAt model p p) δ) :
    ContinuousOn (fun z : ℂ ↦ J (densitizedChartField g p X
      (J.symm z + extChartAt model p p))) {z : ℂ | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r} := by
  intro z hz
  obtain ⟨ht, hnot⟩ := cr_annulus_points S p J hr hrδ htarget havoid hz
  have hXin := (hX _ hnot).contMDiffAt (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hnot)
  have hF := cr_field_continuousAt g p X ht hXin
  have hshift : ContinuousAt (fun w : ℂ ↦ J.symm w + extChartAt model p p) z :=
    (J.symm.continuous.add_const _).continuousAt
  have hG : ContinuousAt (fun w : ℂ ↦ densitizedChartField g p X
      (J.symm w + extChartAt model p p)) z :=
    ContinuousAt.comp (f := fun w : ℂ ↦ J.symm w + extChartAt model p p)
      (g := densitizedChartField g p X) (x := z) hF hshift
  exact (J.continuous.continuousAt.comp hG).continuousWithinAt

private lemma cr_complex_pairing (η : ContDiffBump (0 : ℝ)) (r : ℝ)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) (c : Plane) (V : Plane → Plane) (z : ℂ) :
    fderiv ℝ (crLocal η c r) (J.symm z + c) (V (J.symm z + c)) =
      inner ℝ (J (V (J.symm z + c))) (_root_.gradient (radialCutoff η r) z) := by
  have hfun : crLocal η c r = (radialCutoff η r) ∘ (fun w : Plane ↦ J (w - c)) := by
    funext w
    simp only [crLocal, Function.comp_apply, radialCutoff, J.norm_map]
  have hshift : HasFDerivAt (fun w : Plane ↦ J (w - c)) J.toContinuousLinearEquiv.toContinuousLinearMap
      (J.symm z + c) := by
    have hd := J.hasFDerivAt.comp (J.symm z + c)
      ((hasFDerivAt_id (J.symm z + c)).sub_const c)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using hd
  have hD := ((radialCutoff_contDiff η r).differentiable (by simp) _).hasFDerivAt.comp
    (J.symm z + c) hshift
  rw [hfun, hD.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_sub_cancel_right, J.apply_symm_apply]
  simp only [inner_gradient_right, conj_trivial]
  rfl

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

private lemma cr_integral_extension_pairing (g : SmoothMetric M) (p : M)
    (X : ∀ y : M, TangentSpace model y) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφcompact : HasCompactSupport φ)
    (hφtarget : tsupport φ ⊆ (extChartAt model p).target) :
    letI _crMetric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ContMDiff model 𝓘(ℝ, ℝ) ∞
      (fun x ↦ inner ℝ (X x) (gradient (chartScalarExtension p φ) x)) →
    Integrable (fun x ↦ inner ℝ (X x) (gradient (chartScalarExtension p φ) x))
      (riemannianVolume g) ∧
    Integrable (fun z ↦ fderiv ℝ φ z (densitizedChartField g p X z)) (volume : Measure Plane) ∧
    (∫ x, inner ℝ (X x) (gradient (chartScalarExtension p φ) x) ∂riemannianVolume g) =
      ∫ z : Plane, fderiv ℝ φ z (densitizedChartField g p X z) := by
  let _crMetric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hpair
  let f : M → ℝ := fun x ↦ inner ℝ (X x) (gradient (chartScalarExtension p φ) x)
  let q : Plane → ℝ := fun z ↦ fderiv ℝ φ z (densitizedChartField g p X z)
  let _ : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  have hf : Integrable f (riemannianVolume g) :=
    hpair.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hχ, _, hχsource⟩ := contMDiff_hasCompactSupport_chartScalarExtension p φ hφ hφcompact hφtarget
  have hsourcezero (x : M) (hx : x ∉ (extChartAt model p).source) : f x = 0 := by
    have hn : x ∉ tsupport (chartScalarExtension p φ) := fun h ↦ hx (hχsource h)
    have hzero := notMem_tsupport_iff_eventuallyEq.mp hn
    change inner ℝ (X x) (gradient (chartScalarExtension p φ) x) = 0
    rw [cr_gradient_eq_zero_of_germ (chartScalarExtension p φ) hzero, inner_zero_right]
  have hqzero (z : Plane) (hz : z ∉ (extChartAt model p).target) : q z = 0 := by
    have hn : z ∉ tsupport φ := fun h ↦ hz (hφtarget h)
    change fderiv ℝ φ z (densitizedChartField g p X z) = 0
    rw [(HasFDerivAt.of_notMem_tsupport ℝ hn).fderiv]
    rfl
  have hrestriction : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hchart : Integrable f (metricChartVolume g p) := by
    rw [← hrestriction]
    exact hf.restrict
  obtain ⟨hW, htransport⟩ := integral_metricChartVolume g p f hpair.continuous.measurable hchart
  have hT : MeasurableSet (extChartAt model p).target := (isOpen_extChartAt_target p).measurableSet
  have hpoint (z : Plane) (hz : z ∈ (extChartAt model p).target) :
      q z = metricDensity g p z * f ((extChartAt model p).symm z) :=
    cr_density_pairing g p X φ hχ hz
  have hq : Integrable q (volume : Measure Plane) := by
    apply (hW.integrable_indicator hT).congr
    exact .of_forall fun z ↦ by
      by_cases hz : z ∈ (extChartAt model p).target
      · rw [indicator_of_mem hz]
        exact (hpoint z hz).symm
      · rw [indicator_of_notMem hz, hqzero z hz]
  refine ⟨hf, hq, ?_⟩
  calc
    (∫ x, f x ∂riemannianVolume g) =
        ∫ x in (extChartAt model p).source, f x ∂riemannianVolume g :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hsourcezero).symm
    _ = ∫ x, f x ∂metricChartVolume g p := by rw [hrestriction]
    _ = ∫ z in (extChartAt model p).target,
        metricDensity g p z * f ((extChartAt model p).symm z) ∂(volume : Measure Plane) := htransport
    _ = ∫ z in (extChartAt model p).target, q z ∂(volume : Measure Plane) := by
      apply setIntegral_congr_fun hT
      intro z hz
      exact (hpoint z hz).symm
    _ = ∫ z : Plane, q z := setIntegral_eq_integral_of_forall_compl_eq_zero hqzero

/-- For a field smooth away from finitely many marked points, a sufficiently
small actual chart radial cutoff has integrable metric-gradient pairing; its
integral is the signed weighted radial integral of the actual densitized field.
Both the annular continuity and the integrability statements are derived. -/
theorem eventually_integral_chartRadialCutoff_eq_circularFlux (g : SmoothMetric M)
    (S : Finset M) (p : M) (_hp : p ∈ S)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiffOn model model.tangent ∞
      (fun x ↦ (X x : TangentBundle model M)) (S : Set M)ᶜ)
    (η : ContDiffBump (0 : ℝ)) (hin : η.rIn = (1 : ℝ) / 4) (hout : η.rOut = 1)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) :
    letI _crMetric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let χ : ℝ → M → ℝ := fun r ↦ chartScalarExtension p
      (fun z : Plane ↦ η (‖z - extChartAt model p p‖ ^ 2 / r ^ 2))
    let Y : ℂ → ℂ := fun z ↦ J (densitizedChartField g p X
      (J.symm z + extChartAt model p p))
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ContinuousOn Y {z : ℂ | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r} ∧
      Integrable (fun x ↦ inner ℝ (X x) (gradient (χ r) x)) (riemannianVolume g) ∧
      IntervalIntegrable (fun t : ℝ ↦ 2 * t * deriv (η : ℝ → ℝ) (t ^ 2) *
        circularFlux Y (r * t)) volume (1 / 2) 1 ∧
      (∫ x, inner ℝ (X x) (gradient (χ r) x) ∂riemannianVolume g) =
        ∫ t in (1 / 2 : ℝ)..1,
          2 * t * deriv (η : ℝ → ℝ) (t ^ 2) * circularFlux Y (r * t) := by
  let _crMetric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let χ : ℝ → M → ℝ := crChi η p
  let Y : ℂ → ℂ := fun z ↦ J (densitizedChartField g p X
    (J.symm z + extChartAt model p p))
  change ∀ᶠ r : ℝ in 𝓝[>] 0,
    ContinuousOn Y {z : ℂ | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r} ∧
    Integrable (fun x ↦ inner ℝ (X x) (gradient (χ r) x)) (riemannianVolume g) ∧
    IntervalIntegrable (fun t : ℝ ↦ 2 * t * deriv (η : ℝ → ℝ) (t ^ 2) *
      circularFlux Y (r * t)) volume (1 / 2) 1 ∧
    (∫ x, inner ℝ (X x) (gradient (χ r) x) ∂riemannianVolume g) =
      ∫ t in (1 / 2 : ℝ)..1, 2 * t * deriv (η : ℝ → ℝ) (t ^ 2) * circularFlux Y (r * t)
  obtain ⟨δ, hδ, htarget, havoid⟩ := cr_small_ball S p
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hprops := crChi_properties η hout p hr.1
    ((closedBall_subset_closedBall hr.2.le).trans htarget)
  have hgerms := crChi_constant_germs S p η hin hout hr.1 hr.2.le htarget havoid
  have hpair := cr_pairing_contMDiff S X hX (χ r) hprops.1.1 hgerms
  have hlocalSupport := crLocal_support η hout (extChartAt model p p) hr.1
  have hlocalCompact : HasCompactSupport (crLocal η (extChartAt model p p) r) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hlocalSupport
  obtain ⟨hML1, hPL1, hPull⟩ := cr_integral_extension_pairing g p X
    (crLocal η (extChartAt model p p) r) (crLocal_smooth η _ r) hlocalCompact
    (hlocalSupport.trans ((closedBall_subset_closedBall hr.2.le).trans htarget)) hpair
  have hY : ContinuousOn Y {z : ℂ | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r} :=
    cr_annulus_continuous g S p X hX J hr.1 hr.2.le htarget havoid
  obtain ⟨_, hRL1, hFlux⟩ := integral_radialCutoff_eq_circularFlux η hin hout Y r hr.1 hY
  refine ⟨hY, hML1, hRL1, hPull.trans ?_⟩
  let q : Plane → ℝ := fun z ↦ fderiv ℝ (crLocal η (extChartAt model p p) r) z
    (densitizedChartField g p X z)
  calc
    (∫ w : Plane, q w) = ∫ v : Plane, q (v + extChartAt model p p) :=
      (integral_add_right_eq_self q (extChartAt model p p)).symm
    _ = ∫ z : ℂ, q (J.symm z + extChartAt model p p) :=
      (MeasureTheory.integral_comp J.symm (fun v : Plane ↦ q (v + extChartAt model p p))).symm
    _ = ∫ z : ℂ, inner ℝ (Y z) (_root_.gradient (radialCutoff η r) z) := by
      apply integral_congr_ae
      exact .of_forall fun z ↦ cr_complex_pairing η r J (extChartAt model p p)
        (densitizedChartField g p X) z
    _ = ∫ t in (1 / 2 : ℝ)..1,
        2 * t * deriv (η : ℝ → ℝ) (t ^ 2) * circularFlux Y (r * t) := hFlux

end CriticalPoint
