module

public import CriticalPoint.Geometry.RiemannianVolume
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CriticalPoint.Analysis.CompactSupportDivergence
import CriticalPoint.Geometry.ChartPartitionOfUnity
import CriticalPoint.Geometry.ConnectionCoordinates
import CriticalPoint.Geometry.DivergenceCoordinates
import CriticalPoint.Geometry.EndomorphismTraceSmoothness
import CriticalPoint.Geometry.HessianSmoothness
import CriticalPoint.Geometry.MetricChartVolumeBochner
import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Integral of the actual smooth Riemannian divergence

On a compact Hausdorff smooth Borel surface without boundary, the trace of the
actual Levi-Civita derivative of a globally smooth section is integrable for the
same explicit metric's Riemannian volume and has integral zero. No orientation,
nonempty surface, additional volume finiteness, or divergence regularity and
integrability are assumed. The original model, norm, charts and measure data
are retained.

The public arbitrary-section Hom regularity and trace regularity theorems give
scalar divergence smoothness. Actual finite metric volume and compactness give
L1 before integral manipulations. A finite smooth chart partition localizes the
field. Each actual densitized coordinate field is smooth with compact CLOSED
support inside its true target; its derivative is therefore genuinely zero
off target. Likewise, closed source norm-support gives zero germs for the
section, hence zero Levi-Civita derivative by locality. Actual signed chart
transport and the point density-divergence formula reduce the local integral
to the proved planar compact-support divergence theorem. Guarded scalar
differentiation of sumχ=1 gives sumdχ=0; LC Leibniz and rank-one trace identify
the finite divergence sum, whose integrals are all independently L1.

Source: the smooth divergence theorem underlying Gu–Yau,
`critical-points.pdf`, §2.2, Proposition 2.2. This is its globally smooth
integration ingredient, not a singular-field Stokes theorem. Critical residues,
shrinking-annulus excision, the weighted identity and the final critical-point
theorems remain separate; a flux singular at critical points cannot be fed
directly into this globally smooth statement.
-/

open Bundle Filter Function MeasureTheory Set
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint

attribute [local instance] connectionCoordinatesMetricC1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

section Riemannian
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem divergence_contMDiff (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    ContMDiff model 𝓘(ℝ, ℝ) ∞
      (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap) := by
  intro x
  exact contMDiffAt_trace_endomorphism _ (leviCivita_hom_contMDiffAt X (hX x))

private theorem divergence_eq_zero_of_notMem_tsupport
    (X : ∀ x : M, TangentSpace model x) {x : M}
    (hX : MDifferentiableAt model model.tangent
      (fun y ↦ (X y : TangentBundle model M)) x)
    (hx : x ∉ tsupport (fun y : M ↦ ‖X y‖)) :
    LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap = 0 := by
  have hnorm : (fun y : M ↦ ‖X y‖) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hzero : ∀ᶠ y in 𝓝 x, X y = (0 : TangentSpace model y) := by
    filter_upwards [hnorm] with y hy
    exact norm_eq_zero.mp hy
  have hcov : CovariantDerivative.leviCivitaConnection model M X x =
      CovariantDerivative.leviCivitaConnection model M 0 x :=
    (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hX (mdifferentiableAt_zeroSection ..) Filter.univ_mem hzero
  rw [hcov, (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.zero]
  change LinearMap.trace ℝ (TangentSpace model x) 0 = 0
  exact map_zero _

private theorem trace_leviCivita_smul (χ : M → ℝ)
    (X : ∀ x : M, TangentSpace model x) {x : M}
    (hχ : MDifferentiableAt model 𝓘(ℝ, ℝ) χ x)
    (hX : MDifferentiableAt model model.tangent
      (fun y ↦ (X y : TangentBundle model M)) x) :
    LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M (fun y ↦ χ y • X y) x).toLinearMap =
      χ x * LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap +
        mvfderiv model χ x (X x) := by
  change LinearMap.trace ℝ (TangentSpace model x)
    (CovariantDerivative.leviCivitaConnection model M (χ • X) x).toLinearMap = _
  rw [(CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.leibniz hX hχ]
  change LinearMap.trace ℝ (TangentSpace model x)
      (χ x • (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap +
        (mvfderiv model χ x).toLinearMap.smulRight (X x)) = _
  simp only [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
  rfl

omit [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem sum_mvfderiv_partition {n : ℕ} (χ : Fin n → M → ℝ)
    (hχ : ∀ i, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ i))
    (hsum : ∀ x, ∑ i, χ i x = 1) (x : M) :
    (∑ i, mvfderiv model (χ i) x) = 0 := by
  have hsum_fun : (∑ i, χ i) = (fun _ : M ↦ (1 : ℝ)) := by
    funext y
    simpa only [Finset.sum_apply] using hsum y
  have hd : HasMFDerivAt model 𝓘(ℝ, ℝ) (∑ i, χ i) x
      (∑ i, mfderiv model 𝓘(ℝ, ℝ) (χ i) x) :=
    HasMFDerivAt.sum fun i _ ↦ ((hχ i).mdifferentiable (by simp) x).hasMFDerivAt
  have heq := congrArg (β := TangentSpace model x →L[ℝ] ℝ)
    (fun f : M → ℝ ↦ mfderiv model 𝓘(ℝ, ℝ) f x) hsum_fun
  change (∑ i : Fin n, (mfderiv model 𝓘(ℝ, ℝ) (χ i) x :
    TangentSpace model x →L[ℝ] ℝ)) = (0 : TangentSpace model x →L[ℝ] ℝ)
  exact hd.mfderiv.symm.trans (heq.trans mfderiv_const)

private theorem divergence_partition_sum {n : ℕ} (χ : Fin n → M → ℝ)
    (hχ : ∀ i, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ i))
    (hsum : ∀ x, ∑ i, χ i x = 1) (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) (x : M) :
    (∑ i, LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ χ i y • X y) x).toLinearMap) =
      LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap := by
  have hsumD := sum_mvfderiv_partition χ hχ hsum x
  calc
    (∑ i, LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M (fun y ↦ χ i y • X y) x).toLinearMap) =
        ∑ i, (χ i x * LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap +
          mvfderiv model (χ i) x (X x)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact trace_leviCivita_smul (χ i) X ((hχ i).mdifferentiable (by simp) x)
        (hX.mdifferentiable (by simp) x)
    _ = (∑ i, χ i x) * LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap +
          (∑ i, mvfderiv model (χ i) x) (X x) := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
      simp only [sum_apply]
    _ = _ := by
      rw [hsum x, hsumD]
      simp only [one_mul, zero_apply, add_zero]

end Riemannian

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private theorem divergence_integrable (g : SmoothMetric M)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    letI _riemannianDivergenceMetricG :
        RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap) (riemannianVolume g) := by
  let _riemannianDivergenceMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  exact (divergence_contMDiff X hX).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem chart_supported_divergence_integral (g : SmoothMetric M) (p : M)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    letI _riemannianDivergenceMetricG :
        RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    HasCompactSupport (fun x : M ↦ ‖X x‖) →
      tsupport (fun x : M ↦ ‖X x‖) ⊆ (extChartAt model p).source →
        Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap) (riemannianVolume g) ∧
        (∫ x, LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap ∂riemannianVolume g) = 0 := by
  let _riemannianDivergenceMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hcompact hsource
  let d : M → ℝ := fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
    (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
  let Y : Plane → Plane := densitizedChartField g p X
  let dY : Plane → ℝ := fun z ↦ LinearMap.trace ℝ Plane (fderiv ℝ Y z).toLinearMap
  have hdSmooth : ContMDiff model 𝓘(ℝ, ℝ) ∞ d := divergence_contMDiff X hX
  have hdL1 : Integrable d (riemannianVolume g) := divergence_integrable g X hX
  obtain ⟨hYSmooth, hYCompact, hYTarget⟩ :=
    densitizedChartField_contDiff_hasCompactSupport g p X hX hcompact hsource
  have hPlane := integral_trace_fderiv_eq_zero_of_hasCompactSupport Y
    (hYSmooth.of_le (by simp)) hYCompact
  have hPlaneL1 : Integrable dY (volume : Measure Plane) := hPlane.1
  have hPlaneZero : (∫ z, dY z ∂(volume : Measure Plane)) = 0 := hPlane.2
  have hT : MeasurableSet (extChartAt model p).target :=
    (isOpen_extChartAt_target (I := model) p).measurableSet
  have hOutside (z : Plane) (hz : z ∉ (extChartAt model p).target) : dY z = 0 := by
    have hzsupport : z ∉ tsupport Y := fun h ↦ hz (hYTarget h)
    have hD : HasFDerivAt Y (0 : Plane →L[ℝ] Plane) z :=
      HasFDerivAt.of_notMem_tsupport ℝ hzsupport
    change LinearMap.trace ℝ Plane (fderiv ℝ Y z).toLinearMap = 0
    rw [hD.fderiv]
    change LinearMap.trace ℝ Plane 0 = 0
    exact map_zero _
  have hComplement : (∫ z in (extChartAt model p).targetᶜ,
      dY z ∂(volume : Measure Plane)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hT.compl] with z hz
    exact hOutside z hz
  have hTargetIntegral : (∫ z in (extChartAt model p).target,
      dY z ∂(volume : Measure Plane)) = 0 := by
    have hsplit := integral_add_compl hT hPlaneL1
    simpa only [hComplement, hPlaneZero, add_zero] using hsplit
  have hrestriction : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hChartL1 : Integrable d (metricChartVolume g p) := by
    rw [← hrestriction]
    exact hdL1.restrict
  obtain ⟨_hDensityL1, htransport⟩ :=
    integral_metricChartVolume g p d hdSmooth.continuous.measurable hChartL1
  have hSourceZero (x : M) (hx : x ∉ (extChartAt model p).source) : d x = 0 :=
    divergence_eq_zero_of_notMem_tsupport X (hX.mdifferentiable (by simp) x)
      (fun h ↦ hx (hsource h))
  refine ⟨hdL1, ?_⟩
  calc
    (∫ x, d x ∂riemannianVolume g) =
        ∫ x in (extChartAt model p).source, d x ∂riemannianVolume g :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hSourceZero).symm
    _ = ∫ x, d x ∂metricChartVolume g p := by rw [hrestriction]
    _ = ∫ z in (extChartAt model p).target,
        metricDensity g p z * d ((extChartAt model p).symm z) ∂(volume : Measure Plane) := htransport
    _ = ∫ z in (extChartAt model p).target, dY z ∂(volume : Measure Plane) := by
      apply setIntegral_congr_fun hT
      intro z hz
      exact metricDensity_mul_trace_covariantDerivative g p X hz
        (hX.mdifferentiable (by simp) ((extChartAt model p).symm z))
    _ = 0 := hTargetIntegral

private theorem localized_divergence_integral (g : SmoothMetric M) (p : M)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)))
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hχcompact : HasCompactSupport χ) (hχsource : tsupport χ ⊆ (extChartAt model p).source) :
    letI _riemannianDivergenceMetricG :
        RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ χ y • X y) x).toLinearMap)
        (riemannianVolume g) ∧
      (∫ x, LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M (fun y ↦ χ y • X y) x).toLinearMap
          ∂riemannianVolume g) = 0 := by
  let _riemannianDivergenceMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hsub : tsupport (fun x : M ↦ ‖χ x • X x‖) ⊆ tsupport χ := by
    change closure (support (fun x : M ↦ ‖χ x • X x‖)) ⊆ closure (support χ)
    apply closure_mono
    intro x hx hzero
    exact hx (by simp only [hzero, zero_smul, norm_zero])
  have hcompact : HasCompactSupport (fun x : M ↦ ‖χ x • X x‖) :=
    IsCompact.of_isClosed_subset hχcompact (isClosed_tsupport _) hsub
  exact chart_supported_divergence_integral g p (fun x ↦ χ x • X x)
    (hχ.smul_section hX) hcompact (hsub.trans hχsource)

/-- The actual LC trace of a globally smooth field on the compact smooth Borel
surface is integrable for the same metric's volume, with global integral zero. -/
public theorem integral_trace_leviCivita_eq_zero (g : SmoothMetric M)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    letI _riemannianDivergenceMetricG :
        RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap) (riemannianVolume g) ∧
      (∫ x, LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap ∂riemannianVolume g) = 0 := by
  classical
  let _riemannianDivergenceMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hGlobalL1 := divergence_integrable g X hX
  obtain ⟨n, p, χ, hχ, _, hχcompact, hχsource, hsum⟩ :=
    exists_finite_chart_partition (M := M)
  have hlocal (i : Fin n) :
      Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M (fun y ↦ χ i y • X y) x).toLinearMap)
          (riemannianVolume g) ∧
        (∫ x, LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M (fun y ↦ χ i y • X y) x).toLinearMap
            ∂riemannianVolume g) = 0 :=
    localized_divergence_integral g (p i) X hX (χ i) (hχ i) (hχcompact i) (hχsource i)
  refine ⟨hGlobalL1, ?_⟩
  calc
    (∫ x, LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap ∂riemannianVolume g) =
        ∫ x, ∑ i : Fin n, LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M (fun y ↦ χ i y • X y) x).toLinearMap
            ∂riemannianVolume g := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ (divergence_partition_sum χ hχ hsum X hX x).symm
    _ = ∑ i : Fin n, ∫ x, LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M (fun y ↦ χ i y • X y) x).toLinearMap
          ∂riemannianVolume g :=
      integral_finsetSum Finset.univ (fun i _ ↦ (hlocal i).1)
    _ = 0 := Finset.sum_eq_zero (fun i _ ↦ (hlocal i).2)

end CriticalPoint
