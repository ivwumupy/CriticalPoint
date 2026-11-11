module

public import CriticalPoint.Geometry.MetricDensityTransition
public import CriticalPoint.Analysis.ConformalL2

/-!
# Smooth volume comparison for arbitrary metrics

Two actual smooth metrics on the original compact Hausdorff smooth Borel surface
have a smooth, everywhere positive volume ratio. The exposed `metricVolumeRatio
g h` is the ratio of their actual coordinate densities, with `h` in the numerator.
The principal theorem `exists_smooth_metricVolumeRatio` identifies the original
Riemannian volume of `h` with the volume of `g` weighted by this function.
The coordinate formula is also exported for subsequent metric-comparison work.

Define the ratio in the chart centered at each point. On chart overlaps both
densities acquire the same absolute Jacobian determinant. Positivity of the
original density makes that determinant nonzero, so it cancels. In each fixed
chart the resulting function is a quotient of positive smooth densities, proving
global positivity and smoothness. The chart integration formula identifies the
weighted measure's restrictions, and uniqueness of the actual Riemannian volume
gives the global measure identity.

The companion L2 theorem constructs a native real linear isometry equivalence
from L2(h) to L2(g), with representative multiplier `sqrt (metricVolumeRatio g h)`
and reciprocal inverse. It reuses the existing weighted L2 transport: the proved
volume identity equates the measure of `h` with that of the auxiliary conformal
metric having this factor. No conformal relation between `g` and `h` is assumed
or concluded. No replacement manifold, metric instance, measure, or L2 norm is
introduced. The local ratio formulas require neither compactness nor a measure;
compactness and Hausdorffness enter through the existing volume constructor.

Source: standard Riemannian volume comparison supporting the fixed-Hilbert-space
genericity route for Uhlenbeck's theorem, cited in Gu–Yau,
`critical-points.pdf`, p. 2. The metrics and their coordinate components are those
of the existing C-infinity metric topology. Resolvent continuity is a separate
consumer of these results.
-/

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- The ratio of the volume densities of `h` and `g`, evaluated in the chart at
the point. Chart independence is proved in `metricVolumeRatio_eq_chart`. -/
@[expose] def metricVolumeRatio (g h : SmoothMetric M) (x : M) : ℝ :=
  metricDensity h x ((extChartAt model x) x) /
    metricDensity g x ((extChartAt model x) x)

/-- The ratio has the usual coordinate formula on every actual chart target. -/
theorem metricVolumeRatio_eq_chart (g h : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    metricVolumeRatio g h ((extChartAt model p).symm z) =
      metricDensity h p z / metricDensity g p z := by
  let x := (extChartAt model p).symm z
  have hx : (extChartAt model p).symm z ∈ (extChartAt model x).source :=
    mem_extChartAt_source x
  have hg := metricDensity_transition g p x hz hx
  have hh := metricDensity_transition h p x hz hx
  dsimp only at hg hh
  have hgp := (metricDensity_pos_and_contDiffOn g p).1 z hz
  rw [hg] at hgp
  have hJ := (mul_ne_zero_iff.mp hgp.ne').1
  change metricDensity h x ((extChartAt model x) x) /
    metricDensity g x ((extChartAt model x) x) = _
  rw [hg, hh, mul_div_mul_left _ _ hJ]
  rfl

/-- The volume ratio of two positive definite metrics is everywhere positive. -/
theorem metricVolumeRatio_pos (g h : SmoothMetric M) (x : M) :
    0 < metricVolumeRatio g h x := by
  exact div_pos
    ((metricDensity_pos_and_contDiffOn h x).1 _ (mem_extChartAt_target x))
    ((metricDensity_pos_and_contDiffOn g x).1 _ (mem_extChartAt_target x))

/-- Smoothness follows locally from the ratio of positive smooth chart densities. -/
theorem contMDiff_metricVolumeRatio (g h : SmoothMetric M) :
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (metricVolumeRatio g h) := by
  intro x
  have hr : ContDiffOn ℝ ∞ (fun z ↦ metricDensity h x z / metricDensity g x z)
      (extChartAt model x).target :=
    (metricDensity_pos_and_contDiffOn h x).2.div
      (metricDensity_pos_and_contDiffOn g x).2
      (fun z hz ↦ ((metricDensity_pos_and_contDiffOn g x).1 z hz).ne')
  have hc := (hr.contDiffAt
    ((isOpen_extChartAt_target (I := model) x).mem_nhds (mem_extChartAt_target x))).contMDiffAt
  have hs := hc.comp x (contMDiffAt_extChartAt (I := model) (n := ∞))
  apply hs.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := model) x).mem_nhds
    (mem_extChartAt_source x)] with y hy
  simpa only [Function.comp_apply, (extChartAt model x).left_inv hy] using
    metricVolumeRatio_eq_chart g h x ((extChartAt model x).map_source hy)

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- Weighting the original Riemannian volume by the actual ratio gives the
second metric's Riemannian volume. -/
theorem riemannianVolume_eq_withDensity_metricVolumeRatio (g h : SmoothMetric M) :
    riemannianVolume h = (riemannianVolume g).withDensity
      (fun x ↦ ENNReal.ofReal (metricVolumeRatio g h x)) := by
  have hw : Measurable (fun x ↦ ENNReal.ofReal (metricVolumeRatio g h x)) :=
    (contMDiff_metricVolumeRatio g h).continuous.measurable.ennreal_ofReal
  refine (existsUnique_riemannianVolume h).unique
    (Classical.choose_spec (existsUnique_riemannianVolume h).exists) ?_
  intro p
  have hloc : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  rw [restrict_withDensity (isOpen_extChartAt_source (I := model) p).measurableSet, hloc]
  apply Measure.ext_of_lintegral _
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hf,
    lintegral_metricChartVolume g p _ (hw.mul hf),
    lintegral_metricChartVolume h p f hf]
  apply setLIntegral_congr_fun (isOpen_extChartAt_target (I := model) p).measurableSet
  intro z hz
  have hd : metricVolumeRatio g h ((extChartAt model p).symm z) * metricDensity g p z =
      metricDensity h p z := by
    rw [metricVolumeRatio_eq_chart g h p hz,
      div_mul_cancel₀ _ ((metricDensity_pos_and_contDiffOn g p).1 z hz).ne']
  simp only [Pi.mul_apply]
  calc
    _ = f ((extChartAt model p).symm z) *
        (ENNReal.ofReal (metricVolumeRatio g h ((extChartAt model p).symm z)) *
          ENNReal.ofReal (metricDensity g p z)) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (metricVolumeRatio_pos g h _).le, hd]

/-- Any two actual smooth metrics have a smooth positive volume ratio. -/
theorem exists_smooth_metricVolumeRatio (g h : SmoothMetric M) :
    ∃ ρ : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, 0 < ρ x) ∧
      riemannianVolume h = (riemannianVolume g).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
  ⟨metricVolumeRatio g h, contMDiff_metricVolumeRatio g h, metricVolumeRatio_pos g h,
    riemannianVolume_eq_withDensity_metricVolumeRatio g h⟩

/-- Native real L2 transport for arbitrary actual metrics multiplies representatives
by the square root of their volume ratio, with reciprocal inverse. -/
theorem exists_metricL2LinearIsometryEquiv (g h : SmoothMetric M) :
    ∃ e : Lp ℝ 2 (riemannianVolume h) ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume g),
      (∀ f, (e f : M → ℝ) =ᵐ[riemannianVolume g]
        fun x ↦ Real.sqrt (metricVolumeRatio g h x) * f x) ∧
      (∀ k, (e.symm k : M → ℝ) =ᵐ[riemannianVolume h]
        fun x ↦ (Real.sqrt (metricVolumeRatio g h x))⁻¹ * k x) := by
  have hvol : riemannianVolume h = riemannianVolume
      (conformalMetric g (metricVolumeRatio g h) (contMDiff_metricVolumeRatio g h)
        (metricVolumeRatio_pos g h)) := by
    rw [riemannianVolume_conformalMetric, riemannianVolume_eq_withDensity_metricVolumeRatio]
  rw [hvol]
  exact exists_conformalL2LinearIsometryEquiv g (metricVolumeRatio g h)
    (contMDiff_metricVolumeRatio g h) (metricVolumeRatio_pos g h)

end CriticalPoint
