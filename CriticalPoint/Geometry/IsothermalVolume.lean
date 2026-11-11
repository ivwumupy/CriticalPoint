module

public import CriticalPoint.Geometry.SmoothChartVolume
public import CriticalPoint.Geometry.IsothermalCoordinates
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Actual Riemannian volume in isothermal coordinates

On a compact Hausdorff smooth Borel surface, a genuine smooth isothermal chart
sends the original Riemannian volume on its source to complex volume on its
target weighted by `exp(2σ)`. The hypotheses use the literal inverse-chart
manifold derivative and full bilinear metric identity supplied by
`exists_isothermal_coordinates` for the given smooth metric.

The arbitrary smooth-chart volume theorem identifies the density with the
square root of the actual inverse-chart Gram determinant. In the complex
orthonormal basis, the isothermal identity makes that matrix `exp(2σ)` times
the identity, giving density `exp(2σ)`. The partial inverse laws then identify
the inverse pushforward. This yields the weighted real integral formula and
integrability equivalence for AE strongly measurable functions, including the
singular integrands needed by the surface point-jet parametrix. Measurability
is used only on the chart domains.

Source: Gu–Yau, `critical-points.pdf`, §5.1, p.16, where
`g = exp(2σ) (dx² + dy²)`; geometric test integrals in Uhlenbeck (1976),
p.1063 and Proposition 2.10, pp.1067–1069. The volume transformation is derived
from the proved smooth-chart formula for the original Riemannian volume.
-/

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

local notation "ℂm" => 𝓘(ℝ, ℂ)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem inverseChart_density_eq (g : SmoothMetric M)
    (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ)
    (hmetric : ∀ z ∈ c.target, ∀ v w : ℂ,
      g.inner (c.symm z)
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm v))
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm w)) =
          Real.exp (2 * σ z) * inner ℝ v w)
    {z : ℂ} (hz : z ∈ c.target) :
    Real.sqrt (Matrix.det (Matrix.of (fun i j : Fin 2 ↦
      g.inner (c.symm z)
        (mfderiv ℂm model c.symm z
          ((NormedSpace.fromTangentSpace z).symm (Complex.orthonormalBasisOneI i)))
        (mfderiv ℂm model c.symm z
          ((NormedSpace.fromTangentSpace z).symm (Complex.orthonormalBasisOneI j)))))) =
      Real.exp (2 * σ z) := by
  simp only [Matrix.det_fin_two, Matrix.of_apply, hmetric z hz,
    OrthonormalBasis.inner_eq_ite]
  simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
    one_ne_zero, ↓reduceIte, mul_one, mul_zero, sub_zero]
  rw [← pow_two, Real.sqrt_sq (Real.exp_nonneg _)]

/-- A genuine isothermal chart sends the original Riemannian volume to
complex volume with density `exp(2σ)`. -/
theorem map_riemannianVolume_isothermal
    (g : SmoothMetric M) (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    (hmetric : ∀ z ∈ c.target, ∀ v w : ℂ,
      g.inner (c.symm z)
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm v))
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm w)) =
          Real.exp (2 * σ z) * inner ℝ v w) :
    ((riemannianVolume g).restrict c.source).map c =
      ((volume : Measure ℂ).restrict c.target).withDensity
        (fun z ↦ ENNReal.ofReal (Real.exp (2 * σ z))) := by
  rw [map_riemannianVolume_smoothChart g c hc hci]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem c.open_target.measurableSet] with z hz
  rw [inverseChart_density_eq g c σ hmetric hz]

omit [IsManifold model ∞ M] [ChartedSpace Plane M] [CompactSpace M] [T2Space M] in
theorem map_inverse_of_chart_map (μ : Measure M)
    (c : OpenPartialHomeomorph M ℂ) (ρ : ℂ → ℝ≥0∞)
    (hmap : (μ.restrict c.source).map c =
      ((volume : Measure ℂ).restrict c.target).withDensity ρ) :
    (((volume : Measure ℂ).restrict c.target).withDensity ρ).map c.symm =
      μ.restrict c.source := by
  have hc : AEMeasurable c (μ.restrict c.source) :=
    aemeasurable_restrict_of_measurable_subtype c.open_source.measurableSet
      c.continuousOn.domRestrict.measurable
  have hci : AEMeasurable c.symm
      (((volume : Measure ℂ).restrict c.target).withDensity ρ) :=
    (aemeasurable_restrict_of_measurable_subtype c.open_target.measurableSet
      c.symm.continuousOn.domRestrict.measurable).mono_ac
        (withDensity_absolutelyContinuous _ _)
  rw [← hmap] at hci ⊢
  rw [hci.map_map_of_aemeasurable hc]
  have he : (c.symm ∘ c : M → M) =ᵐ[μ.restrict c.source] id := by
    filter_upwards [ae_restrict_mem c.open_source.measurableSet] with x hx
    exact c.left_inv hx
  exact (Measure.map_congr he).trans Measure.map_id

/-- The actual weighted integral formula for a real function that is AE
strongly measurable on the source of the isothermal chart. -/
theorem integral_riemannianVolume_isothermal (g : SmoothMetric M)
    (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ)
    (hσ : ContDiffOn ℝ ∞ σ c.target)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    (hmetric : ∀ z ∈ c.target, ∀ v w : ℂ,
      g.inner (c.symm z)
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm v))
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm w)) =
          Real.exp (2 * σ z) * inner ℝ v w)
    (f : M → ℝ)
    (hf : AEStronglyMeasurable f ((riemannianVolume g).restrict c.source)) :
    (∫ x in c.source, f x ∂riemannianVolume g) =
      ∫ z in c.target, Real.exp (2 * σ z) * f (c.symm z) := by
  let ν := ((volume : Measure ℂ).restrict c.target).withDensity
    (fun z ↦ ENNReal.ofReal (Real.exp (2 * σ z)))
  have hinv : ν.map c.symm = (riemannianVolume g).restrict c.source :=
    map_inverse_of_chart_map (riemannianVolume g) c _
      (map_riemannianVolume_isothermal g c σ hc hci hmetric)
  have hci : AEMeasurable c.symm ν :=
    (aemeasurable_restrict_of_measurable_subtype c.open_target.measurableSet
      c.symm.continuousOn.domRestrict.measurable).mono_ac
        (withDensity_absolutelyContinuous _ _)
  have hρ : AEMeasurable (fun z ↦ ENNReal.ofReal (Real.exp (2 * σ z)))
      ((volume : Measure ℂ).restrict c.target) :=
    aemeasurable_restrict_of_measurable_subtype c.open_target.measurableSet
      ((Real.continuous_exp.comp_continuousOn
        (hσ.continuousOn.const_mul 2)).domRestrict.measurable.ennreal_ofReal)
  rw [← hinv, integral_map hci (hinv.symm ▸ hf)]
  simpa only [ν, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using
    integral_withDensity_eq_integral_toReal_smul₀ hρ
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun z ↦ f (c.symm z))

/-- Integrability on the original surface chart is equivalent to integrability
of the inverse-chart function multiplied by the genuine volume density. -/
theorem integrableOn_riemannianVolume_isothermal_iff (g : SmoothMetric M)
    (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ)
    (hσ : ContDiffOn ℝ ∞ σ c.target)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    (hmetric : ∀ z ∈ c.target, ∀ v w : ℂ,
      g.inner (c.symm z)
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm v))
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm w)) =
          Real.exp (2 * σ z) * inner ℝ v w)
    (f : M → ℝ)
    (hf : AEStronglyMeasurable f ((riemannianVolume g).restrict c.source)) :
    IntegrableOn f c.source (riemannianVolume g) ↔
      IntegrableOn (fun z ↦ Real.exp (2 * σ z) * f (c.symm z)) c.target := by
  let ν := ((volume : Measure ℂ).restrict c.target).withDensity
    (fun z ↦ ENNReal.ofReal (Real.exp (2 * σ z)))
  have hinv : ν.map c.symm = (riemannianVolume g).restrict c.source :=
    map_inverse_of_chart_map (riemannianVolume g) c _
      (map_riemannianVolume_isothermal g c σ hc hci hmetric)
  have hci : AEMeasurable c.symm ν :=
    (aemeasurable_restrict_of_measurable_subtype c.open_target.measurableSet
      c.symm.continuousOn.domRestrict.measurable).mono_ac
        (withDensity_absolutelyContinuous _ _)
  have hρ : AEMeasurable (fun z ↦ ENNReal.ofReal (Real.exp (2 * σ z)))
      ((volume : Measure ℂ).restrict c.target) :=
    aemeasurable_restrict_of_measurable_subtype c.open_target.measurableSet
      ((Real.continuous_exp.comp_continuousOn
        (hσ.continuousOn.const_mul 2)).domRestrict.measurable.ennreal_ofReal)
  change Integrable f ((riemannianVolume g).restrict c.source) ↔ _
  rw [← hinv, integrable_map_measure (hinv.symm ▸ hf) hci]
  simpa only [ν, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul,
    Function.comp_def, IntegrableOn] using
    (integrable_withDensity_iff_integrable_smul₀' hρ
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
      (g := fun z ↦ f (c.symm z)))

end CriticalPoint
