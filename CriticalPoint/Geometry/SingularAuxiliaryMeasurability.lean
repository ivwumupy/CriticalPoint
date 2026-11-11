module

public import CriticalPoint.Geometry.WeightedAuxiliaryTensorEstimates
public import CriticalPoint.Spectral.TracefreeFieldData
public import CriticalPoint.Geometry.GradientLocal
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Auxiliary fields with finitely many critical points

The actual weighted auxiliary tensor and its divergence main and error fields
are chart measurable when the scalar is smooth, its spectral parameter is
positive, and its critical set is finite. Neither Morse critical points nor
regularity of the zero value is assumed. Away from the critical set the gradient
is nonzero, hence the energy is positive. The local gradient smoothness theorem
therefore gives local smoothness of the logarithmic-energy gradient and of all
three original fields. Their chart coordinates extend measurably across the
finite exceptional set, regardless of their totalized values there.

This is the measurable-data prerequisite for the weak tensor correction in the
extension of Gu–Yau, Sections 2–3, to finite critical sets. It asserts no global
smoothness, integrability bound, or weak divergence identity at singular points.
-/

public section
open Bundle ContinuousLinearMap Filter Set
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private abbrev singularHomSection
    (A : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) :=
  fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
    (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (A y)

private lemma singular_weight_smooth : ContDiff ℝ ∞ auxiliaryTensorWeight := by
  exact (contDiff_const.add (contDiff_id.pow 2)).inv (fun s ↦ by positivity)

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma singular_identity_hom_smooth (x : M) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (singularHomSection (fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace model y))) x := by
  let t := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (contMDiffAt_const (c := ContinuousLinearMap.id ℝ Plane)).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  rw [ContinuousLinearMap.inCoordinates_eq hy hy]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma singular_energy_pos (u : M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {x : M} (hx : x ∉ criticalSet u) : 0 < energy lam (u x) (gradient u x) := by
  apply (energy_pos_iff hlam).mpr
  left
  exact fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)

/-- The original auxiliary fields are smooth at every noncritical point,
even if the energy vanishes elsewhere. -/
theorem auxiliary_fields_contMDiffAt_of_not_critical (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hlam : 0 < lam)
    {x : M} (hx : x ∉ criticalSet u) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        (weightedAuxiliaryTensor u lam y)) x ∧
    ContMDiffAt model model.tangent ∞
      (fun y ↦ (auxiliaryDivergenceMain u lam y : TangentBundle model M)) x ∧
    ContMDiffAt model model.tangent ∞
      (fun y ↦ (auxiliaryDivergenceError u lam y : TangentBundle model M)) x := by
  let v : M → ℝ := fun y ↦ Real.log (energy lam (u y) (gradient u y))
  have hE := (singular_energy_pos u hlam hx).ne'
  have hv : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ v x :=
    ((Real.contDiffAt_log).mpr hE).contMDiffAt.comp x (energy_contMDiff u hu lam x)
  have hV := gradient_contMDiffAt v hv
  have hf := singular_weight_smooth.contDiffAt.contMDiffAt.comp x hv
  have hdf := (contDiff_infty_iff_deriv.mp singular_weight_smooth).2.contDiffAt.contMDiffAt.comp x hv
  have hQ := gradientProjection_contMDiffAt u hu hx
  have hP := auxiliaryTensor_contMDiffAt u lam hu hE
  refine ⟨hf.smul_section (hP.sub_section
    (contMDiffAt_const.smul_section (singular_identity_hom_smooth x))), ?_, ?_⟩
  · exact (hdf.sub hf).smul_section (hQ.clm_bundle_apply hV) |>.sub_section
      ((hdf.div_const 2).smul_section hV)
  · exact ((hdf.sub hf).smul_section ((hP.sub_section hQ).clm_bundle_apply hV)).sub_section
      (((((gaussianCurvature_contMDiff x).mul hf).mul (hu x)).div₀
        (energy_contMDiff u hu lam x) hE).smul_section (gradient_contMDiff u hu x))

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- Finite critical sets suffice for chart measurability of the actual auxiliary
fields used in the weak tensor correction. -/
theorem sectionChartMeasurable_auxiliary_fields_of_finite_criticalSet
    (u : M → ℝ) (lam : ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hlam : 0 < lam) (hcrit : (criticalSet u).Finite) :
    SectionChartMeasurable (F := Plane →L[ℝ] Plane) (weightedAuxiliaryTensor u lam) ∧
    SectionChartMeasurable (F := Plane) (auxiliaryDivergenceMain u lam) ∧
    SectionChartMeasurable (F := Plane) (auxiliaryDivergenceError u lam) := by
  have hfields := fun {x : M} (hx : x ∉ criticalSet u) ↦
    auxiliary_fields_contMDiffAt_of_not_critical u lam hu hlam hx
  constructor
  · intro p
    let e := trivializationAt (Plane →L[ℝ] Plane)
      (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
    let bad : Set e.baseSet := {x | (x : M) ∈ criticalSet u}
    have hbad : bad.Countable := hcrit.countable.preimage Subtype.val_injective
    apply ContinuousOn.measurable_of_countable_compl (s := badᶜ) _ (by simpa only [compl_compl])
    intro x hx
    have hc := (e.contMDiffAt_section_iff (IB := model) (n := ∞) x.property).mp
      ((hfields hx).1)
    exact (hc.continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
  constructor
  · intro p
    let e := trivializationAt Plane (TangentSpace model : M → Type _) p
    let bad : Set e.baseSet := {x | (x : M) ∈ criticalSet u}
    have hbad : bad.Countable := hcrit.countable.preimage Subtype.val_injective
    apply ContinuousOn.measurable_of_countable_compl (s := badᶜ) _ (by simpa only [compl_compl])
    intro x hx
    have hc := (e.contMDiffAt_section_iff (IB := model) (n := ∞) x.property).mp
      ((hfields hx).2.1)
    exact (hc.continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
  · intro p
    let e := trivializationAt Plane (TangentSpace model : M → Type _) p
    let bad : Set e.baseSet := {x | (x : M) ∈ criticalSet u}
    have hbad : bad.Countable := hcrit.countable.preimage Subtype.val_injective
    apply ContinuousOn.measurable_of_countable_compl (s := badᶜ) _ (by simpa only [compl_compl])
    intro x hx
    have hc := (e.contMDiffAt_section_iff (IB := model) (n := ∞) x.property).mp
      ((hfields hx).2.2)
    exact (hc.continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt

end CriticalPoint
