module

public import CriticalPoint.Geometry.WeightedAuxiliaryTensorEstimates
public import CriticalPoint.Spectral.TracefreeFieldData
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The original weighted auxiliary variational solution

For a fixed original smooth metric and critical-point count, the principal
`exists_uniform_weightedAuxiliary_variational_solution` gives one positive
constant before the original eigenfunction and eigenvalue. Every original
Morse eigenfunction with regular zero, eigenvalue at least one, and the given
critical-count bound has a native tracefree H1 solution of the literal smooth-test
variational equation with the weighted auxiliary tensor A and actual main
source G. Its H1 norm is bounded by that one constant. Both displayed original
scalar integral pairings are proved integrable. No normalization, extra
nonemptiness, given measurable field package, L2 datum, or estimate is assumed.

The actual tensor A is globally smooth. The actual main tangent source G is
smooth off the original finite critical set. Their canonical actual bundle
coordinates are therefore measurable, using continuity for A and native
measurability off a countable exceptional set for G. Proposition 3.5 with the
actual canonical metric orthonormal basis gives the intrinsic Hilbert–Schmidt
and tangent L2 guards and squared norm bounds. The proved actual-field Riesz
projection and variational solver then give the exact original-data equation
and a metric-only constant times those data norms. Combining the two constants
proves the uniform H1 bound.

The cohesive `weightedAuxiliaryTracefree` wrapper is pointwise the literal
original A, not a replacement tensor. Existing auxiliary self-adjointness and
trace-one identities and the actual rank-two tangent space show that it is a
native smooth symmetric tracefree section, for use in the subsequent equation.

This is precisely the variational first part of Gu–Yau,
`critical-points.pdf`, Theorem 3.6, equation (3.3), using Proposition 3.5. The
solution is still a native H1 completion element. Actual tensor realization and
the later L1-to-Lp error correction are separate steps; this theorem does not
claim the full remainder conclusion of Theorem 3.6.
-/

public section

open Bundle Set Filter MeasureTheory ContinuousLinearMap
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint.WeightedAuxiliaryVariational
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]
local instance : IsContMDiffRiemannianBundle model 1 Plane
    (TangentSpace model : M → Type _) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private lemma auxiliaryTensorWeight_smooth : ContDiff ℝ ∞ auxiliaryTensorWeight := by
  exact (contDiff_const.add (contDiff_id.pow 2)).inv (fun s ↦ by positivity)

private abbrev homSection (A : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) :=
  fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
    (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (A y)

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma identity_hom_smooth (x : M) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (homSection (fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace model y))) x := by
  let t := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (contMDiffAt_const (c := ContinuousLinearMap.id ℝ Plane)).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  rw [ContinuousLinearMap.inCoordinates_eq hy hy]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

private lemma logEnergy_smooth (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hlam : 0 < lam) (hreg : ZeroIsRegular u) :
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ Real.log (energy lam (u y) (gradient u y))) := by
  intro x
  exact ((Real.contDiffAt_log).mpr (energy_pos_on_surface hlam hreg x).ne').contMDiffAt.comp x
    (energy_contMDiff u hu lam x)

private lemma weightedAuxiliary_smooth (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hlam : 0 < lam) (hreg : ZeroIsRegular u) (x : M) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (homSection (weightedAuxiliaryTensor u lam)) x := by
  exact (auxiliaryTensorWeight_smooth.contDiffAt.contMDiffAt.comp x (logEnergy_smooth u lam hu hlam hreg x)).smul_section
    ((auxiliaryTensor_contMDiffAt u lam hu (energy_pos_on_surface hlam hreg x).ne').sub_section
      (contMDiffAt_const.smul_section (identity_hom_smooth x)))

private lemma main_field_smooth (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hlam : 0 < lam) (hreg : ZeroIsRegular u)
    {x : M} (hx : x ∉ criticalSet u) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ (auxiliaryDivergenceMain u lam y : TangentBundle model M)) x := by
  let v : M → ℝ := fun y ↦ Real.log (energy lam (u y) (gradient u y))
  have hv := logEnergy_smooth u lam hu hlam hreg
  have hV := gradient_contMDiff v hv x
  have hf := auxiliaryTensorWeight_smooth.contDiffAt.contMDiffAt.comp x (hv x)
  have hdf := (contDiff_infty_iff_deriv.mp auxiliaryTensorWeight_smooth).2.contDiffAt.contMDiffAt.comp x (hv x)
  have hQ := gradientProjection_contMDiffAt u hu hx
  exact (hdf.sub hf).smul_section (hQ.clm_bundle_apply hV) |>.sub_section
    ((hdf.div_const 2).smul_section hV)


variable [MeasurableSpace M] [BorelSpace M]

private lemma weightedAuxiliary_chartMeasurable (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hlam : 0 < lam) (hreg : ZeroIsRegular u) :
    SectionChartMeasurable (F := Plane →L[ℝ] Plane) (weightedAuxiliaryTensor u lam) := by
  intro p
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
  have hA : Continuous (homSection (weightedAuxiliaryTensor u lam)) :=
    (show ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (homSection (weightedAuxiliaryTensor u lam)) from
        fun x ↦ weightedAuxiliary_smooth u lam hu hlam hreg x).continuous
  exact (e.continuousOn.comp_continuous (hA.comp continuous_subtype_val)
    (fun x ↦ e.mem_source.mpr x.2)).snd.measurable

variable [T2Space M]

private lemma main_field_chartMeasurable (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hlam : 0 < lam) (hreg : ZeroIsRegular u)
    (hcrit : (criticalSet u).Finite) :
    SectionChartMeasurable (F := Plane) (auxiliaryDivergenceMain u lam) := by
  intro p
  let e := trivializationAt Plane (TangentSpace model : M → Type _) p
  let bad : Set e.baseSet := {x | (x : M) ∈ criticalSet u}
  have hbad : bad.Countable := hcrit.countable.preimage Subtype.val_injective
  apply ContinuousOn.measurable_of_countable_compl (s := badᶜ) _ (by simpa only [compl_compl])
  intro x hx
  have hc := (e.contMDiffAt_section_iff (IB := model) (n := ∞) x.property).mp
    (main_field_smooth u lam hu hlam hreg hx)
  exact (hc.continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt

end CriticalPoint.WeightedAuxiliaryVariational

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private lemma integral_norm_sq_eq_norm_toLp_sq
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : X → E} (hF : MemLp F 2 μ) :
    (∫ x, ‖F x‖ ^ 2 ∂μ) = ‖hF.toLp F‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The literal weighted auxiliary tensor as a native smooth symmetric
tracefree section of the original metric Hom bundle. -/
def weightedAuxiliaryTracefree (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsEigenfunction u lam → 0 < lam → ZeroIsRegular u → TracefreeSmooth g := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hu hlam hreg
  let A : TangentHomSmooth M :=
    { toFun := weightedAuxiliaryTensor u lam
      contMDiff_toFun := fun x ↦
        WeightedAuxiliaryVariational.weightedAuxiliary_smooth u lam hu.1 hlam hreg x }
  refine ⟨A, ?_, ?_⟩
  · intro x v w
    have hAdj : (weightedAuxiliaryTensor u lam x).adjoint = weightedAuxiliaryTensor u lam x := by
      simp only [weightedAuxiliaryTensor, map_smul, map_sub, ContinuousLinearMap.adjoint_id,
        auxiliaryTensor_adjoint u lam hu.1]
    change inner ℝ (weightedAuxiliaryTensor u lam x v) w =
      inner ℝ v (weightedAuxiliaryTensor u lam x w)
    rw [← hAdj, ContinuousLinearMap.adjoint_inner_left]
    rw [hAdj]
  · intro x
    have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
      change Module.finrank ℝ Plane = 2
      simp [Plane]
    change LinearMap.trace ℝ (TangentSpace model x)
      (auxiliaryTensorWeight (Real.log (energy lam (u x) (gradient u x))) •
        ((auxiliaryTensor u lam x).toLinearMap - (1 / 2 : ℝ) • LinearMap.id)) = 0
    rw [map_smul, map_sub, map_smul,
      trace_auxiliaryTensor u lam hu (energy_pos_on_surface hlam hreg x).ne',
      LinearMap.trace_id, hdim]
    norm_num

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The native smooth tracefree wrapper is pointwise the original literal tensor. -/
theorem weightedAuxiliaryTracefree_apply (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (hu : IsEigenfunction u lam) (hlam : 0 < lam) (hreg : ZeroIsRegular u) (x : M),
      (weightedAuxiliaryTracefree g u lam hu hlam hreg).1 x = weightedAuxiliaryTensor u lam x := by
  intros
  rfl

/-- The actual weighted Proposition3.5 data give the original smooth-test
variational equation and a uniform native H1 solution bound from original inputs. -/
theorem exists_uniform_weightedAuxiliary_variational_solution (g : SmoothMetric M) (N : ℕ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 1 ≤ lam →
      IsMorse u → ZeroIsRegular u → (criticalSet u).encard ≤ N →
      ∃ B : TracefreeH1 g, ‖B‖ ≤ C ∧ ∀ V : TracefreeSmooth g,
        Integrable (tracefreeFieldMassPair g (weightedAuxiliaryTensor u lam) V)
          (riemannianVolume g) ∧
        Integrable (tracefreeFieldDivergencePair g (auxiliaryDivergenceMain u lam) V)
          (riemannianVolume g) ∧
        tracefreeH1DivergenceForm g B (tracefreeSmoothToCompletion g .h1 V) =
          (∫ x, tracefreeFieldDivergencePair g (auxiliaryDivergenceMain u lam) V x
            ∂riemannianVolume g) +
          (∫ x, tracefreeFieldMassPair g (weightedAuxiliaryTensor u lam) V x
            ∂riemannianVolume g) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Cp, hCp, hprop⟩ := exists_uniform_weightedAuxiliaryTensor_bounds g N
  obtain ⟨Cs, hCs, hsolve⟩ := exists_unique_tracefreeFieldSolution g
  refine ⟨Cs * (2 * Cp), by positivity, ?_⟩
  intro u lam hu hlam hm hreg hN
  have hlpos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hcrit : (criticalSet u).Finite := finite_of_encard_le_coe hN
  have hA := WeightedAuxiliaryVariational.weightedAuxiliary_chartMeasurable u lam hu.1 hlpos hreg
  have hG := WeightedAuxiliaryVariational.main_field_chartMeasurable u lam hu.1 hlpos hreg hcrit
  obtain ⟨_hdiv, hA2, hG2, _hr, hAint, hGint, _hrint⟩ :=
    hprop u lam hu hlam hm hreg hN (tracefreeBasis g)
  have hLA : MemLp (tracefreeFieldMassNorm g (weightedAuxiliaryTensor u lam)) 2
      (riemannianVolume g) := hA2
  have hLG : MemLp (tracefreeFieldTangentNorm g (auxiliaryDivergenceMain u lam)) 2
      (riemannianVolume g) := hG2
  have hAnorm : ‖hLA.toLp _‖ ≤ Cp := by
    apply (sq_le_sq₀ (norm_nonneg _) hCp.le).mp
    rw [← integral_norm_sq_eq_norm_toLp_sq hLA]
    calc
      _ = ∫ x, ∑ i, ‖weightedAuxiliaryTensor u lam x (tracefreeBasis g x i)‖ ^ 2
          ∂riemannianVolume g := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp only [tracefreeFieldMassNorm]
        rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
      _ ≤ Cp ^ 2 := hAint
  have hGnorm : ‖hLG.toLp _‖ ≤ Cp := by
    apply (sq_le_sq₀ (norm_nonneg _) hCp.le).mp
    rw [← integral_norm_sq_eq_norm_toLp_sq hLG]
    simpa only [tracefreeFieldTangentNorm, Real.norm_eq_abs, abs_norm] using hGint
  obtain ⟨hpair, _hAm, _hGm, _hAu, _hGu, hunique, hbound⟩ :=
    hsolve (weightedAuxiliaryTensor u lam) (auxiliaryDivergenceMain u lam) hA hG hLA hLG
  obtain ⟨B, hB, _huniq⟩ := hunique
  refine ⟨B, ?_, fun V ↦ ⟨(hpair V).1, (hpair V).2.1, hB V⟩⟩
  exact ((hbound B hB).1).trans (mul_le_mul_of_nonneg_left (by linarith) hCs.le)

end CriticalPoint
