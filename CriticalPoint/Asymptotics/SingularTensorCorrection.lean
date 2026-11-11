module

public import CriticalPoint.Geometry.SingularAuxiliaryEstimates
public import CriticalPoint.Spectral.WeakTracefreeCorrectionLp
public import CriticalPoint.Geometry.SingularAuxiliaryDivergence
public import CriticalPoint.Geometry.SingularTensorWeakDivergence
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Intrinsic correction for auxiliary tensors with finite critical sets

Uniform Lorentzian energy control gives actual auxiliary and main-term L²
bounds and a remainder L¹ bound of order lambda to the negative one half.
The weak tracefree solver then constructs one H¹ correction and one actual
mass representative that satisfy the error estimates at every 1 < p < 2.
The metric, energy, auxiliary field and volume remain the original objects.

Finite-singularity removal proves the source decomposition as a genuine weak
divergence identity; only the Lorentzian energy estimate remains an explicit
input. This module extends the tensor-correction step of Gu–Yau §3 to possibly
singular logarithmic energies.
-/

public section
open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint
open TracefreeCorrectionLpReview
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private theorem auxiliary_totalDivergence_integrable (g : SmoothMetric M)
    (u : M → ℝ) (lam : ℝ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsEigenfunction u lam → 0 < lam → (criticalSet u).Finite →
    MemLp (fun x ↦ ‖auxiliaryDivergenceMain u lam x‖) 2 (riemannianVolume g) →
    Integrable (fun x ↦ ‖auxiliaryDivergenceError u lam x‖) (riemannianVolume g) →
    Integrable (fun x ↦ ‖auxiliaryDivergenceMain u lam x +
      auxiliaryDivergenceError u lam x‖) (riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hu hlam hS hG hr
  have hm : Measurable (fun x ↦ ‖auxiliaryDivergenceMain u lam x +
      auxiliaryDivergenceError u lam x‖) := by
    apply ContinuousOn.measurable_of_countable_compl (s := (criticalSet u)ᶜ) _
      (by simpa only [compl_compl] using hS.countable)
    intro x hx
    have hl := auxiliary_fields_contMDiffAt_of_not_critical u lam hu.1 hlam hx
    have hsum := hl.2.1.add_section hl.2.2
    have hn := (hsum.inner_bundle hsum).continuousAt.sqrt
    apply ContinuousAt.continuousWithinAt
    simpa only [← norm_eq_sqrt_real_inner, Pi.add_apply] using hn
  apply ((hG.integrable (by norm_num)).add hr).mono' hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact norm_add_le _ _


private lemma integral_norm_sq_eq_norm_toLp_sq
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : X → E} (hF : MemLp F 2 μ) :
    (∫ x, ‖F x‖ ^ 2 ∂μ) = ‖hF.toLp F‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- The actual weighted auxiliary tensor has its source decomposition as global
weak divergence, with no defect at the finite critical set. -/
theorem hasWeakEndomorphismDivergence_weightedAuxiliaryTensor_of_finite_criticalSet
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsEigenfunction u lam → 0 < lam → (criticalSet u).Finite →
    MemLp (tracefreeFieldMassNorm g (weightedAuxiliaryTensor u lam)) 2 (riemannianVolume g) →
    MemLp (fun x ↦ ‖auxiliaryDivergenceMain u lam x‖) 2 (riemannianVolume g) →
    Integrable (fun x ↦ ‖auxiliaryDivergenceError u lam x‖) (riemannianVolume g) →
    HasWeakEndomorphismDivergence g (weightedAuxiliaryTensor u lam)
      (fun x ↦ auxiliaryDivergenceMain u lam x + auxiliaryDivergenceError u lam x) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hu hlam hS hLA hLG hr
  classical
  refine hasWeakEndomorphismDivergence_of_finite_singularities_l2 g hS.toFinset
    (weightedAuxiliaryTensor u lam)
    (fun x ↦ auxiliaryDivergenceMain u lam x + auxiliaryDivergenceError u lam x) ?_ hLA
    (auxiliary_totalDivergence_integrable g u lam hu hlam hS hLG hr) ?_
  · intro x hx
    have hx' : x ∉ criticalSet u := by simpa only [Set.Finite.mem_toFinset] using hx
    exact (auxiliary_fields_contMDiffAt_of_not_critical u lam hu.1 hlam hx').1
  · intro x hx
    have hx' : x ∉ criticalSet u := by simpa only [Set.Finite.mem_toFinset] using hx
    exact endomorphismDivergence_weightedAuxiliaryTensor_of_not_critical u lam hu hlam hx'

/-- Uniform intrinsic tensor correction once the genuine weak divergence
identity has been established. -/
private theorem exists_singular_weightedAuxiliary_correction_of_weak_divergence
    (g : SmoothMetric M) (D : ℝ) (hD : 0 ≤ D) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ H : ℝ, 0 < H ∧ ∃ Cp : ℝ → ℝ,
      (∀ p : ℝ, 1 < p → p < 2 → 0 < Cp p) ∧
      ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 1 ≤ lam →
        (criticalSet u).Finite →
        let L : M → ℝ := fun x ↦ weightedLogEnergyGradient u lam x ^ 2 /
          (1 + Real.log (energy lam (u x) (gradient u x)) ^ 2)
        Integrable L (riemannianVolume g) →
        (∫ x, L x ∂riemannianVolume g) ≤ D →
        HasWeakEndomorphismDivergence g (weightedAuxiliaryTensor u lam)
          (fun x ↦ auxiliaryDivergenceMain u lam x + auxiliaryDivergenceError u lam x) →
        ∃ B : TracefreeH1 g,
          ∃ T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
            MassRepresentative g (tracefreeH1Mass g B) T ∧
            (∀ V : TracefreeSmooth g,
              Integrable (tracefreeFieldDivergencePair g (auxiliaryDivergenceMain u lam) V)
                (riemannianVolume g) ∧
              Integrable (tracefreeFieldMassPair g (weightedAuxiliaryTensor u lam) V)
                (riemannianVolume g) ∧
              tracefreeH1DivergenceForm g B (tracefreeSmoothToCompletion g .h1 V) =
                (∫ x, tracefreeFieldDivergencePair g (auxiliaryDivergenceMain u lam) V x
                  ∂riemannianVolume g) +
                (∫ x, tracefreeFieldMassPair g (weightedAuxiliaryTensor u lam) V x
                  ∂riemannianVolume g)) ∧
            ‖B‖ ≤ H ∧
            ∀ p : ℝ, 1 < p → p < 2 →
              eLpNorm (tracefreeFieldMassNorm g (fun x ↦ weightedAuxiliaryTensor u lam x - T x))
                (ENNReal.ofReal p) (riemannianVolume g) ≤
                ENNReal.ofReal (Cp p / Real.sqrt lam) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨C, hC, hbound⟩ := weightedAuxiliaryTensor_bounds_of_lorentzian_estimate g D hD
  obtain ⟨CH, hCH, Cp, hCp, hsolve⟩ := exists_weak_tracefree_correction_lp g
  refine ⟨CH * (2 * C), by positivity, fun p ↦ Cp p * C,
    fun p hp hp2 ↦ mul_pos (hCp p hp hp2) hC, ?_⟩
  intro u lam hu hlam hS
  dsimp only
  intro hL hLD hdiv
  have hlpos : 0 < lam := zero_lt_one.trans_le hlam
  obtain ⟨hA, hG, _hr⟩ :=
    sectionChartMeasurable_auxiliary_fields_of_finite_criticalSet u lam hu.1 hlpos hS
  obtain ⟨hA2, hG2, hr1, hAint, hGint, hrint⟩ :=
    hbound u lam hu hlam hS hL hLD (tracefreeBasis g)
  have hLA : MemLp (tracefreeFieldMassNorm g (weightedAuxiliaryTensor u lam)) 2
      (riemannianVolume g) := hA2
  have hLG : MemLp (tracefreeFieldTangentNorm g (auxiliaryDivergenceMain u lam)) 2
      (riemannianVolume g) := hG2
  have hTA : IsTracefreeAE g (weightedAuxiliaryTensor u lam) :=
    weightedAuxiliaryTensor_symmetric_tracefree_ae g u lam hu hlpos hS
  have hAnorm : (eLpNorm (tracefreeFieldMassNorm g (weightedAuxiliaryTensor u lam)) 2
      (riemannianVolume g)).toReal ≤ C := by
    rw [← Lp.norm_toLp _ hLA]
    apply (sq_le_sq₀ (norm_nonneg _) hC.le).mp
    rw [← integral_norm_sq_eq_norm_toLp_sq hLA]
    calc
      _ = ∫ x, ∑ i, ‖weightedAuxiliaryTensor u lam x (tracefreeBasis g x i)‖ ^ 2
          ∂riemannianVolume g := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp only [tracefreeFieldMassNorm]
        rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
      _ ≤ C ^ 2 := hAint
  have hGnorm : (eLpNorm (tracefreeFieldTangentNorm g (auxiliaryDivergenceMain u lam)) 2
      (riemannianVolume g)).toReal ≤ C := by
    rw [← Lp.norm_toLp _ hLG]
    apply (sq_le_sq₀ (norm_nonneg _) hC.le).mp
    rw [← integral_norm_sq_eq_norm_toLp_sq hLG]
    simpa only [tracefreeFieldTangentNorm, Real.norm_eq_abs, abs_norm] using hGint
  obtain ⟨B, T, hT, hBV, hBH, herror⟩ := hsolve
    (weightedAuxiliaryTensor u lam) (auxiliaryDivergenceMain u lam) (auxiliaryDivergenceError u lam)
    hA hLA hTA hG hLG hr1 hdiv
  obtain ⟨_, _, hfield⟩ := exists_unique_tracefreeFieldSolution g
  have hpair := (hfield (weightedAuxiliaryTensor u lam) (auxiliaryDivergenceMain u lam)
    hA hG hLA hLG).1
  refine ⟨B, T, hT, fun V ↦ ⟨(hpair V).2.1, (hpair V).1, hBV V⟩, ?_, ?_⟩
  · apply hBH.trans
    apply mul_le_mul_of_nonneg_left _ hCH.le
    linarith
  · intro p hp hp2
    apply (herror p hp hp2).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Cp p * (C / Real.sqrt lam) :=
        mul_le_mul_of_nonneg_left hrint (hCp p hp hp2).le
      _ = _ := by ring

/-- One uniform H¹ correction and actual mass representative control every
intrinsic subcritical error for finite-critical eigenfunctions. The Lorentzian
energy estimate is explicit; weak divergence is derived by finite-singularity removal. -/
theorem exists_singular_weightedAuxiliary_correction
    (g : SmoothMetric M) (D : ℝ) (hD : 0 ≤ D) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ H : ℝ, 0 < H ∧ ∃ Cp : ℝ → ℝ,
      (∀ p : ℝ, 1 < p → p < 2 → 0 < Cp p) ∧
      ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 1 ≤ lam →
        (criticalSet u).Finite →
        let L : M → ℝ := fun x ↦ weightedLogEnergyGradient u lam x ^ 2 /
          (1 + Real.log (energy lam (u x) (gradient u x)) ^ 2)
        Integrable L (riemannianVolume g) →
        (∫ x, L x ∂riemannianVolume g) ≤ D →
        ∃ B : TracefreeH1 g,
          ∃ T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
            MassRepresentative g (tracefreeH1Mass g B) T ∧
            (∀ V : TracefreeSmooth g,
              Integrable (tracefreeFieldDivergencePair g (auxiliaryDivergenceMain u lam) V)
                (riemannianVolume g) ∧
              Integrable (tracefreeFieldMassPair g (weightedAuxiliaryTensor u lam) V)
                (riemannianVolume g) ∧
              tracefreeH1DivergenceForm g B (tracefreeSmoothToCompletion g .h1 V) =
                (∫ x, tracefreeFieldDivergencePair g (auxiliaryDivergenceMain u lam) V x
                  ∂riemannianVolume g) +
                (∫ x, tracefreeFieldMassPair g (weightedAuxiliaryTensor u lam) V x
                  ∂riemannianVolume g)) ∧
            ‖B‖ ≤ H ∧
            ∀ p : ℝ, 1 < p → p < 2 →
              eLpNorm (tracefreeFieldMassNorm g (fun x ↦ weightedAuxiliaryTensor u lam x - T x))
                (ENNReal.ofReal p) (riemannianVolume g) ≤
                ENNReal.ofReal (Cp p / Real.sqrt lam) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨H, hH, Cp, hCp, hsolve⟩ :=
    exists_singular_weightedAuxiliary_correction_of_weak_divergence g D hD
  refine ⟨H, hH, Cp, hCp, ?_⟩
  intro u lam hu hlam hS
  dsimp only
  intro hL hLD
  obtain ⟨C, _hC, hbound⟩ := weightedAuxiliaryTensor_bounds_of_lorentzian_estimate g D hD
  obtain ⟨hLA, hLG, hr, _⟩ := hbound u lam hu hlam hS hL hLD (tracefreeBasis g)
  exact hsolve u lam hu hlam hS hL hLD
    (hasWeakEndomorphismDivergence_weightedAuxiliaryTensor_of_finite_criticalSet
      g u lam hu (zero_lt_one.trans_le hlam) hS hLA hLG hr)

end CriticalPoint
