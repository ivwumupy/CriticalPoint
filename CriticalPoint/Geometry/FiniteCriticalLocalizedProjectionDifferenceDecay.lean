module

public import CriticalPoint.Geometry.SingularAuxiliaryMeasurability
public import CriticalPoint.Geometry.FiniteCriticalWeightedProjectionDifferenceBound
public import CriticalPoint.Analysis.MeasurableTensorChartBound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Weighted projection errors for finite critical sets

A uniform Lorentzian weighted-energy bound makes the actual weighted difference
between the auxiliary tensor and gradient projection tend to zero in every
fixed supported chart at exponent 3/2 as the eigenvalues diverge. Finite critical
sets suffice: local positive energy gives smoothness away from these sets,
and measurable tensor chart bounds transfer the intrinsic Hilbert--Schmidt
estimate to the genuine coordinate operator norm.

No Morse condition, regularity of the zero value, or logarithmic normalization
is used. The Lorentzian estimate remains an explicit analytic input.
-/

public section
open Bundle ContinuousLinearMap MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

section Ambient

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- The weighted auxiliary-minus-gradient projection is locally smooth off the
critical set, even when the energy vanishes at critical points. -/
theorem weighted_projection_difference_contMDiffAt_of_not_critical
    (u : M → ℝ) (lam : ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hlam : 0 < lam) {x : M} (hx : x ∉ criticalSet u) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        (auxiliaryTensorWeight (Real.log (energy lam (u y) (gradient u y))) •
          (auxiliaryTensor u lam y - gradientProjection u y))) x := by
  have hE : 0 < energy lam (u x) (gradient u x) :=
    (energy_pos_iff hlam).mpr (Or.inl (fun hg ↦ hx ((gradient_eq_zero_iff u x).mp hg)))
  have hv : ContMDiffAt model 𝓘(ℝ, ℝ) ∞
      (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x :=
    ((Real.contDiffAt_log).mpr hE.ne').contMDiffAt.comp x (energy_contMDiff u hu lam x)
  have hw : ContDiff ℝ ∞ auxiliaryTensorWeight :=
    (contDiff_const.add (contDiff_id.pow 2)).inv (fun s ↦ by positivity)
  exact (hw.contDiffAt.contMDiffAt.comp x hv).smul_section
    ((auxiliaryTensor_contMDiffAt u lam hu hE.ne').sub_section
      (gradientProjection_contMDiffAt u hu hx))

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- A finite critical set suffices for chart measurability of the literal
weighted projection difference. -/
theorem sectionChartMeasurable_weighted_projection_difference_of_finite_criticalSet
    (u : M → ℝ) (lam : ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hlam : 0 < lam) (hcrit : (criticalSet u).Finite) :
    SectionChartMeasurable (F := Plane →L[ℝ] Plane) (fun x ↦
      auxiliaryTensorWeight (Real.log (energy lam (u x) (gradient u x))) •
        (auxiliaryTensor u lam x - gradientProjection u x)) := by
  intro p
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
  let bad : Set e.baseSet := {x | (x : M) ∈ criticalSet u}
  have hbad : bad.Countable := hcrit.countable.preimage Subtype.val_injective
  apply ContinuousOn.measurable_of_countable_compl (s := badᶜ) _ (by simpa only [compl_compl])
  intro x hx
  have hc := (e.contMDiffAt_section_iff (IB := model) (n := ∞) x.property).mp
    (weighted_projection_difference_contMDiffAt_of_not_critical u lam hu hlam hx)
  exact (hc.continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt

end Ambient

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- A uniform genuine Lorentzian bound yields decay of the actual localized
weighted projection difference, allowing finite singular critical sets. -/
theorem tendsto_localized_weighted_projection_difference_eLpNorm_of_lorentzian_bound
    (g : SmoothMetric M) (D : ℝ) (hD : 0 ≤ D) (p : M) (χ : M → ℝ)
    (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hsource : tsupport χ ⊆ (extChartAt model p).source) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
      (∀ n, IsEigenfunction (u n) (lam n)) → (∀ n, 0 < lam n) →
      (∀ n, (criticalSet (u n)).Finite) →
      (∀ n, Integrable (fun x ↦ weightedLogEnergyGradient (u n) (lam n) x ^ 2 /
        (1 + Real.log (energy (lam n) (u n x) (gradient (u n) x)) ^ 2))
        (riemannianVolume g)) →
      (∀ n, (∫ x, weightedLogEnergyGradient (u n) (lam n) x ^ 2 /
        (1 + Real.log (energy (lam n) (u n x) (gradient (u n) x)) ^ 2)
        ∂riemannianVolume g) ≤ D) →
      Tendsto lam atTop atTop →
      let F : ℕ → Plane → (Plane →L[ℝ] Plane) := fun n z ↦
        chartScalarLocalization p χ z • endomorphismCoordinate p (fun x ↦
          auxiliaryTensorWeight (Real.log (energy (lam n) (u n x) (gradient (u n) x))) •
            (auxiliaryTensor (u n) (lam n) x - gradientProjection (u n) x)) z
      (∀ n, AEStronglyMeasurable (F n) volume) ∧
        Tendsto (fun n ↦ eLpNorm (F n) (3 / 2) volume) atTop (𝓝 0) := by
  let _finiteProjectionMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro u lam hu hlam hcrit hL hLD ht
  let T : ℕ → ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x := fun n x ↦
    auxiliaryTensorWeight (Real.log (energy (lam n) (u n x) (gradient (u n) x))) •
      (auxiliaryTensor (u n) (lam n) x - gradientProjection (u n) x)
  have hTm (n : ℕ) : SectionChartMeasurable (F := Plane →L[ℝ] Plane) (T n) :=
    sectionChartMeasurable_weighted_projection_difference_of_finite_criticalSet
      (u n) (lam n) (hu n).1 (hlam n) (hcrit n)
  have hFm (n : ℕ) : AEStronglyMeasurable
      (fun z ↦ chartScalarLocalization p χ z • endomorphismCoordinate p (T n) z) volume :=
    (measurable_localized_endomorphismCoordinate p χ hχ.continuous (T n) (hTm n)).aestronglyMeasurable
  refine ⟨hFm, ?_⟩
  obtain ⟨H, _hH, hHS⟩ := exists_weighted_projection_difference_bound_of_lorentzian_bound g D hD
  have hSm (n : ℕ) : AEStronglyMeasurable (tracefreeFieldMassNorm g (T n))
      (riemannianVolume g) :=
    (hHS (u n) (lam n) (hu n) (hlam n) (hcrit n) (hL n) (hLD n)
      (tracefreeBasis g)).1.aestronglyMeasurable
  have hSzero : Tendsto (fun n ↦ eLpNorm (tracefreeFieldMassNorm g (T n))
      (3 / 2) (riemannianVolume g)) atTop (𝓝 0) :=
    tendsto_weighted_projection_difference_eLpNorm_of_lorentzian_bound g D hD
      u lam hu hlam hcrit hL hLD ht (fun _ ↦ tracefreeBasis g)
  obtain ⟨C, _hC, hbound⟩ := exists_measurable_tensor_cutoff_lp_bound g p χ hχ hsource
    (3 / 2) (by
      apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).2
      norm_num) (by finiteness)
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hSzero
    (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) (fun n ↦ hbound (T n) (hTm n) (hSm n))

end CriticalPoint
