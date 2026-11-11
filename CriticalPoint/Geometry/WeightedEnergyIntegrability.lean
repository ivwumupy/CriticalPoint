module

public import CriticalPoint.Geometry.EnergyGradientQuotientBound
public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of continuously weighted energy-gradient quotients

For one smooth real function on a compact Hausdorff smooth Borel surface and
any real parameter, the actual totalized quotient `‖grad E‖² / ‖grad u‖²` is
integrable for the original metric's Riemannian volume after multiplication by
any continuous real weight. The weight may have either sign. No eigenfunction,
Morse, regular-zero, positive-parameter, nonempty or connectedness hypothesis
is required, and no continuity at the critical set is asserted.

The squared gradient length is the zero-parameter energy, hence continuous
by actual smooth energy calculus, even where the gradient is zero. Measurable
real division therefore makes the totalized quotient measurable. Its proved
fixed-function nonnegative bound and actual finite volume give integrability
by domination. Compactness bounds the continuous multiplier, and the native
bounded-multiplier theorem finishes. All gradients, norms, actions and volume
are those of the one explicit original metric.

Source: the integrability required by Gu–Yau, Eq.(2.6), using the fixed-function
energy-gradient quotient bound derived from Eq.(2.3). This is qualitative L1
control for cutoff limits, not a critical-count-uniform estimate, a weighted
Green/divergence identity, or either final theorem.
-/

open Bundle MeasureTheory Set
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem weightedEnergy_normSq_gradient_continuous
    [RiemannianBundle (TangentSpace model : M → Type _)]
    [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) :
    Continuous (fun x ↦ ‖gradient u x‖ ^ 2) := by
  simpa only [energy, zero_mul, add_zero] using (energy_contMDiff u hu 0).continuous

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- Any continuous signed weight times the actual totalized energy-gradient
quotient is integrable for the original metric's volume, for every real parameter. -/
public theorem integrable_weighted_energyGradient_quotient
    (g : SmoothMetric M) (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (lam : ℝ) (w : M → ℝ) (hw : Continuous w) :
    letI _weightedEnergyMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    Integrable (fun x ↦ w x *
      (‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
        ‖gradient u x‖ ^ 2)) (riemannianVolume g) := by
  let _weightedEnergyMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hN := (weightedEnergy_normSq_gradient_continuous
    (fun y ↦ energy lam (u y) (gradient u y)) (energy_contMDiff u hu lam)).measurable
  have hD := (weightedEnergy_normSq_gradient_continuous u hu).measurable
  obtain ⟨C, _, hC⟩ := exists_bound_energyGradient_quotient u hu lam
  have hQ : Integrable (fun x ↦
      ‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
        ‖gradient u x‖ ^ 2) (riemannianVolume g) := by
    apply (integrable_const C).mono' (hN.div hD).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hC x
  obtain ⟨B, hB⟩ := (isCompact_range hw.norm).bddAbove
  exact hQ.bdd_mul hw.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ hB (mem_range_self x))

end CriticalPoint
