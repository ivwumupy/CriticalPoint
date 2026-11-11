module

public import CriticalPoint.Geometry.EnergyGradientQuotientBound
public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# Fixed-function finiteness of the actual weighted logarithmic-energy gradient

For the actual energy `E = ‖grad u‖² + lam*u²`, define the nonnegative scalar
`A = sqrt(‖grad E‖² / (E * ‖grad u‖²))` using totalized real division. On a compact
Hausdorff smooth Borel surface, `lam > 0` and regularity of zero make `E` positive.
The proved fixed-function bound for `‖grad E‖² / ‖grad u‖²`, together with a compact
bound for the continuous reciprocal of `E`, bounds `A`. Squared gradient lengths
are continuous by actual energy calculus, so measurable division and square root
make `A` measurable even at critical points. Finite actual Riemannian volume then
gives `MemLp A p` for every exponent, including infinity and zero.

The actual scalar log chain rule and Riesz duality identify `grad(log E)` with
`E⁻¹ • grad E`. Square-root algebra identifies `A` with the paper's weighted length
`sqrt(E) / ‖grad u‖ * ‖grad(log E)‖`, including the totalized critical points. This
weighted length dominates `‖grad(log E)‖`: away from critical points use `E ≥ ‖grad u‖²`,
and at critical points use the actual energy-gradient formula to prove vanishing.
All gradients, norms, bundle instances, and volume belong to the same original metric.

Source: Gu–Yau, `critical-points.pdf`, Proposition 2.3 and the finite-norm absorption
in Proposition 2.4. This is fixed-function finiteness, not a critical-count-uniform
estimate or an absorption inequality. No eigenfunction, Morse, nonempty, or connectedness
hypothesis is added. Bounding the reciprocal avoids selecting a minimum point when the
surface is empty.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

section Metric

variable [RiemannianBundle (TangentSpace model : M → Type _)]

/-- The actual source weighted logarithmic-energy length, with totalized real division. -/
@[expose] public def weightedLogEnergyGradient (u : M → ℝ) (lam : ℝ) (x : M) : ℝ :=
  Real.sqrt (‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
    (energy lam (u x) (gradient u x) * ‖gradient u x‖ ^ 2))

public theorem weightedLogEnergyGradient_nonneg (u : M → ℝ) (lam : ℝ) (x : M) :
    0 ≤ weightedLogEnergyGradient u lam x := Real.sqrt_nonneg _

/-- The quotient-factor spelling has exactly the same critical-point totalization. -/
public theorem weightedLogEnergyGradient_eq_sqrt_quotient (u : M → ℝ) (lam : ℝ) (x : M) :
    weightedLogEnergyGradient u lam x =
      Real.sqrt ((‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
        ‖gradient u x‖ ^ 2) / energy lam (u x) (gradient u x)) := by
  simp only [weightedLogEnergyGradient, div_div, mul_comm]

public theorem weightedLogEnergyGradient_sq (u : M → ℝ) (lam : ℝ)
    (hlam : 0 < lam) (hreg : ZeroIsRegular u) (x : M) :
    weightedLogEnergyGradient u lam x ^ 2 =
      ‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
        (energy lam (u x) (gradient u x) * ‖gradient u x‖ ^ 2) := by
  exact Real.sq_sqrt (div_nonneg (sq_nonneg _)
    (mul_nonneg (energy_pos_on_surface hlam hreg x).le (sq_nonneg _)))

variable [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem weightedLogEnergy_gradient_log (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ)
    (hlam : 0 < lam) (hreg : ZeroIsRegular u) (x : M) :
    gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x =
      (energy lam (u x) (gradient u x))⁻¹ •
        gradient (fun y ↦ energy lam (u y) (gradient u y)) x := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu lam
  have hpos : 0 < E x := energy_pos_on_surface hlam hreg x
  change gradient (fun y ↦ Real.log (E y)) x = (E x)⁻¹ • gradient E x
  apply ext_inner_right ℝ
  intro v
  have hleft : inner ℝ (gradient (fun y ↦ Real.log (E y)) x) v =
      mvfderiv model (fun y ↦ Real.log (E y)) x v := InnerProductSpace.toDual_symm_apply
  have hright : inner ℝ (gradient E x) v = mvfderiv model E x v :=
    InnerProductSpace.toDual_symm_apply
  rw [hleft, real_inner_smul_left, hright]
  change mvfderiv model (Real.log ∘ E) x v = _
  rw [mvfderiv_comp x (Real.hasDerivAt_log hpos.ne').differentiableAt.mdifferentiableAt
    (hE.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ Real.log (E x) (mvfderiv model E x v) = _
  rw [(Real.hasDerivAt_log hpos.ne').hasFDerivAt.fderiv]
  change mvfderiv model E x v * (E x)⁻¹ = (E x)⁻¹ * mvfderiv model E x v
  exact mul_comm _ _

/-- Equality with the genuine source weighted gradient length, also at critical points. -/
public theorem weightedLogEnergyGradient_eq_source (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ)
    (hlam : 0 < lam) (hreg : ZeroIsRegular u) (x : M) :
    weightedLogEnergyGradient u lam x =
      Real.sqrt (energy lam (u x) (gradient u x)) / ‖gradient u x‖ *
        ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖ := by
  have hpos := energy_pos_on_surface hlam hreg x
  rw [weightedLogEnergyGradient, weightedLogEnergy_gradient_log u hu lam hlam hreg x,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    Real.sqrt_div (sq_nonneg _) _, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul hpos.le _, Real.sqrt_sq (norm_nonneg _)]
  have hs : Real.sqrt (energy lam (u x) (gradient u x)) *
      (energy lam (u x) (gradient u x))⁻¹ =
      (Real.sqrt (energy lam (u x) (gradient u x)))⁻¹ := by
    simpa only [div_eq_mul_inv] using
      (Real.sqrt_div_self (x := energy lam (u x) (gradient u x)))
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [← hs]
  ring

/-- The weighted length dominates the actual logarithmic-energy gradient. At critical
points the genuine energy-gradient formula supplies its vanishing; no division is canceled. -/
public theorem norm_gradient_logEnergy_le_weightedLogEnergyGradient (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ)
    (hlam : 0 < lam) (hreg : ZeroIsRegular u) (x : M) :
    ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖ ≤
      weightedLogEnergyGradient u lam x := by
  by_cases hz : gradient u x = 0
  · have hEz : gradient (fun y ↦ energy lam (u y) (gradient u y)) x = 0 := by
      rw [gradient_energy u hu lam x, hz]
      simp only [map_zero, smul_zero, add_zero]
    rw [weightedLogEnergy_gradient_log u hu lam hlam hreg x, hEz, smul_zero, norm_zero]
    exact weightedLogEnergyGradient_nonneg u lam x
  · rw [weightedLogEnergyGradient_eq_source u hu lam hlam hreg x]
    have hnorm : 0 < ‖gradient u x‖ := norm_pos_iff.mpr hz
    have hEbound : ‖gradient u x‖ ≤ Real.sqrt (energy lam (u x) (gradient u x)) := by
      calc
        _ = Real.sqrt (‖gradient u x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt
          (le_add_of_nonneg_right (mul_nonneg hlam.le (sq_nonneg (u x))))
    have hweight : 1 ≤ Real.sqrt (energy lam (u x) (gradient u x)) / ‖gradient u x‖ :=
      (le_div_iff₀ hnorm).2 (by simpa only [one_mul] using hEbound)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hweight
      (norm_nonneg (gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x))

private theorem weightedLogEnergy_normSq_gradient_continuous (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) :
    Continuous (fun x ↦ ‖gradient u x‖ ^ 2) := by
  simpa only [energy, zero_mul, add_zero] using (energy_contMDiff u hu 0).continuous

private theorem weightedLogEnergyGradient_measurable [MeasurableSpace M] [BorelSpace M]
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ) :
    Measurable (weightedLogEnergyGradient u lam) := by
  have hN := (weightedLogEnergy_normSq_gradient_continuous
    (fun y ↦ energy lam (u y) (gradient u y)) (energy_contMDiff u hu lam)).measurable
  have hD := (weightedLogEnergy_normSq_gradient_continuous u hu).measurable
  have hE := (energy_contMDiff u hu lam).continuous.measurable
  exact Real.continuous_sqrt.measurable.comp (hN.div (hE.mul hD))

private theorem exists_bound_weightedLogEnergyGradient [CompactSpace M]
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ)
    (hlam : 0 < lam) (hreg : ZeroIsRegular u) :
    ∃ B : ℝ, ∀ x : M, ‖weightedLogEnergyGradient u lam x‖ ≤ B := by
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  have hE : Continuous E := (energy_contMDiff u hu lam).continuous
  have hpos : ∀ x, 0 < E x := fun x ↦ energy_pos_on_surface hlam hreg x
  have hInv : Continuous (fun x ↦ (E x)⁻¹) := hE.inv₀ (fun x ↦ (hpos x).ne')
  obtain ⟨B, hB⟩ := (isCompact_range hInv).bddAbove
  obtain ⟨C, hC0, hC⟩ := exists_bound_energyGradient_quotient u hu lam
  refine ⟨Real.sqrt (C * max B 0), fun x ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (weightedLogEnergyGradient_nonneg u lam x)]
  apply Real.sqrt_le_sqrt
  change ‖gradient E x‖ ^ 2 / (E x * ‖gradient u x‖ ^ 2) ≤ C * max B 0
  calc
    _ = (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2) * (E x)⁻¹ := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ C * (E x)⁻¹ := mul_le_mul_of_nonneg_right (hC x) (inv_nonneg.mpr (hpos x).le)
    _ ≤ C * max B 0 := mul_le_mul_of_nonneg_left
      ((hB (mem_range_self x)).trans (le_max_left B 0)) hC0

end Metric

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The actual weighted logarithmic-energy length belongs to every `Lᵖ`, including
`L∞`, for one fixed smooth function with positive energy on the original compact surface. -/
public theorem memLp_weightedLogEnergyGradient (g : SmoothMetric M) (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ)
    (hlam : 0 < lam) (hreg : ZeroIsRegular u) (p : ENNReal) :
    letI _weightedLogEnergyMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    MemLp (weightedLogEnergyGradient u lam) p (riemannianVolume g) := by
  let _weightedLogEnergyMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨B, hB⟩ := exists_bound_weightedLogEnergyGradient u hu lam hlam hreg
  exact MemLp.of_bound (weightedLogEnergyGradient_measurable u hu lam).aestronglyMeasurable B
    (Filter.Eventually.of_forall hB)

end CriticalPoint
