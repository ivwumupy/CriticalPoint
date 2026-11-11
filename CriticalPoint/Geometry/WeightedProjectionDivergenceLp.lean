module

public import CriticalPoint.Geometry.WeightedProjectionDivergence
public import CriticalPoint.Geometry.NormalizedLogEnergyLpEstimates
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All-exponent weak divergence bounds for the weighted complementary projection

For a normalized Morse eigenfunction on a compact connected smooth Borel surface
with its given smooth metric, put `v = log E` and
`W = ‖gradient u‖ / sqrt(E) • (id - gradientProjection u)`. This module proves
Corollary 3.2 for every real `1 ≤ p < 2`: a positive constant depending only on
p, the critical-point bound and the metric bounds the actual divergence of W
in Lp. The theorem also includes the regular-point complementary-projection
equation and the global weak identity against every smooth tangent test field,
with integrability of both test pairings. The eigenvalue is merely positive;
zero is regular, and the original-volume mean of v vanishes.

The public pointwise divergence formula splits div W into orthogonal components
in the ranges of Q and id-Q. Self-adjointness and idempotence of the actual Q
give `‖div W‖ ≤ weightedLogEnergyGradient u lam / 2` away from the finite
critical set. That set has zero Riemannian volume, so the all-exponent bound of
Proposition 2.4 gives the claimed Lp estimate, including p = 1. The previously
proved finite-singularity extension supplies measurability and the weak identity;
only the pointwise majorant and the all-exponent estimate supply the new norm
bound. Applying id-Q to the public divergence formula gives the source equation.
All norms, gradients, Levi-Civita operators and integrals use the literal metric
bundle `⟨g.toRiemannianMetric⟩` and its original `riemannianVolume g`.

Source: Gu–Yau, `critical-points.pdf`, Corollary 3.2, pp. 8–9, and Proposition 2.4,
p. 5. This supplies the full exponent range for the weighted-projection step in
the transverse-rigidity argument and final source coverage.
-/

open Bundle ContinuousLinearMap Filter MeasureTheory Set
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

section Pointwise

variable [RiemannianBundle (TangentSpace model : M → Type _)]

private lemma projection_parts (u : M → ℝ) (x : M) (v : TangentSpace model x) :
    inner ℝ ((ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x) v)
      (gradientProjection u x v) = 0 ∧
    ‖(ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x) v‖ ^ 2 +
      ‖gradientProjection u x v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hfix : gradientProjection u x (gradientProjection u x v) = gradientProjection u x v :=
    congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A v)
      (gradientProjection_idempotent u x)
  have hinner : inner ℝ v (gradientProjection u x v) = ‖gradientProjection u x v‖ ^ 2 := by
    calc
      inner ℝ v (gradientProjection u x v) =
          inner ℝ v ((gradientProjection u x).adjoint (gradientProjection u x v)) := by
            rw [gradientProjection_adjoint, hfix]
      _ = inner ℝ (gradientProjection u x v) (gradientProjection u x v) :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = _ := real_inner_self_eq_norm_sq _
  simp only [sub_apply, ContinuousLinearMap.id_apply]
  constructor
  · rw [inner_sub_left, hinner, real_inner_self_eq_norm_sq, sub_self]
  · rw [norm_sub_sq_real, hinner]
    ring

variable [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance projectionLpMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private lemma norm_divergence_le
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam)
    (hlam : 0 < lam) (hreg : ZeroIsRegular u) {x : M} (hx : x ∉ criticalSet u) :
    ‖endomorphismDivergence (weightedComplementaryProjection u lam) x‖ ≤
      weightedLogEnergyGradient u lam x / 2 := by
  let E := energy lam (u x) (gradient u x)
  let r := ‖gradient u x‖
  let s := Real.sqrt E
  let v := gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x
  let P := ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x
  let f := r / (2 * s)
  let c := s / (2 * r)
  have hrpos : 0 < r := norm_pos_iff.mpr (fun h ↦ hx ((gradient_eq_zero_iff u x).mp h))
  have hEpos : 0 < E := energy_pos_on_surface hlam hreg x
  have hspos : 0 < s := Real.sqrt_pos.mpr hEpos
  have hf : 0 ≤ f := div_nonneg hrpos.le (by positivity)
  have hc : 0 ≤ c := div_nonneg hspos.le (by positivity)
  have hsq : r ^ 2 ≤ s ^ 2 := by
    rw [Real.sq_sqrt hEpos.le]
    exact le_add_of_nonneg_right (mul_nonneg hlam.le (sq_nonneg (u x)))
  have hfc : f ≤ c := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * s) (by positivity : 0 < 2 * r)).mpr
    nlinarith
  have hfcSq : f ^ 2 ≤ c ^ 2 := (sq_le_sq₀ hf hc).mpr hfc
  obtain ⟨horth, hparts⟩ := projection_parts u x v
  change inner ℝ (P v) (gradientProjection u x v) = 0 at horth
  have hD : endomorphismDivergence (weightedComplementaryProjection u lam) x =
      (-f) • P v + c • gradientProjection u x v :=
    divergence_weightedComplementaryProjection u lam hu hx hEpos
  have hDsq : ‖endomorphismDivergence (weightedComplementaryProjection u lam) x‖ ^ 2 =
      f ^ 2 * ‖P v‖ ^ 2 + c ^ 2 * ‖gradientProjection u x v‖ ^ 2 := by
    rw [hD, norm_add_sq_real]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq,
      real_inner_smul_left, real_inner_smul_right, horth, mul_zero, add_zero]
  have hmajor : ‖endomorphismDivergence (weightedComplementaryProjection u lam) x‖ ^ 2 ≤
      c ^ 2 * ‖v‖ ^ 2 := by
    rw [hDsq]
    have hmul := mul_nonneg (sub_nonneg.mpr hfcSq) (sq_nonneg ‖P v‖)
    change ‖P v‖ ^ 2 + ‖gradientProjection u x v‖ ^ 2 = ‖v‖ ^ 2 at hparts
    nlinarith
  apply (sq_le_sq₀ (norm_nonneg _)
    (div_nonneg (weightedLogEnergyGradient_nonneg u lam x) (by norm_num))).mp
  rw [weightedLogEnergyGradient_eq_source u hu.1 lam hlam hreg x]
  change _ ≤ (s / r * ‖v‖ / 2) ^ 2
  calc
    _ ≤ c ^ 2 * ‖v‖ ^ 2 := hmajor
    _ = _ := by dsimp only [c]; ring

end Pointwise

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- Corollary 3.2 for every source exponent: the actual weighted complementary
projection satisfies the regular-point equation and has a uniformly bounded
global weak divergence in Lp, for every real `1 ≤ p < 2`. -/
public theorem exists_uniform_weakDivergence_weightedComplementaryProjection_lp_bounds
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (g : SmoothMetric M) (N : ℕ) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ (p : ℝ), 1 ≤ p → p < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (lam : ℝ),
        IsEigenfunction u lam → 0 < lam → IsMorse u → ZeroIsRegular u →
        (criticalSet u).encard ≤ N →
        (∫ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g) = 0 →
        let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
        let W := weightedComplementaryProjection u lam
        let D := fun x ↦ endomorphismDivergence W x
        MemLp (fun x ↦ ‖D x‖) (ENNReal.ofReal p) (riemannianVolume g) ∧
        lpNorm (fun x ↦ ‖D x‖) (ENNReal.ofReal p) (riemannianVolume g) ≤ C ∧
        (∀ x, x ∉ criticalSet u →
          (ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x) (D x) =
            (-(‖gradient u x‖ / (2 * Real.sqrt (energy lam (u x) (gradient u x))))) •
              ((ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x)
                (gradient v x))) ∧
        ∀ X : ∀ y : M, TangentSpace model y,
          ContMDiff model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) →
          Integrable (fun x ↦ inner ℝ (D x) (X x)) (riemannianVolume g) ∧
          Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
            ((W x).comp (∇ X x)).toLinearMap) (riemannianVolume g) ∧
          (∫ x, inner ℝ (D x) (X x) ∂riemannianVolume g) =
            -(∫ x, LinearMap.trace ℝ (TangentSpace model x)
              ((W x).comp (∇ X x)).toLinearMap ∂riemannianVolume g) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro p hp hp2
  obtain ⟨C, hC, hBounds⟩ := (exists_uniform_normalized_logEnergy_lp_bounds g N).1 p hp hp2
  obtain ⟨_, _, hWeak⟩ := exists_uniform_weakDivergence_weightedComplementaryProjection_bounds g N
  refine ⟨C, hC, ?_⟩
  intro u lam hu hlam hm hreg hN hmean
  obtain ⟨hA, _, _, hAnorm⟩ := hBounds u lam hu hlam hm hreg hN hmean
  obtain ⟨hDfixed, _, hIdentity⟩ := hWeak u lam hu hlam hm hreg hN hmean
  let μ := riemannianVolume g
  let D := fun x ↦ endomorphismDivergence (weightedComplementaryProjection u lam) x
  have hS : (criticalSet u).Finite := finite_of_encard_le_coe hN
  have hmajor : ∀ᵐ x ∂μ, ‖‖D x‖‖ ≤ weightedLogEnergyGradient u lam x := by
    filter_upwards [hS.countable.ae_notMem μ] with x hx
    rw [norm_norm]
    have h := norm_divergence_le u lam hu hlam hreg hx
    change ‖D x‖ ≤ weightedLogEnergyGradient u lam x / 2 at h
    exact h.trans (by linarith [weightedLogEnergyGradient_nonneg u lam x])
  have hDlp : MemLp (fun x ↦ ‖D x‖) (ENNReal.ofReal p) μ :=
    hA.mono' hDfixed.aestronglyMeasurable hmajor
  have hNorm : lpNorm (fun x ↦ ‖D x‖) (ENNReal.ofReal p) μ ≤
      lpNorm (weightedLogEnergyGradient u lam) (ENNReal.ofReal p) μ := by
    have h := (ENNReal.toReal_le_toReal hDlp.ne hA.ne).mpr
      (eLpNorm_mono_ae_real hDfixed.aestronglyMeasurable hmajor)
    simpa only [toReal_eLpNorm] using h
  refine ⟨hDlp, hNorm.trans hAnorm, ?_, hIdentity⟩
  intro x hx
  have hfix (w : TangentSpace model x) :
      gradientProjection u x (gradientProjection u x w) = gradientProjection u x w :=
    congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A w)
      (gradientProjection_idempotent u x)
  dsimp only
  rw [divergence_weightedComplementaryProjection u lam hu hx (energy_pos_on_surface hlam hreg x)]
  simp only [map_add, map_smul, sub_apply, ContinuousLinearMap.id_apply,
    map_sub, hfix, sub_self, sub_zero, smul_zero, add_zero]

end CriticalPoint
