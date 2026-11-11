module

public import CriticalPoint.Geometry.WeightedEnergyFlux
public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import CriticalPoint.Geometry.RiemannianDivergence
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import CriticalPoint.Geometry.WeightedEnergyIntegrability
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

/-!
# Local weighted-flux bounds from smooth cutoff products

For an eigenfunction with finite critical set, the product of a smooth cutoff
and a weighted energy flux is globally smooth whenever its scalar coefficient
vanishes near each critical point. The actual global divergence theorem gives
integration by parts, including integrability of the pairing. A bound on the
weight and its derivative bounds the pairing by the cutoff integral of
curvature and the energy-gradient quotient. No bound on the flux norm near a
degenerate critical point is needed.
-/

open Bundle Filter Function MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

section Differential
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

attribute [local instance] energyFluxDivergenceMetricC1

private theorem wcb_flux_contMDiffAt (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (F : ℝ → ℝ)
    (hF : ∀ x : M, ContDiffAt ℝ ∞ F (energy lam (u x) (gradient u x)))
    (x : M) (hx : x ∉ criticalSet u) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ ((F (energy lam (u y) (gradient u y)) • energyFlux u lam y :
        TangentSpace model y) : TangentBundle model M)) x := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  let a : M → ℝ := fun y ↦ ‖gradient u y‖ ^ 2
  have hg : gradient u x ≠ 0 := by
    intro h
    exact hx ((gradient_eq_zero_iff u x).mp h)
  have ha : a x ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu lam
  have hA : ContMDiff model 𝓘(ℝ, ℝ) ∞ a := by
    simpa only [a, energy, zero_mul, add_zero] using energy_contMDiff u hu 0
  have hY : ContMDiffAt model model.tangent ∞
      (fun y ↦ (energyFlux u lam y : TangentBundle model M)) x :=
    ((hA x).inv₀ ha).smul_section (gradient_contMDiff E hE x)
  exact ((hF x).contMDiffAt.comp x (hE x)).smul_section hY

private theorem wcb_trace_smul (χ : M → ℝ)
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

end Differential

attribute [local instance] energyFluxDivergenceMetricC1

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Integration by parts for an actual weighted energy flux after a scalar
cutoff makes the full product vanish near its finite critical set. The pairing
is integrable as a consequence, rather than as an additional premise. -/
public theorem integral_cutoff_weightedEnergyFlux (g : SmoothMetric M)
    (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hfinite : (criticalSet u).Finite)
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (F : ℝ → ℝ)
    (hF : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ x : M, ContDiffAt ℝ ∞ F (energy lam (u x) (gradient u x)))
    (hzero : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ p ∈ criticalSet u,
        (fun x ↦ χ x * F (energy lam (u x) (gradient u x))) =ᶠ[𝓝 p] 0) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    let Q : M → ℝ := fun x ↦ ‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2
    Integrable (fun x ↦ mvfderiv model χ x (weightedEnergyFlux u lam F x))
        (riemannianVolume g) ∧
      (∫ x, mvfderiv model χ x (weightedEnergyFlux u lam F x)
        ∂riemannianVolume g) =
        -(∫ x, χ x * (2 * gaussianCurvature x * F (E x) + deriv F (E x) * Q x)
          ∂riemannianVolume g) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let Q : M → ℝ := fun x ↦ ‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2
  let X := weightedEnergyFlux u lam F
  let Z : ∀ x : M, TangentSpace model x := fun x ↦ χ x • X x
  let d : M → ℝ := fun x ↦ 2 * gaussianCurvature x * F (E x) + deriv F (E x) * Q x
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu.1 lam
  have hFE : Continuous (fun x ↦ F (E x)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hF x).continuousAt.comp (f := E) (x := x) hE.continuous.continuousAt
  have hDFE : Continuous (fun x ↦ deriv F (E x)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      ((hF x).derivWithin (m := 0) (by simp)).continuousAt.comp
        (f := E) (x := x) hE.continuous.continuousAt
  have hχd : Integrable (fun x ↦ χ x * d x) (riemannianVolume g) := by
    have hcurv : Integrable (fun x ↦ χ x * (2 * gaussianCurvature x * F (E x)))
        (riemannianVolume g) :=
      (hχ.continuous.mul ((continuous_const.mul
        gaussianCurvature_contMDiff.continuous).mul hFE)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hquot := integrable_weighted_energyGradient_quotient g u hu.1 lam
      (fun x ↦ χ x * deriv F (E x)) (hχ.continuous.mul hDFE)
    convert hcurv.add hquot using 1
    funext x
    dsimp only [d, Q, E, Pi.add_apply]
    ring
  have hZ : ContMDiff model model.tangent ∞
      (fun x ↦ (Z x : TangentBundle model M)) := by
    intro x
    by_cases hx : x ∈ criticalSet u
    · have h0 : ContMDiffAt model model.tangent ∞
          (fun y ↦ ((0 : TangentSpace model y) : TangentBundle model M)) x :=
        contMDiffAt_zeroSection ℝ (TangentSpace model)
      apply h0.congr_of_eventuallyEq
      filter_upwards [hzero x hx] with y hy
      simp only [Pi.zero_apply] at hy
      change ((χ y • (F (E y) • energyFlux u lam y) : TangentSpace model y) :
        TangentBundle model M) = _
      rw [smul_smul, hy, zero_smul]
    · exact (hχ x).smul_section (wcb_flux_contMDiffAt u lam hu.1 F hF x hx)
  obtain ⟨hdivInt, hdivZero⟩ := integral_trace_leviCivita_eq_zero g Z hZ
  have heq : (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M Z x).toLinearMap) =ᵐ[riemannianVolume g]
      (fun x ↦ χ x * d x + mvfderiv model χ x (X x)) := by
    filter_upwards [hfinite.countable.ae_notMem (riemannianVolume g)] with x hx
    have hXF := mdifferentiableAt_trace_leviCivita_weightedEnergyFlux
      u lam hu F (deriv F (E x)) x hx
        ((hF x).differentiableAt (by simp)).hasDerivAt
    rw [wcb_trace_smul χ X (hχ.mdifferentiable (by simp) x) hXF.1, hXF.2]
  have hPair : Integrable (fun x ↦ mvfderiv model χ x (X x))
      (riemannianVolume g) := by
    apply (hdivInt.sub hχd).congr
    filter_upwards [heq] with x hx
    change _ - χ x * d x = mvfderiv model χ x (X x)
    dsimp only
    rw [hx]
    ring
  refine ⟨hPair, ?_⟩
  have hI := (integral_congr_ae heq).symm.trans hdivZero
  rw [integral_add hχd hPair] at hI
  exact eq_neg_of_add_eq_zero_right hI

/-- Uniform scalar and derivative bounds control the cutoff pairing by the
actual curvature and energy-gradient quotient for the same metric. -/
public theorem abs_integral_cutoff_weightedEnergyFlux_le (g : SmoothMetric M)
    (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hfinite : (criticalSet u).Finite)
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (F : ℝ → ℝ)
    (hF : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ x : M, ContDiffAt ℝ ∞ F (energy lam (u x) (gradient u x)))
    (hzero : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ p ∈ criticalSet u,
        (fun x ↦ χ x * F (energy lam (u x) (gradient u x))) =ᶠ[𝓝 p] 0)
    (A B : ℝ)
    (hA : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ x : M, |F (energy lam (u x) (gradient u x))| ≤ A)
    (hB : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ x : M, |deriv F (energy lam (u x) (gradient u x))| ≤ B) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    let Q : M → ℝ := fun x ↦ ‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2
    |∫ x, mvfderiv model χ x (weightedEnergyFlux u lam F x)
        ∂riemannianVolume g| ≤
      ∫ x, |χ x| * (2 * |gaussianCurvature x| * A + B * Q x)
        ∂riemannianVolume g := by
  let : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let Q : M → ℝ := fun x ↦ ‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2
  have hmajor : Integrable (fun x ↦ |χ x| *
      (2 * |gaussianCurvature x| * A + B * Q x)) (riemannianVolume g) := by
    have hcurv : Integrable (fun x ↦ |χ x| * (2 * |gaussianCurvature x| * A))
        (riemannianVolume g) :=
      (hχ.continuous.abs.mul ((continuous_const.mul
        gaussianCurvature_contMDiff.continuous.abs).mul continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hquot := integrable_weighted_energyGradient_quotient g u hu.1 lam
      (fun x ↦ |χ x| * B) (hχ.continuous.abs.mul continuous_const)
    convert hcurv.add hquot using 1
    funext x
    dsimp only [Q, E, Pi.add_apply]
    ring
  rw [(integral_cutoff_weightedEnergyFlux g u lam hu hfinite χ hχ F hF hzero).2, abs_neg]
  change ‖∫ x, χ x * (2 * gaussianCurvature x * F (E x) + deriv F (E x) * Q x)
    ∂riemannianVolume g‖ ≤ _
  apply norm_integral_le_of_norm_le hmajor
  filter_upwards with x
  have hQ : 0 ≤ Q x := div_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    |2 * gaussianCurvature x * F (E x) + deriv F (E x) * Q x| ≤
        |2 * gaussianCurvature x * F (E x)| + |deriv F (E x) * Q x| := abs_add_le _ _
    _ = 2 * |gaussianCurvature x| * |F (E x)| + |deriv F (E x)| * Q x := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hQ]
      norm_num
    _ ≤ 2 * |gaussianCurvature x| * A + B * Q x :=
      add_le_add (mul_le_mul_of_nonneg_left (hA x) (by positivity))
        (mul_le_mul_of_nonneg_right (hB x) hQ)

end CriticalPoint
