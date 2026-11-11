module

public import CriticalPoint.Geometry.EnergyDifferential
public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CriticalPoint.Geometry.RiemannianVolumePositive
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Positive eigenfunction scaling to mean-zero logarithmic energy

On a compact Hausdorff smooth Borel surface, use one explicit smooth metric and
its actual Riemannian volume. For a positive eigenvalue, a genuine nonzero smooth
Morse eigenfunction with regular zero admits a positive constant scaling that
preserves all three predicates and its critical set, and whose actual logarithmic
energy is integrable with integral zero. No connectedness, extra nonemptiness,
assumed scaling/mean/volume property, or replacement metric/measure data is used.

Native scalar manifold differentiation and the same real Riesz map give gradient
scaling. Guarded actual Levi-Civita constant scaling gives Hessian scaling;
nonzero scalar equivalences preserve Morse/regular-zero properties, while the
actual Hessian trace preserves the PDE. Public pointwise energy/log scaling gives
the logarithmic shift. Smooth positive energy yields both genuine L1 logarithms
on the compact finite-volume surface. Nonzeroness of the eigenfunction supplies
nonemptiness, and actual open-positive volume supplies V = μ_g.real univ > 0.
Taking c = exp(-(integral v)/(2V)), integrate the proved shift using the actual
measure and cancel V to obtain zero.

Source: Gu–Yau §2.3, the positive rescaling before the normalized energy estimates.
This is logarithmic-energy normalization, not L2 normalization, a Poincaré
inequality, sequence estimates, or the final rigidity/growth theorems.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma normalization_mfderiv_smul (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (c : ℝ) (x : M) :
    mfderiv model 𝓘(ℝ, ℝ) (fun y ↦ c * u y) x =
      c • mfderiv model 𝓘(ℝ, ℝ) u x := by
  ext v
  change mvfderiv model (fun y ↦ c * u y) x v = c * mvfderiv model u x v
  rw [mvfderiv_fun_mul mdifferentiableAt_const (hu.mdifferentiableAt (by simp)),
    mvfderiv_const]
  simp only [add_apply, smul_apply, zero_apply, smul_eq_mul, mul_zero, add_zero]

variable [IsManifold model ∞ M]

section Ambient
variable [RiemannianBundle (TangentSpace model : M → Type _)]

private lemma normalization_gradient_smul (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (c : ℝ) :
    gradient (fun y ↦ c * u y) = c • gradient u := by
  funext x
  simp only [gradient, normalization_mfderiv_smul u hu, Pi.smul_apply]
  let e : TangentSpace model x ≃L[ℝ] StrongDual ℝ (TangentSpace model x) :=
    (InnerProductSpace.toDual ℝ (TangentSpace model x)).toContinuousLinearEquiv
  let du : StrongDual ℝ (TangentSpace model x) := mfderiv model 𝓘(ℝ, ℝ) u x
  change e.symm (c • du) = c • e.symm du
  exact e.symm.map_smul c du

variable [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private lemma normalization_hessian_smul (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (c : ℝ) (x : M) :
    hessian (fun y ↦ c * u y) x = c • hessian u x := by
  let : IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let D := CovariantDerivative.leviCivitaConnection model M
  change D (gradient (fun y ↦ c * u y)) x = c • D (gradient u) x
  rw [normalization_gradient_smul u hu]
  exact D.isCovariantDerivativeOnUniv.smul_const c
    ((gradient_contMDiff u hu).mdifferentiableAt (by simp))

private lemma normalization_preserves (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam) (hmorse : IsMorse u) (hreg : ZeroIsRegular u)
    (c : ℝ) (hc : c ≠ 0) :
    IsEigenfunction (fun y ↦ c * u y) lam ∧
      IsMorse (fun y ↦ c * u y) ∧
      ZeroIsRegular (fun y ↦ c * u y) ∧
      criticalSet (fun y ↦ c * u y) = criticalSet u := by
  have hcu : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ c * u y) :=
    ((c • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hu.1)
  have hcrit : criticalSet (fun y ↦ c * u y) = criticalSet u := by
    ext x
    change mfderiv model 𝓘(ℝ, ℝ) (fun y ↦ c * u y) x = 0 ↔
      mfderiv model 𝓘(ℝ, ℝ) u x = 0
    rw [normalization_mfderiv_smul u hu.1 c x]
    let du : StrongDual ℝ (TangentSpace model x) := mfderiv model 𝓘(ℝ, ℝ) u x
    change c • du = (0 : StrongDual ℝ (TangentSpace model x)) ↔ du = 0
    rw [smul_eq_zero]
    simp only [hc, false_or]
  have heigen : IsEigenfunction (fun y ↦ c * u y) lam := by
    refine ⟨hcu, ?_, ?_⟩
    · intro hz
      apply hu.2.1
      funext x
      have hx : c * u x = 0 := congrFun hz x
      exact (mul_eq_zero.mp hx).resolve_left hc
    · intro x
      have hlap : laplacian (fun y ↦ c * u y) x = c * laplacian u x := by
        change LinearMap.trace ℝ (TangentSpace model x)
          (hessian (fun y ↦ c * u y) x).toLinearMap = _
        rw [normalization_hessian_smul u hu.1 c x]
        change LinearMap.trace ℝ (TangentSpace model x)
          (c • (hessian u x).toLinearMap) = _
        simp only [map_smul, smul_eq_mul, laplacian]
      rw [hlap]
      calc
        -(c * laplacian u x) = c * (-laplacian u x) := by ring
        _ = c * (lam * u x) := by rw [hu.2.2 x]
        _ = lam * (c * u x) := by ring
  have hm : IsMorse (fun y ↦ c * u y) := by
    refine ⟨hcu, ?_⟩
    intro x hx
    have hxu : x ∈ criticalSet u := by rwa [hcrit] at hx
    rw [normalization_hessian_smul u hu.1 c x]
    change Function.Bijective (fun v : TangentSpace model x ↦ c • hessian u x v)
    simpa only [Function.comp_def, LinearEquiv.smulOfNeZero_apply] using
      (LinearEquiv.smulOfNeZero ℝ (TangentSpace model x) c hc).bijective.comp (hmorse.2 x hxu)
  have hr : ZeroIsRegular (fun y ↦ c * u y) := by
    intro x hx
    have hux : u x = 0 := (mul_eq_zero.mp hx).resolve_left hc
    rw [normalization_mfderiv_smul u hu.1 c x]
    change Function.Surjective (fun v : TangentSpace model x ↦
      c • mfderiv model 𝓘(ℝ, ℝ) u x v)
    simpa only [Function.comp_def, LinearEquiv.smulOfNeZero_apply] using
      (LinearEquiv.smulOfNeZero ℝ (TangentSpace 𝓘(ℝ, ℝ) (u x)) c hc).surjective.comp
        (hreg x hux)
  exact ⟨heigen, hm, hr, hcrit⟩

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma normalization_log_shift (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {lam : ℝ} (hlam : 0 < lam)
    (hreg : ZeroIsRegular u) (c : ℝ) (hc : 0 < c) (x : M) :
    Real.log (energy lam (c * u x) (gradient (fun y ↦ c * u y) x)) =
      Real.log (energy lam (u x) (gradient u x)) + 2 * Real.log c := by
  rw [normalization_gradient_smul u hu c]
  exact log_energy_scale hc (energy_pos_on_surface hlam hreg x)

end Ambient

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- Positive scaling preserves the original geometric eigenfunction data and normalizes
its actual logarithmic energy to an integrable function of integral zero. -/
public theorem exists_pos_smul_eigenfunction_normalization
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hu : letI _normalizationMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsEigenfunction u lam)
    (hmorse : letI _normalizationMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsMorse u)
    (hreg : ZeroIsRegular u) :
    ∃ c : ℝ, 0 < c ∧
      (letI _normalizationMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨g.toRiemannianMetric⟩;
        IsEigenfunction (fun y ↦ c * u y) lam ∧
          IsMorse (fun y ↦ c * u y) ∧
          ZeroIsRegular (fun y ↦ c * u y) ∧
          criticalSet (fun y ↦ c * u y) = criticalSet u ∧
          Integrable (fun x ↦ Real.log
            (energy lam (c * u x) (gradient (fun y ↦ c * u y) x))) (riemannianVolume g) ∧
          (∫ x, Real.log (energy lam (c * u x) (gradient (fun y ↦ c * u y) x))
            ∂(riemannianVolume g)) = 0) := by
  let _normalizationMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨x₀, _⟩ := Function.ne_iff.mp hu.2.1
  let : Nonempty M := ⟨x₀⟩
  let V : ℝ := (riemannianVolume g).real univ
  have hV : 0 < V := measureReal_univ_pos
  let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  have hvcont : Continuous v := (log_energy_contMDiff u hu.1 hlam hreg).continuous
  have hvInt : Integrable v (riemannianVolume g) :=
    hvcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  let A : ℝ := ∫ x, v x ∂(riemannianVolume g)
  let c : ℝ := Real.exp (-A / (2 * V))
  have hc : 0 < c := Real.exp_pos _
  have hp := normalization_preserves u lam hu hmorse hreg c hc.ne'
  have hscaled : Integrable (fun x ↦ Real.log
      (energy lam (c * u x) (gradient (fun y ↦ c * u y) x))) (riemannianVolume g) :=
    (log_energy_contMDiff (fun y ↦ c * u y) hp.1.1 hlam hp.2.2.1).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconst : Integrable (fun _ : M ↦ 2 * Real.log c) (riemannianVolume g) :=
    integrable_const _
  refine ⟨c, hc, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hscaled, ?_⟩
  calc
    (∫ x, Real.log (energy lam (c * u x) (gradient (fun y ↦ c * u y) x))
        ∂(riemannianVolume g)) =
        ∫ x, v x + 2 * Real.log c ∂(riemannianVolume g) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (normalization_log_shift u hu.1 hlam hreg c hc)
    _ = A + V * (2 * Real.log c) := by
      rw [integral_add hvInt hconst, integral_const, smul_eq_mul]
    _ = 0 := by
      change A + V * (2 * Real.log (Real.exp (-A / (2 * V)))) = 0
      rw [Real.log_exp]
      field_simp [hV.ne']
      simp

end CriticalPoint
