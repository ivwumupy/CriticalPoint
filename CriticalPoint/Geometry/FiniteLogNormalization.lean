module

public import CriticalPoint.Geometry.EigenfunctionNormalization
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import CriticalPoint.Geometry.RiemannianVolumePositive
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic normalization with finitely many singular points

A smooth positive-eigenvalue eigenfunction with finite critical set and integrable
logarithmic energy admits a positive scalar normalization with zero logarithmic
mean. Scaling preserves its eigenfunction equation and exact critical set.
The logarithmic shift is used almost everywhere: energy is positive away from
the finite critical set, whose Riemannian volume is zero. This replaces the
regular-zero hypothesis in the scalar normalization step of Gu–Yau §2.3.
Log integrability is an explicit input supplied by the regularized estimates.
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
    (hu : IsEigenfunction u lam) (c : ℝ) (hc : c ≠ 0) :
    IsEigenfunction (fun y ↦ c * u y) lam ∧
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
  exact ⟨heigen, hcrit⟩

end Ambient

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- Positive scaling normalizes an integrable logarithmic energy even when the
energy vanishes at finitely many critical points. -/
public theorem exists_pos_smul_eigenfunction_normalization_of_integrable_log
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hfinite : (criticalSet u).Finite)
    (hlog : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      Integrable (fun x ↦ Real.log (energy lam (u x) (gradient u x)))
        (riemannianVolume g)) :
    ∃ c : ℝ, 0 < c ∧
      (letI : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨g.toRiemannianMetric⟩;
        IsEigenfunction (fun y ↦ c * u y) lam ∧
          criticalSet (fun y ↦ c * u y) = criticalSet u ∧
          Integrable (fun x ↦ Real.log
            (energy lam (c * u x) (gradient (fun y ↦ c * u y) x))) (riemannianVolume g) ∧
          (∫ x, Real.log (energy lam (c * u x) (gradient (fun y ↦ c * u y) x))
            ∂(riemannianVolume g)) = 0) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨x₀, _⟩ := Function.ne_iff.mp hu.2.1
  let : Nonempty M := ⟨x₀⟩
  let V : ℝ := (riemannianVolume g).real univ
  have hV : 0 < V := measureReal_univ_pos
  let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  let A : ℝ := ∫ x, v x ∂(riemannianVolume g)
  let c : ℝ := Real.exp (-A / (2 * V))
  have hc : 0 < c := Real.exp_pos _
  have hp := normalization_preserves u lam hu c hc.ne'
  have hshift : (fun x ↦ Real.log
      (energy lam (c * u x) (gradient (fun y ↦ c * u y) x))) =ᵐ[riemannianVolume g]
      (fun x ↦ v x + 2 * Real.log c) := by
    filter_upwards [hfinite.countable.ae_notMem (riemannianVolume g)] with x hx
    have hg : gradient u x ≠ 0 := by
      intro h
      exact hx ((gradient_eq_zero_iff u x).mp h)
    have hE : 0 < energy lam (u x) (gradient u x) :=
      (energy_pos_iff hlam).mpr (Or.inl hg)
    rw [normalization_gradient_smul u hu.1 c]
    exact log_energy_scale hc hE
  have hconst : Integrable (fun _ : M ↦ 2 * Real.log c) (riemannianVolume g) :=
    integrable_const _
  have hscaled := (hlog.add hconst).congr hshift.symm
  refine ⟨c, hc, hp.1, hp.2, hscaled, ?_⟩
  calc
    (∫ x, Real.log (energy lam (c * u x) (gradient (fun y ↦ c * u y) x))
        ∂(riemannianVolume g)) =
        ∫ x, v x + 2 * Real.log c ∂(riemannianVolume g) := integral_congr_ae hshift
    _ = A + V * (2 * Real.log c) := by
      rw [integral_add hlog hconst, integral_const, smul_eq_mul]
    _ = 0 := by
      change A + V * (2 * Real.log (Real.exp (-A / (2 * V)))) = 0
      rw [Real.log_exp]
      field_simp [hV.ne']
      simp

end CriticalPoint
