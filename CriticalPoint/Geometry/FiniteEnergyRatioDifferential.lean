module

import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import CriticalPoint.Geometry.EnergyDifferential
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Local divergence of the energy-ratio moment field

For a smooth eigenfunction, the vector field formed from its gradient and the
energy-ratio moment weight is smooth wherever its energy is positive. There its
actual Levi-Civita divergence gives the moment recurrence integrand. Scalar
product, power, reciprocal and logarithm chain rules compute the local gradient
pairing; the eigenfunction equation identifies the remaining Laplacian term.
No regular-zero or Morse assumption is used. This is the differential part of
the finite-singularity extension of Gu–Yau, Theorem 2.5, p. 6.
-/

public section

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma moment_chain (f : M → ℝ) {x : M}
    (hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f x) (F : ℝ → ℝ) (c : ℝ)
    (hF : HasDerivAt F c (f x)) (w : TangentSpace model x) :
    mvfderiv model (fun y ↦ F (f y)) x w = c * mvfderiv model f x w := by
  change mvfderiv model (F ∘ f) x w = _
  rw [mvfderiv_comp x hF.differentiableAt.mdifferentiableAt hf]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ F (f x) (mvfderiv model f x w) = _
  rw [hF.hasFDerivAt.fderiv]
  change mvfderiv model f x w * c = c * mvfderiv model f x w
  exact mul_comm _ _

private lemma moment_dpow (f : M → ℝ) {x : M}
    (hf : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ f x) (n : ℕ)
    (w : TangentSpace model x) :
    mvfderiv model (fun y ↦ f y ^ (n + 1)) x w =
      ((n : ℝ) + 1) * f x ^ n * mvfderiv model f x w := by
  have h := moment_chain f (hf.mdifferentiableAt (by simp))
    (fun t : ℝ ↦ t ^ (n + 1)) _ (hasDerivAt_pow (n + 1) (f x)) w
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_assoc] using h

private lemma moment_dinv (f : M → ℝ)
    (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : f x ≠ 0)
    (w : TangentSpace model x) :
    mvfderiv model (fun y ↦ (f y)⁻¹) x w =
      -((f x)⁻¹)^2 * mvfderiv model f x w := by
  have h := moment_chain f (hf.mdifferentiableAt (by simp))
    (fun t : ℝ ↦ t⁻¹) _ (hasDerivAt_inv hx) w
  simpa only [inv_pow] using h

private lemma moment_dtest (u E φ : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E)
    (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ)
    (lam : ℝ) (k : ℕ) (x : M) (hE0 : E x ≠ 0)
    (w : TangentSpace model x) :
    mvfderiv model
      (fun y ↦ φ y * lam ^ k * u y ^ (2 * k + 1) * (E y)⁻¹ ^ (k + 1)) x w =
      (lam ^ k * u x ^ (2 * k) * (E x)⁻¹ ^ (k + 1)) *
        (u x * mvfderiv model φ x w + (2 * (k : ℝ) + 1) * φ x * mvfderiv model u x w -
          ((k : ℝ) + 1) * φ x * u x * (E x)⁻¹ * mvfderiv model E x w) := by
  have hi := (hE x).inv₀ hE0
  have hn : ContMDiff model 𝓘(ℝ, ℝ) ∞
      (fun y ↦ φ y * lam ^ k * u y ^ (2 * k + 1)) :=
    (hφ.mul contMDiff_const).mul (hu.pow _)
  rw [mvfderiv_fun_mul (hn.mdifferentiableAt (by simp))
    ((hi.pow (k + 1)).mdifferentiableAt (by simp))]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [moment_dpow (fun y ↦ (E y)⁻¹) hi k w, moment_dinv E hE hE0 w,
    mvfderiv_fun_mul (f := fun y ↦ φ y * lam ^ k) (g := fun y ↦ u y ^ (2 * k + 1))
      (x := x) ((hφ.mul (contMDiff_const (c := lam ^ k))).mdifferentiableAt (by simp))
      ((hu.pow (2 * k + 1)).mdifferentiableAt (by simp))]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [moment_dpow u (hu x) (2 * k) w,
    mvfderiv_fun_mul (x := x) (hφ.mdifferentiableAt (by simp))
      (mdifferentiableAt_const (c := lam ^ k)),
    mvfderiv_const]
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, mul_zero,
    Nat.cast_mul, Nat.cast_ofNat, pow_add, pow_one, pow_two]
  ring

private lemma moment_power_factor (a b e : ℝ) (k : ℕ) :
    a ^ k * b ^ (2 * k) * e⁻¹ ^ (k + 1) = (a * b ^ 2 / e) ^ k / e := by
  simp only [div_eq_mul_inv, mul_pow, pow_mul, pow_succ]
  ring

private lemma moment_test_mass (a b e c : ℝ) (k : ℕ) :
    (c * a ^ k * b ^ (2 * k + 1) * e⁻¹ ^ (k + 1)) * (a * b) =
      c * (a * b ^ 2 / e) ^ (k + 1) := by
  simp only [div_eq_mul_inv, mul_pow, pow_mul, pow_succ]
  ring

private lemma moment_log_deriv (E : M → ℝ)
    (hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E)
    (x : M) (hE0 : E x ≠ 0) (w : TangentSpace model x) :
    mvfderiv model (fun y ↦ Real.log (E y)) x w = (E x)⁻¹ * mvfderiv model E x w := by
  exact moment_chain E (hE.mdifferentiableAt (by simp)) Real.log _
    (Real.hasDerivAt_log hE0) w

variable [IsManifold model ∞ M]

section Metric
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance momentMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private lemma moment_pairing (u φ : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ)
    (lam : ℝ) (k : ℕ) (x : M)
    (hEpos : 0 < energy lam (u x) (gradient u x)) :
    let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
    let t : M → ℝ := fun y ↦ lam * u y ^ 2 / E y
    let v : M → ℝ := fun y ↦ Real.log (E y)
    inner ℝ (gradient
      (fun y ↦ φ y * lam ^ k * u y ^ (2 * k + 1) * (E y)⁻¹ ^ (k + 1)) x)
      (gradient u x) =
      t x ^ k * (u x / E x) *
          inner ℝ (gradient u x) (gradient φ x - (((k : ℝ) + 1) * φ x) • gradient v x) +
        (2 * (k : ℝ) + 1) * (φ x * t x ^ k) -
        (2 * (k : ℝ) + 1) * (φ x * t x ^ (k + 1)) := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  let t : M → ℝ := fun y ↦ lam * u y ^ 2 / E y
  let v : M → ℝ := fun y ↦ Real.log (E y)
  have hE := energy_contMDiff u hu lam
  have hE0 : E x ≠ 0 := hEpos.ne'
  change inner ℝ (gradient
      (fun y ↦ φ y * lam ^ k * u y ^ (2 * k + 1) * (E y)⁻¹ ^ (k + 1)) x)
      (gradient u x) = _
  rw [show inner ℝ (gradient
      (fun y ↦ φ y * lam ^ k * u y ^ (2 * k + 1) * (E y)⁻¹ ^ (k + 1)) x)
      (gradient u x) = mvfderiv model
      (fun y ↦ φ y * lam ^ k * u y ^ (2 * k + 1) * (E y)⁻¹ ^ (k + 1)) x
      (gradient u x) from InnerProductSpace.toDual_symm_apply,
    moment_dtest u E φ hu hE hφ lam k x hE0 (gradient u x),
    moment_power_factor]
  have hdφ : inner ℝ (gradient u x) (gradient φ x) =
      mvfderiv model φ x (gradient u x) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hdv : inner ℝ (gradient u x) (gradient v x) =
      (E x)⁻¹ * mvfderiv model E x (gradient u x) := by
    rw [real_inner_comm]
    exact (InnerProductSpace.toDual_symm_apply).trans
      (moment_log_deriv E hE x hE0 (gradient u x))
  have hdu : mvfderiv model u x (gradient u x) = ‖gradient u x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact InnerProductSpace.toDual_symm_apply.symm
  have hnorm : ‖gradient u x‖ ^ 2 / E x = 1 - t x := by
    change ‖gradient u x‖ ^ 2 / E x = 1 - lam * u x ^ 2 / E x
    field_simp [hE0]
    dsimp only [E, energy]
    ring
  rw [hdu, inner_sub_right, real_inner_smul_right, hdφ, hdv]
  change t x ^ k / E x * _ = _
  rw [pow_succ]
  calc
    _ = t x ^ k * (u x / E x) *
          (mvfderiv model φ x (gradient u x) - (((k : ℝ) + 1) * φ x) *
            ((E x)⁻¹ * mvfderiv model E x (gradient u x))) +
        (2 * (k : ℝ) + 1) * φ x * t x ^ k * (‖gradient u x‖ ^ 2 / E x) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [hnorm]; ring


/-- The actual moment field is smooth at every positive-energy point. -/
public theorem energyRatioMomentField_contMDiffAt_of_energy_pos
    (u φ : M → ℝ) (lam : ℝ) (k : ℕ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (x : M)
    (hEpos : 0 < energy lam (u x) (gradient u x)) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ (((φ y * lam ^ k * u y ^ (2 * k + 1) *
        (energy lam (u y) (gradient u y))⁻¹ ^ (k + 1)) • gradient u y :
          TangentSpace model y) : TangentBundle model M)) x := by
  have hi := (energy_contMDiff u hu lam x).inv₀ hEpos.ne'
  exact (((hφ x).mul contMDiffAt_const).mul ((hu x).pow _)).mul (hi.pow _) |>.smul_section
    (gradient_contMDiff u hu x)

/-- The local moment field has the exact recurrence divergence wherever its
energy is positive; finite singularities can be removed in the integral step. -/
public theorem trace_leviCivita_energyRatioMomentField_of_energy_pos
    (u φ : M → ℝ) (lam : ℝ) (k : ℕ) (hu : IsEigenfunction u lam)
    (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (x : M)
    (hEpos : 0 < energy lam (u x) (gradient u x)) :
    let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
    let t : M → ℝ := fun y ↦ lam * u y ^ 2 / E y
    let v : M → ℝ := fun y ↦ Real.log (E y)
    let F : M → ℝ := fun y ↦ φ y * lam ^ k * u y ^ (2 * k + 1) * (E y)⁻¹ ^ (k + 1)
    LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ F y • gradient u y) x).toLinearMap =
      t x ^ k * (u x / E x) *
        inner ℝ (gradient u x) (gradient φ x - (((k : ℝ) + 1) * φ x) • gradient v x) +
        (2 * (k : ℝ) + 1) * (φ x * t x ^ k) -
        (2 * ((k : ℝ) + 1)) * (φ x * t x ^ (k + 1)) := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  let t : M → ℝ := fun y ↦ lam * u y ^ 2 / E y
  let v : M → ℝ := fun y ↦ Real.log (E y)
  let F : M → ℝ := fun y ↦ φ y * lam ^ k * u y ^ (2 * k + 1) * (E y)⁻¹ ^ (k + 1)
  have hi := (energy_contMDiff u hu.1 lam x).inv₀ hEpos.ne'
  have hF : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ F x :=
    (((hφ x).mul contMDiffAt_const).mul ((hu.1 x).pow _)).mul (hi.pow _)
  have hgrad := (gradient_contMDiff u hu.1 x).mdifferentiableAt (by simp)
  have htrace : LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ F y • gradient u y) x).toLinearMap =
      F x * laplacian u x + inner ℝ (gradient F x) (gradient u x) := by
    change LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M (F • gradient u) x).toLinearMap = _
    rw [(CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.leibniz
      hgrad (hF.mdifferentiableAt (by simp))]
    change LinearMap.trace ℝ (TangentSpace model x)
      (F x • (CovariantDerivative.leviCivitaConnection model M (gradient u) x).toLinearMap +
        (mvfderiv model F x).toLinearMap.smulRight (gradient u x)) = _
    simp only [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
    rw [show inner ℝ (gradient F x) (gradient u x) =
      mvfderiv model F x (gradient u x) from InnerProductSpace.toDual_symm_apply]
    rfl
  have hmass : F x * laplacian u x = -(φ x * t x ^ (k + 1)) := by
    have hlap : laplacian u x = -(lam * u x) := by linarith [hu.2.2 x]
    rw [hlap, mul_neg]
    congr 1
    exact moment_test_mass lam (u x) (E x) (φ x) k
  have hpair := moment_pairing u φ hu.1 hφ lam k x hEpos
  change LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ F y • gradient u y) x).toLinearMap = _
  rw [htrace, hmass, hpair]
  dsimp only [E, t, v]
  ring

end Metric
end CriticalPoint
