module

public import CriticalPoint.Geometry.GreenIdentity
public import CriticalPoint.Geometry.EnergyDifferential
import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Moments of the actual eigenfunction energy ratio

For a nonzero smooth eigenfunction of the negative Laplace–Beltrami operator,
positive eigenvalue and regularity of zero make its actual energy
`E = ‖grad u‖² + lam*u²` everywhere positive. For the ratio `t = lam*u²/E`
and logarithmic energy `v = log E`, this module proves the exact moment
recurrence against every smooth real test function on the original compact
Hausdorff smooth Borel surface. Every gradient, inner product, eigenfunction
equation and volume uses the same explicit smooth metric.

The proof applies the actual Green identity to `u` with smooth test
`φ * lam^k * u^(2*k+1) / E^(k+1)`. Scalar product, power, reciprocal and log
chain rules compute the gradient pairing. The energy identity replaces
`‖grad u‖²/E` by `1-t`; the eigenfunction equation identifies the Laplacian
term with the next moment. Smoothness and finite metric volume supply the
moment integrability, and Green's pairing integrability supplies the error
term integrability before collecting the integrals.

Source: Gu–Yau, `critical-points.pdf`, Theorem 2.5 proof, p. 6. The natural
index here is one less than the paper's positive integer index. This is the
exact identity; uniform estimates and weak-star limits are separate results.
-/

open Bundle MeasureTheory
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

private lemma moment_dpow (f : M → ℝ)
    (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f) (n : ℕ) (x : M)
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
    (hE0 : ∀ x, E x ≠ 0) (lam : ℝ) (k : ℕ) (x : M)
    (w : TangentSpace model x) :
    mvfderiv model
      (fun y ↦ φ y * lam ^ k * u y ^ (2 * k + 1) * (E y)⁻¹ ^ (k + 1)) x w =
      (lam ^ k * u x ^ (2 * k) * (E x)⁻¹ ^ (k + 1)) *
        (u x * mvfderiv model φ x w + (2 * (k : ℝ) + 1) * φ x * mvfderiv model u x w -
          ((k : ℝ) + 1) * φ x * u x * (E x)⁻¹ * mvfderiv model E x w) := by
  have hi := hE.inv₀ hE0
  have hn : ContMDiff model 𝓘(ℝ, ℝ) ∞
      (fun y ↦ φ y * lam ^ k * u y ^ (2 * k + 1)) :=
    (hφ.mul contMDiff_const).mul (hu.pow _)
  rw [mvfderiv_fun_mul (hn.mdifferentiableAt (by simp))
    ((hi.pow (k + 1)).mdifferentiableAt (by simp))]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [moment_dpow (fun y ↦ (E y)⁻¹) hi k x w, moment_dinv E hE (hE0 x) w,
    mvfderiv_fun_mul (f := fun y ↦ φ y * lam ^ k) (g := fun y ↦ u y ^ (2 * k + 1))
      (x := x) ((hφ.mul (contMDiff_const (c := lam ^ k))).mdifferentiableAt (by simp))
      ((hu.pow (2 * k + 1)).mdifferentiableAt (by simp))]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [moment_dpow u hu (2 * k) x w,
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
    (hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E) (hE0 : ∀ x, E x ≠ 0)
    (x : M) (w : TangentSpace model x) :
    mvfderiv model (fun y ↦ Real.log (E y)) x w = (E x)⁻¹ * mvfderiv model E x w := by
  exact moment_chain E (hE.mdifferentiableAt (by simp)) Real.log _
    (Real.hasDerivAt_log (hE0 x)) w

variable [IsManifold model ∞ M]

section Metric
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private lemma moment_pairing (u φ : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ)
    (lam : ℝ) (hlam : 0 < lam) (hreg : ZeroIsRegular u) (k : ℕ) (x : M) :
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
  have hE0 : ∀ y, E y ≠ 0 := fun y ↦ (energy_pos_on_surface hlam hreg y).ne'
  change inner ℝ (gradient
      (fun y ↦ φ y * lam ^ k * u y ^ (2 * k + 1) * (E y)⁻¹ ^ (k + 1)) x)
      (gradient u x) = _
  rw [show inner ℝ (gradient
      (fun y ↦ φ y * lam ^ k * u y ^ (2 * k + 1) * (E y)⁻¹ ^ (k + 1)) x)
      (gradient u x) = mvfderiv model
      (fun y ↦ φ y * lam ^ k * u y ^ (2 * k + 1) * (E y)⁻¹ ^ (k + 1)) x
      (gradient u x) from InnerProductSpace.toDual_symm_apply,
    moment_dtest u E φ hu hE hφ hE0 lam k x (gradient u x),
    moment_power_factor]
  have hdφ : inner ℝ (gradient u x) (gradient φ x) =
      mvfderiv model φ x (gradient u x) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hdv : inner ℝ (gradient u x) (gradient v x) =
      (E x)⁻¹ * mvfderiv model E x (gradient u x) := by
    rw [real_inner_comm]
    exact (InnerProductSpace.toDual_symm_apply).trans
      (moment_log_deriv E hE hE0 x (gradient u x))
  have hdu : mvfderiv model u x (gradient u x) = ‖gradient u x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact InnerProductSpace.toDual_symm_apply.symm
  have hnorm : ‖gradient u x‖ ^ 2 / E x = 1 - t x := by
    change ‖gradient u x‖ ^ 2 / E x = 1 - lam * u x ^ 2 / E x
    field_simp [hE0 x]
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

end Metric

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The exact Gu–Yau moment recurrence for the actual energy ratio, with the
natural index shifted so that `k = 0` is the first source moment. -/
public theorem integral_energyRatio_moment_recurrence
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI _energyRatioMomentMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsEigenfunction u lam)
    (hlam : 0 < lam) (hreg : ZeroIsRegular u)
    (φ : M → ℝ) (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (k : ℕ) :
    letI _energyRatioMomentMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    let v : M → ℝ := fun x ↦ Real.log (E x)
    let t : M → ℝ := fun x ↦ lam * u x ^ 2 / E x
    2 * ((k : ℝ) + 1) * (∫ x, φ x * t x ^ (k + 1) ∂riemannianVolume g) -
        (2 * (k : ℝ) + 1) * (∫ x, φ x * t x ^ k ∂riemannianVolume g) =
      ∫ x, t x ^ k * (u x / E x) *
        inner ℝ (gradient u x) (gradient φ x - (((k : ℝ) + 1) * φ x) • gradient v x)
        ∂riemannianVolume g := by
  let _energyRatioMomentMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let v : M → ℝ := fun x ↦ Real.log (E x)
  let t : M → ℝ := fun x ↦ lam * u x ^ 2 / E x
  let F : M → ℝ := fun x ↦ φ x * lam ^ k * u x ^ (2 * k + 1) * (E x)⁻¹ ^ (k + 1)
  let R : M → ℝ := fun x ↦ t x ^ k * (u x / E x) *
    inner ℝ (gradient u x) (gradient φ x - (((k : ℝ) + 1) * φ x) • gradient v x)
  change 2 * ((k : ℝ) + 1) * (∫ x, φ x * t x ^ (k + 1) ∂riemannianVolume g) -
      (2 * (k : ℝ) + 1) * (∫ x, φ x * t x ^ k ∂riemannianVolume g) =
    ∫ x, R x ∂riemannianVolume g
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu.1 lam
  have hE0 : ∀ x, E x ≠ 0 := fun x ↦ (energy_pos_on_surface hlam hreg x).ne'
  have hi := hE.inv₀ hE0
  have ht : ContMDiff model 𝓘(ℝ, ℝ) ∞ t :=
    ((contMDiff_const.mul (hu.1.pow 2)).mul hi)
  have hF : ContMDiff model 𝓘(ℝ, ℝ) ∞ F :=
    ((hφ.mul contMDiff_const).mul (hu.1.pow _)).mul (hi.pow _)
  have hM (n : ℕ) : Integrable (fun x ↦ φ x * t x ^ n) (riemannianVolume g) :=
    (hφ.mul (ht.pow n)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hG := integral_gradient_pairing_eq_neg_laplacian g F u hF hu.1
  have hP (x : M) : inner ℝ (gradient F x) (gradient u x) =
      R x + (2 * (k : ℝ) + 1) * (φ x * t x ^ k) -
        (2 * (k : ℝ) + 1) * (φ x * t x ^ (k + 1)) :=
    moment_pairing u φ hu.1 hφ lam hlam hreg k x
  have hR : Integrable R (riemannianVolume g) :=
    ((hG.1.add ((hM (k + 1)).const_mul (2 * (k : ℝ) + 1))).sub
      ((hM k).const_mul (2 * (k : ℝ) + 1))).congr
        (Filter.Eventually.of_forall fun x ↦ by
          simp only [Pi.sub_apply, Pi.add_apply]
          rw [hP x]
          ring)
  have hMass (x : M) : F x * laplacian u x = -(φ x * t x ^ (k + 1)) := by
    have hlap : laplacian u x = -(lam * u x) := by linarith [hu.2.2 x]
    rw [hlap, mul_neg]
    congr 1
    exact moment_test_mass lam (u x) (E x) (φ x) k
  have hGI : (∫ x, inner ℝ (gradient F x) (gradient u x) ∂riemannianVolume g) =
      ∫ x, φ x * t x ^ (k + 1) ∂riemannianVolume g := by
    rw [hG.2.2]
    simp_rw [hMass]
    rw [integral_neg, neg_neg]
  have hPI : (∫ x, inner ℝ (gradient F x) (gradient u x) ∂riemannianVolume g) =
      (∫ x, R x ∂riemannianVolume g) +
        (2 * (k : ℝ) + 1) * (∫ x, φ x * t x ^ k ∂riemannianVolume g) -
        (2 * (k : ℝ) + 1) * (∫ x, φ x * t x ^ (k + 1) ∂riemannianVolume g) := by
    simp_rw [hP]
    calc
      _ = (∫ x, R x + (2 * (k : ℝ) + 1) * (φ x * t x ^ k) ∂riemannianVolume g) -
          (∫ x, (2 * (k : ℝ) + 1) * (φ x * t x ^ (k + 1)) ∂riemannianVolume g) :=
        integral_sub (hR.add ((hM k).const_mul _)) ((hM (k + 1)).const_mul _)
      _ = _ := by
        rw [integral_add hR ((hM k).const_mul _), integral_const_mul, integral_const_mul]
  linarith

end CriticalPoint
