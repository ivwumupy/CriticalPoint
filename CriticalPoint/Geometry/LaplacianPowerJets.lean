module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import CriticalPoint.Geometry.LaplacianLinearity
import CriticalPoint.Geometry.LaplacianProduct
import CriticalPoint.Geometry.LaplacianSmoothness
import CriticalPoint.Geometry.GradientInner
import CriticalPoint.Geometry.Energy
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Cubic and quintic jets for the actual Riemannian Laplacian

For a globally smooth scalar `u` with `u(p)=0`, its cube and fifth power have
zero value, differential and entire Hessian at `p`. Writing
`q = ‖gradient u p‖²`, their actual original-metric differentials satisfy
`dΔ(u³)=6q du`, `dΔ(u⁵)=0` and `dΔ²(u⁵)=120q² du` at `p`.
No chart, compactness, separation, flatness, or nonzero-gradient assumption is
needed. All gradients, Hessians, Laplacians, norms and scalar differentials
are the existing operators of the same ambient smooth Riemannian bundle.

Scalar differentiation and Riesz duality give the gradient power rule. Actual
Levi-Civita Leibniz and its rank-one trace give the Hessian and Laplacian power
rules. For a scalar `f` flat through the Hessian at `p`, actual smooth metric
inner calculus yields `dΔ(fv)(p)=v(p)dΔf(p)`. Apply this to
`Δ(u⁵)=5u⁴Δu+20u³‖grad u‖²`: the quartic contribution vanishes, while the cubic
one gives the stated fifth-order principal term. Thus metric derivatives are
eliminated only by genuine vanishing factors, never replaced by Euclidean data.

Source role: elementary actual-metric scalar calculus for the supported jet
perturbations in Beig–Chruściel–Schoen, *KIDs are non-generic*, Theorem 3.1 and
the opening of §4. Cubics prescribe the first Laplacian differential; quintics
correct their actual bi-Laplacian residual without changing lower jets. The
chart-supported realization and no-local-Killing genericity are separate.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma lpj_dscale (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (a : ℝ) (p : M) :
    mvfderiv model (fun y ↦ a * u y) p = a • mvfderiv model u p := by
  simpa only [mvfderiv_const, smul_zero, add_zero] using
    mvfderiv_fun_mul (mdifferentiableAt_const (c := a))
      (hu.mdifferentiableAt (x := p) (by simp))

private lemma lpj_dpow (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (n : ℕ) (p : M) :
    mvfderiv model (fun y ↦ u y ^ (n + 1)) p =
      ((n + 1 : ℕ) * u p ^ n : ℝ) • mvfderiv model u p := by
  ext v
  change mvfderiv model ((fun t : ℝ ↦ t ^ (n + 1)) ∘ u) p v = _
  have hd := (hasDerivAt_pow (n + 1) (u p))
  rw [mvfderiv_comp p hd.differentiableAt.mdifferentiableAt
    (hu.mdifferentiableAt (x := p) (by simp))]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ (fun t : ℝ ↦ t ^ (n + 1)) (u p) (mvfderiv model u p v) = _
  rw [hd.hasFDerivAt.fderiv]
  simp only [smul_apply, smul_eq_mul, Nat.add_sub_cancel]
  change mvfderiv model u p v * ((n + 1 : ℕ) * u p ^ n : ℝ) = _
  exact mul_comm _ _

variable [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]

private lemma lpj_gpow (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (n : ℕ) :
    gradient (fun y ↦ u y ^ (n + 1)) =
      (fun y ↦ ((n + 1 : ℕ) : ℝ) * u y ^ n) • gradient u := by
  funext p
  apply ext_inner_right ℝ
  intro v
  have hpair (f : M → ℝ) : inner ℝ (gradient f p) v = mvfderiv model f p v :=
    InnerProductSpace.toDual_symm_apply
  change inner ℝ (gradient (fun y ↦ u y ^ (n + 1)) p) v =
    inner ℝ ((((n + 1 : ℕ) : ℝ) * u p ^ n) • gradient u p) v
  rw [hpair, real_inner_smul_left, hpair, lpj_dpow u hu n p]
  rfl

variable [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private lemma lpj_hpow (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (n : ℕ) (p : M) :
    hessian (fun y ↦ u y ^ (n + 2)) p =
      (((n + 2 : ℕ) : ℝ) * u p ^ (n + 1)) • hessian u p +
      ((((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * u p ^ n) •
        mvfderiv model u p).smulRight (gradient u p) := by
  let : IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let D := CovariantDerivative.leviCivitaConnection model M
  have hcoeff : ContMDiff model 𝓘(ℝ, ℝ) ∞
      (fun y ↦ ((n + 2 : ℕ) : ℝ) * u y ^ (n + 1)) := contMDiff_const.mul (hu.pow _)
  have hdu := (gradient_contMDiff u hu).mdifferentiableAt (x := p) (by simp)
  change D (gradient (fun y ↦ u y ^ (n + 2))) p = _
  rw [show n + 2 = (n + 1) + 1 by omega, lpj_gpow u hu (n + 1),
    D.isCovariantDerivativeOnUniv.leibniz hdu
      (hcoeff.mdifferentiableAt (x := p) (by simp)),
    lpj_dscale _ (hu.pow (n + 1)) _ p, lpj_dpow u hu n p]
  simp only [smul_smul, mul_assoc]
  rfl

private lemma lpj_Lpow (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (n : ℕ) (p : M) :
    laplacian (fun y ↦ u y ^ (n + 2)) p =
      ((n + 2 : ℕ) : ℝ) * u p ^ (n + 1) * laplacian u p +
      ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * u p ^ n * ‖gradient u p‖ ^ 2 := by
  unfold laplacian
  rw [lpj_hpow u hu n p]
  change LinearMap.trace ℝ (TangentSpace model p)
    ((((n + 2 : ℕ) : ℝ) * u p ^ (n + 1)) • (hessian u p).toLinearMap +
      ((((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * u p ^ n) •
        mvfderiv model u p).toLinearMap.smulRight (gradient u p)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  have hpair : mvfderiv model u p (gradient u p) = ‖gradient u p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact InnerProductSpace.toDual_symm_apply.symm
  simp only [smul_eq_mul, ContinuousLinearMap.coe_coe, smul_apply, hpair]

private lemma lpj_qsmooth (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ ‖gradient u y‖ ^ 2) := by
  intro y
  simpa only [real_inner_self_eq_norm_sq] using
    (gradient_contMDiff u hu y).inner_bundle (IB := model) (gradient_contMDiff u hu y)

omit [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma lpj_dlinear (u v : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (a b : ℝ) (p : M) :
    mvfderiv model (fun y ↦ a * u y + b * v y) p =
      a • mvfderiv model u p + b • mvfderiv model v p := by
  have ha : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ a * u y) := contMDiff_const.mul hu
  have hb : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ b * v y) := contMDiff_const.mul hv
  rw [mvfderiv_fun_add (ha.mdifferentiableAt (x := p) (by simp))
    (hb.mdifferentiableAt (x := p) (by simp)),
    lpj_dscale u hu a p, lpj_dscale v hv b p]

omit [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma lpj_dpow_zero (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (p : M) (h0 : u p = 0) (n : ℕ) :
    mvfderiv model (fun y ↦ u y ^ (n + 2)) p = 0 := by
  simpa only [h0, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_smul] using
    lpj_dpow u hu (n + 1) p

private lemma lpj_hpow_zero (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (p : M) (h0 : u p = 0) (n : ℕ) :
    hessian (fun y ↦ u y ^ (n + 3)) p = 0 := by
  rw [show n + 3 = (n + 1) + 2 by omega, lpj_hpow u hu (n + 1) p]
  simp [h0]

omit [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma lpj_dpow_mul_zero (u v : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (p : M) (h0 : u p = 0) (n : ℕ) :
    mvfderiv model (fun y ↦ u y ^ (n + 2) * v y) p = 0 := by
  rw [mvfderiv_fun_mul ((hu.pow _).mdifferentiableAt (by simp))
    (hv.mdifferentiableAt (by simp)), lpj_dpow_zero u hu p h0 n]
  simp [h0]

private lemma lpj_dLcube (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (p : M) (h0 : u p = 0) :
    mvfderiv model (laplacian (fun y ↦ u y ^ 3)) p =
      (6 * ‖gradient u p‖ ^ 2) • mvfderiv model u p := by
  let q : M → ℝ := fun y ↦ ‖gradient u y‖ ^ 2
  have hq : ContMDiff model 𝓘(ℝ, ℝ) ∞ q := lpj_qsmooth u hu
  have hLu := laplacian_contMDiff u hu
  have heq : laplacian (fun y ↦ u y ^ 3) =
      fun y ↦ 3 * (u y ^ 2 * laplacian u y) + 6 * (u y * q y) := by
    funext y
    rw [show 3 = 1 + 2 from rfl, lpj_Lpow u hu 1 y]
    simp only [Nat.reduceAdd, Nat.cast_ofNat, pow_one, q]
    ring
  rw [heq, lpj_dlinear (fun y ↦ u y ^ 2 * laplacian u y) (fun y ↦ u y * q y)
    ((hu.pow 2).mul hLu) (hu.mul hq) 3 6 p,
    lpj_dpow_mul_zero u _ hu hLu p h0 0,
    mvfderiv_fun_mul (hu.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))]
  simp only [h0, smul_zero, zero_smul, zero_add, smul_smul, q]

private lemma lpj_dLhigh (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (p : M) (h0 : u p = 0) (n : ℕ) :
    mvfderiv model (laplacian (fun y ↦ u y ^ (n + 4))) p = 0 := by
  let q : M → ℝ := fun y ↦ ‖gradient u y‖ ^ 2
  have hq : ContMDiff model 𝓘(ℝ, ℝ) ∞ q := lpj_qsmooth u hu
  have hLu := laplacian_contMDiff u hu
  have heq : laplacian (fun y ↦ u y ^ (n + 4)) =
      fun y ↦ ((n + 4 : ℕ) : ℝ) * (u y ^ (n + 3) * laplacian u y) +
        (((n + 4 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ)) * (u y ^ (n + 2) * q y) := by
    funext y
    rw [show n + 4 = (n + 2) + 2 by omega, lpj_Lpow u hu (n + 2) y]
    simp only [Nat.add_assoc, Nat.reduceAdd, q]
    ring
  rw [heq, lpj_dlinear (fun y ↦ u y ^ (n + 3) * laplacian u y)
    (fun y ↦ u y ^ (n + 2) * q y) ((hu.pow (n + 3)).mul hLu)
    ((hu.pow (n + 2)).mul hq) _ _ p,
    show n + 3 = (n + 1) + 2 by omega,
    lpj_dpow_mul_zero u _ hu hLu p h0 (n + 1), lpj_dpow_mul_zero u _ hu hq p h0 n]
  simp only [smul_zero, add_zero]

private lemma lpj_dinner_zero (u v : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (p : M) (hdu : mvfderiv model u p = 0) (hhu : hessian u p = 0) :
    mvfderiv model (fun y ↦ inner ℝ (gradient u y) (gradient v y)) p = 0 := by
  apply (gradient_eq_zero_iff _ p).mp
  have hgu : gradient u p = 0 := (gradient_eq_zero_iff u p).mpr hdu
  rw [gradient_inner_eq_adjoint (gradient u) (gradient v)
    (gradient_contMDiff u hu p) (gradient_contMDiff v hv p)]
  change (hessian u p).adjoint (gradient v p) + (hessian v p).adjoint (gradient u p) = 0
  simp [hhu, hgu]

private lemma lpj_dLmul_flat (u v : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (p : M) (h0 : u p = 0) (hdu : mvfderiv model u p = 0) (hhu : hessian u p = 0) :
    mvfderiv model (laplacian (u * v)) p = v p • mvfderiv model (laplacian u) p := by
  have hLu := laplacian_contMDiff u hu
  have hLv := laplacian_contMDiff v hv
  have hLu0 : laplacian u p = 0 := by
    simp [laplacian, hhu]
  let B : M → ℝ := fun y ↦ inner ℝ (gradient u y) (gradient v y)
  have hB : ContMDiff model 𝓘(ℝ, ℝ) ∞ B := by
    intro y
    exact (gradient_contMDiff u hu y).inner_bundle (IB := model) (gradient_contMDiff v hv y)
  have hdB : mvfderiv model B p = 0 := lpj_dinner_zero u v hu hv p hdu hhu
  have heq : laplacian (u * v) =
      fun y ↦ u y * laplacian v y + v y * laplacian u y + 2 * B y := by
    funext y
    exact laplacian_mul u v hu hv y
  have hT : ContMDiff model 𝓘(ℝ, ℝ) ∞
      (fun y ↦ u y * laplacian v y + v y * laplacian u y) := (hu.mul hLv).add (hv.mul hLu)
  have h2B : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ 2 * B y) := contMDiff_const.mul hB
  have hT1 : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ u y * laplacian v y) := hu.mul hLv
  have hT2 : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ v y * laplacian u y) := hv.mul hLu
  rw [heq, mvfderiv_fun_add (hT.mdifferentiableAt (x := p) (by simp))
    (h2B.mdifferentiableAt (x := p) (by simp)),
    mvfderiv_fun_add (hT1.mdifferentiableAt (x := p) (by simp))
      (hT2.mdifferentiableAt (x := p) (by simp)),
    mvfderiv_fun_mul (hu.mdifferentiableAt (by simp)) (hLv.mdifferentiableAt (by simp)),
    mvfderiv_fun_mul (hv.mdifferentiableAt (by simp)) (hLu.mdifferentiableAt (by simp)),
    lpj_dscale B hB 2 p, h0, hdu, hLu0, hdB]
  simp only [zero_smul, smul_zero, zero_add, add_zero]

private lemma lpj_dLLquintic (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (p : M) (h0 : u p = 0) :
    mvfderiv model (laplacian (laplacian (fun y ↦ u y ^ 5))) p =
      (120 * ‖gradient u p‖ ^ 4) • mvfderiv model u p := by
  let q : M → ℝ := fun y ↦ ‖gradient u y‖ ^ 2
  have hq : ContMDiff model 𝓘(ℝ, ℝ) ∞ q := lpj_qsmooth u hu
  have hLu := laplacian_contMDiff u hu
  have heq : laplacian (fun y ↦ u y ^ 5) =
      fun y ↦ 5 * (u y ^ 4 * laplacian u y) + 20 * (u y ^ 3 * q y) := by
    funext y
    rw [show 5 = 3 + 2 from rfl, lpj_Lpow u hu 3 y]
    norm_num only [Nat.cast_ofNat, Nat.reduceAdd]
    dsimp only [q]
    ring
  have hLL : laplacian (laplacian (fun y ↦ u y ^ 5)) =
      fun y ↦ 5 * laplacian (fun y ↦ u y ^ 4 * laplacian u y) y +
        20 * laplacian (fun y ↦ u y ^ 3 * q y) y := by
    rw [heq]
    funext y
    exact laplacian_linearCombination _ _ ((hu.pow 4).mul hLu) ((hu.pow 3).mul hq) 5 20 y
  rw [hLL, lpj_dlinear (laplacian (fun y ↦ u y ^ 4 * laplacian u y))
    (laplacian (fun y ↦ u y ^ 3 * q y))
    (laplacian_contMDiff _ ((hu.pow 4).mul hLu))
    (laplacian_contMDiff _ ((hu.pow 3).mul hq)) 5 20 p]
  have hc : mvfderiv model (laplacian (fun y ↦ u y ^ 3 * q y)) p =
      q p • ((6 * q p) • mvfderiv model u p) := by
    change mvfderiv model (laplacian ((fun y ↦ u y ^ 3) * q)) p = _
    rw [lpj_dLmul_flat (fun y ↦ u y ^ 3) q (hu.pow 3) hq p (by simp [h0])
      (lpj_dpow_zero u hu p h0 1) (lpj_hpow_zero u hu p h0 0), lpj_dLcube u hu p h0]
  have h4 : mvfderiv model (laplacian (fun y ↦ u y ^ 4 * laplacian u y)) p = 0 := by
    change mvfderiv model (laplacian ((fun y ↦ u y ^ 4) * laplacian u)) p = _
    rw [lpj_dLmul_flat (fun y ↦ u y ^ 4) _ (hu.pow 4) hLu p (by simp [h0])
      (lpj_dpow_zero u hu p h0 2) (lpj_hpow_zero u hu p h0 1), lpj_dLhigh u hu p h0 0]
    exact smul_zero _
  rw [h4, hc]
  simp only [smul_zero, zero_add, smul_smul, q]
  congr 1
  ring

/-- Cubic and quintic powers of a centered smooth scalar give a triangular
pair of actual Laplacian differential jets while remaining flat through the Hessian. -/
theorem laplacian_cubic_quintic_jets
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (p : M) (h0 : u p = 0) :
    ((fun y ↦ u y ^ 3) p = 0 ∧
      mvfderiv model (fun y ↦ u y ^ 3) p = 0 ∧
      hessian (fun y ↦ u y ^ 3) p = 0 ∧
      mvfderiv model (laplacian (fun y ↦ u y ^ 3)) p =
        (6 * ‖gradient u p‖ ^ 2) • mvfderiv model u p) ∧
    ((fun y ↦ u y ^ 5) p = 0 ∧
      mvfderiv model (fun y ↦ u y ^ 5) p = 0 ∧
      hessian (fun y ↦ u y ^ 5) p = 0 ∧
      mvfderiv model (laplacian (fun y ↦ u y ^ 5)) p = 0 ∧
      mvfderiv model (laplacian (laplacian (fun y ↦ u y ^ 5))) p =
        (120 * ‖gradient u p‖ ^ 4) • mvfderiv model u p) := by
  exact ⟨⟨by simp [h0], lpj_dpow_zero u hu p h0 1, lpj_hpow_zero u hu p h0 0,
      lpj_dLcube u hu p h0⟩,
    ⟨by simp [h0], lpj_dpow_zero u hu p h0 3, lpj_hpow_zero u hu p h0 2,
      lpj_dLhigh u hu p h0 1, lpj_dLLquintic u hu p h0⟩⟩

end CriticalPoint
