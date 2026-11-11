module

public import CriticalPoint.Geometry.EndomorphismDerivativeMetric
public import CriticalPoint.Geometry.ConnectionCommutator
public import CriticalPoint.Geometry.GaussianCurvature
import Mathlib.Tactic.LinearCombination

/-!
# The connection derivative of an actual local Killing field

For a smooth local Killing field `X`, the covariant derivative of the actual
endomorphism `∇X` satisfies `D(∇X)(v)w = R(v,X)w`. On the actual surface this is
`K • (⟪X,w⟫ • v - ⟪v,w⟫ • X)`. Only the existing local Killing equation on an
open set is required; the metric, tangent norms and Levi-Civita connection
remain the caller's. The sign agrees with the standard positive Gauss convention.

The Killing equation gives a genuine neighborhood skew-adjoint relation, and
proved metric compatibility differentiates that relation. Genuine smooth center
extensions in the general connection commutator, followed by the actual Gauss
formula, give the antisymmetrization of `D(∇X)`. After subtracting the displayed
curvature expression and pairing with a third vector, the residual is symmetric
in its first two arguments and skew in its last two. Six swaps force it to zero.
No flat frame, global smoothness, eventual C∞ inference, or assumed derivative
or curvature identity is used.

Source role: the finite-type Killing equation used in preserving curvature
invariants for Beig–Chruściel–Schoen's no-local-Killing genericity input to
Gu–Yau, `critical-points.pdf`, Theorem 1.2. Preservation of Gaussian curvature,
Laplacian commutation and genericity itself are separate, not asserted here.
-/

@[expose] public section

open Bundle Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

private lemma killingDerivative_six_swaps {E : Type*} (T : E → E → E → ℝ)
    (hsym : ∀ v w z, T v w z = T w v z)
    (hskew : ∀ v w z, T v w z = -T v z w) (v w z : E) : T v w z = 0 := by
  have h1 := hsym v w z
  have h2 := hskew w v z
  have h3 := hsym w z v
  have h4 := hskew z w v
  have h5 := hsym z v w
  have h6 := hskew v z w
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance killingDerivativeMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- The actual induced derivative of a local Killing field's connection
endomorphism is `R(v,X)w`, in the standard-sign surface Gauss form. -/
theorem endomorphismDerivative_leviCivita_of_isKillingOn
    (X : ∀ y : M, TangentSpace model y) {U : Set M} (hU : IsOpen U)
    (hKill : IsKillingOn X U) {x : M} (hx : x ∈ U) (v w : TangentSpace model x) :
    endomorphismDerivative (fun y ↦ ∇ X y) x v w =
      gaussianCurvature x • (inner ℝ (X x) w • v - inner ℝ v w • X x) := by
  have hX := hKill.1.contMDiffAt (hU.mem_nhds hx)
  have hA := leviCivita_hom_contMDiffAt X hX
  let D := endomorphismDerivative (fun y ↦ ∇ X y) x
  have hmetric : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace model y,
      inner ℝ (∇ X y a) b = (-1 : ℝ) * inner ℝ a (∇ X y b) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    intro a b
    have h := hKill.2 y hy a b
    linarith
  have hskew (a b c : TangentSpace model x) :
      inner ℝ (D a b) c = -inner ℝ (D a c) b := by
    have h := endomorphismDerivative_inner_relation (fun y ↦ ∇ X y) (-1) hA
      hmetric a b c
    simpa only [neg_one_mul, real_inner_comm b (D a c)] using h
  have hcomm (a b : TangentSpace model x) :
      D a b - D b a = gaussianCurvature x •
        (inner ℝ b (X x) • a - inner ℝ a (X x) • b) := by
    let A := FiberBundle.extend Plane a
    let B := FiberBundle.extend Plane b
    have ha : ContMDiffAt model model.tangent ∞
        (fun y ↦ (A y : TangentBundle model M)) x :=
      FiberBundle.contMDiffAt_extend model Plane a
    have hb : ContMDiffAt model model.tangent ∞
        (fun y ↦ (B y : TangentBundle model M)) x :=
      FiberBundle.contMDiffAt_extend model Plane b
    have h := endomorphismDerivative_leviCivita_comm X A B hX ha hb
    rw [← curvatureTensor_apply A B X ha hb hX, curvatureTensor_eq_gauss_form] at h
    simpa only [A, B, FiberBundle.extend_apply_self] using h
  let T : TangentSpace model x → TangentSpace model x → TangentSpace model x → ℝ :=
    fun a b c ↦ inner ℝ (D a b) c - gaussianCurvature x *
      (inner ℝ (X x) b * inner ℝ a c - inner ℝ a b * inner ℝ (X x) c)
  have hTsym (a b c : TangentSpace model x) : T a b c = T b a c := by
    have h := congrArg (fun z : TangentSpace model x ↦ inner ℝ z c) (hcomm a b)
    simp only [inner_sub_left, real_inner_smul_left] at h
    rw [← real_inner_comm b (X x), ← real_inner_comm a (X x)] at h
    dsimp only [T]
    rw [← real_inner_comm b a]
    linear_combination h
  have hTskew (a b c : TangentSpace model x) : T a b c = -T a c b := by
    dsimp only [T]
    linear_combination hskew a b c
  apply ext_inner_right ℝ
  intro z
  have hzero := killingDerivative_six_swaps T hTsym hTskew v w z
  dsimp only [T] at hzero
  simpa only [inner_sub_left, real_inner_smul_left] using sub_eq_zero.mp hzero


end CriticalPoint
