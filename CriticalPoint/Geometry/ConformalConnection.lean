module

public import CriticalPoint.Geometry.ConformalMetric
import Mathlib.Tactic.LinearCombination

/-!
# The actual Levi-Civita connection under a conformal metric change

For a globally smooth positive factor `ρ`, compare the native Levi-Civita
connections of the given smooth metric `g` and the actual metric
`conformalMetric g ρ`. The input vector field need only be manifold-differentiable
at the evaluation point, and the differentiating tangent vector is arbitrary.
The correction is `(2ρ)⁻¹(dρ(v)X + dρ(X)v - g(X,v) grad_g ρ)`.
Both sides of the public theorem explicitly install the metric's own Riemannian
bundle. In particular, the gradient on the right is that of `g`.

Apply the public pointwise Koszul formula in both actual metrics. Differentiate
the global inner-product scaling identity using the genuine scalar product
rule. All bracket and metric-derivative terms cancel except the three displayed
first-derivative terms. Canonical bundle extensions supply differentiable fields
with the prescribed direction and testing values at the center. Pairing against
every tangent vector, metric duality identifies the resulting vector correction.
No normal frame, smoothness of the input field off the point, or supplied
connection law is used; all regularity downgrades concern proofs only.

This is standard conformal Riemannian calculus, needed for the actual conformal
Gaussian-curvature variation in the genericity inputs cited by Gu–Yau,
`critical-points.pdf`, p. 2. It does not re-prove the existing conformal Laplacian
law or assert curvature variation or genericity.
-/

public section

open Bundle VectorField ContinuousLinearMap
open scoped Manifold ContDiff RealInnerProductSpace

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private lemma conformalConnection_inner_mdifferentiableAt (g : SmoothMetric M)
    {X Y : ∀ y : M, TangentSpace model y} {x : M}
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : MDifferentiableAt model model.tangent (fun y ↦ (Y y : TangentBundle model M)) x) :
    MDifferentiableAt model 𝓘(ℝ, ℝ) (fun y ↦ g.inner y (X y) (Y y)) x := by
  let _conformalConnectionMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact MDifferentiableAt.inner_bundle (IB := model) hX hY

private lemma conformalConnection_koszul (g : SmoothMetric M)
    {X Y Z : ∀ y : M, TangentSpace model y} {x : M}
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : MDifferentiableAt model model.tangent (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : MDifferentiableAt model model.tangent (fun y ↦ (Z y : TangentBundle model M)) x) :
    g.inner x
      (letI _conformalConnectionMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨g.toRiemannianMetric⟩;
        CovariantDerivative.leviCivitaConnection model M Y x (X x)) (Z x) =
      (mvfderiv model (fun y ↦ g.inner y (Y y) (Z y)) x (X x) +
        mvfderiv model (fun y ↦ g.inner y (Z y) (X y)) x (Y x) -
        mvfderiv model (fun y ↦ g.inner y (X y) (Y y)) x (Z x) -
        g.inner x (Y x) (mlieBracket model X Z x) -
        g.inner x (Z x) (mlieBracket model Y X x) +
        g.inner x (X x) (mlieBracket model Z Y x)) / 2 := by
  let _conformalConnectionMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection model).apply_eq
    model hX hY hZ

private lemma conformalConnection_inner (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ y, 0 < ρ y)
    {X Y Z : ∀ y : M, TangentSpace model y} {x : M}
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : MDifferentiableAt model model.tangent (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : MDifferentiableAt model model.tangent (fun y ↦ (Z y : TangentBundle model M)) x) :
    g.inner x
      (letI _conformalConnectionMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
        CovariantDerivative.leviCivitaConnection model M Y x (X x)) (Z x) =
      g.inner x
        (letI _conformalConnectionMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
            ⟨g.toRiemannianMetric⟩;
          CovariantDerivative.leviCivitaConnection model M Y x (X x)) (Z x) +
        (mvfderiv model ρ x (X x) * g.inner x (Y x) (Z x) +
          mvfderiv model ρ x (Y x) * g.inner x (Z x) (X x) -
          mvfderiv model ρ x (Z x) * g.inner x (X x) (Y x)) / (2 * ρ x) := by
  have hh := conformalConnection_koszul (conformalMetric g ρ hρ hρpos) hX hY hZ
  have hg := conformalConnection_koszul g hX hY hZ
  have hρd := hρ.mdifferentiable (by simp) x
  have hρx := (hρpos x).ne'
  simp_rw [conformalMetric_inner] at hh
  rw [mvfderiv_fun_mul hρd (conformalConnection_inner_mdifferentiableAt g hY hZ),
    mvfderiv_fun_mul hρd (conformalConnection_inner_mdifferentiableAt g hZ hX),
    mvfderiv_fun_mul hρd (conformalConnection_inner_mdifferentiableAt g hX hY)] at hh
  simp only [add_apply, _root_.smul_apply, smul_eq_mul] at hh
  apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hρx))
  field_simp
  linear_combination 2 * hh - 2 * ρ x * hg

/-- The native connection of an actual positive conformal metric, for a field
that is only differentiable at the point and an arbitrary tangent direction. -/
theorem leviCivitaConnection_conformal (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ y, 0 < ρ y)
    (X : ∀ y : M, TangentSpace model y) {x : M}
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M)) x)
    (v : TangentSpace model x) :
    (letI _conformalConnectionMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
      CovariantDerivative.leviCivitaConnection model M X x v) =
    (letI _conformalConnectionMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      CovariantDerivative.leviCivitaConnection model M X x v +
        (2 * ρ x)⁻¹ •
          (mvfderiv model ρ x v • X x + mvfderiv model ρ x (X x) • v -
            g.inner x (X x) v • gradient ρ x)) := by
  let _conformalConnectionMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  have h := conformalConnection_inner g ρ hρ hρpos
    (FiberBundle.mdifferentiableAt_extend model Plane v) hX
    (FiberBundle.mdifferentiableAt_extend model Plane w)
  simp only [FiberBundle.extend_apply_self] at h
  change g.inner x _ w = g.inner x _ w
  have hd : g.inner x (gradient ρ x) w = mvfderiv model ρ x w :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (E := TangentSpace model x) (x := w) (y := mfderiv model 𝓘(ℝ, ℝ) ρ x)
  rw [h]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, _root_.smul_apply, smul_eq_mul]
  rw [hd, g.symm x w v, g.symm x v (X x)]
  ring

end CriticalPoint
