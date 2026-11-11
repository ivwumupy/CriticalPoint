module

public import CriticalPoint.Geometry.Surface
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Coordinate differentiation at a zero of an actual tangent section

In any compatible tangent-bundle trivialization, the derivative of the
coordinate function of a differentiable section vanishing at the base point
is the coordinate representation of its actual Levi-Civita derivative.
The original ambient metric and tangent norms are retained. No normal,
parallel, or flat frame, and no regularity away from the point, is assumed.

Expand the section in the genuine smooth local frame supplied by the
trivialization. The section is zero precisely when its frame coefficients
are zero there. Connection locality and the actual Leibniz rule therefore
leave only the differentiated coefficients. Differentiating the coordinate
expansion gives the same linear combination of the model basis vectors.
This derives the vanishing of the connection's zeroth-order contribution,
without assuming a connection-coordinate or first-jet dependence formula.

Source: the geometric-to-coordinate linearization for Gu–Yau,
`critical-points.pdf`, Proposition 2.2. Actual inverse-chart pullback and
Hessian/energy critical-point specializations are consumers of this result;
no geodesic coordinates or small-circle flux integral is asserted here.
-/

@[expose] public section

open Bundle FiberBundle Module Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance sectionDerivativeAtZeroMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- At a zero of a differentiable tangent section, actual coordinate and
covariant derivatives agree in every compatible tangent trivialization. -/
theorem mfderiv_coordinates_eq_covariantDerivative_of_eq_zero
    (τ : Trivialization Plane
      (TotalSpace.proj : TotalSpace Plane (TangentSpace model : M → Type _) → M))
    [MemTrivializationAtlas τ] (X : ∀ y : M, TangentSpace model y) {x : M}
    (hx : x ∈ τ.baseSet)
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M)) x)
    (hzero : X x = 0) (v : TangentSpace model x) :
    mfderiv model model (fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2) x v =
      τ.linearMapAt ℝ x (∇ X x v) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let s := τ.localFrame b
  let a (i : Fin 2) (y : M) := τ.localFrameCoeff model b i y (X y)
  have hs (i) : MDifferentiableAt model model.tangent
      (fun y ↦ (s i y : TangentBundle model M)) x :=
    (contMDiffAt_localFrame_of_mem ∞ τ b i hx).mdifferentiableAt (by simp)
  have ha (i) : MDifferentiableAt model 𝓘(ℝ, ℝ) (a i) x :=
    mdifferentiableAt_localFrameCoeff b hx hX i
  have haz (i) : a i x = 0 := by simp only [a, hzero, map_zero]
  have hsum : MDifferentiableAt model model.tangent
      (fun y ↦ ((a 0 y • s 0 y + a 1 y • s 1 y : TangentSpace model y) :
        TangentBundle model M)) x :=
    mdifferentiableAt_add_section ((ha 0).smul_section (hs 0)) ((ha 1).smul_section (hs 1))
  have heq : ∀ᶠ y in 𝓝 x, X y = a 0 y • s 0 y + a 1 y • s 1 y := by
    simpa only [Fin.sum_univ_two] using
      (τ.eventually_eq_localFrame_sum_coeff_smul (I := model) b (s := X) hx)
  have hcov : ∇ X x v = mvfderiv model (a 0) x v • s 0 x +
      mvfderiv model (a 1) x v • s 1 x := by
    rw [(∇).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hX hsum (by simp) heq]
    change ∇ (a 0 • s 0 + a 1 • s 1) x v = _
    rw [(∇).isCovariantDerivativeOnUniv.add ((ha 0).smul_section (hs 0))
      ((ha 1).smul_section (hs 1)),
      (∇).isCovariantDerivativeOnUniv.leibniz (hs 0) (ha 0),
      (∇).isCovariantDerivativeOnUniv.leibniz (hs 1) (ha 1)]
    simp only [haz, zero_smul, zero_add, add_apply, ContinuousLinearMap.smulRight_apply]
  have hframe (i : Fin 2) : τ.linearMapAt ℝ x (s i x) = b i := by
    simp only [s, τ.localFrame_apply_of_mem_baseSet b hx, Trivialization.basisAt,
      Basis.map_apply, Trivialization.linearEquivAt_symm_apply]
    rw [τ.linearMapAt_apply, ite_eq_left hx]
    exact congrArg Prod.snd (τ.apply_mk_symm hx (b i))
  have hcoords : (fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2) =ᶠ[𝓝 x]
      (fun y ↦ a 0 y • b 0 + a 1 y • b 1) := by
    filter_upwards [τ.open_baseSet.mem_nhds hx] with y hy
    have hc (i : Fin 2) : a i y = b.repr (τ (TotalSpace.mk' Plane y (X y))).2 i :=
      τ.localFrameCoeff_eq_coeff (I := model) (b := b) hy
    rw [hc 0, hc 1]
    have hb := b.sum_repr ((τ (TotalSpace.mk' Plane y (X y))).2)
    simpa only [Fin.sum_univ_two] using hb.symm
  rw [hcov, map_add, map_smul, map_smul, hframe, hframe]
  rw [hcoords.mfderiv_eq (I := model) (I' := model)]
  change mvfderiv model
    (a 0 • (fun _ : M ↦ b 0) + a 1 • (fun _ : M ↦ b 1)) x v = _
  rw [mvfderiv_add ((ha 0).smul (mdifferentiableAt_const (c := b 0)))
      ((ha 1).smul (mdifferentiableAt_const (c := b 1))),
    mvfderiv_smul (ha 0) (mdifferentiableAt_const (c := b 0)),
    mvfderiv_smul (ha 1) (mdifferentiableAt_const (c := b 1))]
  simp only [mvfderiv_const, smul_zero, zero_add, add_apply,
    ContinuousLinearMap.smulRight_apply]

end CriticalPoint
