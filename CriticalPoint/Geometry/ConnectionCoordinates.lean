module

public import CriticalPoint.Geometry.SectionDerivativeAtZero
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Actual connection coordinates in a compatible frame

For an actual tangent-bundle trivialization and any model basis, the coordinates
of the Levi-Civita derivative of a section are its differentiated coordinates
plus the actual connection derivatives of the coordinate-constant basis sections,
weighted by the section's coordinate values. The input section is assumed only
manifold differentiable at the chosen point in the trivialization's base set.
There is no normal/parallel or commuting-frame assumption, isometry, supplied
coefficient law or regularity of the input section on a neighborhood.

The canonical `NormedSpace.fromTangentSpace` identifies only the tangent of the
normed model codomain with `Plane`, so the coordinate differential and correction
sum have the same type. The original ambient tangent norms, Riemannian metric
and Levi-Civita connection are unchanged; the actual trivialization is not
asserted to preserve the metric.

Fix the coordinate value `c` of the section at the point. The actual section
`Z y = τ.symmL ℝ y c` has constant coordinates on the true open base-set germ.
The native smooth-atlas criterion makes this section and the coordinate basis
sections smooth at the point. Subtracting Z gives a differentiable section
which genuinely vanishes there. The proved zero-section coordinate theorem
identifies its connection derivative with the derivative of the original
coordinates, since subtracting c has zero derivative. Native connection
addition, constant scaling and the model-basis expansion of c then produce
the full correction term.

Source: the standard coordinate expression of a connection, derived from the
actual zero-section theorem used in the Gu–Yau Proposition 2.2 linearization.
This is infrastructure for the later divergence-density transport, not a
formula for a density derivative, a divergence theorem or a global integral.
-/

@[expose] public section

open Bundle FiberBundle Module Filter
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance connectionCoordinatesMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem coordinate_constant_section
    (τ : Trivialization Plane
      (TotalSpace.proj : TotalSpace Plane (TangentSpace model : M → Type _) → M))
    [MemTrivializationAtlas τ] {x : M} (hx : x ∈ τ.baseSet) (c : Plane) :
    ContMDiffAt model model.tangent ∞
        (fun y ↦ (τ.symmL ℝ y c : TangentBundle model M)) x ∧
      (fun y ↦ (τ (TotalSpace.mk' Plane y (τ.symmL ℝ y c))).2) =ᶠ[𝓝 x]
        (fun _ : M ↦ c) := by
  have heq : (fun y ↦ (τ (TotalSpace.mk' Plane y (τ.symmL ℝ y c))).2) =ᶠ[𝓝 x]
      (fun _ : M ↦ c) := by
    filter_upwards [τ.open_baseSet.mem_nhds hx] with y hy
    rw [τ.symmL_apply hy]
    exact congrArg Prod.snd (τ.apply_mk_symm hy c)
  exact ⟨(τ.contMDiffAt_section_iff (IB := model) (n := ∞) hx).mpr
    (contMDiffAt_const.congr_of_eventuallyEq heq), heq⟩

/-- The actual Levi-Civita connection formula in any compatible tangent frame,
with only pointwise differentiability of the input section. -/
theorem covariantDerivative_coordinates
    (τ : Trivialization Plane
      (TotalSpace.proj : TotalSpace Plane (TangentSpace model : M → Type _) → M))
    [MemTrivializationAtlas τ] (b : Basis (Fin 2) ℝ Plane)
    (X : ∀ y : M, TangentSpace model y) {x : M} (hx : x ∈ τ.baseSet)
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M)) x)
    (v : TangentSpace model x) :
    τ.linearMapAt ℝ x (∇ X x v) =
      NormedSpace.fromTangentSpace ((τ (TotalSpace.mk' Plane x (X x))).2)
        (mfderiv model model (fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2) x v) +
        ∑ i : Fin 2, b.repr (τ.linearMapAt ℝ x (X x)) i •
          τ.linearMapAt ℝ x (∇ (fun y ↦ τ.symmL ℝ y (b i)) x v) := by
  classical
  let c : Plane := τ.linearMapAt ℝ x (X x)
  let Z : ∀ y : M, TangentSpace model y := fun y ↦ τ.symmL ℝ y c
  let W : ∀ y : M, TangentSpace model y := X - Z
  have hZinfo := coordinate_constant_section τ hx c
  have hZ : MDifferentiableAt model model.tangent (fun y ↦ (Z y : TangentBundle model M)) x :=
    hZinfo.1.mdifferentiableAt (by simp)
  have hZx : Z x = X x := τ.symmL_continuousLinearMapAt hx (X x)
  have hW : MDifferentiableAt model model.tangent (fun y ↦ (W y : TangentBundle model M)) x :=
    mdifferentiableAt_sub_section hX hZ
  have hzero : W x = 0 := by
    change X x - Z x = 0
    rw [hZx, sub_self]
  have hcX := (τ.mdifferentiableAt_section_iff model X hx).mp hX
  have hCW : (fun y ↦ (τ (TotalSpace.mk' Plane y (W y))).2) =ᶠ[𝓝 x]
      (fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2 - c) := by
    filter_upwards [τ.open_baseSet.mem_nhds hx, hZinfo.2] with y hy hzy
    change (τ (TotalSpace.mk' Plane y (X y - Z y))).2 = _
    rw [(τ.linear ℝ hy).map_sub, hzy]
  have hdCW : mvfderiv model (fun y ↦ (τ (TotalSpace.mk' Plane y (W y))).2) x v =
      mvfderiv model (fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2) x v := by
    change mfderiv model model (fun y ↦ (τ (TotalSpace.mk' Plane y (W y))).2) x v =
      mfderiv model model (fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2) x v
    rw [hCW.mfderiv_eq (I := model) (I' := model)]
    change mvfderiv model ((fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2) - (fun _ ↦ c)) x v =
      mvfderiv model (fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2) x v
    rw [mvfderiv_sub hcX mdifferentiableAt_const]
    simp only [mvfderiv_const, sub_zero]
  have hWcoord : mvfderiv model (fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2) x v =
      τ.linearMapAt ℝ x (∇ W x v) := by
    rw [← hdCW]
    exact mfderiv_coordinates_eq_covariantDerivative_of_eq_zero τ W hx hW hzero v
  have hdecomp : W + Z = X := by
    funext y
    exact sub_add_cancel (X y) (Z y)
  have hLCX := (∇).isCovariantDerivativeOnUniv.add hW hZ
  rw [hdecomp] at hLCX
  let S (i : Fin 2) (y : M) : TangentSpace model y := τ.symmL ℝ y (b i)
  have hS (i : Fin 2) : MDifferentiableAt model model.tangent
      (fun y ↦ (S i y : TangentBundle model M)) x :=
    (coordinate_constant_section τ hx (b i)).1.mdifferentiableAt (by simp)
  have hZsum : Z = (b.repr c 0) • S 0 + (b.repr c 1) • S 1 := by
    funext y
    simpa only [Z, S, Fin.sum_univ_two, map_add, map_smul, Pi.add_apply, Pi.smul_apply] using
      congrArg (τ.symmL ℝ y) (b.sum_repr c).symm
  have hLCZ : ∇ Z x = (b.repr c 0) • ∇ (S 0) x + (b.repr c 1) • ∇ (S 1) x := by
    rw [hZsum, (∇).isCovariantDerivativeOnUniv.add
      ((hS 0).smul_const_section (a := b.repr c 0))
      ((hS 1).smul_const_section (a := b.repr c 1)),
      (∇).isCovariantDerivativeOnUniv.smul_const (b.repr c 0) (hS 0),
      (∇).isCovariantDerivativeOnUniv.smul_const (b.repr c 1) (hS 1)]
  have hZcoord : τ.linearMapAt ℝ x (∇ Z x v) =
      ∑ i : Fin 2, b.repr c i • τ.linearMapAt ℝ x (∇ (fun y ↦ τ.symmL ℝ y (b i)) x v) := by
    rw [hLCZ]
    simp only [add_apply, smul_apply,
      map_add, map_smul, Fin.sum_univ_two, S]
  change τ.linearMapAt ℝ x (∇ X x v) =
    mvfderiv model (fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2) x v + _
  rw [hLCX, add_apply, map_add, ← hWcoord, hZcoord]

end CriticalPoint
