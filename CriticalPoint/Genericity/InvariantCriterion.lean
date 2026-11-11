module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Topology.Separation.Hausdorff

/-!
# A dense scalar-invariant obstruction to local Killing fields

For two real scalar functions, suppose every local Killing field annihilates
both manifold differentials. If their joint differential is injective on a
dense set, there are no nonzero local Killing fields. The differential used
here is Mathlib's `mvfderiv`, the actual manifold derivative with its target
tangent space identified canonically with the real scalars.

The intended geometric specialization is scalar curvature `R` and
`laplacian R`. Their invariance under Killing fields is an independent
geometric obligation, stated explicitly as two hypotheses rather than proved
here. Neither smoothness of the scalar functions nor a metric perturbation
or genericity assertion is needed for this implication.

The proof first forces a Killing field to vanish at the good points of its
open domain. Its squared length is continuous by the smoothness included in
`IsKillingOn` and smoothness of the metric. Density then forces its squared
length, and hence the field, to vanish throughout that domain. Using the
real squared length avoids imposing a separation hypothesis on the tangent
total space.

Source: Beig–Chruściel–Schoen, *KIDs are non-generic*, Theorem 3.1 and the
opening of §4. The scalar-invariant argument is explicitly all-dimensional;
on surfaces its two invariants are `R` and `ΔR`.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- If local Killing fields annihilate two scalar differentials whose joint map is
injective on a dense set, there is no nonzero local Killing field. The two
annihilation hypotheses are separate geometric invariance assumptions; the
continuity needed for the density argument follows from `IsKillingOn`. -/
theorem no_localKilling_of_dense_invariant_differentials (F G : M → ℝ)
    (hF : ∀ (U : Set M) (X : ∀ x : M, TangentSpace model x),
      IsOpen U → IsKillingOn X U → ∀ x ∈ U, mvfderiv model F x (X x) = 0)
    (hG : ∀ (U : Set M) (X : ∀ x : M, TangentSpace model x),
      IsOpen U → IsKillingOn X U → ∀ x ∈ U, mvfderiv model G x (X x) = 0)
    (hdense : Dense {x : M | Function.Injective
      (fun w : TangentSpace model x ↦ (mvfderiv model F x w, mvfderiv model G x w))}) :
    ¬ HasLocalKillingField (M := M) := by
  rintro ⟨U, X, hU, hX, x, hxU, hx⟩
  let S : Set M := {y : M | Function.Injective
    (fun w : TangentSpace model y ↦ (mvfderiv model F y w, mvfderiv model G y w))}
  have hz : ∀ y ∈ U ∩ S, X y = 0 := by
    intro y hy
    apply hy.2
    simp only [hF U X hU hX y hy.1, hG U X hU hX y hy.1, map_zero]
  have hq : ContinuousOn (fun y ↦ inner ℝ (X y) (X y)) U :=
    (hX.1.inner_bundle hX.1).continuousOn
  have heq : Set.EqOn (fun y ↦ inner ℝ (X y) (X y)) (fun _ ↦ (0 : ℝ)) (U ∩ S) := by
    intro y hy
    simp only [hz y hy, inner_zero_left]
  have heqU : Set.EqOn (fun y ↦ inner ℝ (X y) (X y)) (fun _ ↦ (0 : ℝ)) U :=
    heq.of_subset_closure hq continuousOn_const Set.inter_subset_left
      (hdense.open_subset_closure_inter hU)
  exact hx (inner_self_eq_zero.mp (heqU hxU))

end CriticalPoint
