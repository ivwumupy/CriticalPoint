module

public import CriticalPoint.Analysis.WeakL2JetSmooth
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Lindelof

/-!
# A smooth weak-jet representative on the prescribed open domain

If the original scalar `u` has actual native L2 weak jets of every finite order
on an open finite-dimensional real Hilbert domain `U`, then one actual function
is smooth on that same `U` and equals `u` almost everywhere there. The common jet
bound may depend on the order. No finite-volume or nonempty-domain assumption,
local representative, regularity or shrinking of the conclusion's domain is
supplied. Values of the constructed global function outside `U` are immaterial;
no smoothness across the boundary is asserted.

The proved local weak-jet smooth-representative theorem gives a smooth function
on a ball about each point of `U`. Native Lebesgue volume is positive on every
nonempty open set, so continuous almost-everywhere equal representatives agree
pointwise on their open overlaps. Choosing each point's representative value
gives a function locally equal to every such representative, hence smooth on
`U`. Finite-dimensional second countability supplies a countable open subcover.
The native countable-union almost-everywhere theorem then combines the genuine
local equalities on exactly `U`, rather than intersecting uncountably many
full-measure sets or replacing the prescribed domain by one selected ball.

This is the standard local-to-global Sobolev representative argument for the
fixed-domain quantitative elliptic construction underlying the geometric
regularity in Gu–Yau, `critical-points.pdf`, Theorem 1.2. Local weak jets and their
local Sobolev-to-smooth transfer are proved in the imported modules.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

namespace CriticalPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual weak L2 jets of every order give one smooth representative on the
same prescribed open domain, with its original almost-everywhere values. -/
theorem exists_smoothOn_ae_eq_of_all_order_weak_jets
    {U : TopologicalSpace.Opens E} {u : E → ℝ}
    (hjets : ∀ n : ℕ, ∃ C : ℝ, HasL2WeakJet U n u C) :
    ∃ f : E → ℝ, ContDiffOn ℝ ∞ f (U : Set E) ∧ f =ᵐ[volume.restrict U] u := by
  classical
  have hlocal (p : U) := exists_local_smooth_ae_eq_of_all_weakJet hjets p p.property
  choose r hr hsub g hg heq using hlocal
  let W : U → Set E := fun p ↦ ball (p : E) (r p)
  have hWU (p : U) : W p ⊆ (U : Set E) :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith [hr p])).trans (hsub p))
  have hover (p q : U) : EqOn (g p) (g q) (W p ∩ W q) := by
    have hp : g p =ᵐ[volume.restrict (W p ∩ W q)] u :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (heq p)
    have hq : g q =ᵐ[volume.restrict (W p ∩ W q)] u :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (heq q)
    exact volume.eqOn_open_of_ae_eq (hp.trans hq.symm) (isOpen_ball.inter isOpen_ball)
      (hg p).continuous.continuousOn (hg q).continuous.continuousOn
  let f : E → ℝ := fun x ↦ if hx : x ∈ U then g ⟨x, hx⟩ x else 0
  have hfg (p : U) : EqOn f (g p) (W p) := by
    intro x hx
    have hxU : x ∈ U := hWU p hx
    simp only [f, dite_eq_left hxU]
    exact hover ⟨x, hxU⟩ p ⟨mem_ball_self (hr ⟨x, hxU⟩), hx⟩
  have hf : ContDiffOn ℝ ∞ f (U : Set E) := by
    intro x hx
    let p : U := ⟨x, hx⟩
    have hloc : f =ᶠ[𝓝 x] g p := by
      filter_upwards [ball_mem_nhds x (hr p)] with y hy
      exact hfg p hy
    exact ((hg p).contDiffAt.congr_of_eventuallyEq hloc).contDiffWithinAt
  refine ⟨f, hf, ?_⟩
  have hcover : (⋃ p : U, W p) = (U : Set E) := by
    apply Subset.antisymm
    · exact iUnion_subset hWU
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨s, hs, hsu⟩ := eq_open_union_countable W (fun _ ↦ isOpen_ball)
  have hs_ae : f =ᵐ[volume.restrict (⋃ p ∈ s, W p)] u := by
    apply (ae_eq_restrict_biUnion_iff W hs f u).mpr
    intro p _
    filter_upwards [heq p, ae_restrict_mem isOpen_ball.measurableSet] with x hxu hxW
    exact (hfg p hxW).trans hxu
  simpa only [hsu, hcover] using hs_ae

end CriticalPoint
