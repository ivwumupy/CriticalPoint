module

public import Mathlib.Topology.Homotopy.Lifting

/-! Deck transformations of the simply connected cover used in §5.4. -/

public section

namespace CriticalPoint

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] {p : E → M}

/-- A deck transformation of a connected covering which fixes one point is the identity. -/
theorem deck_eq_refl_of_fixed [PreconnectedSpace E] (hp : IsCoveringMap p)
    (h : E ≃ₜ E) (hh : p ∘ h = p) {x : E} (hx : h x = x) : h = Homeomorph.refl E := by
  have heq : (h : E → E) = id := hp.eq_of_comp_eq h.continuous continuous_id hh x hx
  exact Homeomorph.ext (congrFun heq)

/-- Two points of the same fiber in a simply connected covering are related by a
deck transformation. Its inverse is the lift with the base points exchanged. -/
theorem exists_deck_of_same_fiber [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) {x y : E} (hxy : p x = p y) :
    ∃ h : E ≃ₜ E, p ∘ h = p ∧ h x = y := by
  let f : C(E, M) := ⟨p, hp.continuous⟩
  obtain ⟨g, ⟨hgx, hg⟩, _⟩ := hp.existsUnique_continuousMap_lifts f x y hxy.symm
  obtain ⟨k, ⟨hky, hk⟩, _⟩ := hp.existsUnique_continuousMap_lifts f y x hxy
  have leftInv : (k : E → E) ∘ g = id := by
    exact hp.eq_of_comp_eq (k.continuous.comp g.continuous) continuous_id
      ((congrArg (fun a : E → M ↦ a ∘ g) hk).trans hg) x ((congrArg k hgx).trans hky)
  have rightInv : (g : E → E) ∘ k = id := by
    exact hp.eq_of_comp_eq (g.continuous.comp k.continuous) continuous_id
      ((congrArg (fun a : E → M ↦ a ∘ k) hg).trans hk) y ((congrArg g hky).trans hgx)
  exact ⟨{ toFun := g, invFun := k, left_inv := congrFun leftInv,
           right_inv := congrFun rightInv, continuous_toFun := g.continuous,
           continuous_invFun := k.continuous }, hg, hgx⟩

end CriticalPoint
