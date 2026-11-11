module

public import CriticalPoint.Geometry.FlatCoverAlignment
import Mathlib.Topology.LocallyConstant.Basic

/-! The parallel kernel direction on the Euclidean covering in §5.4. -/

public section
open Filter Set
open scoped Topology Manifold ContDiff
namespace CriticalPoint

/-- If each kernel line admits a constant nonzero generator near each point,
the lifted kernel is globally constant. This retains the derivative balance
without making local choices of sign agree. -/
theorem exists_constant_kernel_of_local_directions (K : Plane → Submodule ℝ Plane)
    (hK : ∀ z, K z ≠ ⊤) (D : Plane → Plane →L[ℝ] ℝ)
    (hloc : ∀ z, ∃ e : Plane, e ≠ 0 ∧ ∀ᶠ w in 𝓝 z, e ∈ K w ∧ D w e = 0) :
    ∃ e : Plane, e ≠ 0 ∧ ∀ w, e ∈ K w ∧ D w e = 0 := by
  have hspan (z : Plane) {e : Plane} (he : e ≠ 0) (heK : e ∈ K z) :
      ℝ ∙ e = K z := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem e (K z)).mpr heK)
    rw [finrank_span_singleton he]
    have H := Submodule.finrank_lt (hK z)
    have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
    omega
  have hconst : IsLocallyConstant K := by
    apply (IsLocallyConstant.iff_eventually_eq K).mpr
    intro z
    obtain ⟨e, he, h⟩ := hloc z
    filter_upwards [h] with x hx
    exact (hspan x he hx.1).symm.trans (hspan z he h.self_of_nhds.1)
  obtain ⟨e, he, h₀⟩ := hloc 0
  refine ⟨e, he, fun w ↦ ?_⟩
  have heK : e ∈ K w :=
    (hconst.apply_eq_of_preconnectedSpace 0 w) ▸ h₀.self_of_nhds.1
  obtain ⟨u, hu, h⟩ := hloc w
  have hw := h.self_of_nhds
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((hspan w hu hw.1).symm ▸ heK)
  exact ⟨heK, by rw [← hc, map_smul, hw.2, smul_zero]⟩

end CriticalPoint
