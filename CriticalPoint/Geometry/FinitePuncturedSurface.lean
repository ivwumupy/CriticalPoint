module

public import CriticalPoint.Geometry.CylinderEnds
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Connectedness of the regular locus in the proof of Theorem 1.1. -/

public section
open Filter Set Topology
namespace CriticalPoint

/-- A connected surface remains connected after finitely many punctures. -/
theorem connectedSpace_compl_finite_on_surface {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] [ConnectedSpace M] {D : Set M} (hD : D.Finite) :
    ConnectedSpace ↥(Dᶜ) := by
  have hd := dense_compl_finite_on_surface hD
  obtain ⟨p, hp⟩ := hd.nonempty
  have : Nonempty ↥(Dᶜ) := ⟨⟨p, hp⟩⟩
  suffices PreconnectedSpace ↥(Dᶜ) by exact ⟨⟨⟨p, hp⟩⟩⟩
  apply preconnectedSpace_of_forall_constant
  intro f hf a b
  have hc : Continuous (hd.extend f) := by
    apply hd.continuous_extend
    intro x
    by_cases hx : x ∈ D
    · let l := comap (Subtype.val : ↥(Dᶜ) → M) (𝓝 x)
      have hl : l.NeBot := hd.comap_val_nhds_neBot x
      obtain ⟨V, hV, _, hconn⟩ := connected_end_neighborhoods_of_surface hD x hx univ univ_mem
      obtain ⟨v, hv⟩ := Filter.nonempty_of_mem (f := l) hV
      refine ⟨f v, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hV] with y hy
      exact hconn.constant hf.continuousOn hv hy
    · refine ⟨f ⟨x, hx⟩, ?_⟩
      rw [← nhds_subtype_eq_comap (x := x) (h := hx)]
      exact hf.continuousAt
  exact (hd.extend_eq hf a).symm.trans
    (((inferInstance : PreconnectedSpace M).constant hc).trans (hd.extend_eq hf b))

end CriticalPoint
