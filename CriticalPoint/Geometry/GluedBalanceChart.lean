module

public import CriticalPoint.Geometry.RegularProjectionRepresentatives
import CriticalPoint.Geometry.RegularPointFlatChart
import CriticalPoint.Analysis.MeasurableTensorChartBound

/-! Coordinate balances for the glued smooth representatives at every regular point. -/

public section
open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Shrink a weak-balance chart around a point in the open smooth locus. In the
smaller chart the glued scalar and endomorphism represent the weak solution. -/
theorem exists_glued_balance_chart (g : SmoothMetric M) (p : M)
    {O : Set M} (hO : IsOpen O) (hp : p ∈ O)
    {f v : M → ℝ} {P Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y}
    (hf : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f O)
    (hP : ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (P y)) O)
    (hfv : f =ᵐ[riemannianVolume g] v) (hPQ : ∀ᵐ y ∂riemannianVolume g, P y = Q y)
    {Ω : TopologicalSpace.Opens Plane} (hpΩ : extChartAt model p p ∈ Ω)
    (hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    {V : Plane → ℝ} {C : Plane → Plane →L[ℝ] Plane}
    (hV : EqOn V (v ∘ (extChartAt model p).symm) Ω)
    (hC : C =ᵐ[volume.restrict (Ω : Set Plane)] endomorphismCoordinate p Q)
    (hb : HasChartProjectionBalances g p Ω V C) :
    ∃ U : TopologicalSpace.Opens Plane, extChartAt model p p ∈ U ∧ U ≤ Ω ∧
      MapsTo (extChartAt model p).symm U O ∧
      ContDiffOn ℝ ∞ (f ∘ (extChartAt model p).symm) U ∧
      ContDiffOn ℝ ∞ (endomorphismCoordinate p P) U ∧
      f ∘ (extChartAt model p).symm =ᵐ[volume.restrict (U : Set Plane)] V ∧
      endomorphismCoordinate p P =ᵐ[volume.restrict (U : Set Plane)] C ∧
      HasChartProjectionBalances g p U V C := by
  let e := extChartAt model p
  let U : TopologicalSpace.Opens Plane := ⟨(Ω : Set Plane) ∩ (e.target ∩ e.symm ⁻¹' O),
    Ω.isOpen.inter ((continuousOn_extChartAt_symm (I := model) p).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := model) p) hO)⟩
  have hU : U ≤ Ω := inter_subset_left
  have hUt : (U : Set Plane) ⊆ e.target := fun _ hz ↦ hΩ (hU hz)
  have hmap : MapsTo e.symm U O := fun _ hz ↦ hz.2.2
  have ht := mem_extChartAt_source (I := model) p
  refine ⟨U, ⟨hpΩ, e.map_source ht, by
    change e.symm (e p) ∈ O
    rwa [e.left_inv ht]⟩, hU, hmap,
    contMDiffOn_iff_contDiffOn.mp (hf.comp
      ((contMDiffOn_extChartAt_symm (I := model) (n := ∞) p).mono hUt) hmap),
    ?_, ?_, ?_, hb.mono hU⟩
  · intro z hz
    let τ := trivializationAt (Plane →L[ℝ] Plane)
      (fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) p
    have hx : e.symm z ∈ τ.baseSet := by
      simpa only [τ, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
        e, extChartAt_source, mem_inter_iff, and_self] using e.map_target (hUt hz)
    have hc := (τ.contMDiffAt_section_iff (IB := model) (n := ∞) hx).mp
      (hP.contMDiffAt (hO.mem_nhds (hmap hz)))
    have hi := (contMDiffOn_extChartAt_symm (I := model) (n := ∞) p z (hUt hz)).contMDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds (hUt hz))
    exact (hc.comp z hi).contDiffAt.contDiffWithinAt
  · have heq := ae_inverse_chart_of_riemannianVolume g p (fun x ↦ f x = v x) hfv
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUt heq,
      ae_restrict_mem U.isOpen.measurableSet] with z h hz
    exact h.trans (hV (hU hz)).symm
  · have heq := ae_inverse_chart_of_riemannianVolume g p (fun x ↦ P x = Q x) hPQ
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUt heq,
      ae_restrict_of_ae_restrict_of_subset hU hC] with z h hz
    rw [hz]
    simp only [endomorphismCoordinate, h]

end CriticalPoint
