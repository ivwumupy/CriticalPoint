module

public import CriticalPoint.Defs
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic

/-! Finite end compactifications of a punctured surface. -/

@[expose] public section
open Filter Set Topology
namespace CriticalPoint

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A basis of connected sets approaching each missing point from the open surface. -/
def HasConnectedEndNeighborhoods (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ U ∈ comap (Subtype.val : ↥(Dᶜ) → X) (𝓝 x),
    ∃ V ∈ comap (Subtype.val : ↥(Dᶜ) → X) (𝓝 x), V ⊆ U ∧ IsPreconnected V

/-- Balls in a surface chart can be parametrized by the whole plane. Deleting
finitely many points in these coordinates leaves a connected neighborhood. -/
theorem connected_end_neighborhoods_of_surface [ChartedSpace Plane X]
    {D : Set X} (hD : D.Finite) : HasConnectedEndNeighborhoods D := by
  intro x _ U hU
  obtain ⟨N, hN, hNU⟩ := mem_comap.mp hU
  let c := chartAt Plane x
  have hx : x ∈ c.source := mem_chart_source Plane x
  have hn : c.target ∩ c.symm ⁻¹' N ∈ 𝓝 (c x) :=
    inter_mem (c.open_target.mem_nhds (c.map_source hx))
      ((c.continuousAt_symm (c.map_source hx)).tendsto (by rwa [c.left_inv hx]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  let d : OpenPartialHomeomorph Plane Plane := OpenPartialHomeomorph.univBall (c x) r
  have ds : d.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have dt : d.target = Metric.ball (c x) r := OpenPartialHomeomorph.univBall_target _ hr
  let F := c.symm ∘ d
  have hb (t : Plane) : d t ∈ Metric.ball (c x) r :=
    dt ▸ d.map_source (ds ▸ mem_univ t)
  have hFt (t : Plane) : d t ∈ c.target := (hball (hb t)).1
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun t ↦
    (c.continuousAt_symm (hFt t)).comp (OpenPartialHomeomorph.continuous_univBall _ _).continuousAt
  have hfi : Function.Injective F := fun a b h ↦ d.injOn (ds ▸ mem_univ a)
    (ds ▸ mem_univ b) (c.symm.injOn (hFt a) (hFt b) h)
  let W := c.source ∩ c ⁻¹' Metric.ball (c x) r
  have hw : IsOpen W := c.isOpen_inter_preimage Metric.isOpen_ball
  have hxw : x ∈ W := ⟨hx, Metric.mem_ball_self hr⟩
  have hFW : range F = W := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨c.map_target (hFt t), by simpa [F, c.right_inv (hFt t)] using hb t⟩
    · rintro ⟨hy, hyb⟩
      exact ⟨d.symm (c y), by simp only [F, Function.comp_apply, d.right_inv (dt ▸ hyb),
        c.left_inv hy]⟩
  refine ⟨Subtype.val ⁻¹' W, preimage_mem_comap (hw.mem_nhds hxw), ?_, ?_⟩
  · intro y hy
    apply hNU
    have hn' := (hball hy.2).2
    simpa [c.left_inv hy.1] using hn'
  · have hfD := hD.preimage hfi.injOn
    have hrank : 1 < Module.rank ℝ Plane := by
      rw [← Module.finrank_eq_rank]
      norm_num [Plane]
    have hC := (hfD.countable.isConnected_compl_of_one_lt_rank hrank).isPreconnected.image F
      hf.continuousOn
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    convert hC using 1
    rw [image_preimage_eq_inter_range, Subtype.range_coe, ← hFW]
    ext y
    constructor
    · rintro ⟨⟨t, rfl⟩, ht⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, rfl⟩, ht⟩

private theorem exists_end_limit [T2Space X] [T2Space Y] [CompactSpace Y]
    {D : Set X} {E : Set Y} (he : E.Finite) (hdense : Dense Dᶜ)
    (hconn : HasConnectedEndNeighborhoods D) (f : ↥(Dᶜ) ≃ₜ ↥(Eᶜ)) (x : X) (hx : x ∈ D) :
    ∃ y ∈ E, Tendsto (fun t : ↥(Dᶜ) ↦ (f t : Y)) (comap Subtype.val (𝓝 x)) (𝓝 y) := by
  let l := comap (Subtype.val : ↥(Dᶜ) → X) (𝓝 x)
  let F := fun t : ↥(Dᶜ) ↦ (f t : Y)
  let L := map F l
  have : NeBot l := hdense.comap_val_nhds_neBot x
  have hcont : Continuous F := continuous_subtype_val.comp f.continuous
  have hnear : L ≤ 𝓝ˢ E := by
    intro U hU
    obtain ⟨O, hO, hEO, hOU⟩ := mem_nhdsSet_iff_exists.mp hU
    have hsub : Oᶜ ⊆ range (Subtype.val : ↥(Eᶜ) → Y) := by
      simpa only [Subtype.range_coe] using compl_subset_compl.mpr hEO
    let K := (Subtype.val : ↥(Eᶜ) → Y) ⁻¹' Oᶜ
    have hK : IsCompact K := IsInducing.subtypeVal.isCompact_preimage'
      hO.isClosed_compl.isCompact hsub
    let B := (fun t : ↥(Eᶜ) ↦ (f.symm t : X)) '' K
    have hB : IsClosed B := (hK.image (continuous_subtype_val.comp f.symm.continuous)).isClosed
    have hxb : x ∉ B := by
      rintro ⟨t, _, ht⟩
      have heq : ↑(f.symm t) = x := ht
      exact (f.symm t).property (heq.symm ▸ hx)
    apply mem_map.mpr
    refine mem_of_superset (preimage_mem_comap (hB.isOpen_compl.mem_nhds hxb)) ?_
    intro t ht
    apply hOU
    by_contra hn
    exact ht ⟨f t, hn, by simp⟩
  have hmem {y : Y} (hy : ClusterPt y L) : y ∈ E := by
    by_contra hn
    obtain ⟨U, V, hU, hV, hEU, hyV, hdis⟩ := he.isCompact.separation_of_notMem hn
    have heU := hnear (hU.mem_nhdsSet.mpr hEU)
    obtain ⟨z, hzV, hzU⟩ := ((hy.frequently (hV.mem_nhds hyV)).and_eventually heU).exists
    exact disjoint_left.mp hdis hzU hzV
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace L
  refine ⟨y, hmem hy, le_nhds_of_unique_clusterPt fun z hz ↦ ?_⟩
  by_contra hzy
  obtain ⟨U, V, hU, hV, hDU, hyV, hdis⟩ :=
    (he.sdiff (t := {y})).isCompact.separation_of_notMem (x := y) (by simp)
  have hsub : E ⊆ U ∪ V := by
    intro a ha
    by_cases h : a = y
    · exact Or.inr (h ▸ hyV)
    · exact Or.inl (hDU ⟨ha, h⟩)
  have hUV : F ⁻¹' (U ∪ V) ∈ l := hnear ((hU.union hV).mem_nhdsSet.mpr hsub)
  obtain ⟨W, hW, hWU, hconnW⟩ := hconn x hx _ hUV
  have hpre := hconnW.image F hcont.continuousOn
  obtain h | h := isPreconnected_iff_subset_of_disjoint.mp hpre U V hU hV
    (image_subset_iff.mpr hWU) (by simp [hdis.inter_eq])
  · have hu : U ∈ L := mem_map.mpr (mem_of_superset hW (image_subset_iff.mp h))
    obtain ⟨a, ha, hb⟩ := ((hy.frequently (hV.mem_nhds hyV)).and_eventually hu).exists
    exact disjoint_left.mp hdis hb ha
  · have hv : V ∈ L := mem_map.mpr (mem_of_superset hW (image_subset_iff.mp h))
    obtain ⟨a, ha, hb⟩ :=
      ((hz.frequently (hU.mem_nhds (hDU ⟨hmem hz, hzy⟩))).and_eventually hv).exists
    exact disjoint_left.mp hdis ha hb

private theorem continuous_endExtension {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [T2Space P] [T2Space Q] [CompactSpace Q] {A : Set P} {B : Set Q}
    (hb : B.Finite) (ha : Dense Aᶜ) (hc : HasConnectedEndNeighborhoods A)
    (k : ↥(Aᶜ) ≃ₜ ↥(Bᶜ)) : Continuous (ha.extend (fun t : ↥(Aᶜ) ↦ (k t : Q))) := by
  apply ha.continuous_extend
  intro x
  by_cases hx : x ∈ A
  · obtain ⟨y, _, h⟩ := exists_end_limit hb ha hc k x hx
    exact ⟨y, h⟩
  · let t : ↥(Aᶜ) := ⟨x, hx⟩
    refine ⟨k t, ?_⟩
    rw [← nhds_subtype_eq_comap (x := x) (h := hx)]
    exact (continuous_subtype_val.comp k.continuous).continuousAt

/-- A homeomorphism of complements of finite sets in compact Hausdorff
spaces extends across the ends when punctured neighborhoods are connected. -/
theorem exists_homeomorph_of_finite_ends [CompactSpace X] [CompactSpace Y]
    [T2Space X] [T2Space Y] {D : Set X} {E : Set Y}
    (hD : D.Finite) (hE : E.Finite) (hd : Dense Dᶜ) (he : Dense Eᶜ)
    (hcD : HasConnectedEndNeighborhoods D) (hcE : HasConnectedEndNeighborhoods E)
    (f : ↥(Dᶜ) ≃ₜ ↥(Eᶜ)) : ∃ e : X ≃ₜ Y, ∀ a : ↥(Dᶜ), e a = (f a : Y) := by
  let F (a : ↥(Dᶜ)) : Y := f a
  let G (b : ↥(Eᶜ)) : X := f.symm b
  have hF : Continuous F := continuous_subtype_val.comp f.continuous
  have hG : Continuous G := continuous_subtype_val.comp f.symm.continuous
  have hf := continuous_endExtension hE hd hcD f
  have hg := continuous_endExtension hD he hcE f.symm
  refine ⟨{ toFun := hd.extend F, invFun := he.extend G, continuous_toFun := hf,
            continuous_invFun := hg, left_inv := ?_, right_inv := ?_ }, hd.extend_eq hF⟩
  · have hh : he.extend G ∘ hd.extend F = id :=
      hd.isDenseInducing_val.dense.equalizer (hg.comp hf) continuous_id
        (funext fun t ↦ by simp [Function.comp_def, hd.extend_eq hF, F, he.extend_eq hG, G])
    exact congrFun hh
  · have hh : hd.extend F ∘ he.extend G = id :=
      he.isDenseInducing_val.dense.equalizer (hf.comp hg) continuous_id
        (funext fun t ↦ by simp [Function.comp_def, he.extend_eq hG, G, hd.extend_eq hF, F])
    exact congrFun hh

/-- Removing finitely many points from a surface leaves a dense subset. -/
theorem dense_compl_finite_on_surface [ChartedSpace Plane X]
    {D : Set X} (hD : D.Finite) : Dense Dᶜ := by
  apply dense_iff_inter_open.mpr
  intro U hU ⟨x, hx⟩
  let c := chartAt Plane x
  have hs : x ∈ c.source := mem_chart_source Plane x
  have hO := c.isOpen_image_of_subset_source (c.open_source.inter hU)
    (inter_subset_left (t := U))
  obtain ⟨z, ⟨y, hy, rfl⟩, hz⟩ :=
    ((hD.image c).countable.dense_compl ℝ).inter_open_nonempty _ hO ⟨c x, x, ⟨hs, hx⟩, rfl⟩
  exact ⟨y, hy.2, fun h ↦ hz ⟨y, h, rfl⟩⟩

/-- A homeomorphism between finitely punctured closed surfaces determines
a homeomorphism between the original surfaces. -/
theorem extends_homeomorph_punctured_surfaces [ChartedSpace Plane X] [ChartedSpace Plane Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] {D : Set X} {E : Set Y}
    (hD : D.Finite) (hE : E.Finite) (f : ↥(Dᶜ) ≃ₜ ↥(Eᶜ)) :
    ∃ e : X ≃ₜ Y, ∀ a : ↥(Dᶜ), e a = (f a : Y) :=
  exists_homeomorph_of_finite_ends hD hE (dense_compl_finite_on_surface hD)
    (dense_compl_finite_on_surface hE) (connected_end_neighborhoods_of_surface hD)
    (connected_end_neighborhoods_of_surface hE) f

end CriticalPoint
