module

public import CriticalPoint.Geometry.DevelopedMetricCover
public import CriticalPoint.Geometry.FlatCoverTorus

/-! The flat translation covering of the open regular locus in §5.4. -/

public section
open Bundle Filter Function Metric Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint

/-- A chart radius available on a regular neighborhood of every point of a
compact surface can be chosen uniformly throughout the entire regular locus.
At omitted points the neighborhood condition applies only to its regular points. -/
theorem exists_uniform_regular_chart_radius {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (A : Set (OpenPartialHomeomorph M Plane)) (R : Set M)
    (hlocal : ∀ p : M, ∃ t : ℝ, 0 < t ∧ ∀ᶠ y in 𝓝 p, y ∈ R →
      ∃ c ∈ A, y ∈ c.source ∧ ball (c y) t ⊆ c.target) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ R, ∃ c ∈ A, y ∈ c.source ∧ ball (c y) r ⊆ c.target := by
  classical
  cases isEmpty_or_nonempty M with
  | inl h => exact ⟨1, zero_lt_one, isEmptyElim⟩
  | inr h =>
    choose t ht hnear using hlocal
    choose V hV hVo hVp using fun p ↦ _root_.mem_nhds_iff.mp (hnear p)
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVo (fun p _ ↦ mem_iUnion.mpr ⟨p, hVp p⟩)
    have hit (y : M) : ∃ p ∈ s, y ∈ V p := by
      simpa only [mem_iUnion, exists_prop] using hs (mem_univ y)
    obtain ⟨a, ha, _⟩ := hit (Classical.choice h)
    refine ⟨s.inf' ⟨a, ha⟩ t, (Finset.lt_inf'_iff _).mpr (fun i _ ↦ ht i), ?_⟩
    intro y hy
    obtain ⟨p, hp, hyV⟩ := hit y
    obtain ⟨c, hc, hys, hb⟩ := hV p hyV hy
    exact ⟨c, hc, hys, (ball_subset_ball (Finset.inf'_le _ hp)).trans hb⟩

/-- At an ordinary point one flat chart gives a positive radius for nearby
centers by shrinking the chart around that point. -/
theorem eventually_uniform_regular_chart {M : Type*} [TopologicalSpace M]
    (A : Set (OpenPartialHomeomorph M Plane)) {x : M}
    (c : OpenPartialHomeomorph M Plane) (hc : c ∈ A) (hx : x ∈ c.source) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ y in 𝓝 x,
      ∃ d ∈ A, y ∈ d.source ∧ ball (d y) t ⊆ d.target := by
  obtain ⟨s, hs, hb⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hx))
  refine ⟨s/2, half_pos hs, ?_⟩
  filter_upwards [c.open_source.mem_nhds hx,
    (c.continuousAt hx).eventually (ball_mem_nhds _ (half_pos hs))] with y hy hdist
  refine ⟨c, hc, hy, fun z hz ↦ hb ?_⟩
  simp only [mem_ball] at hz hdist ⊢
  linarith [dist_triangle z (c y) (c x)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- A common radius of flat charts on an open regular set gives its universal
Euclidean cover. Composing with the inclusion into the ambient surface keeps
the metric identity, and orientability makes its deck transformations translations. -/
theorem exists_regular_metric_cover [T2Space M] (hM : SurfaceOrientable M)
    (g : SmoothMetric M) (v : M → ℝ) (U : TopologicalSpace.Opens M) [ConnectedSpace U]
    {r : ℝ} (hr : 0 < r)
    (hcover : ∀ x ∈ U, ∃ c : OpenPartialHomeomorph M Plane, IsFlatMetricChart g v c ∧
      c.source ⊆ U ∧ x ∈ c.source ∧ ball (c x) r ⊆ c.target) :
    ∃ q : Plane → U, Surjective q ∧ IsCoveringMap q ∧
      let p := Subtype.val ∘ q
      IsLocalDiffeomorph model model ∞ p ∧ (∀ z w, p z = p w ↔ z - w ∈ coverPeriods p) ∧
      ∀ z a b : Plane, let D := mfderiv model model p z
        let ι := (NormedSpace.fromTangentSpace z).symm
        g.inner (p z) (D (ι a)) (D (ι b)) = Real.exp (-2 * v (p z)) * inner ℝ a b := by
  let hU : Nonempty U := inferInstance
  let A := {c : OpenPartialHomeomorph M Plane | IsFlatMetricChart g v c ∧ c.source ⊆ U}
  let B := (fun c : OpenPartialHomeomorph M Plane ↦ c.subtypeRestr hU) '' A
  have ha : HasFlatTransitions A := hasFlatTransitions_of_metric_charts g v (fun _ h ↦ h.1)
  have htarget (c : OpenPartialHomeomorph M Plane) (hc : c ∈ A) :
      (c.subtypeRestr hU).target = c.target := by
    apply Subset.antisymm (c.subtypeRestr_target_subset hU)
    intro z hz
    let x : U := ⟨c.symm z, hc.2 (c.map_target hz)⟩
    simpa only [x, c.right_inv hz] using c.map_subtype_source hU (x := x) (c.map_target hz)
  have hb : HasFlatTransitions B := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ x hx
    simp only [OpenPartialHomeomorph.subtypeRestr_source, mem_inter_iff, mem_preimage] at hx
    obtain ⟨L, hL⟩ := ha c hc d hd x hx
    exact ⟨L, continuous_subtype_val.continuousAt.tendsto.eventually hL⟩
  have hB (x : U) : ∃ c ∈ B, x ∈ c.source ∧ ball (c x) r ⊆ c.target := by
    obtain ⟨c, hflat, hsub, hx, hdisk⟩ := hcover x x.property
    have hc : c ∈ A := ⟨hflat, hsub⟩
    exact ⟨c.subtypeRestr hU, ⟨c, hc, rfl⟩, (c.subtypeRestr_source hU) ▸ hx,
      (htarget c hc).symm ▸ hdisk⟩
  obtain ⟨q, hs, hcov, hdev⟩ := exists_cover_of_uniform_flat_atlas hb hr hB
  let p : Plane → M := Subtype.val ∘ q
  have hd : DevelopsEuclideanDisks A r p := by
    intro c hc z hz s hs' hsr hball
    have hz' : q z ∈ (c.subtypeRestr hU).source := by
      rw [c.subtypeRestr_source]
      exact hz
    obtain ⟨L, hL⟩ := hdev (c.subtypeRestr hU) ⟨c, hc, rfl⟩ z hz' s hs' hsr
      ((htarget c hc).symm ▸ hball)
    refine ⟨L, fun u hu ↦ ?_⟩
    have ht : c (p z) + L u ∈ (c.subtypeRestr hU).target := by
      rw [htarget c hc]
      apply hball
      simpa [mem_ball, dist_eq_norm] using hu
    exact (congrArg Subtype.val (hL u hu)).trans (c.subtypeRestr_symm_apply hU ht)
  obtain ⟨hp, hg⟩ := hd.metric_on_image g v (fun _ h ↦ h.1) (fun z ↦ by
    obtain ⟨c, hf, hU', hx, _⟩ := hcover (q z) (q z).property
    exact ⟨c, ⟨hf,hU'⟩, hx⟩) hr
  refine ⟨q, hs, hcov, hp, ?_, hg⟩
  have hdeck (h : Plane ≃ₜ Plane) (hh : q ∘ h = q) :
      Isometry h ∧ 0 < (fderiv ℝ h 0).toLinearMap.det := by
    have hpeq (z : Plane) : p (h z) = p z := congrArg Subtype.val (congrFun hh z)
    exact ⟨isometry_deck_of_conformal_cover g p hp v hg h hpeq,
      det_fderiv_pos_of_oriented_deck hM hp
        ((contDiff_deck_of_localDiffeomorph hp h.continuous hpeq).differentiable (by simp))
        hpeq 0⟩
  intro z w
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have h := (fiber_eq_iff_sub_mem_coverPeriods hcov hdeck z w).mp (Subtype.ext hz)
    exact fun u ↦ congrArg Subtype.val (h u)
  · simpa [p] using (show Function.Periodic p (z - w) from hz) w

end CriticalPoint
