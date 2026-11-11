module

public import CriticalPoint.Geometry.RegularProjectionKilling
public import CriticalPoint.Geometry.RegularPointFlatChart
public import CriticalPoint.Geometry.ProjectionLogEnd
public import CriticalPoint.Geometry.FlatChartsAtLogEnd
public import CriticalPoint.Geometry.RegularMetricCover
import CriticalPoint.Geometry.GluedBalanceChart
import Mathlib.Tactic

/-! Regular and singular flat-coordinate data for one common projection limit. -/

public section
open Bundle Filter Set MeasureTheory Metric
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- The actual sequence provides the regular flat atlas, normalized local fields,
and the negative logarithmic expansions at every point omitted from that atlas. -/
theorem exists_flat_locus_of_finite_critical_sequence (g : SmoothMetric M)
    (hs : HasFiniteCriticalSequence g) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (D : Set M) (f : M → ℝ) (P : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x),
      D.Finite ∧ ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f Dᶜ ∧
      (∀ x ∈ Dᶜ, LinearMap.trace ℝ _ (P x).toLinearMap = 1) ∧
      (∀ x ∈ Dᶜ, ∃ d : OpenPartialHomeomorph M Plane,
        x ∈ d.source ∧ d.source ⊆ Dᶜ ∧ IsFlatMetricChart g f d) ∧
      (∀ x ∈ Dᶜ, ∃ (V : Set M) (Y : ∀ y : M, TangentSpace model y),
        IsOpen V ∧ x ∈ V ∧ V ⊆ Dᶜ ∧ IsKillingOn Y V ∧ ∀ y ∈ V,
          P y (Y y) = 0 ∧ ‖Y y‖ = Real.exp (-f y) ∧ mvfderiv model f y (Y y) = 0) ∧
      (∀ x ∈ D, HasLogarithmicEnd g D f x) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨v, Q, f, P, hD, hf, hP, hfv, hPQ, hproj, hcharts⟩ :=
    exists_glued_projection_of_bounded_sequence g hs
  let D := {x | ¬ IsRegularProjectionPoint v Q x}
  have ho : IsOpen Dᶜ := hD.isClosed.isOpen_compl
  refine ⟨D, f, P, hD, hf, fun x hx ↦ (hproj x hx).2.2, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨Ω, hΩ, _, ht, V, C, hV, hC, hb⟩ := hcharts p
    obtain ⟨O, hpO, hO, _, _, _, hrep, _, hb'⟩ := exists_glued_balance_chart g p ho hp
      hf hP hfv hPQ hΩ (subset_closure.trans ht) hV hC hb
    exact exists_flatMetricChart_of_regular_balances g p O
      (fun _ hz ↦ ht (subset_closure (hO hz))) V C hb' f ho hf hrep hp (mem_chart_source Plane p) hpO
  · apply normalized_killing_on_glued_regular_locus g ho hf hP hfv hPQ _ hproj
    intro p _
    obtain ⟨Ω, hp, _, hΩ, h⟩ := hcharts p
    exact ⟨Ω, hp, subset_closure.trans hΩ, h⟩
  · intro p hp
    obtain ⟨Ω, hΩ, _, ht, V, C, hV, hC, hb⟩ := hcharts p
    exact hasLogarithmicEnd_of_projection_balances g v f Q D hD hf.continuousOn hfv p hp Ω hΩ
      (subset_closure.trans ht) V C hV hC hb

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The local isothermal expansion gives the flat end charts and field length
estimates of Proposition 5.5. -/
theorem HasLogarithmicEnd.to_isothermalLogEnd {g : SmoothMetric M} {D : Set M} {f : M → ℝ}
    {p : M} (h : HasLogarithmicEnd g D f p) : Nonempty (IsothermalLogEnd g f Dᶜ p) := by
  obtain ⟨c, σ, ψ, r, hp, h0, hr, hct, hF, hI, hσ, hg, _, hh, hmap, hlog⟩ := h
  exact ⟨⟨c, hp, h0, σ, ψ, r, hr, ball_subset_closedBall.trans hct, hmap, hF, hI,
    (hσ.continuousOn.continuousAt (c.open_target.mem_nhds (hct (mem_closedBall_self hr.le)))),
    hh, hg, fun z hz ↦ hlog hz⟩⟩

omit [T2Space M] [ConnectedSpace M] in
/-- The ordinary flat charts and the uniform charts in each logarithmic end
give a common positive chart radius on the entire regular locus. -/
theorem exists_flat_radius_of_logarithmic_ends (g : SmoothMetric M) (f : M → ℝ) (D : Set M)
    (hchart : ∀ x ∈ Dᶜ, ∃ d : OpenPartialHomeomorph M Plane,
      x ∈ d.source ∧ d.source ⊆ Dᶜ ∧ IsFlatMetricChart g f d)
    (hend : ∀ x ∈ D, HasLogarithmicEnd g D f x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Dᶜ, ∃ c : OpenPartialHomeomorph M Plane,
      IsFlatMetricChart g f c ∧ c.source ⊆ Dᶜ ∧ x ∈ c.source ∧ ball (c x) r ⊆ c.target := by
  let A := {c : OpenPartialHomeomorph M Plane | IsFlatMetricChart g f c ∧ c.source ⊆ Dᶜ}
  obtain ⟨r, hr, h⟩ := exists_uniform_regular_chart_radius A Dᶜ (fun p ↦ by
    by_cases hp : p ∈ D
    · obtain ⟨e⟩ := (hend p hp).to_isothermalLogEnd
      obtain ⟨t, ht, h⟩ := e.eventually_flat_charts (fun h ↦ h hp)
      exact ⟨t, ht, h.mono fun y hy hU ↦ by
        obtain ⟨c, hc, hsub, hc', hb⟩ := hy hU
        exact ⟨c, ⟨hc, hsub⟩, hc', hb⟩⟩
    · obtain ⟨c, hc, hsub, hf⟩ := hchart p hp
      obtain ⟨t, ht, h⟩ := eventually_uniform_regular_chart A c ⟨hf, hsub⟩ hc
      exact ⟨t, ht, h.mono fun y hy _ ↦ hy⟩)
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  obtain ⟨c, ⟨hc, hsub⟩, hxc, hb⟩ := h x hx
  exact ⟨c, hc, hsub, hxc, hb⟩

end CriticalPoint
