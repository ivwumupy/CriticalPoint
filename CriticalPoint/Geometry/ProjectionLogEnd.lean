module

public import CriticalPoint.Geometry.GluedLogEnd
public import CriticalPoint.Geometry.IrregularProjectionChart
public import CriticalPoint.Geometry.IsothermalTransitionChart
public import CriticalPoint.Analysis.FiniteIrregularLogEnd
public import CriticalPoint.Geometry.RegularProjectionRepresentatives
public import CriticalPoint.RevisedStatements

/-! The cylindrical expansion at the singular points of the projection limit (§5.4). -/

@[expose] public section
open Bundle MeasureTheory Filter Set Metric
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- A centered isothermal disk with the logarithmic expansion of Proposition 5.5. -/
def HasLogarithmicEnd (g : SmoothMetric M) (D : Set M) (f : M → ℝ) (p : M) : Prop :=
  ∃ (c : OpenPartialHomeomorph M ℂ) (σ ψ : ℂ → ℝ) (r : ℝ),
    p ∈ c.source ∧ c p = 0 ∧ 0 < r ∧ closedBall 0 r ⊆ c.target ∧
    ContMDiffOn model 𝓘(ℝ, ℂ) ∞ c c.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) model ∞ c.symm c.target ∧
    ContDiffOn ℝ ∞ σ c.target ∧
    (∀ z ∈ c.target, ∀ a b : ℂ, g.inner (c.symm z)
      (mfderiv 𝓘(ℝ, ℂ) model c.symm z ((NormedSpace.fromTangentSpace z).symm a))
      (mfderiv 𝓘(ℝ, ℂ) model c.symm z ((NormedSpace.fromTangentSpace z).symm b)) =
        Real.exp (2 * σ z) * inner ℝ a b) ∧
    ContDiff ℝ ∞ ψ ∧ InnerProductSpace.HarmonicOnNhd ψ (ball 0 r) ∧
    MapsTo c.symm (ball 0 r \ {0}) Dᶜ ∧
    EqOn (fun y ↦ f (c.symm y) + σ y) (fun y ↦ -Real.log ‖y‖ + ψ y) (ball 0 r \ {0})

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The weak chart balances yield the stated end expansion for the actual glued scalar. -/
theorem hasLogarithmicEnd_of_projection_balances
    (g : SmoothMetric M) (v f : M → ℝ)
    (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (D : Set M) (hD : D.Finite) (hf : ContinuousOn f Dᶜ) (hfv : f =ᵐ[riemannianVolume g] v)
    (p : M) (hirr : ¬ IsRegularProjectionPoint v Q p)
    (Ω : TopologicalSpace.Opens Plane) (hp : extChartAt model p p ∈ Ω)
    (ht : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (V : Plane → ℝ) (C : Plane → Plane →L[ℝ] Plane)
    (hV : EqOn V (v ∘ (extChartAt model p).symm) Ω)
    (hC : C =ᵐ[volume.restrict (Ω : Set Plane)] endomorphismCoordinate p Q)
    (hbal : HasChartProjectionBalances g p Ω V C) :
    HasLogarithmicEnd g D f p := by
  obtain ⟨G, H, hv, hg', hC', hH, hwv, hwC, hPr, hAl, hDiv, hEn⟩ := hbal
  let z₀ := extChartAt model p p
  obtain ⟨e, σ, ρ, a, b, hz, hs, hsrc, he, hei, hσ, hg, hρ,
    htarget, hfin, ⟨Gw, hsys⟩, hmat⟩ :=
    exists_centered_weak_log_end_system g p Ω z₀ hp ht V G C H
      hv hg' hC' hH hwv hwC hPr hAl hDiv hEn
  let c := (chartAt Plane p).trans e
  have hc := isothermalTransitionChart g p e σ (hsrc.trans ht) he hei hg
  obtain ⟨hcT, hcInv, hcF, hcI, hcG⟩ := hc
  have h0 := not_isRegularProjectionCenter_of_not_isRegularProjectionPoint hirr
    (mem_extChartAt_source p) ht hV hC e σ a b hs hsrc he hei hσ
    (ball_subset_closedBall.trans htarget) hmat
  change ¬ IsRegularProjectionCenter (ball (e z₀) ρ) (fun y ↦ V (e.symm y) + σ y) a b (e z₀) at h0
  rw [hz] at h0 htarget hfin hsys
  have hsc : p ∈ c.source := ⟨mem_chart_source Plane p, hs⟩
  have hcz : c p = 0 := hz
  obtain ⟨R, hR, hRsub, ψ, hψ, hψh, hweak⟩ :=
    exists_negative_log_expansion_of_finite_irregular_centers hsys
      (hσ.mono (ball_subset_closedBall.trans htarget)) (mem_ball_self hρ) hfin h0
  have hweak' : (fun z ↦ v (c.symm z) + σ z) =ᵐ[volume.restrict (ball (0 : ℂ) R)]
      (fun z ↦ -Real.log ‖z‖ + ψ z) := by
    filter_upwards [hweak, ae_restrict_mem (μ := (volume : Measure ℂ)) measurableSet_ball] with z hz' hy
    have h3 : R ≤ 3 * R := by linarith
    have hy' := htarget (ball_subset_closedBall (hRsub (closedBall_subset_closedBall h3
      (ball_subset_closedBall hy))))
    have hv' := hV (hsrc (e.map_target hy'))
    change V (e.symm z) = v ((extChartAt model p).symm (e.symm z)) at hv'
    change v (c.symm z) + σ z = _
    rw [hcInv, ← hv']
    exact hz'
  have hcσ : ContDiffOn ℝ ∞ σ c.target := hcT.symm ▸ hσ
  obtain ⟨r, hr, hrR, hct, hmap, hpoint⟩ := exists_punctured_disk_glued_log_end
    g c σ hcF hcI hcσ hcG hD hsc hcz hf hfv hψ.continuous hR hweak'
  exact ⟨c, σ, ψ, r, hsc, hcz, hr, hct, hcF, hcI, hcσ, hcG,
    hψ, hψh.mono (ball_subset_ball hrR.le), hmap, hpoint⟩

/-- Every exceptional point of the same glued limit of a bounded-critical sequence
has a cylindrical end. The exceptional set consists exactly of the irregular points. -/
theorem exists_glued_log_ends_of_finite_critical_sequence [ConnectedSpace M]
    (g : SmoothMetric M) (hs : HasFiniteCriticalSequence g) :
    ∃ (v f : M → ℝ) (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x),
      let D := {x | ¬ IsRegularProjectionPoint v Q x}
      D.Finite ∧ ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f Dᶜ ∧ f =ᵐ[riemannianVolume g] v ∧
        ∀ x ∈ D, HasLogarithmicEnd g D f x := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨v, Q, f, _, hD, hf, _, hfv, _, _, hcharts⟩ :=
    exists_glued_projection_of_bounded_sequence g hs
  refine ⟨v, f, Q, hD, hf, hfv, ?_⟩
  intro p hp
  obtain ⟨Ω, hΩ, _, ht, V, C, hV, hC, hb⟩ := hcharts p
  exact hasLogarithmicEnd_of_projection_balances g v f Q _ hD hf.continuousOn hfv p hp
    Ω hΩ (subset_closure.trans ht) V C hV hC hb

end CriticalPoint
