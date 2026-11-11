module

public import CriticalPoint.Geometry.IsothermalVolume
import Mathlib.Tactic

/-! Pointwise logarithmic end coordinates for the smooth representative in Proposition 5.5. -/

public section
open Set MeasureTheory Filter Metric
open scoped Manifold ContDiff Topology

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- In a centered isothermal chart the expansion of the weak limit gives the same
expansion pointwise for its continuous representative away from the exceptional set. -/
theorem exists_punctured_disk_glued_log_end (g : SmoothMetric M)
    (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ)
    (hc : ContMDiffOn model 𝓘(ℝ, ℂ) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ, ℂ) model ∞ c.symm c.target)
    (hσ : ContDiffOn ℝ ∞ σ c.target)
    (hmetric : ∀ z ∈ c.target, ∀ v w : ℂ, g.inner (c.symm z)
      (mfderiv 𝓘(ℝ, ℂ) model c.symm z ((NormedSpace.fromTangentSpace z).symm v))
      (mfderiv 𝓘(ℝ, ℂ) model c.symm z ((NormedSpace.fromTangentSpace z).symm w)) =
        Real.exp (2 * σ z) * inner ℝ v w)
    {D : Set M} (hD : D.Finite) {p : M} (hp : p ∈ c.source) (hz : c p = 0)
    {f v : M → ℝ} (hf : ContinuousOn f Dᶜ) (hfv : f =ᵐ[riemannianVolume g] v)
    {ψ : ℂ → ℝ} (hψ : Continuous ψ) {R : ℝ} (hR : 0 < R)
    (he : (fun z ↦ v (c.symm z) + σ z) =ᵐ[volume.restrict (ball (0 : ℂ) R)]
      (fun z ↦ -Real.log ‖z‖ + ψ z)) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ closedBall (0 : ℂ) r ⊆ c.target ∧
      MapsTo c.symm (ball (0 : ℂ) r \ {0}) Dᶜ ∧
      EqOn (fun z ↦ f (c.symm z) + σ z) (fun z ↦ -Real.log ‖z‖ + ψ z)
        (ball (0 : ℂ) r \ {0}) := by
  let μ := riemannianVolume g
  let ρ (z : ℂ) := ENNReal.ofReal (Real.exp (2 * σ z))
  let ν := ((volume : Measure ℂ).restrict c.target).withDensity ρ
  have hρ : AEMeasurable ρ ((volume : Measure ℂ).restrict c.target) :=
    aemeasurable_restrict_of_measurable_subtype c.open_target.measurableSet
      ((Real.continuous_exp.comp_continuousOn
        (hσ.continuousOn.const_mul 2)).domRestrict.measurable.ennreal_ofReal)
  have hm : ν.map c.symm = μ.restrict c.source := map_inverse_of_chart_map μ c ρ
    (map_riemannianVolume_isothermal g c σ hc hci hmetric)
  have hmeas : AEMeasurable c.symm ν :=
    (aemeasurable_restrict_of_measurable_subtype c.open_target.measurableSet
      c.symm.continuousOn.domRestrict.measurable).mono_ac (withDensity_absolutelyContinuous _ _)
  have hμ : f =ᵐ[ν.map c.symm] v := hm ▸ ae_restrict_of_ae hfv
  have ht := (ae_withDensity_iff' hρ).mp (ae_of_ae_map hmeas hμ)
  have hrep : ∀ᵐ z ∂volume.restrict c.target, f (c.symm z) = v (c.symm z) :=
    ht.mono fun z h ↦ h (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  let S := c '' (c.source ∩ (D \ {p}))
  have hS : S.Finite := ((hD.sdiff).subset inter_subset_right).image c
  have hzero : (0 : ℂ) ∉ S := by
    rintro ⟨q, hq, hqz⟩
    exact hq.2.2 (c.injOn hq.1 hp (hqz.trans hz.symm))
  have hzt : (0 : ℂ) ∈ c.target := hz ▸ c.map_source hp
  obtain ⟨t, htpos, htball⟩ := Metric.mem_nhds_iff.mp
    ((c.open_target.inter hS.isClosed.isOpen_compl).mem_nhds ⟨hzt,hzero⟩)
  let r := min R t / 2
  have hr : 0 < r := half_pos (lt_min hR htpos)
  have hrR : r < R := (half_lt_self (lt_min hR htpos)).trans_le (min_le_left ..)
  have hrt : r < t := (half_lt_self (lt_min hR htpos)).trans_le (min_le_right ..)
  have hcrt := (closedBall_subset_ball hrt).trans htball
  let U := ball (0 : ℂ) r \ {0}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUt : U ⊆ c.target := sdiff_subset.trans (ball_subset_closedBall.trans
    (hcrt.trans inter_subset_left))
  have hmU : MapsTo c.symm U Dᶜ := by
    intro z hzu hbad
    have hy := hUt hzu
    have hnot : c.symm z ≠ p := by
      intro h
      exact hzu.2 ((c.right_inv hy).symm.trans ((congrArg c h).trans hz))
    exact (hcrt (ball_subset_closedBall hzu.1)).2
      ⟨c.symm z, ⟨c.map_target hy, hbad, hnot⟩, c.right_inv hy⟩
  refine ⟨r, hr, hrR, hcrt.trans inter_subset_left, hmU, ?_⟩
  have h1 := ae_restrict_of_ae_restrict_of_subset hUt hrep
  have h2 := ae_restrict_of_ae_restrict_of_subset
    (show U ⊆ ball 0 R from sdiff_subset.trans (ball_subset_ball hrR.le)) he
  apply (volume : Measure ℂ).eqOn_open_of_ae_eq _ hU
    ((hf.comp (c.symm.continuousOn.mono hUt) hmU).add (hσ.continuousOn.mono hUt))
    ((continuous_norm.continuousOn.log (fun _ hz ↦ norm_ne_zero_iff.mpr hz.2)).neg.add hψ.continuousOn)
  filter_upwards [h1,h2] with z h₁ h₂
  exact (congrArg (· + σ z) h₁).trans h₂

end CriticalPoint
