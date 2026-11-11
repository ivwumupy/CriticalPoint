module

public import CriticalPoint.Geometry.WeakProjectionRigidity
public import CriticalPoint.Asymptotics.FiniteCriticalProjectionBalances

/-! Harmonicity of the smooth conformal logarithm on the regular locus of §5.4. -/

public section
open Bundle Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Manifold ContDiff Topology InnerProductSpace
namespace CriticalPoint

/-- A smooth representative of the shifted logarithm is harmonic throughout
an open disk if the weak projection system has only finitely many irregular centers. -/
theorem harmonicOnNhd_of_finite_irregular_centers {U : Set ℂ} (hU : IsOpen U)
    {W w a b : ℂ → ℝ} (hW : ContDiffOn ℝ ∞ W U)
    (hw : W =ᵐ[volume.restrict U] w)
    (hfin : {z ∈ U | ¬ IsRegularProjectionCenter U w a b z}.Finite) :
    HarmonicOnNhd W U := by
  have hΔ : ContinuousOn (Δ W) U := by
    intro x hx
    have hx' := hW.contDiffAt (hU.mem_nhds hx)
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    have he (v : Fin 2 → ℂ) := (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 2 ↦ ℂ) ℝ v).continuous.continuousAt.comp
        (hx'.continuousAt_iteratedFDeriv (k := 2) (by simp))
    exact ((he ![1, 1]).add (he ![Complex.I, Complex.I])).continuousWithinAt
  have hae : Δ W =ᵐ[volume.restrict U] 0 := by
    filter_upwards [ae_restrict_mem hU.measurableSet, ae_restrict_of_ae
      (hfin.countable.ae_notMem (volume : Measure ℂ))] with z hz hreg
    have hr : IsRegularProjectionCenter U w a b z := by
      by_contra h
      exact hreg ⟨hz, h⟩
    obtain ⟨r, hr, hsub, F, _, _, hF, _, _, _, hFw, _, _⟩ := hr
    have hs := ball_subset_closedBall.trans hsub
    have hw' : W =ᵐ[volume.restrict (ball z r)] w := ae_restrict_of_ae_restrict_of_subset hs hw
    have heq := (volume : Measure ℂ).eqOn_open_of_ae_eq (hw'.trans hFw.symm)
      isOpen_ball (hW.continuousOn.mono hs) hF.contDiffOn.continuousOn
    have hnh := heq.eventuallyEq_of_mem (ball_mem_nhds z hr)
    exact ((harmonicAt_congr_nhds hnh).mpr (hF z (mem_ball_self hr))).2.eq_of_nhds
  have hzero := (volume : Measure ℂ).eqOn_open_of_ae_eq hae hU hΔ continuousOn_const
  intro x hx
  exact ⟨(hW.contDiffAt (hU.mem_nhds hx)).of_le (by simp), hzero.eventuallyEq_of_mem (hU.mem_nhds hx)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- The scalar in the original projection balances, wherever it has a smooth
representative, gives a harmonic shifted logarithm in a genuine isothermal
chart about the prescribed point. -/
theorem exists_harmonic_isothermal_disk_of_chartProjectionBalances
    (g : SmoothMetric M) (p : M) (Ω : TopologicalSpace.Opens Plane)
    {z₀ : Plane} (hz₀ : z₀ ∈ Ω) (htarget : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (v f : Plane → ℝ) (C : Plane → Plane →L[ℝ] Plane)
    (hbal : HasChartProjectionBalances g p Ω v C)
    (hf : ContDiffOn ℝ ∞ f Ω) (hfv : f =ᵐ[volume.restrict (Ω : Set Plane)] v) :
    ∃ (e : OpenPartialHomeomorph Plane ℂ) (σ : ℂ → ℝ) (r : ℝ),
      z₀ ∈ e.source ∧ e.source ⊆ (Ω : Set Plane) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ σ e.target ∧
      (∀ y ∈ e.target, ∀ a b : ℂ,
        let x := (extChartAt model p).symm (e.symm y)
        let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
        g.inner x (τ.symmL ℝ x (fderiv ℝ e.symm y a))
          (τ.symmL ℝ x (fderiv ℝ e.symm y b)) = Real.exp (2 * σ y) * inner ℝ a b) ∧
      0 < r ∧ closedBall (e z₀) r ⊆ e.target ∧
      HarmonicOnNhd (fun y ↦ f (e.symm y) + σ y) (ball (e z₀) r) := by
  obtain ⟨G, H, hv, hG, hC, hH, hwv, hwC, hPr, hAl, hDiv, hEn⟩ := hbal
  obtain ⟨e, σ, r, a, b, hz, hsrc, he, hei, hσ, hg, hr, htarget', hfin, _⟩ :=
    exists_isothermal_regular_centers_of_weak_coordinate_projection_balances
      g p Ω z₀ hz₀ htarget v G C H hv hG hC hH hwv hwC hPr hAl hDiv hEn
  have hsub := ball_subset_closedBall.trans htarget'
  refine ⟨e, σ, r, hz, hsrc, he, hei, hσ, hg, hr, htarget', ?_⟩
  apply harmonicOnNhd_of_finite_irregular_centers isOpen_ball _ _ hfin
  · exact ((hf.comp hei (fun z hy ↦ hsrc (e.map_target hy))).add hσ).mono hsub
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (ae_comp_symm_plane_complex_chart e he (ae_restrict_of_ae_restrict_of_subset hsrc hfv))]
      with y hy
    exact congrArg (· + σ y) hy

end CriticalPoint
