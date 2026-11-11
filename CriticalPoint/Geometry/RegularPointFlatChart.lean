module

public import CriticalPoint.Geometry.RegularHarmonicFlatMetric
public import CriticalPoint.Geometry.IsothermalFlatMetricChart

/-! Flat charts near smooth representatives of the weak projection balances. -/

public section
open Bundle Metric MeasureTheory Set
open scoped Manifold Topology ContDiff
namespace CriticalPoint

noncomputable local instance regularPointEndGroup : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance regularPointEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance regularPointEndDerivativeGroup : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- Restrict the original scalar and tensor test identities and energy estimate
to any smaller open subset of the coordinate chart. -/
theorem HasChartProjectionBalances.mono {g : SmoothMetric M} {p : M}
    {Ω U : TopologicalSpace.Opens Plane} {V : Plane → ℝ} {C : Plane → Plane →L[ℝ] Plane}
    (h : HasChartProjectionBalances g p Ω V C) (hU : U ≤ Ω) :
    HasChartProjectionBalances g p U V C := by
  obtain ⟨G, H, hV, hG, hC, hH, hwV, hwC, hfib, hal, hd, hn⟩ := h
  exact ⟨G, H, hV.mono_set hU, hG.mono_set hU, hC.mono_set hU, hH.mono_set hU,
    weakRigidity_restrict_test hU hwV, fun ell ↦ weakRigidity_restrict_test hU (hwC ell),
    ae_restrict_of_ae_restrict_of_subset hU hfib, ae_restrict_of_ae_restrict_of_subset hU hal,
    ae_restrict_of_ae_restrict_of_subset hU hd, fun c r hr hb ↦ hn c r hr (hb.trans hU)⟩

/-- A regular point of the weak projection balances admits a smooth chart for
the conformal metric, with its source contained in the specified regular set. -/
theorem exists_flatMetricChart_of_regular_balances
    (g : SmoothMetric M) (p : M) (Ω : TopologicalSpace.Opens Plane)
    (hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (V : Plane → ℝ) (C : Plane → Plane →L[ℝ] Plane) (hb : HasChartProjectionBalances g p Ω V C)
    (f : M → ℝ) {O : Set M} (hO : IsOpen O) (hf : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f O)
    (hrep : f ∘ (extChartAt model p).symm =ᵐ[volume.restrict (Ω : Set Plane)] V)
    {x : M} (hx : x ∈ O) (hxs : x ∈ (chartAt Plane p).source)
    (hxΩ : extChartAt model p x ∈ Ω) :
    ∃ d : OpenPartialHomeomorph M Plane, x ∈ d.source ∧ d.source ⊆ O ∧ IsFlatMetricChart g f d := by
  let χ := chartAt Plane p
  have heq : extChartAt model p = χ.toPartialEquiv := by simp [χ, extChartAt, model, OpenPartialHomeomorph.extend]
  let U : TopologicalSpace.Opens Plane := ⟨(Ω : Set Plane) ∩
    (χ.target ∩ χ.symm ⁻¹' O), Ω.isOpen.inter (χ.symm.isOpen_inter_preimage hO)⟩
  have hU : U ≤ Ω := inter_subset_left
  have hUt : (U : Set Plane) ⊆ (extChartAt model p).target := fun _ hz ↦ hΩ (hU hz)
  have hxU : extChartAt model p x ∈ U := ⟨hxΩ, χ.map_source hxs, by
    change χ.symm (χ x) ∈ O
    rwa [χ.left_inv hxs]⟩
  have hdiff : ContDiffOn ℝ ∞ (f ∘ (extChartAt model p).symm) U := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact hf.comp ((contMDiffOn_extChartAt_symm (I := model) (n := ∞) p).mono hUt)
      (fun _ hz ↦ hz.2.2)
  obtain ⟨e, σ, r, hxe, hesub, he, hei, _, hg, hr, _, hhar⟩ :=
    exists_harmonic_isothermal_disk_of_chartProjectionBalances g p U hxU hUt V
      (f ∘ (extChartAt model p).symm) C (hb.mono hU) hdiff
      (ae_restrict_of_ae_restrict_of_subset hU hrep)
  let c := χ.trans e
  have hχ : ContMDiffOn model model ∞ χ χ.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := model) p)
  have hχi : ContMDiffOn model model ∞ χ.symm χ.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := model) p)
  have hco : ContMDiffOn model 𝓘(ℝ, ℂ) ∞ c c.source :=
    he.contMDiffOn.comp (hχ.mono inter_subset_left) inter_subset_right
  have hci : ContMDiffOn 𝓘(ℝ, ℂ) model ∞ c.symm c.target :=
    hχi.comp (hei.contMDiffOn.mono inter_subset_left) inter_subset_right
  have hmetric (y : ℂ) (hy : y ∈ c.target) (a b : ℂ) :
      let D := mfderiv 𝓘(ℝ, ℂ) model c.symm y
      let ι := (NormedSpace.fromTangentSpace y).symm
      g.inner (c.symm y) (D (ι a)) (D (ι b)) = Real.exp (2 * σ y) * inner ℝ a b := by
    let k := extChartAt model p
    let w := e.symm y
    have hw : w ∈ k.target := hUt (hesub (e.map_target hy.1))
    have hi := ((contMDiffOn_extChartAt_symm (I := model) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hw)).mdifferentiableAt (by simp)
    have he' := (hei.contDiffAt (e.open_target.mem_nhds hy.1)).differentiableAt (by simp)
    have hchain := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := model) (I'' := model)
      (f := (e.symm : ℂ → Plane)) (g := (k.symm : Plane → M)) y hi he'.mdifferentiableAt
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    have hd (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) model c.symm y ((NormedSpace.fromTangentSpace y).symm v) =
        τ.symmL ℝ (k.symm w) (fderiv ℝ e.symm y v) := by
      have h := TangentBundle.symmL_trivializationAt (I := model)
        (show k.symm w ∈ (chartAt Plane p).source by simpa only [k, extChartAt_source] using k.map_target hw)
      have h' := DFunLike.congr_fun h (fderiv ℝ e.symm y v)
      change τ.symmL ℝ (k.symm w) _ = mfderivWithin model model k.symm (range model)
        (k (k.symm w)) ((NormedSpace.fromTangentSpace (k (k.symm w))).symm _) at h'
      rw [k.right_inv hw] at h'
      change mfderiv 𝓘(ℝ, ℂ) model (k.symm ∘ e.symm) y _ = _
      rw [hchain, mfderiv_eq_fderiv]
      simpa [model] using h'.symm
    simp only [hd]
    exact hg y hy.1 a b
  obtain ⟨d, hxd, hflat⟩ := exists_flatMetricChart_of_harmonic_isothermal g f c σ hco hci hmetric
    hhar (show x ∈ c.source from ⟨hxs,hxe⟩) (mem_ball_self hr)
  let d' := d.restrOpen O hO
  refine ⟨d', ⟨hxd, hx⟩, inter_subset_right, ?_⟩
  refine ⟨?_, fun y hy ↦ hflat.2 y hy.1⟩
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contMDiffOn_of_mem_maximalAtlas hflat.1).mono inter_subset_left
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hflat.1).mono inter_subset_left

end CriticalPoint
