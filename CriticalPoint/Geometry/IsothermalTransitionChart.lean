module

public import CriticalPoint.Geometry.IsothermalCoordinates

/-! Lift an isothermal transition from canonical coordinates to the surface. -/

public section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- Composing the canonical chart with a planar isothermal transition gives a
surface chart with the same target and conformal metric factor. -/
theorem isothermalTransitionChart (g : SmoothMetric M) (p : M)
    (e : OpenPartialHomeomorph Plane ℂ) (σ : ℂ → ℝ)
    (hsource : e.source ⊆ (extChartAt model p).target)
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (hg : ∀ y ∈ e.target, ∀ a b : ℂ,
      let x := (extChartAt model p).symm (e.symm y)
      let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
      g.inner x (τ.symmL ℝ x (fderiv ℝ e.symm y a))
        (τ.symmL ℝ x (fderiv ℝ e.symm y b)) = Real.exp (2 * σ y) * inner ℝ a b) :
    let c := (chartAt Plane p).trans e
    c.target = e.target ∧
      (∀ z, c.symm z = (extChartAt model p).symm (e.symm z)) ∧
      ContMDiffOn model 𝓘(ℝ, ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) model ∞ c.symm c.target ∧
      ∀ y ∈ c.target, ∀ a b : ℂ,
        let D := mfderiv 𝓘(ℝ, ℂ) model c.symm y
        let ι := (NormedSpace.fromTangentSpace y).symm
        g.inner (c.symm y) (D (ι a)) (D (ι b)) = Real.exp (2 * σ y) * inner ℝ a b := by
  let χ := chartAt Plane p
  have heq : extChartAt model p = χ.toPartialEquiv := by
    simp [χ, extChartAt, model, OpenPartialHomeomorph.extend]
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
    have hw : w ∈ k.target := hsource (e.map_target hy.1)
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
  refine ⟨Subset.antisymm inter_subset_left (fun y hy ↦ ⟨hy, ?_⟩), ?_, hco, hci, hmetric⟩
  · change e.symm y ∈ χ.target
    simpa only [heq] using hsource (e.map_target hy)
  · intro z
    rw [heq]
    rfl

end CriticalPoint
