module

public import CriticalPoint.Geometry.HarmonicFlatChart
public import CriticalPoint.Geometry.FlatChartTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic

/-! Flat metric charts from the harmonic logarithm in isothermal coordinates. -/

public section
open Bundle Filter Metric Set InnerProductSpace
open scoped ContDiff Manifold Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- Composing an isothermal coordinate with a holomorphic coordinate whose
differential has the prescribed conformal factor produces a flat metric chart. -/
theorem isFlatMetricChart_trans_conformal (g : SmoothMetric M)
    (v : M → ℝ) (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ)
    (hc : ContMDiffOn model 𝓘(ℝ, ℂ) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ, ℂ) model ∞ c.symm c.target)
    (hg : ∀ y ∈ c.target, ∀ a b : ℂ,
      let D := mfderiv 𝓘(ℝ, ℂ) model c.symm y
      let ι := (NormedSpace.fromTangentSpace y).symm
      g.inner (c.symm y) (D (ι a)) (D (ι b)) = Real.exp (2 * σ y) * inner ℝ a b)
    (f : OpenPartialHomeomorph ℂ ℂ) (hf : AnalyticOnNhd ℂ f f.source)
    (hfi : AnalyticOnNhd ℂ f.symm f.target)
    (hfl : ∀ z ∈ f.source, ∀ a b : ℂ, inner ℝ (fderiv ℝ f z a) (fderiv ℝ f z b) =
      Real.exp (2 * (v (c.symm z) + σ z)) * inner ℝ a b) :
    IsFlatMetricChart g v (c.trans (f.trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph)) := by
  let J := Complex.orthonormalBasisOneI.repr
  let j := J.toHomeomorph.toOpenPartialHomeomorph
  let e := f.trans j
  let d := c.trans e
  have hf₁ (z : ℂ) (hz : z ∈ f.source) : ContDiffAt ℝ ∞ f z :=
    ((hf z hz).contDiffAt).restrict_scalars ℝ
  have hf₂ (z : ℂ) (hz : z ∈ f.target) : ContDiffAt ℝ ∞ f.symm z :=
    ((hfi z hz).contDiffAt).restrict_scalars ℝ
  have hsource (p : M) (hp : p ∈ d.source) : p ∈ c.source ∧ c p ∈ f.source :=
    ⟨hp.1, hp.2.1⟩
  have htarget (y : Plane) (hy : y ∈ d.target) : J.symm y ∈ f.target ∧
      e.symm y ∈ c.target := ⟨hy.1.2, hy.2⟩
  have he (y : Plane) (hy : J.symm y ∈ f.target) : ContDiffAt ℝ ∞ e.symm y :=
    (hf₂ _ hy).comp y J.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  refine ⟨?_, ?_⟩
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro p hp
      obtain ⟨hp₁, hp₂⟩ := hsource p hp
      exact (J.toContinuousLinearEquiv.contDiff.contDiffAt.contMDiffAt.comp p
        ((hf₁ _ hp₂).contMDiffAt.comp p (hc.contMDiffAt
          (c.open_source.mem_nhds hp₁)))).contMDiffWithinAt
    · intro y hy
      obtain ⟨hy₁, hy₂⟩ := htarget y hy
      exact ((hi.contMDiffAt (c.open_target.mem_nhds hy₂)).comp y
        (he y hy₁).contMDiffAt).contMDiffWithinAt
  · intro y hy a b
    obtain ⟨hy₁, hy₂⟩ := htarget y hy
    let z := e.symm y
    have hz : z ∈ f.source := f.map_target hy₁
    have hi' := (hi.contMDiffAt (c.open_target.mem_nhds hy₂)).mdifferentiableAt (by simp)
    have hE := (he y hy₁).differentiableAt (by simp)
    have hcomp : (d.symm : Plane → M) = c.symm ∘ e.symm := rfl
    dsimp only
    rw [hcomp, mfderiv_comp y hi' hE.mdifferentiableAt, mfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply]
    rw [hg _ hy₂]
    let A := fderiv ℝ e.symm y
    have hnear : (f ∘ e.symm) =ᶠ[𝓝 y] J.symm := by
      filter_upwards [(J.symm.continuous.continuousAt.tendsto).eventually
        (f.open_target.mem_nhds hy₁)] with t ht
      exact f.right_inv ht
    have hD := hnear.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp y ((hf₁ _ hz).differentiableAt (by simp)) hE] at hD
    have hJ : fderiv ℝ J.symm y = J.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
      J.symm.toContinuousLinearEquiv.fderiv
    rw [hJ] at hD
    have heq (t : Plane) : fderiv ℝ f z (A t) = J.symm t :=
      DFunLike.congr_fun hD t
    have hm := hfl z hz (A a) (A b)
    rw [heq a, heq b, J.symm.inner_map_map] at hm
    change Real.exp (2 * σ z) * inner ℝ (A a) (A b) =
      Real.exp (-2 * v (c.symm z)) * inner ℝ a b
    rw [hm, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-- On an isothermal disk where the sum of the two logarithmic factors is
harmonic, its Euclidean developing coordinate straightens the rescaled metric. -/
theorem exists_flatMetricChart_of_harmonic_isothermal (g : SmoothMetric M)
    (v : M → ℝ) (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ)
    (hc : ContMDiffOn model 𝓘(ℝ, ℂ) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ, ℂ) model ∞ c.symm c.target)
    (hg : ∀ y ∈ c.target, ∀ a b : ℂ,
      let D := mfderiv 𝓘(ℝ, ℂ) model c.symm y
      let ι := (NormedSpace.fromTangentSpace y).symm
      g.inner (c.symm y) (D (ι a)) (D (ι b)) = Real.exp (2 * σ y) * inner ℝ a b)
    {o : ℂ} {r : ℝ}
    (hw : HarmonicOnNhd (fun z ↦ v (c.symm z) + σ z) (ball o r))
    {x : M} (hx : x ∈ c.source) (hcx : c x ∈ ball o r) :
    ∃ d : OpenPartialHomeomorph M Plane, x ∈ d.source ∧ IsFlatMetricChart g v d := by
  obtain ⟨f, hfx, _, hf, hfi, hfl⟩ := exists_flat_chart_of_harmonic_logarithm hw hcx
  exact ⟨c.trans (f.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph),
    ⟨hx, hfx, trivial⟩, isFlatMetricChart_trans_conformal g v c σ hc hi hg f hf hfi hfl⟩

end CriticalPoint
