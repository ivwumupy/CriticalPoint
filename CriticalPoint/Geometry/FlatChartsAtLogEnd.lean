module

public import CriticalPoint.Geometry.IsothermalFlatMetricChart
public import CriticalPoint.Geometry.LogEndCoordinates
import Mathlib.Tactic

/-! Intrinsic uniform flat charts and the normalized field length at a logarithmic end. -/

public section
open Bundle Complex Filter Metric Set InnerProductSpace
open scoped ContDiff Manifold Topology ComplexConjugate

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- Centered isothermal coordinates and the negative logarithmic expansion in
Proposition 5.5. The punctured coordinate disk lies in the regular locus. -/
structure IsothermalLogEnd (g : SmoothMetric M) (v : M → ℝ) (U : Set M) (p : M) where
  chart : OpenPartialHomeomorph M ℂ
  mem_source : p ∈ chart.source
  center : chart p = 0
  sigma : ℂ → ℝ
  psi : ℂ → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  disk : ball 0 radius ⊆ chart.target
  regular : MapsTo chart.symm (ball 0 radius \ {0}) U
  smooth : ContMDiffOn model 𝓘(ℝ, ℂ) ∞ chart chart.source
  smooth_inv : ContMDiffOn 𝓘(ℝ, ℂ) model ∞ chart.symm chart.target
  continuous_sigma : ContinuousAt sigma 0
  harmonic : HarmonicOnNhd psi (ball 0 radius)
  metric : ∀ z ∈ chart.target, ∀ a b : ℂ,
    let D := mfderiv 𝓘(ℝ, ℂ) model chart.symm z
    let ι := (NormedSpace.fromTangentSpace z).symm
    g.inner (chart.symm z) (D (ι a)) (D (ι b)) = Real.exp (2 * sigma z) * inner ℝ a b
  expansion : ∀ z ∈ ball 0 radius \ {0}, v (chart.symm z) + sigma z = -Real.log ‖z‖ + psi z

variable {g : SmoothMetric M} {v : M → ℝ} {U : Set M} {p : M}

theorem IsothermalLogEnd.eventually_flat_charts (h : IsothermalLogEnd g v U p) (hp : p ∉ U) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ y in 𝓝 p, y ∈ U →
      ∃ d : OpenPartialHomeomorph M Plane, IsFlatMetricChart g v d ∧ d.source ⊆ U ∧
        y ∈ d.source ∧ ball (d y) t ⊆ d.target := by
  let c := h.chart
  let J := Complex.orthonormalBasisOneI.repr
  obtain ⟨δ, hδ, hcharts⟩ := exists_uniform_log_end_charts h.radius_pos h.harmonic
  have hlim : Tendsto c (𝓝 p) (𝓝 0) := h.center ▸ (c.continuousAt h.mem_source).tendsto
  refine ⟨Real.exp (h.psi 0) / 2, by positivity, ?_⟩
  filter_upwards [c.open_source.mem_nhds h.mem_source, hlim.eventually (ball_mem_nhds 0 hδ)]
    with y hy hyδ hyU
  have hne : c y ≠ 0 := fun e ↦ hp ((c.injOn hy h.mem_source (e.trans h.center.symm)) ▸ hyU)
  obtain ⟨f, hf, hfy, ht, hsub, ha, hai, hder⟩ := hcharts (c y) hyδ hne
  let j := J.toHomeomorph.toOpenPartialHomeomorph
  let d := c.trans (f.trans j)
  refine ⟨d, isFlatMetricChart_trans_conformal g v c h.sigma h.smooth h.smooth_inv
    h.metric f ha hai ?_, ?_, ⟨hy, hf, trivial⟩, ?_⟩
  · intro z hz a b
    have hd := (ha z hz).differentiableAt
    rw [hd.fderiv_restrictScalars (𝕜 := ℝ)]
    simp only [ContinuousLinearMap.coe_restrictScalars', hd.hasDerivAt.hasFDerivAt.fderiv]
    change inner ℝ (a * deriv f z) (b * deriv f z) = _
    rw [Complex.inner, Complex.inner, map_mul,
      show b * deriv f z * (conj a * conj (deriv f z)) =
        (b * conj a) * (deriv f z * conj (deriv f z)) by ring, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, sub_zero, hder z hz, h.expansion z (hsub hz), two_mul,
      Real.exp_add (-Real.log ‖z‖ + h.psi z) (-Real.log ‖z‖ + h.psi z)]
    ring
  · intro q hq
    have hcq : c q ∈ f.source := hq.2.1
    exact (c.left_inv hq.1) ▸ h.regular (hsub hcq)
  · intro b hb
    have hd : d y = 0 := by change J (f (c y)) = 0; rw [hfy, map_zero]
    rw [hd] at hb
    have hb' : J.symm b ∈ f.target := by
      simpa [ht, mem_ball_zero_iff] using hb
    exact ⟨⟨trivial, hb'⟩, h.disk (hsub (f.map_target hb')).1⟩

/-- The field length from Proposition 5.4 tends to zero at a logarithmic end. -/
theorem IsothermalLogEnd.tendsto_exp_neg (h : IsothermalLogEnd g v U p) :
    Tendsto (fun x ↦ Real.exp (-v x)) (𝓝[≠] p) (𝓝 0) := by
  let c := h.chart
  have hlim : Tendsto c (𝓝 p) (𝓝 0) := h.center ▸ (c.continuousAt h.mem_source).tendsto
  have hψ := ((h.harmonic 0 (mem_ball_self h.radius_pos)).1.continuousAt).tendsto
  have hzero : Tendsto (fun x ↦ ‖c x‖ * Real.exp (h.sigma (c x) - h.psi (c x)))
      (𝓝 p) (𝓝 0) := by
    simpa only [Function.comp_apply, norm_zero, zero_mul] using hlim.norm.mul
      ((Real.continuous_exp.tendsto _).comp ((h.continuous_sigma.tendsto.comp hlim).sub (hψ.comp hlim)))
  apply (hzero.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (c.open_source.mem_nhds h.mem_source),
    mem_nhdsWithin_of_mem_nhds (hlim.eventually (ball_mem_nhds 0 h.radius_pos))] with y hne hy hyr
  have hn : c y ≠ 0 := fun e ↦ hne (c.injOn hy h.mem_source (e.trans h.center.symm))
  have hex := h.expansion (c y) ⟨hyr, hn⟩
  rw [c.left_inv hy] at hex
  rw [show -v y = Real.log ‖c y‖ + (h.sigma (c y) - h.psi (c y)) by linarith,
    Real.exp_add, Real.exp_log (norm_pos_iff.mpr hn)]

end CriticalPoint
