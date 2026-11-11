module

public import CriticalPoint.Geometry.ConformalMetric
public import CriticalPoint.Geometry.MetricComponentSmoothness
public import CriticalPoint.Analysis.ParametricJets
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# C-infinity continuity of the actual conformal metric family

For a smooth metric `g` and smooth real function `φ`, the actual metric family
`expConformalMetric g φ hφ t` is continuous in `smoothMetricTopology`. This is
the existing topology induced by all coordinate jets, with uniform convergence
on every compact subset contained in a chart target. No pointwise or arbitrary
replacement topology is used, and compactness of the surface is not required.

The coordinate component of the new metric is exactly
`exp(2*t*φ(chart.symm x)) * metricComponent g p i j x`. The chart target is open;
its inverse chart, the scalar factor, and the actual base metric components are
smooth there. The parameterized spatial-jet theorem therefore gives joint
operator-norm continuity of every finite spatial jet in `(t,x)`. Restrict to a
compact chart set and use compactness, with the locally compact real parameter,
to obtain uniform convergence as `t` varies. This proves continuity in each
`UniformOnFun` jet coordinate, then in their dependent product, and finally in
the topology induced by `metricJets`.

Source: the compact-open C-infinity topology on smooth metrics used by Gu–Yau,
`critical-points.pdf`, p. 2. This supplies genuine small conformal perturbations
in that topology. It does not assert continuity or genericity of spectral
eigenbranches, nor a residual-set transfer from a finite-regularity topology.
-/

public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology UniformConvergence

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private lemma metricComponent_expConformal (g : SmoothMetric M) (φ : M → ℝ)
    (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (t : ℝ) (p : M) (i j : Fin 2) (x : Plane) :
    metricComponent (expConformalMetric g φ hφ t) p i j x =
      Real.exp (2 * t * φ ((extChartAt model p).symm x)) * metricComponent g p i j x := by
  simp only [metricComponent, expConformalMetric_inner]

private lemma scalarChart_contDiffOn (φ : M → ℝ)
    (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (p : M) :
    ContDiffOn ℝ ∞ (fun x ↦ φ ((extChartAt model p).symm x))
      (extChartAt model p).target := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) p)

private lemma metricComponent_expConformal_joint (g : SmoothMetric M) (φ : M → ℝ)
    (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (p : M) (i j : Fin 2) :
    ContDiffOn ℝ ∞
      (Function.uncurry (fun t : ℝ ↦ metricComponent (expConformalMetric g φ hφ t) p i j))
      (univ ×ˢ (extChartAt model p).target) := by
  have hA : ContDiffOn ℝ ∞
      (fun z : ℝ × Plane ↦ φ ((extChartAt model p).symm z.2))
      (univ ×ˢ (extChartAt model p).target) :=
    (scalarChart_contDiffOn φ hφ p).comp contDiffOn_snd (fun _ hz ↦ hz.2)
  have hB : ContDiffOn ℝ ∞ (fun z : ℝ × Plane ↦ metricComponent g p i j z.2)
      (univ ×ˢ (extChartAt model p).target) :=
    (metricComponent_contDiffOn g p i j).comp contDiffOn_snd (fun _ hz ↦ hz.2)
  simpa only [Function.uncurry_def, metricComponent_expConformal] using
    (((contDiffOn_const.mul contDiffOn_fst).mul hA).exp.mul hB)

/-- The actual exponential conformal metric family is continuous in the C∞ metric topology. -/
theorem continuous_expConformalMetric (g : SmoothMetric M) (φ : M → ℝ)
    (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) :
    Continuous (fun t : ℝ ↦ expConformalMetric g φ hφ t) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro p
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply continuous_pi
  intro n
  have hJ := (contDiffOn_iteratedFDeriv_parameter
    (isOpen_extChartAt_target (I := model) p)
    (metricComponent_expConformal_joint g φ hφ p i j) n).continuousOn
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply UniformOnFun.tendsto_iff_tendstoUniformlyOn.mpr
  intro K hK
  change IsCompact K ∧ K ⊆ (extChartAt model p).target at hK
  let _conformalMetricTopologyCompactK : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  have hR : Continuous
      (fun z : ℝ × K ↦
        iteratedFDeriv ℝ n (metricComponent (expConformalMetric g φ hφ z.1) p i j) z.2) :=
    hJ.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z ↦ ⟨mem_univ z.1, hK.2 z.2.property⟩)
  have hT := Continuous.tendstoUniformly
    (fun t : ℝ ↦ fun y : K ↦
      iteratedFDeriv ℝ n (metricComponent (expConformalMetric g φ hφ t) p i j) y) hR t₀
  have hU : TendstoUniformlyOn
      (fun t : ℝ ↦ iteratedFDeriv ℝ n (metricComponent (expConformalMetric g φ hφ t) p i j))
      (iteratedFDeriv ℝ n (metricComponent (expConformalMetric g φ hφ t₀) p i j))
      (𝓝 t₀) K :=
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr hT
  simpa only [metricJets, Function.comp_def, UniformOnFun.toFun_ofFun] using hU

end CriticalPoint
