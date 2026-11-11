module

public import CriticalPoint.Spectral.FiniteConformalResolvent
public import CriticalPoint.Geometry.MetricComponentSmoothness
public import CriticalPoint.Analysis.ParametricJets
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# C-infinity continuity of finite conformal metric families

For any finite index type and smooth real directions `φ i` on the original
smooth surface, `continuous_finiteConformalMetric` proves continuity of the
published metric family `finiteConformalMetric g φ` in `smoothMetricTopology`.
This is joint continuity in all real parameters, at every parameter value.
No compactness or separation assumption on the surface is needed.

The coordinate components of the actual metric are
`exp (2 * ∑ i, t i * φ i (chart.symm x)) * metricComponent g p i j x`.
They are jointly smooth in `(t,x)` on the open chart target. The parameterized
spatial-jet theorem gives joint continuity of every iterated spatial derivative
in its continuous multilinear operator norm. Compactness of each chart subset
and local compactness of the finite parameter space give uniform convergence
there as the parameters vary. Continuity in every coordinate of `metricJets`
then proves continuity in the existing induced C-infinity metric topology.

Source: Gu–Yau, `critical-points.pdf`, p. 2, and the finite-parameter conformal
route to Uhlenbeck's Theorem 8 (pp. 1075–1076). This supplies the neighborhood
control for finite-band regular-eigenfunction density in the smooth topology.
-/

public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology UniformConvergence

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
variable {ι : Type*} [Fintype ι]

private lemma metricComponent_finiteConformal (g : SmoothMetric M)
    (φ : ι → C^∞⟮model, M; ℝ⟯) (t : ι → ℝ) (p : M) (i j : Fin 2) (x : Plane) :
    metricComponent (finiteConformalMetric g φ t) p i j x =
      Real.exp (2 * ∑ k, t k * φ k ((extChartAt model p).symm x)) *
        metricComponent g p i j x := by
  simp only [metricComponent, finiteConformalMetric_inner]

private lemma scalarChart_contDiffOn (φ : C^∞⟮model, M; ℝ⟯) (p : M) :
    ContDiffOn ℝ ∞ (fun x ↦ φ ((extChartAt model p).symm x))
      (extChartAt model p).target := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) p)

private lemma metricComponent_finiteConformal_joint (g : SmoothMetric M)
    (φ : ι → C^∞⟮model, M; ℝ⟯) (p : M) (i j : Fin 2) :
    ContDiffOn ℝ ∞
      (Function.uncurry (fun t : ι → ℝ ↦ metricComponent (finiteConformalMetric g φ t) p i j))
      (univ ×ˢ (extChartAt model p).target) := by
  have hA (k : ι) : ContDiffOn ℝ ∞
      (fun z : (ι → ℝ) × Plane ↦ φ k ((extChartAt model p).symm z.2))
      (univ ×ˢ (extChartAt model p).target) :=
    (scalarChart_contDiffOn (φ k) p).comp contDiffOn_snd (fun _ hz ↦ hz.2)
  have hS : ContDiffOn ℝ ∞
      (fun z : (ι → ℝ) × Plane ↦ ∑ k, z.1 k * φ k ((extChartAt model p).symm z.2))
      (univ ×ˢ (extChartAt model p).target) :=
    ContDiffOn.sum (fun k _ ↦
      ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) k).comp contDiff_fst).contDiffOn.mul (hA k))
  have hB : ContDiffOn ℝ ∞
      (fun z : (ι → ℝ) × Plane ↦ metricComponent g p i j z.2)
      (univ ×ˢ (extChartAt model p).target) :=
    (metricComponent_contDiffOn g p i j).comp contDiffOn_snd (fun _ hz ↦ hz.2)
  simpa only [Function.uncurry_def, metricComponent_finiteConformal] using
    (contDiffOn_const.mul hS).exp.mul hB

/-- The actual finite conformal metric family is continuous in the C∞ metric topology. -/
theorem continuous_finiteConformalMetric (g : SmoothMetric M)
    (φ : ι → C^∞⟮model, M; ℝ⟯) : Continuous (finiteConformalMetric g φ) := by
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
    (metricComponent_finiteConformal_joint g φ p i j) n).continuousOn
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply UniformOnFun.tendsto_iff_tendstoUniformlyOn.mpr
  intro K hK
  change IsCompact K ∧ K ⊆ (extChartAt model p).target at hK
  let _finiteConformalMetricTopologyCompactK : CompactSpace K :=
    isCompact_iff_compactSpace.mp hK.1
  have hR : Continuous
      (fun z : (ι → ℝ) × K ↦
        iteratedFDeriv ℝ n (metricComponent (finiteConformalMetric g φ z.1) p i j) z.2) :=
    hJ.comp_continuous (f := fun z : (ι → ℝ) × K ↦ (z.1, (z.2 : Plane)))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z ↦ ⟨mem_univ z.1, hK.2 z.2.property⟩)
  have hT := Continuous.tendstoUniformly
    (fun t : ι → ℝ ↦ fun y : K ↦
      iteratedFDeriv ℝ n (metricComponent (finiteConformalMetric g φ t) p i j) y) hR t₀
  have hU : TendstoUniformlyOn
      (fun t : ι → ℝ ↦ iteratedFDeriv ℝ n (metricComponent (finiteConformalMetric g φ t) p i j))
      (iteratedFDeriv ℝ n (metricComponent (finiteConformalMetric g φ t₀) p i j))
      (𝓝 t₀) K :=
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr hT
  simpa only [metricJets, Function.comp_def, UniformOnFun.toFun_ofFun] using hU

end CriticalPoint
