module

public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Smooth L1 density for the actual Riemannian surface volume

Every integrable real function on a compact Hausdorff smooth Borel surface can
be approximated in the integral of absolute error by a native smooth real
function. The charted surface, its topology and Borel measurable structure,
the smooth metric, and the original `riemannianVolume g` are the caller's
actual data. No smooth-density premise or regularity of the integrable
function is assumed.

The compact charted surface has second-countable topology. Native smooth
approximation makes smooth maps dense among continuous maps in the uniform
norm. The proved finiteness of the actual Riemannian volume and native
continuous-function Lp density make the continuous-to-L1 map have dense range.
Composing these two dense ranges and unfolding the actual L1 quotient norm
gives the requested integral of absolute error. The local second-countability
instance is a proved topological property, not replacement topology data.

Source: the standard smooth L1 density argument used to extend the smooth-test
energy-ratio moment limits to all integrable tests in Gu–Yau,
`critical-points.pdf`, Theorem 2.5, p. 6. The proof uses Mathlib's native
manifold smooth approximation and continuous-function Lp-density theorems.
-/

open MeasureTheory
open scoped Manifold ContDiff Topology

namespace CriticalPoint

/-- Smooth real functions are dense in L1 for the actual Riemannian volume
of a compact Hausdorff smooth Borel surface. -/
public theorem exists_smooth_L1_approx {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric M) (φ : M → ℝ)
    (hφ : Integrable φ (riemannianVolume g)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : C^∞⟮model, M; ℝ⟯,
      (∫ x, |φ x - u x| ∂riemannianVolume g) < ε := by
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact Plane M
  have hs : DenseRange (fun u : C^∞⟮model, M; ℝ⟯ ↦ (u : C(M, ℝ))) := by
    rw [Metric.denseRange_iff]
    intro f δ hδ
    obtain ⟨u, hu, -⟩ := f.continuous.exists_contMDiff_approx model (⊤ : ℕ∞)
      (ε := fun _ ↦ δ) continuous_const (fun _ ↦ hδ)
    refine ⟨u, (ContinuousMap.dist_lt_iff hδ).mpr ?_⟩
    intro x
    simpa only [ContinuousMap.coe_apply, dist_comm] using hu x
  have hdC : DenseRange
      (ContinuousMap.toLp 1 (riemannianVolume g) ℝ : C(M, ℝ) →L[ℝ]
        Lp ℝ 1 (riemannianVolume g)) :=
    ContinuousMap.toLp_denseRange ℝ (riemannianVolume g) ℝ (by simp)
  have hd : DenseRange (fun u : C^∞⟮model, M; ℝ⟯ ↦
      ContinuousMap.toLp 1 (riemannianVolume g) ℝ (u : C(M, ℝ))) :=
    hdC.comp hs (ContinuousMap.toLp 1 (riemannianVolume g) ℝ).continuous
  let hφLp := memLp_one_iff_integrable.mpr hφ
  obtain ⟨u, hu⟩ := hd.exists_dist_lt (hφLp.toLp φ) hε
  let hum : MemLp u 1 (riemannianVolume g) :=
    (u : C(M, ℝ)).memLp (riemannianVolume g) ℝ
  have heq : hum.toLp u = ContinuousMap.toLp 1 (riemannianVolume g) ℝ
      (u : C(M, ℝ)) := by
    apply Lp.ext
    exact hum.coeFn_toLp.trans ((u : C(M, ℝ)).coeFn_toLp
      (riemannianVolume g)).symm
  refine ⟨u, ?_⟩
  have hdist : dist (hφLp.toLp φ) (hum.toLp u) < ε := by rwa [heq]
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_one_eq_integral_norm (hφLp.sub hum).aestronglyMeasurable] at hdist
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using hdist

end CriticalPoint
