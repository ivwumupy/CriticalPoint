module

public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Smooth scalar density in the actual L2 space

On a compact Hausdorff smooth Borel surface with its given smooth metric `g`,
every element of `Lp ℝ 2 (riemannianVolume g)` is approximated by native smooth
real functions. The conclusion supplies a genuine `MemLp` certificate and uses
its unchanged `MemLp.toLp` representative; no competing smooth-to-L2 map is
introduced. Neither connectedness nor nonemptiness is required.

Native manifold smooth approximation first gives uniform density in the space
of continuous functions. Compact Plane charts give second countability, hence
metrizability and regularity of the already proved finite Riemannian volume.
The native continuous-to-L2 map is continuous and has dense range. Composing
these two density statements and identifying the actual almost-everywhere
representatives proves the result, including the empty-surface case.

Source role: the dense smooth domain in the Hilbert realization of the actual
geometric Laplacian required for the spectral genericity input in Gu–Yau,
`critical-points.pdf`, Theorem 1.2. This does not assert injectivity or compactness
of the H1-to-L2 map, elliptic regularity, a resolvent, or genericity.
-/

@[expose] public section

open Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]

private theorem smoothL2_dense_toContinuous :
    DenseRange (fun u : C^∞⟮model, M; ℝ⟯ ↦ (u : C(M, ℝ))) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨u, hu, -⟩ := f.continuous.exists_contMDiff_approx model (⊤ : ℕ∞)
    (ε := fun _ ↦ ε) continuous_const (fun _ ↦ hε)
  refine ⟨u, (ContinuousMap.dist_lt_iff hε).mpr ?_⟩
  intro x
  simpa only [ContinuousMap.coe_apply, dist_comm] using hu x

variable [MeasurableSpace M] [BorelSpace M]

/-- Native smooth scalar functions approximate every element of the actual L2 space. -/
theorem exists_smooth_L2_approx (g : SmoothMetric M)
    (h : Lp ℝ 2 (riemannianVolume g)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : C^∞⟮model, M; ℝ⟯, ∃ hu : MemLp u 2 (riemannianVolume g),
      dist (hu.toLp u) h < ε := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact Plane M
  have hdC : DenseRange
      (ContinuousMap.toLp 2 (riemannianVolume g) ℝ : C(M, ℝ) →L[ℝ]
        Lp ℝ 2 (riemannianVolume g)) :=
    ContinuousMap.toLp_denseRange ℝ (riemannianVolume g) ℝ (by simp)
  have hd : DenseRange (fun u : C^∞⟮model, M; ℝ⟯ ↦
      ContinuousMap.toLp 2 (riemannianVolume g) ℝ (u : C(M, ℝ))) :=
    hdC.comp smoothL2_dense_toContinuous (ContinuousMap.toLp 2 (riemannianVolume g) ℝ).continuous
  obtain ⟨u, hu⟩ := hd.exists_dist_lt h hε
  let hum : MemLp u 2 (riemannianVolume g) :=
    (u : C(M, ℝ)).memLp (riemannianVolume g) ℝ
  refine ⟨u, hum, ?_⟩
  have heq : hum.toLp u = ContinuousMap.toLp 2 (riemannianVolume g) ℝ (u : C(M, ℝ)) := by
    apply Lp.ext
    exact hum.coeFn_toLp.trans ((u : C(M, ℝ)).coeFn_toLp (riemannianVolume g)).symm
  rw [heq, dist_comm]
  exact hu

end CriticalPoint
