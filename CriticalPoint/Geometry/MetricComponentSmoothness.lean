module

public import CriticalPoint.Geometry.MetricTopology
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smooth coordinate components of an actual metric

For a smooth metric `g`, every `metricComponent g p i j` is C∞ on the target of
its defining chart. These are the existing components obtained by applying the
actual derivative of the inverse chart to the coordinate vectors, and then
pairing with `g.inner`. Neither the components nor the metric topology are
replaced by auxiliary data. No compactness hypothesis is needed.

The full-plane model makes the chart target open. At each target point the
inverse chart is smooth, so its tangent map is smooth. Compose this tangent map
with a constant coordinate-vector section, retaining the canonical
`NormedSpace.fromTangentSpace` identification from `metricComponent`. The two
resulting vectors lie in the same tangent fiber; their bundle inner product is
smooth after installing exactly `g`'s Riemannian bundle. Finally convert scalar
manifold smoothness on a normed source to `ContDiffOn`.

Source: the C-infinity topology on smooth metrics used in Gu–Yau, Critical
Points on Generic Surfaces, p. 2 and Theorem 1.2. This is the coordinate
smoothness prerequisite for the existing coordinate-jet topology. It does not
assert conformal-family continuity or genericity, and makes no claim about
component values outside the chart target.
-/

@[expose] public section

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private lemma inverseChart_vector_contMDiffAt (p : M) (v : Plane) {x : Plane}
    (hx : x ∈ (extChartAt model p).target) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ (mfderiv model model (extChartAt model p).symm y
        ((NormedSpace.fromTangentSpace y).symm v) : TangentBundle model M)) x := by
  have hc : ContMDiffAt model model ∞ (extChartAt model p).symm x :=
    (contMDiffOn_extChartAt_symm (n := ∞) p x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hx)
  let V : ∀ y : Plane, TangentSpace model y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm v
  have hV : ContMDiffAt model model.tangent ∞
      (fun y ↦ (V y : TangentBundle model Plane)) x := by
    apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
    change ContDiffAt ℝ ∞ (fun _ : Plane ↦ v) x
    exact contDiffAt_const
  have ht := hc.contMDiffAt_tangentMap
    (X := (V x : TangentBundle model Plane)) (m := ∞) (by simp)
  exact ht.comp x hV

/-- The actual coordinate components of a smooth metric are smooth on the chart target. -/
theorem metricComponent_contDiffOn (g : SmoothMetric M) (p : M) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (metricComponent g p i j) (extChartAt model p).target := by
  let metricComponentSmoothnessMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply contMDiffOn_iff_contDiffOn.mp
  intro x hx
  have hi := inverseChart_vector_contMDiffAt p (EuclideanSpace.single i 1) hx
  have hj := inverseChart_vector_contMDiffAt p (EuclideanSpace.single j 1) hx
  exact (hi.inner_bundle (IB := model) hj).contMDiffWithinAt

end CriticalPoint
