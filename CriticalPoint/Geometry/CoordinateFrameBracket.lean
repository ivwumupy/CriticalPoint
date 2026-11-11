module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The canonical coordinate frame has zero Lie bracket

The inverse canonical tangent trivialization at a chart center sends arbitrary
constant model vectors to commuting local vector fields on that chart's source.
The trivialization must be the canonical one: smooth compatible frames need
not commute. No metric, normal-frame property, compactness, connectedness or
nonemptiness assumption is needed.

The native chart-derivative identity and the actual trivialization's continuous
linear equivalence identify these fields, on the open source, with chart
pullbacks of constant vector fields. The target constants use the canonical
`NormedSpace.fromTangentSpace` identification explicitly. Neighborhood congruence
and the native Lie-bracket pullback theorem reduce the claim to the ordinary
vector-space constant bracket. Only genuine chart-source smoothness is used;
no global inverse-chart regularity or assumed bracket law is introduced.

This native coordinate geometry supplies the torsion-free symmetry of coordinate
connection coefficients used in the later coordinate density/divergence and
geometric integration arguments. Surface conventions are those of
`CriticalPoint.Geometry.Surface`, following Gu–Yau's `critical-points.pdf`.
No arbitrary-frame commutation or later divergence/integration formula is asserted.
-/

open Bundle VectorField
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

local instance coordinateFrameBracketManifoldMin : IsManifold model (minSmoothness ℝ 2) M :=
  IsManifold.of_le (n := ∞) (by simp)

private lemma coordinateConstant_eq_mpullback (p : M) (v : Plane) {y : M}
    (hy : y ∈ (extChartAt model p).source) :
    (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ y v =
      mpullback model model (extChartAt model p)
        (fun z : Plane ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) y := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hτ : y ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hy' : y ∈ (chartAt Plane p).source := by simpa only [extChartAt_source] using hy
  rw [mpullback_apply, ← TangentBundle.continuousLinearMapAt_trivializationAt hy']
  change τ.symmL ℝ y v = (τ.continuousLinearMapAt ℝ y).inverse v
  rw [← τ.coe_continuousLinearEquivAt_eq' hτ, ContinuousLinearMap.inverse_equiv,
    τ.symm_continuousLinearEquivAt_eq' hτ]

private lemma coordinateConstant_eventuallyEq_mpullback (p : M) (v : Plane) {x : M}
    (hx : x ∈ (extChartAt model p).source) :
    (fun y ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ y v)
      =ᶠ[𝓝 x] mpullback model model (extChartAt model p)
        (fun z : Plane ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) := by
  filter_upwards [(isOpen_extChartAt_source (I := model) p).mem_nhds hx] with y hy
  exact coordinateConstant_eq_mpullback p v hy

/-- Constant vectors in the actual canonical tangent trivialization give
commuting coordinate fields at every point in the chart source. -/
public theorem mlieBracket_coordinateConstant_eq_zero (p : M) (v w : Plane) {x : M}
    (hx : x ∈ (extChartAt model p).source) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    mlieBracket model (fun y ↦ τ.symmL ℝ y v) (fun y ↦ τ.symmL ℝ y w) x = 0 := by
  dsimp only
  rw [(coordinateConstant_eventuallyEq_mpullback p v hx).mlieBracket_vectorField_eq
    (coordinateConstant_eventuallyEq_mpullback p w hx)]
  have hv : MDifferentiableAt model model.tangent
      (fun y : Plane ↦ TotalSpace.mk' Plane y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v)) (extChartAt model p x) := by
    apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
    apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
    change ContDiffAt ℝ ∞ (fun _ : Plane ↦ v) (extChartAt model p x)
    exact contDiffAt_const
  have hw : MDifferentiableAt model model.tangent
      (fun y : Plane ↦ TotalSpace.mk' Plane y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)) (extChartAt model p x) := by
    apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
    apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
    change ContDiffAt ℝ ∞ (fun _ : Plane ↦ w) (extChartAt model p x)
    exact contDiffAt_const
  have hc : ContMDiffAt model model ∞ (extChartAt model p) x :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hx)
  rw [← mpullback_mlieBracket hv hw hc (by simp)]
  have hz : mlieBracket model
      (fun z : Plane ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
      (fun z : Plane ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w) = 0 := by
    funext z
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    change lieBracketWithin ℝ (fun _ : Plane ↦ v) (fun _ : Plane ↦ w) Set.univ z = 0
    rw [lieBracketWithin_univ, lieBracket_eq]
    change fderiv ℝ (fun _ : Plane ↦ w) z v - fderiv ℝ (fun _ : Plane ↦ v) z w = 0
    rw [(hasFDerivAt_const w z).fderiv, (hasFDerivAt_const v z).fderiv]
    simp only [zero_apply, sub_self]
  simp only [hz, mpullback_zero, Pi.zero_apply]

end CriticalPoint
