module

public import CriticalPoint.Geometry.MetricTopology
import CriticalPoint.Asymptotics.OriginalProjectionBalances
import CriticalPoint.Geometry.WeakProjectionRigidity

/-!
# Local rigidity from a bounded critical-point sequence

For every smooth metric on a compact connected Hausdorff smooth surface, a
sequence of Morse eigenfunctions with regular zero values, diverging eigenvalues
and uniformly bounded critical sets yields a nontrivial local Killing field.
The conclusion is the existing `MetricHasRigidity` for that exact metric.

The original-sequence projection theorem constructs scalar and tensor limits
with genuine weak derivatives, both Levi-Civita projection balances, and local
truncated-energy bounds. The weak rigidity theorem smooths these same limits on
a smaller chart patch, retains both balances, and constructs the Killing field.
All analytic inputs are thus supplied by the original sequence. Its initial
eigenvalues need not be positive: the upstream normalization uses a positive
tail. Choose the canonical Borel structure internally for the Riemannian-volume
arguments, and use exactly the bundle instance `⟨g.toRiemannianMetric⟩`.

Source: Gu–Yau, `critical-points.pdf`, Theorem 1.1, pp. 1–2, with its proof in
§5.3, p. 20, and the limit construction of §§4–5.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]

/-- Gu–Yau Theorem 1.1: a bounded critical-point sequence forces a nontrivial
local Killing field for the original smooth metric. -/
theorem metric_has_rigidity (g : SmoothMetric M) : MetricHasRigidity g := by
  let rigidityMeasurable : MeasurableSpace M := borel M
  let rigidityBorel : BorelSpace M := ⟨rfl⟩
  let rigidityMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change HasBoundedCriticalSequence (M := M) → HasLocalKillingField (M := M)
  intro hseq
  obtain ⟨p, Ω, hne, hcompact, htarget, v, G, C, H, hv, hG, hC, hH,
      hweakv, hweakC, hfiber, halign, hbalance, henergy⟩ :=
    exists_original_weak_projection_balances g hseq
  exact hasLocalKillingField_of_weak_coordinate_projection_balances g p Ω
    hne hcompact (fun _ hz ↦ htarget (subset_closure hz)) v G C H hv hG hC hH
    hweakv hweakC hfiber halign hbalance henergy

end CriticalPoint
