module

public import CriticalPoint.Geometry.MetricTopology
import CriticalPoint.Genericity.FiniteBandRegularDensity
import CriticalPoint.Genericity.FiniteBandRegularOpen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Generic Morse eigenfunctions with regular zero level

On a compact connected Hausdorff smooth surface, the metrics for which every
positive-eigenvalue eigenfunction is Morse and has zero as a regular value form
a residual set in the actual C-infinity topology on smooth metrics.

For each natural index, the proved finite-band density and openness theorems
give a residual set of metrics with regular eigenfunctions on the closed
resolvent band `[1/(N+2), 1-1/(N+2)]`. Their countable intersection remains
residual. Every positive Laplace eigenvalue has resolvent value in `(0,1)`,
and an Archimedean estimate places it in one of these bands. The shared band
condition already covers every nonzero eigenfunction, so it directly gives
the required Morse and regular-zero conclusions with the exact metric bundle.

The Borel structure used by the spectral results is installed locally; the
public statement has only geometric hypotheses. The Riemannian volume and
Levi-Civita operators are those of each actual smooth metric.

Source: Uhlenbeck's Theorem 8 as invoked in Gu–Yau, `critical-points.pdf`, p. 2.
This supplies the regular-eigenfunction input to the generic-growth assembly
for Theorem 1.2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CriticalPoint

private theorem exists_closedBand_of_pos_lt_one {μ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) :
    ∃ N : ℕ, 1 / (N + 2 : ℝ) ≤ μ ∧ μ ≤ 1 - 1 / (N + 2 : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hμ (sub_pos.mpr hμ1))
  have hle : 1 / (N + 2 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
    apply one_div_le_one_div_of_le
    · positivity
    · linarith
  refine ⟨N, hle.trans (hN.le.trans (min_le_left _ _)), ?_⟩
  have hr := hle.trans (hN.le.trans (min_le_right _ _))
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- For a residual set of smooth metrics in the C-infinity topology, every
positive-eigenvalue eigenfunction is Morse and has zero as a regular value. -/
public theorem generic_regular_eigenfunctions :
    {g : SmoothMetric M | MetricHasRegularEigenfunctions g} ∈ residual (SmoothMetric M) := by
  let _regularEigenfunctionsBorelMeasure : MeasurableSpace M := borel M
  let _regularEigenfunctionsBorelSpace : BorelSpace M := ⟨rfl⟩
  have hband (N : ℕ) : ∀ᶠ g in residual (SmoothMetric M), MetricHasSimpleRegularBand g N :=
    residual_of_dense_open (isOpen_finiteBand_regular_eigenfunctions N)
      (dense_finiteBand_regular_eigenfunctions N)
  have hall : ∀ᶠ g in residual (SmoothMetric M), ∀ N : ℕ, MetricHasSimpleRegularBand g N :=
    eventually_countable_forall.mpr hband
  filter_upwards [hall] with g hg
  let _regularEigenfunctionsMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 0 < lam →
    IsMorse u ∧ ZeroIsRegular u
  intro u lam hu hlam
  have hμ : 0 < (lam + 1)⁻¹ := inv_pos.mpr (by linarith)
  have hμ1 : (lam + 1)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr (by linarith)
  obtain ⟨N, hlo, hhi⟩ := exists_closedBand_of_pos_lt_one hμ hμ1
  exact (hg N).2 u lam hu hlam hlo hhi

end CriticalPoint
