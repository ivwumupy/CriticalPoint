module

public import CriticalPoint.Geometry.MetricChartUniformBounds
import Mathlib.Tactic.Linarith

/-!
# Uniform comparison of two smooth tangent metrics

On the original compact Hausdorff smooth surface, any two smooth Riemannian
metrics have one positive constant bounding the first quadratic form by the
second on every tangent fiber. Interchanging the metrics gives the reverse
comparison. The result requires no measure or nonemptiness assumption and no
relation between the metrics beyond smoothness and positive definiteness.

For each point, choose a compact coordinate ball inside its actual chart
target. Apply `exists_metricChart_uniformBounds` to both metrics on that ball:
the first metric's upper bound divided by the second metric's positive lower
bound controls the two forms in the canonical inverse tangent trivialization.
The genuine inverse identity transfers this estimate to every tangent vector.
A finite neighborhood subcover then gives a uniform constant; one plus the sum
of its positive local constants also handles the empty surface.

Source: the compact smooth Riemannian setting in Gu–Yau,
`critical-points.pdf`, pp. 1–2. This supporting comparison provides the tangent
energy bounds for identifying the actual metric H1 completions in the
Uhlenbeck genericity route. It uses the existing manifold, tangent spaces,
metrics, and coordinate forms from the C-infinity metric topology.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open Bundle Set Metric
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private lemma eventually_smoothMetric_quadratic_le (g h : SmoothMetric M) (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, ∀ v : TangentSpace model x,
      g.inner x v v ≤ C * h.inner x v v := by
  obtain ⟨r, hr, htarget⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := model) p).mem_nhds (mem_extChartAt_target p))
  let K := closedBall (extChartAt model p p) r
  obtain ⟨cg, Cg, hcg, hcgCg, hg⟩ :=
    exists_metricChart_uniformBounds g p K (isCompact_closedBall _ _) htarget
  obtain ⟨ch, Ch, hch, _hchCh, hh⟩ :=
    exists_metricChart_uniformBounds h p K (isCompact_closedBall _ _) htarget
  have hC : 0 < Cg / ch := div_pos (hcg.trans_le hcgCg) hch
  have hlocal (z : Plane) (hz : z ∈ K)
      (v : TangentSpace model ((extChartAt model p).symm z)) :
      g.inner ((extChartAt model p).symm z) v v ≤
        (Cg / ch) * h.inner ((extChartAt model p).symm z) v v := by
    let x := (extChartAt model p).symm z
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    have hx : x ∈ τ.baseSet := by
      simpa only [x, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt model p).map_target (htarget hz)
    let w : Plane := τ.continuousLinearMapAt ℝ x v
    have hw : τ.symmL ℝ x w = v := τ.symmL_continuousLinearMapAt hx v
    have hgupper := ((hg z hz).2.2 w).2
    have hhlower := ((hh z hz).2.2 w).1
    change g.inner x (τ.symmL ℝ x w) (τ.symmL ℝ x w) ≤ Cg * ‖w‖ ^ 2 at hgupper
    change ch * ‖w‖ ^ 2 ≤ h.inner x (τ.symmL ℝ x w) (τ.symmL ℝ x w) at hhlower
    rw [hw] at hgupper hhlower
    calc
      g.inner x v v ≤ Cg * ‖w‖ ^ 2 := hgupper
      _ = (Cg / ch) * (ch * ‖w‖ ^ 2) := by rw [← mul_assoc, div_mul_cancel₀ _ hch.ne']
      _ ≤ (Cg / ch) * h.inner x v v := mul_le_mul_of_nonneg_left hhlower hC.le
  refine ⟨Cg / ch, hC, ?_⟩
  have hK : ∀ᶠ x in 𝓝 p, extChartAt model p x ∈ K :=
    (continuousAt_extChartAt (I := model) p) (closedBall_mem_nhds _ hr)
  filter_upwards [(isOpen_extChartAt_source (I := model) p).mem_nhds
    (mem_extChartAt_source p), hK] with x hx hxK
  have hbound := hlocal (extChartAt model p x) hxK
  rwa [(extChartAt model p).left_inv hx] at hbound

/-- Two actual smooth metrics on a compact Hausdorff surface have one positive
uniform comparison constant for their quadratic forms on every tangent fiber. -/
theorem exists_smoothMetric_quadratic_le [CompactSpace M] [T2Space M]
    (g h : SmoothMetric M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : M) (v : TangentSpace model x),
      g.inner x v v ≤ C * h.inner x v v := by
  classical
  choose B hB hlocal using eventually_smoothMetric_quadratic_le g h
  let U : M → Set M := fun p ↦ {x | ∀ v : TangentSpace model x,
    g.inner x v v ≤ B p * h.inner x v v}
  obtain ⟨S, hS⟩ := CompactSpace.elim_nhds_subcover U hlocal
  have hsum : 0 ≤ ∑ p ∈ S, B p := Finset.sum_nonneg (fun p _ ↦ (hB p).le)
  refine ⟨1 + ∑ p ∈ S, B p, by linarith, ?_⟩
  intro x v
  have hx : x ∈ ⋃ p ∈ S, U p := by rw [hS]; trivial
  rcases mem_iUnion.mp hx with ⟨p, hp⟩
  rcases mem_iUnion.mp hp with ⟨hpS, hxU⟩
  have hBp : B p ≤ 1 + ∑ p ∈ S, B p :=
    (Finset.single_le_sum (fun q _ ↦ (hB q).le) hpS).trans (by linarith)
  have hnonneg : 0 ≤ h.inner x v v := by
    by_cases hv : v = 0
    · simp only [hv, map_zero, le_refl]
    · exact (h.pos x v hv).le
  exact (hxU v).trans (mul_le_mul_of_nonneg_right hBp hnonneg)

end CriticalPoint
