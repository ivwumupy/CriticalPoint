module

public import CriticalPoint.RevisedStatements
public import CriticalPoint.Geometry.MetricTopology
import CriticalPoint.Asymptotics.Threshold

/-! Fixed-metric sequence and threshold formulations of critical-count growth. -/

public section
open Bundle Filter Set
open scoped Manifold ContDiff
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

theorem criticalCountsDiverge_iff_no_finite_sequence (g : SmoothMetric M) :
    CriticalCountsDiverge g ↔ ¬ HasFiniteCriticalSequence g := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  constructor
  · rintro h ⟨N, u, lam, hl, hu⟩
    obtain ⟨j, hj⟩ := (h u lam hl (fun j ↦ (hu j).1) N).exists
    exact hj.not_ge (hu j).2
  · intro h u lam hl hu N
    by_contra hf
    have hbad : ∃ᶠ j in atTop, (criticalSet (u j)).encard ≤ N := by
      simpa only [Filter.Frequently, not_le] using hf
    obtain ⟨φ, hφ, hb⟩ := subseq_forall_of_frequently (x := id)
      (p := fun j ↦ (criticalSet (u j)).encard ≤ N) tendsto_id hbad
    exact h ⟨N, u ∘ φ, lam ∘ φ, hl.comp hφ, fun j ↦ ⟨hu _, hb j⟩⟩

theorem metricHasGrowth_iff_criticalCountsDiverge (g : SmoothMetric M) :
    MetricHasGrowth g ↔ CriticalCountsDiverge g := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  constructor
  · intro h u lam hl hu N
    obtain ⟨L, hL⟩ := h (N + 1) (Nat.le_add_left 1 N)
    filter_upwards [hl.eventually (eventually_ge_atTop L)] with j hj
    exact lt_trans (by exact_mod_cast Nat.lt_succ_self N) (hL _ _ (hu j) hj)
  · intro h N _
    let E := {a : (M → ℝ) × ℝ // IsEigenfunction a.1 a.2}
    have hs := (threshold_iff_no_bad_sequence (fun a : E ↦ a.val.2)
      (fun a ↦ (N : ℕ∞) < (criticalSet a.val.1).encard)).2
    obtain ⟨L, hL⟩ := hs (by
      rintro ⟨a, hl, ha⟩
      obtain ⟨j, hj⟩ := (h _ _ hl (fun j ↦ (a j).property) N).exists
      exact ha j hj)
    exact ⟨L, fun u lam hu hl ↦ hL ⟨(u, lam), hu⟩ hl⟩

/-- Assembly of Theorem 1.3 using the surface classification from §5.5,
spherical growth, and the lattice presentation of Proposition 5.6. -/
theorem torus_classification_of_global_rigidity_and_sphere_growth
    (g : SmoothMetric M)
    (rigidity : HasFiniteCriticalSequence g →
      letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      HasGlobalKillingField (M := M))
    (classify :
      letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      HasGlobalKillingField (M := M) → IsSphereSurface M ∨ IsTorusSurface M)
    (sphere : IsSphereSurface M → CriticalCountsDiverge g)
    (torus : HasFiniteCriticalSequence g → IsTorusSurface M → HasTorusMetricPresentation g)
    (hs : HasFiniteCriticalSequence g) : IsTorusSurface M ∧ HasTorusMetricPresentation g := by
  obtain h | h := classify (rigidity hs)
  · exact ((criticalCountsDiverge_iff_no_finite_sequence g).1 (sphere h) hs).elim
  · exact ⟨h, torus hs h⟩

end CriticalPoint
