module

public import CriticalPoint.Defs
public import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-! Small translations of Euclidean chart germs for the developing cover in §5.4. -/

public section
open Filter Metric Set
open scoped Topology
namespace CriticalPoint

/-- Representatives of chart germs on a ball of radius `r` give a local
translation action when translated germs belong to the same family and the
representatives satisfy unique continuation on connected overlaps. -/
theorem exists_local_translation_of_germs {M : Type*}
    (S : Set (Germ (𝓝 (0 : Plane)) M)) (F : S → Plane → M)
    (hrep : ∀ s, Germ.ofFun (F s) = s.val) {r : ℝ} (hr : 0 < r)
    (hclosed : ∀ s v, ‖v‖ < r → Germ.ofFun (fun x ↦ F s (v + x)) ∈ S)
    (hcont : ∀ (s t : S) (v : Plane) (U : Set Plane), IsOpen U → IsPreconnected U →
      U ⊆ ball 0 r → (∀ x ∈ U, v + x ∈ ball 0 r) →
      (∃ x ∈ U, F t =ᶠ[𝓝 x] fun y ↦ F s (v + y)) →
      EqOn (F t) (fun y ↦ F s (v + y)) U) :
    ∃ A : Plane → S → S,
      (∀ v s, ‖v‖ < r → (A v s).val = Germ.ofFun (fun x ↦ F s (v + x))) ∧
      (∀ s, A 0 s = s) ∧
      (∀ u v s, ‖u‖ < r → ‖v‖ < r → ‖u + v‖ < r → A (u + v) s = A u (A v s)) := by
  classical
  let A (v : Plane) (s : S) : S := if hv : ‖v‖ < r then
    ⟨_, hclosed s v hv⟩ else s
  have hA (v : Plane) (s : S) (hv : ‖v‖ < r) :
      (A v s).val = Germ.ofFun (fun x ↦ F s (v + x)) := by simp [A, hv]
  refine ⟨A, hA, ?_, ?_⟩
  · intro s
    apply Subtype.ext
    simpa only [hA 0 s (by simpa using hr), zero_add] using hrep s
  · intro u v s hu hv huv
    let U := ball (0 : Plane) r ∩ ball (-v) r
    have hU : IsOpen U := isOpen_ball.inter isOpen_ball
    have hball (x : Plane) : x ∈ ball (-v) r ↔ v + x ∈ ball 0 r := by
      simp [mem_ball, dist_eq_norm, add_comm]
    have hzero : (0 : Plane) ∈ U := ⟨mem_ball_self hr, (hball 0).mpr (by simpa using hv)⟩
    have huU : u ∈ U :=
      ⟨by simpa using hu, (hball u).mpr (by simpa [add_comm] using huv)⟩
    have hinit : F (A v s) =ᶠ[𝓝 0] fun y ↦ F s (v + y) :=
      Germ.coe_eq.mp ((hrep _).trans (hA v s hv))
    have hEq := hcont s (A v s) v U hU
      ((convex_ball (0 : Plane) r).inter (convex_ball (-v) r)).isPreconnected
      inter_subset_left (fun x hx ↦ (hball x).mp hx.2) ⟨0, hzero, hinit⟩
    have hnear : F (A v s) =ᶠ[𝓝 u] fun y ↦ F s (v + y) :=
      Filter.mem_of_superset (hU.mem_nhds huU) (fun _ hy ↦ hEq hy)
    have hucont : Tendsto (fun x : Plane ↦ u + x) (𝓝 0) (𝓝 u) := by
      have hc : Continuous (fun x : Plane ↦ u + x) := continuous_const.add continuous_id
      simpa using hc.tendsto (0 : Plane)
    apply Subtype.ext
    rw [hA (u + v) s huv, hA u (A v s) hu]
    apply Germ.coe_eq.mpr
    filter_upwards [hucont.eventually hnear] with x hx
    simpa [add_comm, add_assoc, add_left_comm] using hx.symm

end CriticalPoint
