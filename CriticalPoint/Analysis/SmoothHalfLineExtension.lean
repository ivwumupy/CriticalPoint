module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith

open Filter Metric Set
open scoped Topology ContDiff

noncomputable section
namespace CriticalPoint

/-- A smooth scalar on an open half-line has a globally smooth extension
agreeing on a neighborhood of every point of a compact interior interval. -/
public theorem exists_contDiff_extension_of_Ioi
    (F : ℝ → ℝ) (a A B : ℝ) (ha : a < A) (hAB : A ≤ B)
    (hF : ContDiffOn ℝ ∞ F (Ioi a)) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧
      ∀ x ∈ Icc A B, G =ᶠ[𝓝 x] F := by
  let c : ℝ := (A + B) / 2
  let η : ContDiffBump c :=
    ⟨(B - A) / 2 + (A - a) / 4, (B - A) / 2 + (A - a) / 2,
      by linarith, by linarith⟩
  let G : ℝ → ℝ := fun x ↦ η x * F x
  have hηtarget : tsupport (η : ℝ → ℝ) ⊆ Ioi a := by
    intro x hx
    rw [η.tsupport_eq, mem_closedBall, Real.dist_eq] at hx
    have hxl := (abs_le.mp hx).1
    dsimp only [η, c] at hxl
    change a < x
    linarith
  refine ⟨G, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport (η : ℝ → ℝ)
    · exact η.contDiff.contDiffAt.mul (hF.contDiffAt (isOpen_Ioi.mem_nhds (hηtarget hx)))
    · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)) x).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp only [G, hy, Pi.zero_apply, zero_mul]
  · intro x hx
    have hball : x ∈ ball c η.rIn := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      dsimp only [η, c]
      constructor <;> linarith [hx.1, hx.2]
    filter_upwards [η.eventuallyEq_one_of_mem_ball hball] with y hy
    simp only [G, hy, Pi.one_apply, one_mul]

end CriticalPoint
