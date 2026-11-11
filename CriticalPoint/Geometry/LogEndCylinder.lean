module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Tactic

/-! Uniform flat charts for the metric of a cylindrical puncture in §5.4. -/

public section
open Complex Metric Set
namespace CriticalPoint

/-- The logarithm centered at `a` straightens the cylindrical metric
`C² |dz|² / |z|²` on a chart of fixed Euclidean coordinate radius. -/
theorem exists_cylinder_end_chart {C δ : ℝ} (hC : 0 < C) {a : ℂ} (ha : a ≠ 0)
    (hsmall : ‖a‖ * Real.exp (1 / 2) ≤ δ) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, a ∈ e.source ∧ e a = 0 ∧
      e.target = ball 0 (C / 2) ∧ e.source ⊆ ball 0 δ \ {0} ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      ∀ z ∈ e.source, HasDerivAt e ((C : ℂ) / z) z := by
  have hC₀ : (C : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC.ne'
  let scale := Homeomorph.mulLeft₀ (C : ℂ) hC₀
  let center := Homeomorph.mulLeft₀ a ha
  let E := (scale.symm.toOpenPartialHomeomorph.trans expOpenPartialHomeomorph).trans
    center.toOpenPartialHomeomorph
  let B := ball (0 : ℂ) (C / 2)
  let d := E.restrOpen B isOpen_ball
  let e := d.symm
  have he (z : ℂ) : e z = (C : ℂ) * log (a⁻¹ * z) := rfl
  have hd (y : ℂ) : d y = a * exp ((C : ℂ)⁻¹ * y) := rfl
  have hnorm (y : ℂ) (hy : y ∈ B) : ‖(C : ℂ)⁻¹ * y‖ < 1 / 2 := by
    have hy' : ‖y‖ < C / 2 := by simpa [B] using hy
    rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hC, ← div_eq_inv_mul]
    exact (div_lt_iff₀ hC).mpr (by linarith)
  have hB : B ⊆ E.source := by
    intro y hy
    refine ⟨⟨Set.mem_univ _, ?_⟩, Set.mem_univ _⟩
    change -Real.pi < ((C : ℂ)⁻¹ * y).im ∧ ((C : ℂ)⁻¹ * y).im < Real.pi
    have him := abs_le.mp (abs_im_le_norm ((C : ℂ)⁻¹ * y))
    constructor <;> linarith [hnorm y hy, Real.pi_gt_three]
  have htarget : e.target = B := inter_eq_right.mpr hB
  have hzero : 0 ∈ e.target := htarget ▸ mem_ball_self (half_pos hC)
  have ha0 : d 0 = a := by simp [hd]
  have hasrc : a ∈ e.source := ha0 ▸ d.map_source hzero
  have hslit (z : ℂ) (hz : z ∈ e.source) : a⁻¹ * z ∈ slitPlane := by
    exact hz.1.2.1
  have hder (z : ℂ) (hz : z ∈ e.source) : HasDerivAt e ((C : ℂ) / z) z := by
    have h := ((hasDerivAt_log (hslit z hz)).comp z
      ((hasDerivAt_id z).const_mul a⁻¹)).const_mul (C : ℂ)
    convert h using 1
    · exact funext he
    · have hz' : z ≠ 0 := by
        intro h
        exact slitPlane_ne_zero (hslit z hz) (by simp [h])
      field_simp
  refine ⟨e, hasrc, by simp [he, ha], htarget, ?_, ?_, ?_, hder⟩
  · intro z hz
    have hy : e z ∈ B := htarget ▸ e.map_source hz
    have heq : d (e z) = z := e.left_inv hz
    have hexp : (exp ((C : ℂ)⁻¹ * e z)) ≠ 0 := exp_ne_zero _
    rw [← heq, hd]
    refine ⟨?_, mul_ne_zero ha hexp⟩
    rw [mem_ball_zero_iff, norm_mul, norm_exp]
    apply lt_of_lt_of_le _ hsmall
    exact mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr ((re_le_norm _).trans_lt (hnorm _ hy))) (norm_pos_iff.mpr ha)
  · apply DifferentiableOn.analyticOnNhd _ e.open_source
    exact fun z hz ↦ (hder z hz).differentiableAt.differentiableWithinAt
  · apply DifferentiableOn.analyticOnNhd _ e.open_target
    change DifferentiableOn ℂ (fun y ↦ a * exp ((C : ℂ)⁻¹ * y)) _
    fun_prop

end CriticalPoint
