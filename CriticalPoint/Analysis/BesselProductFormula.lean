module

public import CriticalPoint.Analysis.BesselGeneratingSeries
public import CriticalPoint.Analysis.BesselQuadrant
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! The product formula for integer-order Bessel functions, Gu–Yau (A.5). -/

public noncomputable section
open Complex MeasureTheory Filter
open scoped Topology
namespace CriticalPoint

private def mode (n : ℤ) (t : ℝ) : ℂ := exp (n * I * t)

private theorem mode_add (m n : ℤ) (t : ℝ) : mode (m+n) t = mode m t * mode n t := by
  simp only [mode, Int.cast_add, add_mul, Complex.exp_add]

private theorem mode_norm (n : ℤ) (t : ℝ) : ‖mode n t‖ = 1 := by
  simp [mode, norm_exp]

private theorem mode_integral (n : ℤ) :
    (∫ t in (0:ℝ)..2*Real.pi, mode n t) = if n = 0 then (2*Real.pi:ℂ) else 0 := by
  split_ifs with hn
  · subst n
    simp [mode, intervalIntegral.integral_const]
  · unfold mode
    rw [integral_exp_mul_complex (by simpa using hn : (n : ℂ)*I ≠ 0)]
    push_cast
    rw [show (n:ℂ)*I*(2*Real.pi) = n*(2*Real.pi*I) by ring, exp_int_mul_two_pi_mul_I]
    simp

private def coeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0:ℝ)..2*Real.pi, f t * mode (-k) t

/-- Extract all terms of a given frequency, allowing a countable multiplicity at that frequency. -/
private theorem hasSum_at_frequency {ι : Type*} [Countable ι] (a : ι → ℂ) (n : ι → ℤ)
    {f : ℝ → ℂ} (ha : Summable (fun i ↦ ‖a i‖))
    (hf : ∀ t, HasSum (fun i ↦ a i * mode (n i) t) (f t)) (k : ℤ) :
    HasSum (fun i ↦ if n i = k then a i else 0) (coeff f k) := by
  classical
  let F (i : ι) (t : ℝ) := a i * mode (n i - k) t
  have hlt (t : ℝ) : HasSum (fun i ↦ F i t) (f t * mode (-k) t) := by
    simpa only [F, sub_eq_add_neg, mode_add, mul_assoc] using (hf t).mul_right (mode (-k) t)
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0:ℝ)) (b := 2*Real.pi) (F := F)
    (fun i _ ↦ ‖a i‖) (fun i ↦ (show Continuous (F i) by unfold F mode; fun_prop).aestronglyMeasurable)
    (fun i ↦ Eventually.of_forall fun t _ ↦ by simp [F, mode_norm])
    (Eventually.of_forall fun _ _ ↦ ha) intervalIntegrable_const (Eventually.of_forall fun t _ ↦ hlt t)
  apply (h.mul_left ((2 * Real.pi : ℂ)⁻¹)).congr_fun
  intro i
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, mode_integral]
  by_cases h : n i = k
  · simp only [h, sub_self, ite_true]
    field_simp [Real.pi_ne_zero]
  · simp [h, sub_ne_zero.mpr h]

private theorem bessel_norm_summable (r : ℝ) : Summable (fun m : ℤ ↦ ‖besselJ m r‖) := by
  simpa using (hasSum_besselJ_generating r 1 one_ne_zero).summable.norm

private theorem generating_sine (r t : ℝ) :
    HasSum (fun n : ℤ ↦ besselJ n r * mode n t) (exp ((r * Real.sin t : ℝ) * I)) := by
  have h := hasSum_besselJ_generating (r : ℂ) (exp (t * I)) (exp_ne_zero _)
  have hz (n : ℤ) : exp (t*I) ^ n = mode n t := by
    rw [← exp_int_mul, mode]; congr 1; ring
  have hs : exp ((t : ℂ) * I) - (exp ((t : ℂ) * I))⁻¹ = 2 * ↑(Real.sin t) * I := by
    rw [← exp_neg, ofReal_sin, Complex.sin]
    have hn : (-(t : ℂ) * I) = -((t : ℂ) * I) := by ring
    simp only [hn]
    field_simp
    ring_nf
    simp [sub_eq_add_neg]
  simp only [hz, hs, ofReal_mul] at *
  convert h using 2
  ring

private theorem bessel_coeff (r : ℝ) (k : ℤ) :
    coeff (fun t ↦ exp ((r * Real.sin t : ℝ) * I)) k = besselJ k r := by
  have h := hasSum_at_frequency (fun n : ℤ ↦ besselJ n r) id
    (bessel_norm_summable r) (generating_sine r) k
  simpa using h.tsum_eq.symm

private theorem addition_series (k : ℤ) (r t : ℝ) :
    HasSum (fun p : ℤ × ℤ ↦ if p.1 + p.2 = k then
      (besselJ p.1 r * besselJ p.2 r) * mode (p.1-p.2) t else 0)
      (besselJ k (2*r*Real.cos t : ℝ)) := by
  let a (p : ℤ × ℤ) := besselJ p.1 r * besselJ p.2 r * mode (p.1-p.2) t
  have hab := summable_mul_of_summable_norm (bessel_norm_summable r) (bessel_norm_summable r)
  have ha : Summable (fun p ↦ ‖a p‖) := by
    simpa [a, norm_mul, mode_norm] using hab.norm
  rw [← bessel_coeff]
  apply hasSum_at_frequency a (fun p ↦ p.1+p.2) ha
  intro θ
  have h₁ := generating_sine r (θ+t)
  have h₂ := generating_sine r (θ-t)
  have h₁' := (h₁.mul h₂ (summable_mul_of_summable_norm h₁.summable.norm h₂.summable.norm))
  have hs : ((r * Real.sin (θ+t) : ℝ) : ℂ) * I + ((r * Real.sin (θ-t) : ℝ) : ℂ) * I =
      ((2*r*Real.cos t * Real.sin θ : ℝ) : ℂ) * I := by
    rw [Real.sin_add, Real.sin_sub]; push_cast; ring
  rw [← exp_add, hs] at h₁'
  apply h₁'.congr_fun
  rintro ⟨m,n⟩
  simp only [a, mode, sub_eq_add_neg]
  push_cast
  rw [show besselJ m r * besselJ n r * exp ((m + -n) * I * t) * exp ((m+n)*I*θ) =
    (besselJ m r * besselJ n r) * (exp ((m + -n) * I * t) * exp ((m+n)*I*θ)) by ring,
    show besselJ m r * exp (m * I * (θ + t)) * (besselJ n r * exp (n * I * (θ + -t))) =
    (besselJ m r * besselJ n r) * (exp (m * I * (θ + t)) * exp (n * I * (θ + -t))) by ring,
    ← exp_add, ← exp_add]
  congr 2
  ring

/-- Full-circle form of (A.5): take the angular coefficient of the addition series. -/
theorem besselJ_product_fullCircle (p q : ℤ) (r : ℝ) :
    besselJ p r * besselJ q r = (2*Real.pi : ℂ)⁻¹ *
      ∫ t in (0:ℝ)..2*Real.pi, besselJ (p+q : ℤ) (2*r*Real.cos t : ℝ) *
        exp ((-(p-q) : ℤ)*I*t) := by
  let a (z : ℤ × ℤ) := if z.1+z.2 = p+q then besselJ z.1 r * besselJ z.2 r else 0
  have ha : Summable (fun z ↦ ‖a z‖) := by
    apply (summable_mul_of_summable_norm (bessel_norm_summable r) (bessel_norm_summable r)).norm.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _)
    intro z
    dsimp [a]
    split
    · exact le_rfl
    · exact (norm_nonneg _).trans' (by simp)
  have h := hasSum_at_frequency a (fun z ↦ z.1-z.2) ha (f := fun t ↦
    besselJ (p+q : ℤ) (2*r*Real.cos t : ℝ)) (fun t ↦ by
      apply (addition_series (p+q) r t).congr_fun
      intro z
      dsimp [a]; split <;> simp_all) (p-q)
  change _ = coeff (fun t ↦ besselJ (p+q : ℤ) (2*r*Real.cos t : ℝ)) (p-q)
  rw [← h.tsum_eq, tsum_eq_single (p,q)]
  · simp [a]
  · rintro ⟨m,n⟩ hmn
    dsimp [a]
    split_ifs <;> try rfl
    exact (hmn (Prod.ext (by omega) (by omega))).elim

/-- Neumann's product formula (A.5) on the first quadrant. -/
theorem besselJ_product_formula (p q : ℤ) (r : ℝ) :
    besselJ p r * besselJ q r = (2 / Real.pi : ℂ) * ∫ t in (0 : ℝ)..Real.pi/2,
      besselJ (p+q : ℤ) (2 * r * Real.cos t : ℝ) * (Real.cos ((p-q : ℤ) * t) : ℂ) := by
  rw [besselJ_product_fullCircle]
  push_cast
  have hQ := besselJ_quadrant_integral p q (r : ℂ)
  push_cast at hQ
  simp_rw [show ∀ t : ℝ, -((p:ℂ)-q)*I*t = -((p:ℂ)-q)*t*I by intro t; ring]
  rw [hQ]
  ring

end CriticalPoint
