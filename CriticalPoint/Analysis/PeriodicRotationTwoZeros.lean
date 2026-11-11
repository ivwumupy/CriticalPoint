module

public import CriticalPoint.Analysis.PeriodicRotation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Angular bounds from two zeros of a component

A closed absolutely continuous unit rotation whose first component is nonzero
at the endpoints and vanishes at at most two points turns at most once in
absolute value. The primitive rotation formula and the intermediate value
theorem force three distinct zeros if its quantized angular integral has
absolute value at least four pi. This is the planar analytic input for bounding
energy-flux residues at isolated critical points with nonzero Hessian trace.
-/

public section

open MeasureTheory Set

namespace CriticalPoint

private theorem rotation_first_component
    {a b q : ℝ → ℝ} {T : ℝ}
    (ha : AbsolutelyContinuousOnInterval a 0 T)
    (hb : AbsolutelyContinuousOnInterval b 0 T)
    (hq : IntervalIntegrable q volume 0 T)
    (hode : ∀ᵐ t, t ∈ uIcc 0 T →
      HasDerivAt a (q t * b t) t ∧ HasDerivAt b (-(q t * a t)) t) :
    ∀ t ∈ uIcc 0 T,
      a t = Real.cos (∫ s in 0..t, q s) * a 0 +
        Real.sin (∫ s in 0..t, q s) * b 0 := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in 0..t, q s
  have hF : AbsolutelyContinuousOnInterval F 0 T :=
    hq.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hFd : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt F (q t) t := by
    filter_upwards [hq.ae_hasDerivAt_integral] with t ht hmem
    exact ht hmem 0 (by simp)
  have hcos : AbsolutelyContinuousOnInterval (fun t ↦ Real.cos (F t)) 0 T := by
    simpa only [Function.comp_def] using
      Real.lipschitzWith_cos.comp_absolutelyContinuousOnInterval hF
  have hsin : AbsolutelyContinuousOnInterval (fun t ↦ Real.sin (F t)) 0 T := by
    simpa only [Function.comp_def] using
      Real.lipschitzWith_sin.comp_absolutelyContinuousOnInterval hF
  let C : ℝ → ℝ := fun t ↦ Real.cos (F t) * a t - Real.sin (F t) * b t
  let S : ℝ → ℝ := fun t ↦ Real.sin (F t) * a t + Real.cos (F t) * b t
  have hC : AbsolutelyContinuousOnInterval C 0 T :=
    (hcos.fun_mul ha).fun_sub (hsin.fun_mul hb)
  have hS : AbsolutelyContinuousOnInterval S 0 T :=
    (hsin.fun_mul ha).fun_add (hcos.fun_mul hb)
  have hCd : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt C 0 t := by
    filter_upwards [hFd, hode] with t hFt ht hmem
    have hd := ((hFt hmem).cos.mul (ht hmem).1).sub
      ((hFt hmem).sin.mul (ht hmem).2)
    convert hd using 1
    ring
  have hSd : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt S 0 t := by
    filter_upwards [hFd, hode] with t hFt ht hmem
    have hd := ((hFt hmem).sin.mul (ht hmem).1).add
      ((hFt hmem).cos.mul (ht hmem).2)
    convert hd using 1
    ring
  obtain ⟨c, hc⟩ := hC.const_of_ae_hasDerivAt_zero hCd
  obtain ⟨s, hs⟩ := hS.const_of_ae_hasDerivAt_zero hSd
  intro t ht
  have hCt : C t = a 0 := by
    have h := (hc t ht).trans (hc 0 (by simp)).symm
    simpa [C, F] using h
  have hSt : S t = b 0 := by
    have h := (hs t ht).trans (hs 0 (by simp)).symm
    simpa [S, F] using h
  change a t = Real.cos (F t) * a 0 + Real.sin (F t) * b 0
  calc
    a t = (Real.cos (F t) ^ 2 + Real.sin (F t) ^ 2) * a t := by
      rw [Real.cos_sq_add_sin_sq, one_mul]
    _ = Real.cos (F t) * C t + Real.sin (F t) * S t := by dsimp [C, S]; ring
    _ = _ := by rw [hCt, hSt]

private theorem phase_not_large_of_two_zeros
    {a F : ℝ → ℝ} {T A B : ℝ}
    (hT : 0 ≤ T) (hF : ContinuousOn F (Icc 0 T)) (hF0 : F 0 = 0)
    (hA : A ≠ 0)
    (ha : ∀ t ∈ Icc 0 T, a t = Real.cos (F t) * A + Real.sin (F t) * B)
    (hzero : ∃ s t : ℝ, ∀ z ∈ Icc 0 T, a z = 0 → z = s ∨ z = t) :
    F T < 4 * Real.pi := by
  by_contra hlarge
  have hlarge : 4 * Real.pi ≤ F T := le_of_not_gt hlarge
  let g : ℝ → ℝ := fun t ↦ Real.cos t * A + Real.sin t * B
  have hgc : Continuous g := (Real.continuous_cos.mul_const A).add
    (Real.continuous_sin.mul_const B)
  have hg0 : g 0 = A := by simp [g]
  have hgp : g Real.pi = -A := by simp [g]
  have hz : ∃ s ∈ Ioo 0 Real.pi, g s = 0 := by
    rcases lt_or_gt_of_ne hA with hn | hp
    · exact intermediate_value_Ioo Real.pi_pos.le hgc.continuousOn
        (by rw [hg0, hgp]; constructor <;> linarith)
    · exact intermediate_value_Ioo' Real.pi_pos.le hgc.continuousOn
        (by rw [hg0, hgp]; constructor <;> linarith)
  obtain ⟨s, hs, hgs⟩ := hz
  have hs0 : 0 < s := hs.1
  have hsp : s < Real.pi := hs.2
  have hgshift (x : ℝ) : g (x + Real.pi) = -g x := by
    simp only [g, Real.cos_add_pi, Real.sin_add_pi]
    ring
  have hgs1 : g (s + Real.pi) = 0 := by rw [hgshift, hgs, neg_zero]
  have hgs2 : g (s + 2 * Real.pi) = 0 := by
    rw [show s + 2 * Real.pi = (s + Real.pi) + Real.pi by ring, hgshift, hgs1, neg_zero]
  have hreach (x : ℝ) (hx : x ∈ Icc 0 (4 * Real.pi)) :
      ∃ t ∈ Icc 0 T, F t = x := by
    apply intermediate_value_Icc hT hF
    rw [hF0]
    exact ⟨hx.1, hx.2.trans hlarge⟩
  obtain ⟨t0, ht0, he0⟩ := hreach s ⟨hs.1.le, by linarith [Real.pi_pos]⟩
  obtain ⟨t1, ht1, he1⟩ := hreach (s + Real.pi)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨t2, ht2, he2⟩ := hreach (s + 2 * Real.pi)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hz0 : a t0 = 0 := by rw [ha t0 ht0, he0]; exact hgs
  have hz1 : a t1 = 0 := by rw [ha t1 ht1, he1]; exact hgs1
  have hz2 : a t2 = 0 := by rw [ha t2 ht2, he2]; exact hgs2
  have h01 : t0 ≠ t1 := by intro he; rw [he, he1] at he0; linarith [Real.pi_pos]
  have h02 : t0 ≠ t2 := by intro he; rw [he, he2] at he0; linarith [Real.pi_pos]
  have h12 : t1 ≠ t2 := by intro he; rw [he, he2] at he1; linarith [Real.pi_pos]
  obtain ⟨r0, r1, hr⟩ := hzero
  rcases hr t0 ht0 hz0 with h0 | h0 <;>
    rcases hr t1 ht1 hz1 with h1 | h1 <;>
      rcases hr t2 ht2 hz2 with h2 | h2
  all_goals simp_all

private theorem periodic_rotation_integral_le_of_two_zeros
    {a b q : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha : AbsolutelyContinuousOnInterval a 0 T)
    (hb : AbsolutelyContinuousOnInterval b 0 T)
    (hq : IntervalIntegrable q volume 0 T)
    (haT : a T = a 0) (hbT : b T = b 0)
    (hunit : a 0 ^ 2 + b 0 ^ 2 = 1) (ha0 : a 0 ≠ 0)
    (hode : ∀ᵐ t, t ∈ uIcc 0 T →
      HasDerivAt a (q t * b t) t ∧ HasDerivAt b (-(q t * a t)) t)
    (hzero : ∃ s t : ℝ, ∀ z ∈ Icc 0 T, a z = 0 → z = s ∨ z = t) :
    (∫ t in 0..T, q t) ≤ 2 * Real.pi := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in 0..t, q s
  have hF : AbsolutelyContinuousOnInterval F 0 T :=
    hq.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hrep := rotation_first_component ha hb hq hode
  have hsmall : F T < 4 * Real.pi := by
    apply phase_not_large_of_two_zeros hT
      (by simpa only [uIcc_of_le hT] using hF.continuousOn) (by simp) ha0
      (fun t ht ↦ hrep t (by simpa only [uIcc_of_le hT] using ht)) hzero
  obtain ⟨k, hk⟩ := periodic_rotation_integral_quantized ha hb hq haT hbT hunit hode
  by_contra hn
  have hk1 : (1 : ℝ) < (k : ℝ) := by
    have h := lt_of_not_ge hn
    rw [hk] at h
    nlinarith [Real.pi_pos]
  have hk2 : (2 : ℤ) ≤ k := by
    have : (1 : ℤ) < k := by exact_mod_cast hk1
    omega
  have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  change (∫ t in 0..T, q t) < 4 * Real.pi at hsmall
  rw [hk] at hsmall
  nlinarith [Real.pi_pos]

/-- A closed unit rotation with at most two zeros of its first component and
nonzero initial first component has total angular velocity at most one turn. -/
theorem periodic_rotation_integral_abs_le_of_two_zeros
    {a b q : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha : AbsolutelyContinuousOnInterval a 0 T)
    (hb : AbsolutelyContinuousOnInterval b 0 T)
    (hq : IntervalIntegrable q volume 0 T)
    (haT : a T = a 0) (hbT : b T = b 0)
    (hunit : a 0 ^ 2 + b 0 ^ 2 = 1) (ha0 : a 0 ≠ 0)
    (hode : ∀ᵐ t, t ∈ uIcc 0 T →
      HasDerivAt a (q t * b t) t ∧ HasDerivAt b (-(q t * a t)) t)
    (hzero : ∃ s t : ℝ, ∀ z ∈ Icc 0 T, a z = 0 → z = s ∨ z = t) :
    |∫ t in 0..T, q t| ≤ 2 * Real.pi := by
  have hupper := periodic_rotation_integral_le_of_two_zeros
    hT ha hb hq haT hbT hunit ha0 hode hzero
  have hunit' : a 0 ^ 2 + (-b 0) ^ 2 = 1 := by nlinarith [hunit]
  have hode' : ∀ᵐ t, t ∈ uIcc 0 T →
      HasDerivAt a ((-q t) * (-b t)) t ∧
        HasDerivAt (fun s ↦ -b s) (-((-q t) * a t)) t := by
    filter_upwards [hode] with t ht hmem
    constructor
    · simpa only [neg_mul_neg] using (ht hmem).1
    · convert (ht hmem).2.neg using 1
      ring
  have hlower := periodic_rotation_integral_le_of_two_zeros
    hT ha hb.neg hq.neg haT (congrArg Neg.neg hbT) hunit' ha0 hode' hzero
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hlower
  exact abs_le.mpr ⟨by linarith, hupper⟩

end CriticalPoint
