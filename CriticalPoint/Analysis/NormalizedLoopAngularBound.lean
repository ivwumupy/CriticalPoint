module

public import CriticalPoint.Analysis.PeriodicRotationTwoZeros
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Angular integral of a closed nonvanishing planar loop

For real components `f,g`, the normalized pair `f/R,-g/R`, where
`R = sqrt(f²+g²)`, satisfies the rotation equation with angular coefficient
`(f*g' - g*f')/(f²+g²)`. This equation is proved by differentiating the
actual normalized components. C1 regularity near a compact interval makes
the pair absolutely continuous and the angular coefficient integrable.

If the loop closes, its first component is initially nonzero and has at most
two zeros on one period, the proved rotation bound gives absolute angular
integral at most `2*pi`. No normalized equation is assumed by the public API.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section
namespace CriticalPoint

private theorem hasDerivAt_normalized_left
    {f g : ℝ → ℝ} {t f' g' : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hpos : 0 < f t ^ 2 + g t ^ 2) :
    HasDerivAt (fun s ↦ f s / Real.sqrt (f s ^ 2 + g s ^ 2))
      (((f' * g t - g' * f t) / (f t ^ 2 + g t ^ 2)) *
        (g t / Real.sqrt (f t ^ 2 + g t ^ 2))) t := by
  have hs := (hf.pow 2).add (hg.pow 2)
  have hsq : Real.sqrt (f t ^ 2 + g t ^ 2) ^ 2 = f t ^ 2 + g t ^ 2 :=
    Real.sq_sqrt hpos.le
  have hr : Real.sqrt (f t ^ 2 + g t ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  have hd := hf.div (hs.sqrt hpos.ne') hr
  simp only [Pi.pow_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
  convert hd using 1
  field_simp [hr, hpos.ne']
  rw [hsq]
  ring

/-- A nonvanishing C1 closed planar loop whose first component has at most
two zeros accumulates at most one full turn in absolute angular integral. The
normalized rotation equation follows from differentiating the actual pair. -/
public theorem normalized_loop_angular_integral_abs_le_of_two_zeros
    (f g : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 f t)
    (hg : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 g t)
    (hnonzero : ∀ t ∈ Icc 0 T, 0 < f t ^ 2 + g t ^ 2)
    (hfT : f T = f 0) (hgT : g T = g 0) (hf0 : f 0 ≠ 0)
    (hzero : ∃ s t : ℝ, ∀ z ∈ Icc 0 T, f z = 0 → z = s ∨ z = t) :
    |∫ t in 0..T, (f t * deriv g t - g t * deriv f t) / (f t ^ 2 + g t ^ 2)| ≤
      2 * Real.pi := by
  let R : ℝ → ℝ := fun t ↦ Real.sqrt (f t ^ 2 + g t ^ 2)
  let a : ℝ → ℝ := fun t ↦ f t / R t
  let b : ℝ → ℝ := fun t ↦ -(g t / R t)
  let q : ℝ → ℝ := fun t ↦ (f t * deriv g t - g t * deriv f t) / (f t ^ 2 + g t ^ 2)
  have hR (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiffAt ℝ 1 R t :=
    ((hf t ht).pow 2 |>.add ((hg t ht).pow 2)).sqrt (hnonzero t ht).ne'
  have hRpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < R t := Real.sqrt_pos.mpr (hnonzero t ht)
  have ha : ContDiffOn ℝ 1 a (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    intro t ht
    exact ((hf t ht).div (hR t ht) (hRpos t ht).ne').contDiffWithinAt
  have hb : ContDiffOn ℝ 1 b (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    intro t ht
    exact ((hg t ht).div (hR t ht) (hRpos t ht).ne').neg.contDiffWithinAt
  have hqc : ContinuousOn q (Icc 0 T) := by
    intro t ht
    have hdf : ContinuousAt (deriv f) t := ((hf t ht).derivWithin (m := 0) (by simp)).continuousAt
    have hdg : ContinuousAt (deriv g) t := ((hg t ht).derivWithin (m := 0) (by simp)).continuousAt
    exact (((hf t ht).continuousAt.mul hdg).sub ((hg t ht).continuousAt.mul hdf)).div
      (((hf t ht).continuousAt.pow 2).add ((hg t ht).continuousAt.pow 2))
      (hnonzero t ht).ne' |>.continuousWithinAt
  have hq : IntervalIntegrable q volume 0 T := hqc.intervalIntegrable_of_Icc hT
  have hunit : a 0 ^ 2 + b 0 ^ 2 = 1 := by
    have hp := hnonzero 0 (left_mem_Icc.mpr hT)
    have hr := hRpos 0 (left_mem_Icc.mpr hT)
    dsimp only [a, b, R]
    rw [neg_sq, div_pow, div_pow, ← add_div, Real.sq_sqrt hp.le, div_self hp.ne']
  have ha0 : a 0 ≠ 0 := div_ne_zero hf0 (hRpos 0 (left_mem_Icc.mpr hT)).ne'
  have hode : ∀ᵐ t, t ∈ uIcc 0 T →
      HasDerivAt a (q t * b t) t ∧ HasDerivAt b (-(q t * a t)) t := by
    apply Eventually.of_forall
    intro t ht
    rw [uIcc_of_le hT] at ht
    have hfd := ((hf t ht).differentiableAt (by simp)).hasDerivAt
    have hgd := ((hg t ht).differentiableAt (by simp)).hasDerivAt
    have hda := hasDerivAt_normalized_left hfd hgd (hnonzero t ht)
    have hdb := (hasDerivAt_normalized_left hgd hfd
      (by simpa only [add_comm] using hnonzero t ht)).neg
    constructor
    · convert hda using 1
      dsimp only [a, b, q, R]
      ring
    · convert hdb using 1
      · funext s
        simp only [b, R, add_comm, Pi.neg_apply]
      · dsimp only [q, a, R]
        simp only [add_comm (g t ^ 2) (f t ^ 2)]
        ring
  have hz : ∃ s t : ℝ, ∀ z ∈ Icc 0 T, a z = 0 → z = s ∨ z = t := by
    obtain ⟨s, t, hst⟩ := hzero
    refine ⟨s, t, fun z hz hza ↦ hst z hz ?_⟩
    exact (div_eq_zero_iff.mp hza).resolve_right (hRpos z hz).ne'
  apply periodic_rotation_integral_abs_le_of_two_zeros hT
    ha.absolutelyContinuousOnInterval hb.absolutelyContinuousOnInterval hq
    (by dsimp [a, R]; rw [hfT, hgT])
    (by dsimp [b, R]; rw [hfT, hgT]) hunit ha0 hode hz

end CriticalPoint
