module

public import CriticalPoint.Analysis.SmoothHelmholtzExpansion
public import CriticalPoint.Analysis.FiniteHankelEnergy
import all CriticalPoint.Analysis.FiniteHankelEnergy
import all CriticalPoint.Analysis.SmoothHelmholtzExpansion
import Mathlib.Tactic

/-! Symmetric truncations of a real Fourier–Bessel expansion. -/

public noncomputable section
open Complex Filter
open scoped Topology
namespace CriticalPoint

/-- Adjoin the negative frequencies so that the partial sum is real-valued. -/
@[expose] def symmetricBesselSupport (S : Finset ℤ) : Finset ℤ := S ∪ S.image Neg.neg

theorem tendsto_symmetricBesselSupport :
    Tendsto symmetricBesselSupport atTop atTop := by
  apply tendsto_atTop.2
  intro S
  filter_upwards [eventually_ge_atTop S] with T hT
  exact hT.trans Finset.subset_union_left

private theorem symmetricBesselSupport_image_neg (S : Finset ℤ) :
    (symmetricBesselSupport S).image Neg.neg = symmetricBesselSupport S := by
  simp [symmetricBesselSupport, Finset.image_union, Finset.image_image, Finset.union_comm]

private theorem spatialBesselMode_neg (c : ℤ → ℂ)
    (hs : ∀ m, c (-m) = (-1 : ℂ)^m * star (c m)) (m : ℤ) (x : ℂ) :
    spatialBesselMode c (-m) x = star (spatialBesselMode c m x) := by
  let z := exp ((x.arg : ℂ) * I)
  have hz : ‖z‖ = 1 := by simp [z, norm_exp]
  have hb : star (besselJ m ‖x‖) = besselJ m ‖x‖ := by
    rw [besselJ_eq_integral_cos]; exact Complex.conj_ofReal _
  have hp : (-1 : ℂ)^m * (-1 : ℂ)^m = 1 := by rw [← mul_zpow]; simp
  change c (-m) * besselJ (-m : ℤ) ‖x‖ * z^(-m) = star (c m * besselJ m ‖x‖ * z^m)
  have hzp : star (z^m) = (z^m)⁻¹ := (Complex.inv_eq_conj
    (by simp only [norm_zpow, hz, one_zpow])).symm
  rw [hs, Int.cast_neg, besselJ_neg_int, star_mul', star_mul', hb, hzp, zpow_neg]
  linear_combination (norm := ring_nf) star (c m) * besselJ m ‖x‖ * (z^m)⁻¹ * hp

/-- On positive circles the symmetric trigonometric truncation equals the real
part of its smooth spatial partial sum. -/
theorem finitePolarBesselField_eq_real_symmetric_sum (c : ℤ → ℂ)
    (hs : ∀ m, c (-m) = (-1 : ℂ)^m * star (c m)) (S : Finset ℤ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    finitePolarBesselField (symmetricBesselSupport S) c r t =
      (((∑ m ∈ symmetricBesselSupport S, spatialBesselMode c m) (circleMap 0 r t)).re : ℂ) := by
  let p := circleMap (0 : ℂ) r t
  let T := symmetricBesselSupport S
  have hp : ‖p‖ = r := by simp [p, abs_of_pos hr]
  have hphase : exp ((p.arg : ℂ)*I) = exp ((t : ℂ)*I) := by
    apply mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne' : (r : ℂ) ≠ 0)
    conv_lhs => lhs; rw [← hp]
    exact (norm_mul_exp_arg_mul_I p).trans (by simp [p,circleMap])
  have hreal : star (∑ m ∈ T, spatialBesselMode c m p) =
      ∑ m ∈ T, spatialBesselMode c m p := by
    simp only [star_sum, ← spatialBesselMode_neg c hs]
    rw [← Finset.sum_image (f := fun m ↦ spatialBesselMode c m p)
      (g := Neg.neg) (s := T) (by intro a _ b _ he; exact neg_injective he)]
    rw [symmetricBesselSupport_image_neg]
  simp only [Finset.sum_apply]
  change _ = (((∑ m ∈ T, spatialBesselMode c m p)).re : ℂ)
  rw [Complex.conj_eq_iff_re.mp hreal]
  apply Finset.sum_congr rfl
  intro m _
  simp only [spatialBesselMode, hphase, hp, eMode, ← exp_int_mul]
  congr 2
  ring

end CriticalPoint
