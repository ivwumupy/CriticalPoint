module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral

/-!
# A sharp L1 translation estimate for actual C1 functions

For a real C1 function on the Euclidean plane with itself and its actual
Fréchet derivative in L1, the L1 translation difference is at most the
translation length times the L1 operator norm of that derivative. There is
no compact-support assumption and no supplied segment formula or bound.

The genuine one-dimensional FTC on each unit segment expresses the difference
as an integral of the actual derivative applied to the translation vector.
The operator-norm inequality bounds that integral. The derivative norm is
jointly continuous in the segment parameter and the basepoint. Its translates
have the same finite L1 integral, giving genuine product integrability on the
unit interval times the plane. Fubini and Haar invariance then give the exact
constant one in the global estimate.

This is the smooth quantitative translation prerequisite for uniform Sobolev
mollification and the compact embedding used in Gu–Yau, Proposition4.1. The
weak-Sobolev transfer and full Rellich theorem remain separate results.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace CriticalPoint

private theorem smoothTranslation_segment_bound {w : ℂ → ℝ}
    (hw : ContDiff ℝ 1 w) (x h : ℂ) :
    ‖w (x + h) - w x‖ ≤
      ‖h‖ * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • h)‖ := by
  have hd := hw.continuous_fderiv (by simp)
  have hp : Continuous (fun t : ℝ ↦ x + t • h) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hi : Continuous (fun t : ℝ ↦ fderiv ℝ w (x + t • h) h) :=
    (hd.comp hp).clm_apply continuous_const
  have hpath (t : ℝ) : HasDerivAt (fun s : ℝ ↦ w (x + s • h))
      (fderiv ℝ w (x + t • h) h) t := by
    simpa only [one_smul, zero_add, Function.comp_def, Pi.add_apply, id_eq] using
      (hw.differentiable (by simp) (x + t • h)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const h))
  have hFTC : (∫ t in (0 : ℝ)..1, fderiv ℝ w (x + t • h) h) =
      w (x + h) - w x := by
    simpa only [one_smul, zero_smul, add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hpath t) (hi.intervalIntegrable 0 1)
  calc
    ‖w (x + h) - w x‖ =
        ‖∫ t in Ioc (0 : ℝ) 1, fderiv ℝ w (x + t • h) h‖ := by
      rw [← intervalIntegral.integral_of_le zero_le_one, hFTC]
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • h) h‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖h‖ * ‖fderiv ℝ w (x + t • h)‖ := by
      apply integral_mono (hi.norm.intervalIntegrable 0 1).1
        (((hd.comp hp).norm.const_mul ‖h‖).intervalIntegrable 0 1).1
      intro t
      simpa only [mul_comm, Function.comp_apply] using (fderiv ℝ w (x + t • h)).le_opNorm h
    _ = ‖h‖ * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • h)‖ :=
      integral_const_mul _ _

private theorem smoothTranslation_product_integrable {w : ℂ → ℝ}
    (hw : ContDiff ℝ 1 w) (hdw : Integrable (fderiv ℝ w) volume) (h : ℂ) :
    Integrable (fun p : ℝ × ℂ ↦ ‖fderiv ℝ w (p.2 + p.1 • h)‖)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
  have hc : Continuous (fun p : ℝ × ℂ ↦ ‖fderiv ℝ w (p.2 + p.1 • h)‖) :=
    (hw.continuous_fderiv (by simp)).norm.comp
      (continuous_snd.add (continuous_fst.smul continuous_const))
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun t ↦ hdw.norm.comp_add_right (t • h)
  · have hshift (t : ℝ) : (∫ x : ℂ, ‖fderiv ℝ w (x + t • h)‖) =
        ∫ x : ℂ, ‖fderiv ℝ w x‖ :=
      integral_add_right_eq_self (fun x : ℂ ↦ ‖fderiv ℝ w x‖) (t • h)
    simpa only [norm_norm, hshift, IntegrableOn] using
      ((continuous_const : Continuous (fun _ : ℝ ↦ ∫ x : ℂ, ‖fderiv ℝ w x‖)).intervalIntegrable
        (μ := volume) 0 1).1

/-- The sharp planar L1 translation estimate for a genuine C1 function whose
value and Fréchet derivative are integrable, without any support assumption. -/
theorem integral_norm_translate_sub_le {w : ℂ → ℝ}
    (hw : ContDiff ℝ 1 w) (hwL1 : Integrable w volume)
    (hdwL1 : Integrable (fderiv ℝ w) volume) (h : ℂ) :
    (∫ x : ℂ, ‖w (x + h) - w x‖) ≤ ‖h‖ * ∫ x : ℂ, ‖fderiv ℝ w x‖ := by
  have hi := smoothTranslation_product_integrable hw hdwL1 h
  calc
    (∫ x : ℂ, ‖w (x + h) - w x‖) ≤
        ∫ x : ℂ, ‖h‖ * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • h)‖ := by
      apply integral_mono ((hwL1.comp_add_right h).sub hwL1).norm
        (hi.integral_prod_right.const_mul ‖h‖)
      exact fun x ↦ smoothTranslation_segment_bound hw x h
    _ = ‖h‖ * ∫ x : ℂ, ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • h)‖ :=
      integral_const_mul _ _
    _ = ‖h‖ * ∫ t in Ioc (0 : ℝ) 1, ∫ x : ℂ, ‖fderiv ℝ w (x + t • h)‖ := by
      rw [← integral_integral_swap hi]
    _ = ‖h‖ * ∫ x : ℂ, ‖fderiv ℝ w x‖ := by
      have hshift (t : ℝ) : (∫ x : ℂ, ‖fderiv ℝ w (x + t • h)‖) =
          ∫ x : ℂ, ‖fderiv ℝ w x‖ :=
        integral_add_right_eq_self (fun x : ℂ ↦ ‖fderiv ℝ w x‖) (t • h)
      simp_rw [hshift]
      simp

end CriticalPoint
