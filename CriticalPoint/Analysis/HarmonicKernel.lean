module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# An explicit smooth harmonic reproducing kernel

For every positive radius `R`, construct a real C∞, nonnegative, compactly
supported kernel on `ℂ`, of integral one and with topological support inside
the closed radius-`R` disk. Its actual scalar convolution reproduces every
globally continuous function harmonic on a neighborhood of the corresponding
closed disk about the evaluation point. No weak regularity or existence of
a harmonic representative is assumed or concluded here.

The unnormalized kernel is the explicit inner-product bump base at parameter
`2`, evaluated at `(R / 2)⁻¹ • z`. Its smoothness, support, and nonnegativity
come from that base; its displayed norm formula proves radiality. This does
not use radiality of an arbitrary `ContDiffBump`: the classically chosen base
of that API is only guaranteed to be even. Positivity of the integral follows
from continuity, compact support, nonnegativity, and the value one at zero.

For the reproduction identity, compact-supported product integrability first
justifies restriction to the disk. Genuine polar change of variables and
Fubini on a compact rectangle reduce the integral to angular pairings. The
radial weight factors out; `HarmonicOnNhd.circleAverage_eq` identifies each
angular integral with `2 * π * f x`. The reflection `x - z` in convolution is
handled by a negative circle radius and a shift of the angular interval.
Comparison with the constant function gives the unnormalized mass times
`f x`; division by the positive mass yields the normalized identity.

This is an independent mean-value prerequisite for the local Weyl step in
Gu–Yau, Theorem 5.4 (`critical-points.pdf`, p. 19; extraction lines 1035–1038).
The separate weak-convolution harmonicity and a.e. approximation results are
needed to assemble actual Weyl regularity; they are not hypotheses smuggled
into this classical reproducing-kernel theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Metric Real
open scoped Topology Convolution

namespace CriticalPoint

private noncomputable def radialBump (R : ℝ) (z : ℂ) : ℝ :=
  (ContDiffBumpBase.ofInnerProductSpace ℂ).toFun 2 ((R / 2)⁻¹ • z)

private theorem radialBump_smooth (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radialBump R) := by
  have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ ((2 : ℝ), (R / 2)⁻¹ • z)) :=
    contDiff_const.prodMk (contDiff_id.const_smul ((R / 2)⁻¹))
  apply contDiffOn_univ.mp
  change ContDiffOn ℝ (⊤ : ℕ∞)
    (Function.uncurry (ContDiffBumpBase.ofInnerProductSpace ℂ).toFun ∘
      fun z : ℂ ↦ ((2 : ℝ), (R / 2)⁻¹ • z)) univ
  exact (ContDiffBumpBase.ofInnerProductSpace ℂ).smooth.comp hmap.contDiffOn
    (fun _ _ ↦ ⟨by norm_num, mem_univ _⟩)

private theorem radialBump_nonneg (R : ℝ) (z : ℂ) : 0 ≤ radialBump R z :=
  ((ContDiffBumpBase.ofInnerProductSpace ℂ).mem_Icc _ _).1

private theorem radialBump_zero (R : ℝ) : radialBump R 0 = 1 := by
  simpa only [radialBump, smul_zero] using
    (ContDiffBumpBase.ofInnerProductSpace ℂ).eq_one 2 (by norm_num) 0 (by simp)

private theorem radialBump_support {R : ℝ} (hR : 0 < R) :
    Function.support (radialBump R) = ball (0 : ℂ) R := by
  change Function.support ((ContDiffBumpBase.ofInnerProductSpace ℂ).toFun 2 ∘
    fun z : ℂ ↦ (R / 2)⁻¹ • z) = ball (0 : ℂ) R
  rw [Function.support_comp_eq_preimage,
    (ContDiffBumpBase.ofInnerProductSpace ℂ).support 2 (by norm_num)]
  ext z
  simp only [mem_preimage, mem_ball_iff_norm, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos (half_pos hR), ← div_eq_inv_mul, div_lt_iff₀ (half_pos hR)]
  ring_nf

private theorem radialBump_tsupport {R : ℝ} (hR : 0 < R) :
    tsupport (radialBump R) = closedBall (0 : ℂ) R := by
  rw [tsupport, radialBump_support hR, closure_ball _ hR.ne']

private theorem radialBump_compact {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radialBump R) := by
  rw [HasCompactSupport, radialBump_tsupport hR]
  exact isCompact_closedBall _ _

private theorem radialBump_integral_pos {R : ℝ} (hR : 0 < R) :
    0 < ∫ z, radialBump R z := by
  exact (radialBump_smooth R).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (radialBump_compact hR) (radialBump_nonneg R)
    (x := (0 : ℂ)) (by rw [radialBump_zero]; norm_num)

private theorem radialBump_polar (R : ℝ) (p : ℝ × ℝ) :
    radialBump R (Complex.polarCoord.symm p) = radialBump R (p.1 : ℂ) := by
  change smoothTransition ((2 - ‖(R / 2)⁻¹ • Complex.polarCoord.symm p‖) / (2 - 1)) =
    smoothTransition ((2 - ‖(R / 2)⁻¹ • (p.1 : ℂ)‖) / (2 - 1))
  simp only [norm_smul, Complex.norm_polarCoord_symm, Complex.norm_real, Real.norm_eq_abs]

/-- Polar coordinates for the area integral on a disk centered at the origin. -/
theorem integral_disk_eq_polar (R : ℝ) (f : ℂ → ℝ) :
    (∫ z in ball (0 : ℂ) R, f z) =
      ∫ p in Ioo (0 : ℝ) R ×ˢ Ioo (-π) π,
        p.1 * f (Complex.polarCoord.symm p) := by
  rw [← integral_indicator isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  let S : Set (ℝ × ℝ) := {p | p.1 < R}
  have hS : MeasurableSet S := measurableSet_lt continuous_fst.measurable measurable_const
  calc
    _ = ∫ p in polarCoord.target,
        S.indicator (fun p ↦ p.1 * f (Complex.polarCoord.symm p)) p := by
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      have hp0 : 0 < p.1 := hp.1
      simp only [smul_eq_mul, Set.indicator_apply]
      by_cases hp1 : p.1 < R <;> simp [S, hp1, abs_of_pos hp0]
    _ = ∫ p in polarCoord.target ∩ S, p.1 * f (Complex.polarCoord.symm p) :=
      setIntegral_indicator hS
    _ = _ := by
      have hset : polarCoord.target ∩ S = Ioo (0 : ℝ) R ×ˢ Ioo (-π) π := by
        ext p
        simp only [polarCoord_target, S, mem_inter_iff, mem_prod, mem_Ioi,
          mem_ofPred_eq, mem_Ioo]
        tauto
      rw [hset]

private theorem continuous_polar_inverse :
    Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
  simp only [Complex.polarCoord_symm_apply]
  fun_prop

private theorem sub_polar_eq_circleMap (x : ℂ) (r t : ℝ) :
    x - Complex.polarCoord.symm (r, t) = circleMap x (-r) t := by
  simp only [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I,
    Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private theorem integral_harmonic_angle {R r : ℝ} {f : ℂ → ℝ} {x : ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (closedBall x R))
    (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    (∫ t in Ioo (-π) π, f (x - Complex.polarCoord.symm (r, t))) = (2 * π) * f x := by
  have hsmall : InnerProductSpace.HarmonicOnNhd f (closedBall x |(-r)|) := by
    rw [abs_neg, abs_of_nonneg hr0]
    exact hf.mono (closedBall_subset_closedBall hrR)
  have hav : circleAverage f x (-r) = f x := hsmall.circleAverage_eq
  rw [circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun t ↦ f (circleMap x (-r) t)) (-π),
    show (0 : ℝ) + -π = -π by ring, show 2 * π + -π = π by ring, smul_eq_mul] at hav
  have hangle : (∫ t in (-π)..π, f (circleMap x (-r) t)) = (2 * π) * f x := by
    have heq := congrArg (fun y : ℝ ↦ (2 * π) * y) hav
    simpa only [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero pi_ne_zero), one_mul]
      using heq
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  simpa only [sub_polar_eq_circleMap] using hangle

private theorem radialBump_integral_mul_polar {R : ℝ} (hR : 0 < R)
    (g : ℂ → ℝ) (hg : Continuous g) :
    (∫ z, radialBump R z * g z) =
      ∫ r in Ioo (0 : ℝ) R, r * radialBump R (r : ℂ) *
        (∫ t in Ioo (-π) π, g (Complex.polarCoord.symm (r, t))) := by
  have hprod : Integrable (fun z ↦ radialBump R z * g z) :=
    ((radialBump_smooth R).continuous.mul hg).integrable_of_hasCompactSupport
      (radialBump_compact hR).mul_right
  have hcompl : (∫ z in (ball (0 : ℂ) R)ᶜ, radialBump R z * g z) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    have hz0 : radialBump R z = 0 := by
      apply Function.notMem_support.mp
      rwa [radialBump_support hR]
    simp only [hz0, zero_mul]
  calc
    _ = ∫ z in ball (0 : ℂ) R, radialBump R z * g z := by
      rw [← integral_add_compl isOpen_ball.measurableSet hprod, hcompl, add_zero]
    _ = ∫ p in Ioo (0 : ℝ) R ×ˢ Ioo (-π) π,
        p.1 * (radialBump R (Complex.polarCoord.symm p) * g (Complex.polarCoord.symm p)) :=
      integral_disk_eq_polar R _
    _ = _ := by
      have hc : Continuous (fun p : ℝ × ℝ ↦
          p.1 * (radialBump R (Complex.polarCoord.symm p) *
            g (Complex.polarCoord.symm p))) :=
        continuous_fst.mul (((radialBump_smooth R).continuous.comp continuous_polar_inverse).mul
          (hg.comp continuous_polar_inverse))
      have hi : IntegrableOn (fun p : ℝ × ℝ ↦
          p.1 * (radialBump R (Complex.polarCoord.symm p) *
            g (Complex.polarCoord.symm p)))
          (Ioo (0 : ℝ) R ×ˢ Ioo (-π) π) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
          hc.continuousOn).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      rw [Measure.volume_eq_prod, setIntegral_prod _ hi]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r _
      calc
        _ = ∫ t in Ioo (-π) π,
            (r * radialBump R (r : ℂ)) * g (Complex.polarCoord.symm (r, t)) := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t _
          dsimp only
          rw [radialBump_polar]
          ring
        _ = _ := integral_const_mul _ _

private theorem radialBump_mul_harmonic {R : ℝ} (hR : 0 < R)
    (f : ℂ → ℝ) (x : ℂ) (hcont : Continuous f)
    (hhar : InnerProductSpace.HarmonicOnNhd f (closedBall x R)) :
    (∫ z, radialBump R z * f (x - z)) = (∫ z, radialBump R z) * f x := by
  have hg : Continuous (fun z ↦ f (x - z)) := hcont.comp (continuous_const.sub continuous_id)
  have hconst : (∫ t in Ioo (-π) π, f x) = (2 * π) * f x := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  calc
    _ = ∫ z, radialBump R z * f x := by
      rw [radialBump_integral_mul_polar hR _ hg,
        radialBump_integral_mul_polar hR (fun _ ↦ f x) continuous_const]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      dsimp only
      rw [integral_harmonic_angle hhar hr.1.le hr.2.le, hconst]
    _ = _ := integral_mul_const _ _

/-- An explicit smooth nonnegative normalized disk kernel reproduces classical harmonic functions. -/
theorem exists_smooth_harmonic_reproducing_kernel {R : ℝ} (hR : 0 < R) :
    ∃ κ : ℂ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) κ ∧
      HasCompactSupport κ ∧
      tsupport κ ⊆ closedBall (0 : ℂ) R ∧
      (∫ z, κ z) = 1 ∧
      (∀ z, 0 ≤ κ z) ∧
      ∀ (f : ℂ → ℝ) (x : ℂ), Continuous f →
        InnerProductSpace.HarmonicOnNhd f (closedBall x R) →
        (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x = f x := by
  let N : ℝ := ∫ z, radialBump R z
  have hN : 0 < N := radialBump_integral_pos hR
  let κ : ℂ → ℝ := fun z ↦ radialBump R z / N
  have hκsmooth : ContDiff ℝ (⊤ : ℕ∞) κ := (radialBump_smooth R).div_const N
  have hκsupport : tsupport κ ⊆ closedBall (0 : ℂ) R := by
    calc
      tsupport κ ⊆ tsupport (radialBump R) := by
        simpa only [κ, div_eq_mul_inv] using
          (tsupport_mul_subset_left (f := radialBump R) (g := fun _ : ℂ ↦ N⁻¹))
      _ = _ := radialBump_tsupport hR
  have hκcompact : HasCompactSupport κ :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_tsupport κ) hκsupport
  refine ⟨κ, hκsmooth, hκcompact, hκsupport, ?_, ?_, ?_⟩
  · change (∫ z, radialBump R z / N) = 1
    rw [integral_div]
    exact div_self hN.ne'
  · intro z
    exact div_nonneg (radialBump_nonneg R z) hN.le
  · intro f x hcont hhar
    rw [convolution_lsmul]
    simp only [smul_eq_mul]
    change (∫ z, (radialBump R z / N) * f (x - z)) = f x
    calc
      _ = (∫ z, radialBump R z * f (x - z)) / N := by
        rw [← integral_div]
        apply integral_congr_ae
        filter_upwards [] with z
        ring
      _ = ((∫ z, radialBump R z) * f x) / N := by
        rw [radialBump_mul_harmonic hR f x hcont hhar]
      _ = f x := by
        change (N * f x) / N = f x
        exact mul_div_cancel_left₀ (f x) hN.ne'

end CriticalPoint
