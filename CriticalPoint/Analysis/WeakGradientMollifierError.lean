module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import CriticalPoint.Analysis.WeakGradientTranslation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Quantitative actual mollification from an L1 weak gradient

For original global planar L1 data `w` and its genuine L1 weak gradient `G`,
a nonnegative smooth compactly supported unit-mass kernel of radius `ε > 0`
produces an actual L1 convolution with error at most `ε * ∫ ‖G‖`. No regularity
of the original `w`, boundedness of `G`, or approximation conclusion is assumed.

Native convolution and product integrability give joint L1 of
`κ(y) * (w(x-y)-w(x))`. On genuine integrable fibers, unit mass identifies its
integral with the actual convolution difference. The Bochner triangle and true
Fubini reduce the error to translations. The sharp weak-gradient translation
theorem at `-y`, nonnegativity, actual support-radius control and unit mass yield
the stated estimate. In particular no finite measure of the full plane is used.

This supplies quantitative uniform-family mollification toward the compact
embedding used in Gu–Yau Proposition4.1; it is not itself a Rellich theorem.
-/

public section

open MeasureTheory Set Metric ContinuousLinearMap
open scoped ContDiff Convolution

namespace CriticalPoint

private theorem weakGradientMollifierError_compare {κ w : ℂ → ℝ}
    (hκ : Integrable κ volume) (hw : Integrable w volume)
    (hmass : (∫ y : ℂ, κ y) = 1) :
    Integrable (fun p : ℂ × ℂ ↦ κ p.2 * (w (p.1 - p.2) - w p.1))
      (volume.prod volume) ∧
    (∫ x : ℂ, ‖(κ ⋆[lsmul ℝ ℝ, volume] w) x - w x‖) ≤
      ∫ y : ℂ, ∫ x : ℂ, ‖κ y * (w (x - y) - w x)‖ := by
  have hfirst : Integrable (fun p : ℂ × ℂ ↦ κ p.2 * w (p.1 - p.2))
      (volume.prod volume) := by
    simpa only [lsmul_apply, smul_eq_mul] using hκ.convolution_integrand (lsmul ℝ ℝ) hw
  have hsecond : Integrable (fun p : ℂ × ℂ ↦ κ p.2 * w p.1)
      (volume.prod volume) :=
    (hw.mul_prod hκ).congr (Filter.Eventually.of_forall fun p ↦ mul_comm _ _)
  have hprod : Integrable (fun p : ℂ × ℂ ↦ κ p.2 * (w (p.1 - p.2) - w p.1))
      (volume.prod volume) := by
    apply (hfirst.sub hsecond).congr
    filter_upwards [] with p
    simp only [Pi.sub_apply, mul_sub]
  have hc := hκ.integrable_convolution (lsmul ℝ ℝ) hw
  have he : Integrable (fun x : ℂ ↦ ‖(κ ⋆[lsmul ℝ ℝ, volume] w) x - w x‖) volume := by
    simpa only [Pi.sub_apply] using (hc.sub hw).norm
  have heq : ∀ᵐ x : ℂ ∂volume,
      (κ ⋆[lsmul ℝ ℝ, volume] w) x - w x =
        ∫ y : ℂ, κ y * (w (x - y) - w x) := by
    filter_upwards [hfirst.prod_right_ae] with x hx
    calc
      (κ ⋆[lsmul ℝ ℝ, volume] w) x - w x =
          (∫ y : ℂ, κ y * w (x - y)) - ∫ y : ℂ, κ y * w x := by
        rw [convolution_lsmul]
        simp only [smul_eq_mul, integral_mul_const, hmass, one_mul]
      _ = ∫ y : ℂ, κ y * w (x - y) - κ y * w x :=
        (integral_sub hx (hκ.mul_const (w x))).symm
      _ = ∫ y : ℂ, κ y * (w (x - y) - w x) := by
        apply integral_congr_ae
        filter_upwards [] with y
        exact (mul_sub _ _ _).symm
  refine ⟨hprod, ?_⟩
  calc
    (∫ x : ℂ, ‖(κ ⋆[lsmul ℝ ℝ, volume] w) x - w x‖) ≤
        ∫ x : ℂ, ∫ y : ℂ, ‖κ y * (w (x - y) - w x)‖ := by
      apply integral_mono_ae he hprod.norm.integral_prod_left
      filter_upwards [heq] with x hx
      rw [hx]
      exact norm_integral_le_integral_norm _
    _ = ∫ y : ℂ, ∫ x : ℂ, ‖κ y * (w (x - y) - w x)‖ :=
      integral_integral_swap hprod.norm

/-- The actual kernel convolution is L1, with error controlled by its radius and the L1 weak gradient. -/
theorem integral_norm_convolution_sub_le_of_weak_gradient
    {w κ : ℂ → ℝ} {G : ℂ → ℂ} {ε : ℝ}
    (hw : Integrable w volume) (hG : Integrable G volume)
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ y : ℂ, w y * fderiv ℝ (ψ : ℂ → ℝ) y v) =
        -(∫ y : ℂ, inner ℝ (G y) v * ψ y))
    (hκsmooth : ContDiff ℝ (⊤ : ℕ∞) κ) (hκsupport : HasCompactSupport κ)
    (hκnonneg : ∀ y, 0 ≤ κ y) (hmass : (∫ y : ℂ, κ y) = 1)
    (hradius : tsupport κ ⊆ closedBall (0 : ℂ) ε) (hε : 0 < ε) :
    Integrable (κ ⋆[lsmul ℝ ℝ, volume] w) volume ∧
      (∫ x : ℂ, ‖(κ ⋆[lsmul ℝ ℝ, volume] w) x - w x‖) ≤
        ε * ∫ x : ℂ, ‖G x‖ := by
  classical
  have hκ : Integrable κ volume :=
    hκsmooth.continuous.integrable_of_hasCompactSupport hκsupport
  refine ⟨hκ.integrable_convolution (lsmul ℝ ℝ) hw, ?_⟩
  obtain ⟨hprod, hcompare⟩ := weakGradientMollifierError_compare hκ hw hmass
  let M : ℝ := ∫ x : ℂ, ‖G x‖
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hshift (y : ℂ) :
      Integrable (fun x : ℂ ↦ w (x - y) - w x) volume ∧
        (∫ x : ℂ, ‖w (x - y) - w x‖) ≤ ‖y‖ * M := by
    constructor
    · have hi : Integrable (fun x : ℂ ↦ w (x + -y) - w x) volume := by
        simpa only [Pi.sub_def] using (hw.comp_add_right (-y)).sub hw
      simpa only [sub_eq_add_neg] using hi
    · simpa only [sub_eq_add_neg, norm_neg] using
        integral_norm_translate_sub_le_of_weak_gradient hw hG hgrad (-y)
  calc
    (∫ x : ℂ, ‖(κ ⋆[lsmul ℝ ℝ, volume] w) x - w x‖) ≤
        ∫ y : ℂ, ∫ x : ℂ, ‖κ y * (w (x - y) - w x)‖ := hcompare
    _ ≤ ∫ y : ℂ, κ y * (ε * M) := by
      apply integral_mono_ae hprod.norm.integral_prod_right (hκ.mul_const (ε * M))
      apply Filter.Eventually.of_forall
      intro y
      calc
        (∫ x : ℂ, ‖κ y * (w (x - y) - w x)‖) =
            κ y * ∫ x : ℂ, ‖w (x - y) - w x‖ := by
          simp only [norm_mul, Real.norm_of_nonneg (hκnonneg y), integral_const_mul]
        _ ≤ κ y * (ε * M) := by
          by_cases hy : y ∈ tsupport κ
          · have hyε : ‖y‖ ≤ ε := by
              simpa only [mem_closedBall, dist_zero_right] using hradius hy
            exact mul_le_mul_of_nonneg_left
              ((hshift y).2.trans (mul_le_mul_of_nonneg_right hyε hM)) (hκnonneg y)
          · calc
              κ y * (∫ x : ℂ, ‖w (x - y) - w x‖) = 0 := by
                rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
              _ ≤ κ y * (ε * M) := mul_nonneg (hκnonneg y) (mul_nonneg hε.le hM)
    _ = ε * M := by rw [integral_mul_const, hmass, one_mul]

end CriticalPoint
