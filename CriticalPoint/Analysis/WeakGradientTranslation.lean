module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CriticalPoint.Analysis.WeakGradientConvolution
import CriticalPoint.Analysis.MollifierL1Convergence
import CriticalPoint.Analysis.SmoothTranslationEstimate
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp L1 translation from a genuine weak gradient

Actual global L1 scalar data and L1 planar weak-gradient data are mollified by
normalized compact smooth kernels. Genuine vector product integrability and
Fubini give the sharp Young-L1 bound. The actual convolution derivative and the
real Riesz isometry identify an integrable classical derivative of each smooth
approximation. The sharp C1 translation estimate then has a bound independent
of the approximation. Actual L1 approximation and Haar translation transfer
that bound to the original L1 data, with twice the genuine approximation error.
No boundedness of the weak gradient or regularity of the original function is
assumed. This is a quantitative weak-Sobolev prerequisite for the compact
embedding in Gu–Yau Proposition4.1, not the completed Rellich or surface theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution ENNReal

namespace CriticalPoint

private theorem weakGradientTranslation_vector_bound {κ : ℂ → ℝ} {G : ℂ → ℂ}
    (hκ : Integrable κ volume) (hG : Integrable G volume)
    (hκnonneg : ∀ y, 0 ≤ κ y) (hκmass : (∫ y : ℂ, κ y) = 1) :
    (∫ x : ℂ, ‖(κ ⋆[lsmul ℝ ℝ, volume] G) x‖) ≤ ∫ x : ℂ, ‖G x‖ := by
  have hi : Integrable (fun p : ℂ × ℂ ↦ κ p.2 • G (p.1 - p.2))
      (volume.prod volume) := hκ.convolution_integrand (lsmul ℝ ℝ) hG
  have hc := hκ.integrable_convolution (lsmul ℝ ℝ) hG
  calc
    (∫ x : ℂ, ‖(κ ⋆[lsmul ℝ ℝ, volume] G) x‖) ≤
        ∫ x : ℂ, ∫ y : ℂ, ‖κ y • G (x - y)‖ := by
      apply integral_mono hc.norm hi.norm.integral_prod_left
      intro x
      exact norm_integral_le_integral_norm _
    _ = ∫ y : ℂ, ∫ x : ℂ, ‖κ y • G (x - y)‖ := integral_integral_swap hi.norm
    _ = ∫ y : ℂ, κ y * ∫ x : ℂ, ‖G x‖ := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [norm_smul, Real.norm_of_nonneg (hκnonneg y), integral_const_mul]
      rw [integral_sub_right_eq_self (fun x : ℂ ↦ ‖G x‖) y]
    _ = ∫ x : ℂ, ‖G x‖ := by rw [integral_mul_const, hκmass, one_mul]

private theorem weakGradientTranslation_smoothed_bound {w : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : Integrable w volume) (hG : Integrable G volume)
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ y : ℂ, w y * fderiv ℝ (ψ : ℂ → ℝ) y v) =
        -(∫ y : ℂ, inner ℝ (G y) v * ψ y))
    (φ : ContDiffBump (0 : ℂ)) (h : ℂ) :
    (∫ x : ℂ, ‖(w ⋆[lsmul ℝ ℝ, volume] φ.normed volume) (x + h) -
      (w ⋆[lsmul ℝ ℝ, volume] φ.normed volume) x‖) ≤ ‖h‖ * ∫ x : ℂ, ‖G x‖ := by
  let κ : ℂ → ℝ := φ.normed volume
  let u : ℂ → ℝ := w ⋆[lsmul ℝ ℝ, volume] κ
  have hκsmooth : ContDiff ℝ (⊤ : ℕ∞) κ := φ.contDiff_normed
  have hκcompact : HasCompactSupport κ := φ.hasCompactSupport_normed
  have hκL1 : Integrable κ volume := φ.integrable_normed
  have hu : ContDiff ℝ 1 u :=
    hκcompact.contDiff_convolution_right (lsmul ℝ ℝ) hw.locallyIntegrable
      (hκsmooth.of_le (by simp))
  have huL1 : Integrable u volume := hw.integrable_convolution (lsmul ℝ ℝ) hκL1
  have hGconv : Integrable (κ ⋆[lsmul ℝ ℝ, volume] G) volume :=
    hκL1.integrable_convolution (lsmul ℝ ℝ) hG
  have hd (x : ℂ) : HasFDerivAt u
      ((InnerProductSpace.toDual ℝ ℂ) ((κ ⋆[lsmul ℝ ℝ, volume] G) x)) x := by
    simpa only [TopologicalSpace.Opens.coe_top, indicator_univ] using
      hasFDerivAt_convolution_of_weak_gradient (Ω := ⊤) (w := w) (G := G)
        (κ := κ) (x := x) (ε := φ.rOut)
        (by simpa using hw) (by simpa using hG)
        (by intro v ψ; simpa using hgrad v ψ)
        hκsmooth hκcompact (by simpa only [κ] using (φ.tsupport_normed_eq (μ := volume)).le)
        (by simp)
  have hnorm (x : ℂ) : ‖fderiv ℝ u x‖ = ‖(κ ⋆[lsmul ℝ ℝ, volume] G) x‖ := by
    rw [(hd x).fderiv]
    exact (InnerProductSpace.toDual ℝ ℂ).norm_map _
  have hdu : Integrable (fderiv ℝ u) volume :=
    hGconv.norm.mono' (hu.continuous_fderiv (by simp)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (hnorm x).le)
  have hbound : (∫ x : ℂ, ‖fderiv ℝ u x‖) ≤ ∫ x : ℂ, ‖G x‖ := by
    calc
      _ = ∫ x : ℂ, ‖(κ ⋆[lsmul ℝ ℝ, volume] G) x‖ :=
        integral_congr_ae (Eventually.of_forall hnorm)
      _ ≤ ∫ x : ℂ, ‖G x‖ :=
        weakGradientTranslation_vector_bound hκL1 hG φ.nonneg_normed φ.integral_normed
  exact (integral_norm_translate_sub_le hu huL1 hdu h).trans
    (mul_le_mul_of_nonneg_left hbound (norm_nonneg h))

private theorem weakGradientTranslation_compare {w u : ℂ → ℝ}
    (hw : Integrable w volume) (hu : Integrable u volume) (h : ℂ) :
    (∫ x : ℂ, ‖w (x + h) - w x‖) ≤
      (∫ x : ℂ, ‖u (x + h) - u x‖) + 2 * ∫ x : ℂ, ‖u x - w x‖ := by
  have he : Integrable (fun x : ℂ ↦ ‖u x - w x‖) volume := (hu.sub hw).norm
  have hes := he.comp_add_right h
  have hut : Integrable (fun x : ℂ ↦ ‖u (x + h) - u x‖) volume := by
    simpa only [Pi.sub_apply] using ((hu.comp_add_right h).sub hu).norm
  have hwt : Integrable (fun x : ℂ ↦ ‖w (x + h) - w x‖) volume := by
    simpa only [Pi.sub_apply] using ((hw.comp_add_right h).sub hw).norm
  have hsum : Integrable (fun x : ℂ ↦
      ‖u (x + h) - w (x + h)‖ + ‖u (x + h) - u x‖) volume := by
    simpa only [Pi.add_def] using hes.add hut
  have hsum3 : Integrable (fun x : ℂ ↦
      ‖u (x + h) - w (x + h)‖ + ‖u (x + h) - u x‖ + ‖u x - w x‖) volume := by
    simpa only [Pi.add_def] using hsum.add he
  calc
    (∫ x : ℂ, ‖w (x + h) - w x‖) ≤ ∫ x : ℂ,
        ‖u (x + h) - w (x + h)‖ + ‖u (x + h) - u x‖ + ‖u x - w x‖ := by
      apply integral_mono hwt hsum3
      intro x
      calc
        ‖w (x + h) - w x‖ =
            ‖(w (x + h) - u (x + h)) + (u (x + h) - u x) + (u x - w x)‖ := by
          congr 1
          ring
        _ ≤ ‖w (x + h) - u (x + h)‖ + ‖u (x + h) - u x‖ + ‖u x - w x‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = _ := by rw [norm_sub_rev (w (x + h)) (u (x + h))]
    _ = (∫ x : ℂ, ‖u (x + h) - u x‖) + 2 * ∫ x : ℂ, ‖u x - w x‖ := by
      rw [integral_add hsum he, integral_add hes hut,
        integral_add_right_eq_self (fun x : ℂ ↦ ‖u x - w x‖) h]
      ring

private theorem weakGradientTranslation_real_error_tendsto
    {w : ℂ → ℝ} {u : ℕ → ℂ → ℝ} (hw : Integrable w volume)
    (hu : ∀ n, Integrable (u n) volume)
    (he : Tendsto (fun n ↦ eLpNorm (u n - w) 1 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x : ℂ, ‖u n x - w x‖) atTop (𝓝 0) := by
  have heq (n : ℕ) : (eLpNorm (u n - w) 1 volume).toReal = ∫ x : ℂ, ‖u n x - w x‖ := by
    rw [eLpNorm_one_eq_lintegral_enorm ((hu n).sub hw).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hu n).sub hw),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ norm_nonneg _)]
    simp only [Pi.sub_apply]
  have ht := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp he
  simpa only [Function.comp_def, heq, ENNReal.toReal_zero] using ht

/-- A genuine global L1 weak gradient gives the sharp quantitative translation bound. -/
theorem integral_norm_translate_sub_le_of_weak_gradient
    {w : ℂ → ℝ} {G : ℂ → ℂ} (hw : Integrable w volume) (hG : Integrable G volume)
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ y : ℂ, w y * fderiv ℝ (ψ : ℂ → ℝ) y v) =
        -(∫ y : ℂ, inner ℝ (G y) v * ψ y))
    (h : ℂ) :
    (∫ x : ℂ, ‖w (x + h) - w x‖) ≤ ‖h‖ * ∫ x : ℂ, ‖G x‖ := by
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
    ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩
  let u : ℕ → ℂ → ℝ := fun n ↦ w ⋆[lsmul ℝ ℝ, volume] (φ n).normed volume
  have hr : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    simpa only [φ] using tendsto_one_div_add_atTop_nhds_zero_nat
  have happ : (∀ n, Integrable (u n) volume) ∧
      Tendsto (fun n ↦ eLpNorm (u n - w) 1 volume) atTop (𝓝 0) :=
    integrable_convolution_and_tendsto_eLpNorm_one
      (κ := fun n ↦ (φ n).normed volume) (ε := fun n ↦ (φ n).rOut) hw
      (fun n ↦ (φ n).contDiff_normed) (fun n ↦ (φ n).hasCompactSupport_normed)
      (fun n ↦ (φ n).nonneg_normed) (fun n ↦ (φ n).integral_normed)
      (fun n ↦ (φ n).tsupport_normed_eq.le) (fun n ↦ (φ n).rOut_pos) hr
  have he := weakGradientTranslation_real_error_tendsto hw happ.1 happ.2
  let K : ℝ := ‖h‖ * ∫ x : ℂ, ‖G x‖
  have hbound (n : ℕ) : (∫ x : ℂ, ‖w (x + h) - w x‖) ≤
      K + 2 * ∫ x : ℂ, ‖u n x - w x‖ :=
    (weakGradientTranslation_compare hw (happ.1 n) h).trans
      (add_le_add (weakGradientTranslation_smoothed_bound hw hG hgrad (φ n) h) le_rfl)
  have hlim : Tendsto (fun n ↦ K + 2 * ∫ x : ℂ, ‖u n x - w x‖) atTop (𝓝 K) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ K) atTop (𝓝 K)).add
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 2)).mul he))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound

end CriticalPoint
