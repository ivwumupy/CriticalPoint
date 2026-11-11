module

public import CriticalPoint.Analysis.MollifierL1Convergence
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic

/-! Mollification of the planar rows in the determinant argument of Proposition A.13. -/

public section
open MeasureTheory Set Metric ContinuousLinearMap Filter
open scoped Convolution Topology

namespace CriticalPoint

/-- Mollification commutes with the distributional divergence of an integrable row. -/
theorem planar_divergence_convolution {f g d κ : ℂ → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hdiv : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤,
      (∫ y, f y * fderiv ℝ (ψ : ℂ → ℝ) y 1 + g y * fderiv ℝ (ψ : ℂ → ℝ) y Complex.I) =
        -(∫ y, d y * ψ y))
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hc : HasCompactSupport κ) (x : ℂ) :
    fderiv ℝ (f ⋆[lsmul ℝ ℝ, volume] κ) x 1 +
      fderiv ℝ (g ⋆[lsmul ℝ ℝ, volume] κ) x Complex.I = (d ⋆[lsmul ℝ ℝ, volume] κ) x := by
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤ :=
    ⟨fun y ↦ κ (x - y), hκ.comp (contDiff_const.sub contDiff_id),
      hc.comp_homeomorph (Homeomorph.subLeft x), by simp⟩
  have hreflect (y v : ℂ) : fderiv ℝ (ψ : ℂ → ℝ) y v = -(fderiv ℝ κ (x-y) v) := by
    have H := ((hκ.differentiable (by simp) (x-y)).hasFDerivAt).comp y
      ((hasFDerivAt_id y).const_sub x)
    change fderiv ℝ (fun z : ℂ ↦ κ (x - z)) y v = _
    simpa [Function.comp_def] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) H.fderiv
  have hD (u : ℂ → ℝ) (hu : Integrable u) (v : ℂ) :
      fderiv ℝ (u ⋆[lsmul ℝ ℝ, volume] κ) x v = ∫ y, u y * fderiv ℝ κ (x-y) v := by
    rw [(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hu.locallyIntegrable
      (hκ.of_le (by simp)) x).fderiv, convolution_precompR_apply (lsmul ℝ ℝ) hu.locallyIntegrable
      (hc.fderiv ℝ) (hκ.continuous_fderiv (by simp)) x v]
    rfl
  have hint (u : ℂ → ℝ) (hu : Integrable u) (v : ℂ) :
      Integrable (fun y ↦ u y * fderiv ℝ κ (x-y) v) := by
    exact (hc.fderiv_apply ℝ v).convolutionExists_right (lsmul ℝ ℝ) hu.locallyIntegrable
      ((hκ.continuous_fderiv (by simp)).clm_apply continuous_const) x
  rw [hD f hf, hD g hg, ← integral_add (hint f hf 1) (hint g hg Complex.I)]
  have he := hdiv ψ
  simp_rw [hreflect, mul_neg, ← neg_add, integral_neg] at he
  exact neg_inj.mp he

private theorem abs_convolution_le {u κ : ℂ → ℝ} (hu : Integrable u)
    {B : ℝ} (hB : ∀ᵐ y ∂volume, |u y| ≤ B) (hκ : Continuous κ) (hc : HasCompactSupport κ)
    (hp : ∀ x, 0 ≤ κ x) (hm : ∫ x, κ x = 1) (x : ℂ) :
    |(u ⋆[lsmul ℝ ℝ, volume] κ) x| ≤ B := by
  have hκi : Integrable κ volume := hκ.integrable_of_hasCompactSupport hc
  have hi := hc.convolutionExists_right (lsmul ℝ ℝ) hu.locallyIntegrable hκ x
  have hs : Integrable (fun y ↦ κ (x-y)) :=
    (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hκi
  calc
    _ ≤ ∫ y, ‖u y * κ (x-y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, B * κ (x-y) := by
      apply integral_mono_ae hi.norm (hs.const_mul B)
      filter_upwards [hB] with y hy
      change ‖u y * κ (x - y)‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (hp _)]
      exact mul_le_mul_of_nonneg_right hy (hp _)
    _ = _ := by rw [integral_const_mul, integral_sub_left_eq_self, hm, mul_one]

private theorem integral_norm_convolution_unit_le {d κ : ℂ → ℝ} (hd : Integrable d)
    (hκ : Integrable κ) (hp : ∀ x, 0 ≤ κ x) (hm : ∫ x, κ x = 1) :
    (∫ x, ‖(d ⋆[lsmul ℝ ℝ, volume] κ) x‖) ≤ ∫ x, ‖d x‖ := by
  calc
    _ ≤ ∫ x, ((fun y ↦ ‖d y‖) ⋆[lsmul ℝ ℝ, volume] κ) x := by
      apply integral_mono (hd.integrable_convolution _ hκ).norm (hd.norm.integrable_convolution _ hκ)
      intro x
      exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
        (.of_forall fun y ↦ by
          change ‖d y * κ (x-y)‖ = ‖d y‖ * κ (x-y)
          rw [norm_mul, Real.norm_of_nonneg (hp _)]))
    _ = _ := by rw [integral_convolution (lsmul ℝ ℝ) hd.norm hκ, hm]; simp

/-- A compactly supported planar row with integrable divergence admits smooth
compact approximations with the same entry and divergence bounds. -/
theorem exists_smooth_rows_of_weak_divergence {f g d : ℂ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hd : Integrable d)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    {B : ℝ} (hfB : ∀ᵐ y ∂volume, |f y| ≤ B) (hgB : ∀ᵐ y ∂volume, |g y| ≤ B)
    (hdiv : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤,
      (∫ y, f y * fderiv ℝ (ψ : ℂ → ℝ) y 1 + g y * fderiv ℝ (ψ : ℂ → ℝ) y Complex.I) =
        -(∫ y, d y * ψ y)) :
    ∃ (F G : ℕ → ℂ → ℝ),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (F n) ∧ ContDiff ℝ (⊤ : ℕ∞) (G n) ∧
        HasCompactSupport (F n) ∧ HasCompactSupport (G n) ∧
        (∀ x, |F n x| ≤ B ∧ |G n x| ≤ B) ∧
        (∫ x, |fderiv ℝ (F n) x 1 + fderiv ℝ (G n) x Complex.I|) ≤ ∫ x, |d x|) ∧
      Tendsto (fun n ↦ eLpNorm (F n - f) 1 volume) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (G n - g) 1 volume) atTop (𝓝 0) := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let σ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦ ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  let κ : ℕ → ℂ → ℝ := fun n ↦ (σ n).normed volume
  let S := fun (u : ℂ → ℝ) n ↦ u ⋆[lsmul ℝ ℝ, volume] κ n
  have hκ (n) : ContDiff ℝ (⊤ : ℕ∞) (κ n) := (σ n).contDiff_normed
  have hc (n) : HasCompactSupport (κ n) := (σ n).hasCompactSupport_normed
  have hp (n) : ∀ x, 0 ≤ κ n x := (σ n).nonneg_normed
  have hm (n) : ∫ x, κ n x = 1 := (σ n).integral_normed
  have hlim {u : ℂ → ℝ} (hu : Integrable u) :
      Tendsto (fun n ↦ eLpNorm (S u n - u) 1 volume) atTop (𝓝 0) :=
    (integrable_convolution_and_tendsto_eLpNorm_one hu hκ hc hp hm
      (fun n ↦ (σ n).tsupport_normed_eq.le) hr tendsto_one_div_add_atTop_nhds_zero_nat).2
  refine ⟨S f, S g, fun n ↦ ⟨(hc n).contDiff_convolution_right _ hf.locallyIntegrable (hκ n),
    (hc n).contDiff_convolution_right _ hg.locallyIntegrable (hκ n), hfc.convolution _ (hc n),
    hgc.convolution _ (hc n), fun x ↦ ⟨abs_convolution_le hf hfB (hκ n).continuous (hc n) (hp n) (hm n) x,
      abs_convolution_le hg hgB (hκ n).continuous (hc n) (hp n) (hm n) x⟩, ?_⟩, hlim hf, hlim hg⟩
  simp only [S, planar_divergence_convolution hf hg hdiv (hκ n) (hc n)]
  exact integral_norm_convolution_unit_le hd ((hκ n).continuous.integrable_of_hasCompactSupport (hc n))
    (hp n) (hm n)

end CriticalPoint
