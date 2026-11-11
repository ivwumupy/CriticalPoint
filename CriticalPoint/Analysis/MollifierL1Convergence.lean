module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Fixed-input L1 convergence of genuine planar mollification

An integrable real function on the plane is approximated in its actual L1
seminorm by nonnegative, unit-mass, compact smooth kernels whose support radii
shrink to zero. The actual convolutions are integrable. No continuity or weak
derivative of the input, radiality, or extra pointwise convergence is assumed.

Translation is continuous in the actual Lebesgue L1 space. Thus the scalar
translation error G(y) = integral |w(x+y)-w(x)| is continuous and vanishes at0.
The genuine convolution-integrand product is integrable, so Fubini and the
norm inequality bound the mollification error by (kernel * G)(0). The existing
continuous approximate-identity theorem sends this upper bound to zero.

This fixed-input approximation is a prerequisite for the local smoothing route
to the compact embedding used in Gu–Yau, Proposition4.1. It is neither a uniform
Sobolev approximation estimate nor the complete Rellich or final surface theorem.
-/

public section

open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution

namespace CriticalPoint

private theorem mollifier_translation_error_continuous {w : ℂ → ℝ}
    (hw : Integrable w volume) :
    Continuous (fun y : ℂ ↦ ∫ x : ℂ, ‖w (x + y) - w x‖) := by
  let τ : C(ℂ, C(ℂ, ℂ)) :=
    (ContinuousMap.mk (fun p : ℂ × ℂ ↦ p.2 + p.1)
      (continuous_snd.add continuous_fst)).curry
  have hτ : ∀ y, MeasurePreserving (τ y) volume volume :=
    fun y ↦ measurePreserving_add_right volume y
  let T : ℂ → ℂ →₁[volume] ℝ := fun y ↦
    Lp.compMeasurePreserving (τ y) (hτ y) (hw.toL1 w)
  have hT : Continuous T :=
    continuous_const.compMeasurePreservingLp τ.continuous hτ (by simp)
  have heq (y : ℂ) : ‖T y - hw.toL1 w‖ = ∫ x : ℂ, ‖w (x + y) - w x‖ := by
    change ‖((hw.comp_add_right y).sub hw).toL1 (fun x ↦ w (x + y) - w x)‖ = _
    exact L1.norm_of_fun_eq_integral_norm _
  exact (hT.sub continuous_const).norm.congr heq

private theorem mollifier_integral_error_le {w κ : ℂ → ℝ}
    (hw : Integrable w volume) (hκ : Integrable κ volume)
    (hκnonneg : ∀ y, 0 ≤ κ y) (hκmass : ∫ y, κ y = 1) :
    (∫ x : ℂ, ‖(w ⋆[lsmul ℝ ℝ, volume] κ) x - w x‖) ≤
      (κ ⋆[lsmul ℝ ℝ, volume]
        (fun y : ℂ ↦ ∫ x : ℂ, ‖w (x + y) - w x‖)) 0 := by
  have hi₁ : Integrable (fun p : ℂ × ℂ ↦ κ p.2 * w (p.1 - p.2))
      (volume.prod volume) := by
    simpa only [lsmul_apply, smul_eq_mul] using hκ.convolution_integrand (lsmul ℝ ℝ) hw
  have hi₂ : Integrable (fun p : ℂ × ℂ ↦ κ p.2 * w p.1) (volume.prod volume) := by
    simpa only [mul_comm] using hw.mul_prod hκ
  have hi : Integrable (fun p : ℂ × ℂ ↦ κ p.2 * (w (p.1 - p.2) - w p.1))
      (volume.prod volume) := by
    refine (hi₁.sub hi₂).congr ?_
    filter_upwards [] with p
    exact (mul_sub (κ p.2) (w (p.1 - p.2)) (w p.1)).symm
  have hcomm : w ⋆[lsmul ℝ ℝ, volume] κ = κ ⋆[lsmul ℝ ℝ, volume] w :=
    convolution_symm (lsmul ℝ ℝ) (by ext; simp)
  rw [hcomm]
  calc
    (∫ x : ℂ, ‖(κ ⋆[lsmul ℝ ℝ, volume] w) x - w x‖) ≤
        ∫ x : ℂ, ∫ y : ℂ, ‖κ y * (w (x - y) - w x)‖ := by
      apply integral_mono_ae ((hκ.integrable_convolution (lsmul ℝ ℝ) hw).sub hw).norm
        hi.norm.integral_prod_left
      filter_upwards [hκ.ae_convolution_exists (lsmul ℝ ℝ) hw] with x hx
      have hxi : Integrable (fun y : ℂ ↦ κ y * w (x - y)) volume := by
        simpa only [ConvolutionExistsAt, lsmul_apply, smul_eq_mul] using hx
      have heq : (κ ⋆[lsmul ℝ ℝ, volume] w) x - w x =
          ∫ y : ℂ, κ y * (w (x - y) - w x) := by
        calc
          _ = (∫ y : ℂ, κ y * w (x - y)) - (∫ y : ℂ, κ y * w x) := by
            simp only [convolution_lsmul, smul_eq_mul, integral_mul_const, hκmass, one_mul]
          _ = _ := by
            rw [← integral_sub hxi (hκ.mul_const (w x))]
            simp only [mul_sub]
      simp only [Pi.sub_apply, heq]
      exact norm_integral_le_integral_norm _
    _ = ∫ y : ℂ, ∫ x : ℂ, ‖κ y * (w (x - y) - w x)‖ :=
      integral_integral_swap hi.norm
    _ = _ := by
      simp only [convolution_lsmul, smul_eq_mul, zero_sub]
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [norm_mul, Real.norm_of_nonneg (hκnonneg y), integral_const_mul,
        sub_eq_add_neg]

/-- Genuine compact smooth unit-mass mollifiers approximate each fixed planar
L1 input in its actual L1 seminorm; all the convolutions are genuinely integrable. -/
theorem integrable_convolution_and_tendsto_eLpNorm_one
    {w : ℂ → ℝ} {κ : ℕ → ℂ → ℝ} {ε : ℕ → ℝ}
    (hw : Integrable w volume)
    (hκsmooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (κ n))
    (hκcompact : ∀ n, HasCompactSupport (κ n))
    (hκnonneg : ∀ n y, 0 ≤ κ n y)
    (hκmass : ∀ n, ∫ y, κ n y = 1)
    (hκsupport : ∀ n, tsupport (κ n) ⊆ closedBall (0 : ℂ) (ε n))
    (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    (∀ n, Integrable (w ⋆[lsmul ℝ ℝ, volume] κ n) volume) ∧
      Tendsto (fun n ↦ eLpNorm ((w ⋆[lsmul ℝ ℝ, volume] κ n) - w) 1 volume)
        atTop (𝓝 0) := by
  have hκint (n : ℕ) : Integrable (κ n) volume :=
    (hκsmooth n).continuous.integrable_of_hasCompactSupport (hκcompact n)
  have hconv (n : ℕ) : Integrable (w ⋆[lsmul ℝ ℝ, volume] κ n) volume :=
    hw.integrable_convolution (lsmul ℝ ℝ) (hκint n)
  refine ⟨hconv, ?_⟩
  let G : ℂ → ℝ := fun y ↦ ∫ x : ℂ, ‖w (x + y) - w x‖
  have hGc : Continuous G := mollifier_translation_error_continuous hw
  have hGzero : G 0 = 0 := by simp [G]
  have hsmall : Tendsto (fun n ↦ Function.support (κ n)) atTop (𝓝 (0 : ℂ)).smallSets := by
    simp_rw [NormedAddGroup.tendsto_nhds_zero, Real.norm_eq_abs,
      abs_of_pos (hεpos _)] at hε
    rw [nhds_basis_ball.smallSets.tendsto_right_iff]
    intro δ hδ
    filter_upwards [hε δ hδ] with n hn
    exact (subset_tsupport (κ n)).trans ((hκsupport n).trans (closedBall_subset_ball hn))
  have hlim : Tendsto (fun n ↦ (κ n ⋆[lsmul ℝ ℝ, volume] G) 0) atTop (𝓝 0) := by
    simpa only [hGzero] using
      (convolution_tendsto_right (g := fun _ : ℕ ↦ G) (k := fun _ ↦ (0 : ℂ))
        (Eventually.of_forall hκnonneg) (Eventually.of_forall hκmass) hsmall
        (Eventually.of_forall fun _ ↦ hGc.aestronglyMeasurable)
        ((hGc.tendsto 0).comp tendsto_snd) tendsto_const_nhds)
  have hlim_norm : Tendsto (fun n ↦ ∫ x : ℂ, ‖(w ⋆[lsmul ℝ ℝ, volume] κ n) x - w x‖)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ mollifier_integral_error_le hw (hκint n) (hκnonneg n) (hκmass n))
  have heq (n : ℕ) : eLpNorm ((w ⋆[lsmul ℝ ℝ, volume] κ n) - w) 1 volume =
      ENNReal.ofReal (∫ x : ℂ, ‖(w ⋆[lsmul ℝ ℝ, volume] κ n) x - w x‖) := by
    rw [eLpNorm_one_eq_lintegral_enorm ((hconv n).sub hw).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hconv n).sub hw)]
    rfl
  simp_rw [heq]
  simpa only [ENNReal.ofReal_zero, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hlim_norm

end CriticalPoint
