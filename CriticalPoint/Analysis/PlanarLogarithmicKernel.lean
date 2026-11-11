module

public import CriticalPoint.Analysis.PlanarNewtonianGradient
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The planar logarithmic fundamental solution

The literal kernel `Gamma(x,y) = -(2π)⁻¹ log ‖y-x‖` belongs to native `L²` on
every closed ball centered at `x`. For every real smooth compactly supported test `f`, its
integral against `-Δ f` is `f x`. Its first weak derivative has the sign
`∫ Gamma * D_b f = ∫ Psi_b * f`, where
`Psi_b(x,y) = (2π)⁻¹ ‖y-x‖⁻² inner b (y-x)`. All integrands are proved
Bochner integrable with respect to the actual complex-plane volume. The
derivatives and Laplacian are the native Fréchet and Euclidean operators.

For local `L²`, the bound `log(r)² ≤ 4(r + r⁻¹)` reduces the singularity to
the integrable planar inverse-radius kernel. We regularize the logarithm
by `-(4π)⁻¹ log(c + ‖y-x‖²)`. Compact integration by parts and dominated
convergence prove the first weak derivative, including across the pole.
To recover the value identity, apply the already proved Newtonian gradient
representation to the two tests `inner e (y-x) * f y`, with `e = 1, I`.
Summing their product Laplacians gives the dipole-gradient pairing `-f x`,
since the ordinary integral of `Δ f` vanishes. The first weak derivative
then transfers this pairing back to the logarithmic kernel. Thus no new
singular-mass calculation or assumed Green identity is needed.

This is the flat analytic input for the corrected point-jet parametrix in
`tasks/genericity-route.md`. Its source provenance is the use of Uhlenbeck's
genericity theorem in Gu--Yau, `critical-points.pdf`, p.2, together with
Uhlenbeck, *Generic Properties of Eigenfunctions*, p.1063 and Proposition
2.10, pp.1067–1069. The Green properties stated there without proof are
established here for this explicit flat kernel, not taken as hypotheses.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace Laplacian ContDiff
namespace CriticalPoint

/-- The planar logarithmic kernel, with the native totalized value zero at its pole. -/
def planarLogarithmicKernel (x y : ℂ) : ℝ :=
  -(2 * Real.pi)⁻¹ * Real.log ‖y - x‖

/-- The planar dipole kernel representing the positive directional test derivative. -/
def planarDipoleKernel (x b y : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * (‖y - x‖ ^ 2)⁻¹ * inner ℝ b (y - x)

private lemma log_sq_bound {r : ℝ} (hr : 0 ≤ r) :
    (Real.log r) ^ 2 ≤ 4 * (r + r⁻¹) := by
  have h (t : ℝ) (ht : 0 ≤ t) : Real.log t ≤ 2 * Real.sqrt t := by
    simpa [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm] using
      Real.log_le_rpow_div ht (by norm_num : (0 : ℝ) < 1 / 2)
  by_cases hlog : 0 ≤ Real.log r
  · have hs := sq_le_sq₀ hlog (by positivity) |>.mpr (h r hr)
    nlinarith [Real.sq_sqrt hr, inv_nonneg.mpr hr]
  · have hs := sq_le_sq₀ (neg_nonneg.mpr (le_of_not_ge hlog)) (by positivity) |>.mpr
      (show -Real.log r ≤ 2 * Real.sqrt r⁻¹ by simpa using h r⁻¹ (by positivity))
    nlinarith [Real.sq_sqrt (inv_nonneg.mpr hr)]

private lemma inverse_norm_locallyIntegrable :
    LocallyIntegrable (fun z : ℂ ↦ ‖z‖⁻¹) (volume : Measure ℂ) := by
  apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by norm_num) (by norm_num)
  · filter_upwards [] with z
    simp [Real.rpow_neg_one]
  · fun_prop

private lemma translated_inverse_locallyIntegrable (x : ℂ) :
    LocallyIntegrable (fun y : ℂ ↦ ‖y - x‖⁻¹) (volume : Measure ℂ) := by
  have hh := inverse_norm_locallyIntegrable
  rw [← map_add_right_eq_self volume (-x)] at hh
  simpa [Function.comp_def, sub_eq_add_neg] using
    (locallyIntegrable_map_homeomorph (Homeomorph.addRight (-x))).mp hh

private lemma log_norm_memLp (x : ℂ) (R : ℝ) :
    MemLp (fun y : ℂ ↦ Real.log ‖y - x‖) 2
      (volume.restrict (Metric.closedBall x R)) := by
  have hm : Measurable (fun y : ℂ ↦ Real.log ‖y - x‖) := by fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have hinv : IntegrableOn (fun y : ℂ ↦ ‖y - x‖⁻¹) (Metric.closedBall x R) := by
    exact (translated_inverse_locallyIntegrable x).integrableOn_isCompact
      (isCompact_closedBall x R)
  have hnorm : IntegrableOn (fun y : ℂ ↦ ‖y - x‖) (Metric.closedBall x R) :=
    (show Continuous (fun y : ℂ ↦ ‖y - x‖) by fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall x R)
  apply ((hnorm.add hinv).const_mul 4).mono'
  · exact (hm.pow_const 2).aestronglyMeasurable
  · filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact log_sq_bound (norm_nonneg (y - x))

private lemma log_norm_locallyIntegrable (x : ℂ) :
    LocallyIntegrable (fun y : ℂ ↦ Real.log ‖y - x‖) (volume : Measure ℂ) := by
  intro y
  refine ⟨Metric.closedBall x (dist y x + 1), ?_, ?_⟩
  · exact Metric.closedBall_mem_nhds_of_mem (by simp [Metric.mem_ball])
  · have : IsFiniteMeasure (volume.restrict (Metric.closedBall x (dist y x + 1))) :=
      ⟨by simpa using (isCompact_closedBall x (dist y x + 1)).measure_lt_top (μ := volume)⟩
    exact (log_norm_memLp x _).integrable (by norm_num)

private lemma log_mul_integrable {g : ℂ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (x : ℂ) :
    Integrable (fun y ↦ planarLogarithmicKernel x y * g y) := by
  simpa [planarLogarithmicKernel, smul_eq_mul, mul_assoc] using
    ((log_norm_locallyIntegrable x).integrable_smul_right_of_hasCompactSupport hg hgc).const_mul
      (-(2 * Real.pi)⁻¹)

private lemma directional_contDiff {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    ContDiff ℝ ∞ (fun y ↦ fderiv ℝ f y v) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma directional_compact {f : ℂ → ℝ} (hf : HasCompactSupport f) (v : ℂ) :
    HasCompactSupport (fun y ↦ fderiv ℝ f y v) :=
  (hf.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ ↦ L v) (by simp)

private def regLog (c : ℝ) (x y : ℂ) : ℝ :=
  -(4 * Real.pi)⁻¹ * Real.log (c + ‖y - x‖ ^ 2)

private def regDipole (c : ℝ) (x b y : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * (c + ‖y - x‖ ^ 2)⁻¹ * inner ℝ b (y - x)

private lemma regLog_contDiff {c : ℝ} (hc : 0 < c) (x : ℂ) :
    ContDiff ℝ ∞ (regLog c x) := by
  apply contDiff_const.mul
  apply ContDiff.log
  · exact contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ))
  · intro y; exact ne_of_gt (by positivity)

private lemma regLog_deriv {c : ℝ} (hc : 0 < c) (x b y : ℂ) :
    fderiv ℝ (regLog c x) y b = -regDipole c x b y := by
  have hs := ((hasFDerivAt_id y).sub (hasFDerivAt_const x y)).norm_sq.const_add c
  have hd := (hs.log (ne_of_gt (by positivity : 0 < c + ‖y - x‖ ^ 2))).const_mul
    (-(4 * Real.pi)⁻¹)
  change fderiv ℝ (fun y : ℂ ↦ -(4 * Real.pi)⁻¹ * Real.log (c + ‖y - x‖ ^ 2)) y b = _
  dsimp only [Pi.sub_apply, id_eq] at hd
  rw [hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, sub_zero, innerSL_apply_apply, smul_eq_mul, regDipole, nsmul_eq_mul]
  rw [real_inner_comm (y - x) b]
  field_simp
  ring

private lemma regDipole_continuous {c : ℝ} (hc : 0 < c) (x b : ℂ) :
    Continuous (regDipole c x b) := by
  have hi : Continuous (fun y : ℂ ↦ (c + ‖y - x‖ ^ 2)⁻¹) :=
    (continuous_const.add ((continuous_id.sub continuous_const).norm.pow 2)).inv₀
      (fun y ↦ ne_of_gt (by positivity : 0 < c + ‖y - x‖ ^ 2))
  exact (continuous_const.mul hi).mul
    (continuous_const.inner (continuous_id.sub continuous_const))

private lemma reg_ibp {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {c : ℝ} (hc : 0 < c) (x b : ℂ) :
    (∫ y, regLog c x y * fderiv ℝ f y b) = ∫ y, regDipole c x b y * f y := by
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (v := b) (f := regLog c x) (g := f)
    (((regLog_contDiff hc x).continuous_fderiv (by simp)).clm_apply continuous_const |>.mul
      hf.continuous |>.integrable_of_hasCompactSupport hfc.mul_left)
    (((regLog_contDiff hc x).continuous.mul (directional_contDiff hf b).continuous).integrable_of_hasCompactSupport
      (directional_compact hfc b).mul_left)
    (((regLog_contDiff hc x).continuous.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
    (fun y _ ↦ (regLog_contDiff hc x).differentiable (by simp) y)
    (fun y _ ↦ hf.differentiable (by simp) y)
  simpa only [regLog_deriv hc, neg_mul, integral_neg, neg_neg] using hi

private lemma regDipole_bound {c : ℝ} (hc : 0 ≤ c) (x b y : ℂ) :
    ‖regDipole c x b y‖ ≤ (2 * Real.pi)⁻¹ * ‖b‖ * ‖y - x‖⁻¹ := by
  by_cases hz : y - x = 0
  · simp [regDipole, hz]
  have hr : 0 < ‖y - x‖ := norm_pos_iff.mpr hz
  have hi : (c + ‖y - x‖ ^ 2)⁻¹ ≤ (‖y - x‖ ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  calc
    ‖regDipole c x b y‖ =
        (2 * Real.pi)⁻¹ * (c + ‖y - x‖ ^ 2)⁻¹ * |inner ℝ b (y - x)| := by
      simp only [regDipole, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ (2 * Real.pi)⁻¹), abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ (c + ‖y - x‖ ^ 2)⁻¹)]
    _ ≤ (2 * Real.pi)⁻¹ * (c + ‖y - x‖ ^ 2)⁻¹ * (‖b‖ * ‖y - x‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (‖y - x‖ ^ 2)⁻¹ * (‖b‖ * ‖y - x‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity)
    _ = _ := by field_simp

private lemma inverse_mul_integrable {g : ℂ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (x : ℂ) :
    Integrable (fun y : ℂ ↦ ‖y - x‖⁻¹ * ‖g y‖) := by
  simpa [smul_eq_mul] using
    (translated_inverse_locallyIntegrable x).integrable_smul_right_of_hasCompactSupport
      hg.norm hgc.norm

private lemma dipole_mul_integrable {g : ℂ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (x b : ℂ) :
    Integrable (fun y ↦ planarDipoleKernel x b y * g y) := by
  apply ((inverse_mul_integrable hg hgc x).const_mul ((2 * Real.pi)⁻¹ * ‖b‖)).mono'
  · unfold planarDipoleKernel; fun_prop
  · filter_upwards [] with y
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (show ‖planarDipoleKernel x b y‖ ≤ _ by
        simpa only [regDipole, planarDipoleKernel, zero_add] using
          regDipole_bound (c := 0) le_rfl x b y) (norm_nonneg _)

private lemma regDipole_tendsto {g : ℂ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (x b : ℂ) :
    Tendsto (fun d : ℝ ↦ ∫ y : ℂ, regDipole (d⁻¹ ^ 2) x b y * g y) atTop
      (𝓝 (∫ y : ℂ, planarDipoleKernel x b y * g y)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y : ℂ ↦ ((2 * Real.pi)⁻¹ * ‖b‖) * (‖y - x‖⁻¹ * ‖g y‖))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    exact ((regDipole_continuous (by positivity : 0 < d⁻¹ ^ 2) x b).mul hg).aestronglyMeasurable
  · filter_upwards [] with d
    filter_upwards [] with y
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (regDipole_bound (sq_nonneg _) x b y) (norm_nonneg _)
  · exact (inverse_mul_integrable hg hgc x).const_mul _
  · filter_upwards [volume.ae_ne x] with y hy
    have hn : ‖y - x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
    have ht : Tendsto (fun d : ℝ ↦ d⁻¹ ^ 2 + ‖y - x‖ ^ 2) atTop (𝓝 (‖y - x‖ ^ 2)) := by
      simpa using (tendsto_inv_atTop_zero.pow 2).add_const (‖y - x‖ ^ 2)
    exact (((ht.inv₀ hn).const_mul _).mul_const _).mul_const _

private lemma regLog_bound {c r : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) :
    |Real.log (c + r ^ 2)| ≤ 2 * |Real.log r| + r ^ 2 := by
  have hl : 2 * Real.log r ≤ Real.log (c + r ^ 2) := by
    have h := Real.log_le_log (by positivity : 0 < r ^ 2)
      (by linarith : r ^ 2 ≤ c + r ^ 2)
    simpa [Real.log_pow] using h
  have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < c + r ^ 2)
  apply abs_le.mpr
  constructor <;> nlinarith [neg_le_abs (Real.log r), le_abs_self (Real.log r), sq_nonneg r,
    abs_nonneg (Real.log r)]

private lemma regLog_tendsto {g : ℂ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (x : ℂ) :
    Tendsto (fun d : ℝ ↦ ∫ y : ℂ, regLog (d⁻¹ ^ 2) x y * g y) atTop
      (𝓝 (∫ y : ℂ, planarLogarithmicKernel x y * g y)) := by
  have hb : Integrable (fun y : ℂ ↦
      (2 * |Real.log ‖y - x‖| + ‖y - x‖ ^ 2) * ‖g y‖) := by
    have hl := ((log_norm_locallyIntegrable x).integrable_smul_right_of_hasCompactSupport
      hg hgc).norm.const_mul 2
    have hn : Integrable (fun y : ℂ ↦ ‖y - x‖ ^ 2 * ‖g y‖) :=
      (((continuous_id.sub continuous_const).norm.pow 2).mul hg.norm).integrable_of_hasCompactSupport
        hgc.norm.mul_left
    convert hl.add hn using 1
    ext y
    simp only [Pi.add_apply, Real.norm_eq_abs, smul_eq_mul, abs_mul]
    ring
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y : ℂ ↦ |-(4 * Real.pi)⁻¹| *
      ((2 * |Real.log ‖y - x‖| + ‖y - x‖ ^ 2) * ‖g y‖))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    exact ((regLog_contDiff (by positivity : 0 < d⁻¹ ^ 2) x).continuous.mul hg).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd
    filter_upwards [volume.ae_ne x] with y hy
    have hd0 : 0 < d := by linarith
    have hc1 : d⁻¹ ^ 2 ≤ 1 := by
      have hh : 0 ≤ d⁻¹ := by positivity
      have hh1 : d⁻¹ ≤ 1 := (inv_le_one₀ hd0).mpr hd
      nlinarith
    simp only [regLog, norm_mul, Real.norm_eq_abs]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (regLog_bound (by positivity) hc1 (norm_pos_iff.mpr (sub_ne_zero.mpr hy))) (abs_nonneg _)
  · exact hb.const_mul _
  · filter_upwards [volume.ae_ne x] with y hy
    have hn : ‖y - x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
    have ht : Tendsto (fun d : ℝ ↦ d⁻¹ ^ 2 + ‖y - x‖ ^ 2) atTop (𝓝 (‖y - x‖ ^ 2)) := by
      simpa using (tendsto_inv_atTop_zero.pow 2).add_const (‖y - x‖ ^ 2)
    have hlim := ((Real.continuousAt_log hn).tendsto.comp ht).const_mul (-(4 * Real.pi)⁻¹)
    convert hlim.mul_const (g y) using 1
    · rfl
    · congr 1
      simp only [planarLogarithmicKernel, Real.log_pow, Nat.cast_ofNat, mul_inv_rev]
      ring

private lemma log_ibp {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (x b : ℂ) :
    (∫ y, planarLogarithmicKernel x y * fderiv ℝ f y b) =
      ∫ y, planarDipoleKernel x b y * f y := by
  apply tendsto_nhds_unique (regLog_tendsto (directional_contDiff hf b).continuous
    (directional_compact hfc b) x)
  apply (regDipole_tendsto hf.continuous hfc x b).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  exact (reg_ibp hf hfc (by positivity : 0 < d⁻¹ ^ 2) x b).symm

private lemma directional_fderiv {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (v w y : ℂ) :
    fderiv ℝ (fun z ↦ fderiv ℝ f z v) y w = fderiv ℝ (fderiv ℝ f) y w v := by
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y)
    (differentiableAt_const (c := v))]
  simp

private lemma laplacian_directional {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (y : ℂ) :
    Δ f y = fderiv ℝ (fun z ↦ fderiv ℝ f z 1) y 1 +
      fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) y Complex.I := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, directional_fderiv hf]

private lemma laplacian_continuous_compact {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : Continuous (Δ f) ∧ HasCompactSupport (Δ f) := by
  have he : Δ f = fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z 1) y 1 +
      fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) y Complex.I := funext (laplacian_directional hf)
  rw [he]
  exact ⟨(directional_contDiff (directional_contDiff hf 1) 1).continuous.add
    (directional_contDiff (directional_contDiff hf Complex.I) Complex.I).continuous,
    (directional_compact (directional_compact hfc 1) 1).add
      (directional_compact (directional_compact hfc Complex.I) Complex.I)⟩

private lemma integral_directional_zero {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (b : ℂ) : (∫ y, fderiv ℝ f y b) = 0 := by
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (v := b) (f := fun _ : ℂ ↦ (1 : ℝ)) (g := f)
    (by simp)
    (by simpa using ((directional_contDiff hf b).continuous.integrable_of_hasCompactSupport
      (μ := volume) (directional_compact hfc b)))
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hfc)
    (fun y _ ↦ differentiableAt_const _) (fun y _ ↦ hf.differentiable (by simp) y)
  simpa using hi

private lemma integral_laplacian_zero {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : (∫ y, Δ f y) = 0 := by
  simp_rw [laplacian_directional hf]
  rw [integral_add
    ((directional_contDiff (directional_contDiff hf 1) 1).continuous.integrable_of_hasCompactSupport
      (directional_compact (directional_compact hfc 1) 1))
    ((directional_contDiff (directional_contDiff hf Complex.I) Complex.I).continuous.integrable_of_hasCompactSupport
      (directional_compact (directional_compact hfc Complex.I) Complex.I)),
    integral_directional_zero (directional_contDiff hf 1) (directional_compact hfc 1),
    integral_directional_zero (directional_contDiff hf Complex.I) (directional_compact hfc Complex.I)]
  simp

private def linearTest (x b : ℂ) (f : ℂ → ℝ) (y : ℂ) : ℝ := inner ℝ b (y - x) * f y

private lemma linearTest_contDiff {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x b : ℂ) :
    ContDiff ℝ ∞ (linearTest x b f) :=
  (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).mul hf

private lemma linearTest_deriv {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x b y v : ℂ) :
    fderiv ℝ (linearTest x b f) y v =
      inner ℝ b v * f y + inner ℝ b (y - x) * fderiv ℝ f y v := by
  have hi := ((hasFDerivAt_const b y).inner ℝ
    ((hasFDerivAt_id y).sub (hasFDerivAt_const x y))).mul
      (hf.differentiable (by simp) y).hasFDerivAt
  change fderiv ℝ ((fun z : ℂ ↦ inner ℝ b (z - x)) * f) y v = _
  dsimp only [Pi.sub_apply, id_eq] at hi
  rw [hi.fderiv]
  simp
  ring

private lemma linearTest_second {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x b y v : ℂ) :
    fderiv ℝ (fun z ↦ fderiv ℝ (linearTest x b f) z v) y v =
      2 * inner ℝ b v * fderiv ℝ f y v +
        inner ℝ b (y - x) * fderiv ℝ (fun z ↦ fderiv ℝ f z v) y v := by
  simp_rw [linearTest_deriv hf]
  have hl : DifferentiableAt ℝ (fun z ↦ inner ℝ b v * f z) y :=
    (hf.differentiable (by simp) y).const_mul _
  have hr := (linearTest_contDiff (directional_contDiff hf v) x b).differentiable (by simp) y
  change fderiv ℝ (fun z ↦ inner ℝ b v * f z + linearTest x b (fun z ↦ fderiv ℝ f z v) z) y v = _
  rw [fderiv_fun_add hl hr, add_apply, fderiv_const_mul (hf.differentiable (by simp) y)]
  change _ + fderiv ℝ (linearTest x b (fun z ↦ fderiv ℝ f z v)) y v = _
  rw [linearTest_deriv (directional_contDiff hf v)]
  simp only [smul_apply, smul_eq_mul]
  ring

private lemma linearTest_laplacian {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x b y : ℂ) :
    Δ (linearTest x b f) y = inner ℝ b (y - x) * Δ f y + 2 * fderiv ℝ f y b := by
  rw [laplacian_directional (linearTest_contDiff hf x b)]
  simp_rw [linearTest_second hf]
  have he : inner ℝ b 1 • (1 : ℂ) + inner ℝ b Complex.I • Complex.I = b := by
    simp
  have hd := congrArg (fun z ↦ fderiv ℝ f y z) he
  simp only [map_add, map_smul, smul_eq_mul] at hd
  rw [laplacian_directional hf]
  linarith

/- Scalarization of the existing Newtonian gradient identity. -/
private lemma dipole_test {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (x b : ℂ) :
    Integrable (fun y ↦ planarDipoleKernel x b y * (-Δ f y)) ∧
      (∫ y, planarDipoleKernel x b y * (-Δ f y)) = fderiv ℝ f x b := by
  let k : ℂ → ℂ := fun y ↦ ((‖x - y‖ ^ 2)⁻¹ * Δ f y) • (x - y)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hk : Integrable k := integrable_newtonian_laplacian_kernel hf2 hfc x
  have he (y : ℂ) : planarDipoleKernel x b y * (-Δ f y) =
      (2 * Real.pi)⁻¹ * inner ℝ b (k y) := by
    dsimp only [planarDipoleKernel, k]
    rw [real_inner_smul_right, norm_sub_rev x y,
      show x - y = -(y - x) by abel, inner_neg_right]
    ring
  have hi : Integrable (fun y ↦ inner ℝ b (k y)) :=
    (innerSL ℝ b).integrable_comp hk
  refine ⟨(hi.const_mul _).congr (Filter.Eventually.of_forall fun y ↦ (he y).symm), ?_⟩
  simp_rw [he]
  rw [integral_const_mul]
  have hint : (∫ y, inner ℝ b (k y)) = inner ℝ b (∫ y, k y) :=
    (innerSL ℝ b).integral_comp_comm hk
  rw [hint]
  have hg := gradient_eq_newtonian_laplacian_integral hf2 hfc x
  have hb := congrArg (fun v : ℂ ↦ inner ℝ v b) hg
  rw [InnerProductSpace.toDual_symm_apply, real_inner_smul_left, real_inner_comm] at hb
  exact hb.symm

private lemma dipole_trace (x y : ℂ) (hy : y ≠ x) :
    planarDipoleKernel x 1 y * inner ℝ 1 (y - x) +
      planarDipoleKernel x Complex.I y * inner ℝ Complex.I (y - x) = (2 * Real.pi)⁻¹ := by
  have hn : ‖y - x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
  have hs : inner ℝ (1 : ℂ) (y - x) ^ 2 + inner ℝ Complex.I (y - x) ^ 2 = ‖y - x‖ ^ 2 := by
    simpa [real_inner_eq_re_inner, RCLike.inner_apply, Complex.normSq_apply, sq] using
      Complex.normSq_eq_norm_sq (y - x)
  dsimp only [planarDipoleKernel]
  calc
    _ = (2 * Real.pi)⁻¹ * (‖y - x‖ ^ 2)⁻¹ *
        (inner ℝ (1 : ℂ) (y - x) ^ 2 + inner ℝ Complex.I (y - x) ^ 2) := by ring
    _ = _ := by rw [hs, mul_assoc, inv_mul_cancel₀ hn, mul_one]

private lemma dipole_gradient_integral {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (x : ℂ) :
    (∫ y, planarDipoleKernel x 1 y * fderiv ℝ f y 1) +
      (∫ y, planarDipoleKernel x Complex.I y * fderiv ℝ f y Complex.I) = -f x := by
  have hc (b : ℂ) : HasCompactSupport (linearTest x b f) := hfc.mul_left
  have h1 := dipole_test (linearTest_contDiff hf x 1) (hc 1) x 1
  have hI := dipole_test (linearTest_contDiff hf x Complex.I) (hc Complex.I) x Complex.I
  have hg (b : ℂ) := dipole_mul_integrable (directional_contDiff hf b).continuous
    (directional_compact hfc b) x b
  have hgs : Integrable (fun y ↦ planarDipoleKernel x 1 y * fderiv ℝ f y 1 +
      planarDipoleKernel x Complex.I y * fderiv ℝ f y Complex.I) := (hg 1).add (hg Complex.I)
  obtain ⟨hl, hlc⟩ := laplacian_continuous_compact hf hfc
  have hli := hl.integrable_of_hasCompactSupport (μ := volume) hlc
  have he :
      (∫ y, planarDipoleKernel x 1 y * (-Δ (linearTest x 1 f) y) +
        planarDipoleKernel x Complex.I y * (-Δ (linearTest x Complex.I f) y)) =
      ∫ y, -(2 * Real.pi)⁻¹ * Δ f y - 2 *
        (planarDipoleKernel x 1 y * fderiv ℝ f y 1 +
          planarDipoleKernel x Complex.I y * fderiv ℝ f y Complex.I) := by
    apply integral_congr_ae
    filter_upwards [volume.ae_ne x] with y hy
    rw [linearTest_laplacian hf, linearTest_laplacian hf]
    calc
      _ = -(planarDipoleKernel x 1 y * inner ℝ 1 (y - x) +
          planarDipoleKernel x Complex.I y * inner ℝ Complex.I (y - x)) * Δ f y -
          2 * (planarDipoleKernel x 1 y * fderiv ℝ f y 1 +
            planarDipoleKernel x Complex.I y * fderiv ℝ f y Complex.I) := by ring
      _ = _ := by rw [dipole_trace x y hy]
  rw [integral_add h1.1 hI.1, h1.2, hI.2,
    linearTest_deriv hf, linearTest_deriv hf] at he
  simp only [sub_self, inner_zero_right, zero_mul, add_zero,
    real_inner_self_eq_norm_sq, norm_one, Complex.norm_I, one_pow, one_mul] at he
  rw [integral_sub (hli.const_mul (-(2 * Real.pi)⁻¹)) (hgs.const_mul 2),
    integral_const_mul, integral_laplacian_zero hf hfc, mul_zero,
    integral_const_mul, integral_add (hg 1) (hg Complex.I)] at he
  linarith

private lemma log_fundamental {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (x : ℂ) :
    (∫ y, planarLogarithmicKernel x y * (-Δ f y)) = f x := by
  have hi (b : ℂ) := log_mul_integrable
    (directional_contDiff (directional_contDiff hf b) b).continuous
    (directional_compact (directional_compact hfc b) b) x
  simp_rw [mul_neg, integral_neg, laplacian_directional hf, mul_add]
  rw [integral_add (hi 1) (hi Complex.I),
    log_ibp (directional_contDiff hf 1) (directional_compact hfc 1),
    log_ibp (directional_contDiff hf Complex.I) (directional_compact hfc Complex.I),
    dipole_gradient_integral hf hfc, neg_neg]

/-- The genuine planar logarithmic fundamental solution is locally L² and has
the value and first-derivative identities on every smooth compact test. -/
theorem planar_logarithmicKernel_testIdentities (x : ℂ) :
    (∀ R : ℝ, MemLp (planarLogarithmicKernel x) 2
      (volume.restrict (Metric.closedBall x R))) ∧
    ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Integrable (fun y ↦ planarLogarithmicKernel x y * (-Δ f y)) ∧
      (∫ y, planarLogarithmicKernel x y * (-Δ f y)) = f x ∧
      ∀ b : ℂ,
        Integrable (fun y ↦ planarLogarithmicKernel x y * fderiv ℝ f y b) ∧
        Integrable (fun y ↦ planarDipoleKernel x b y * f y) ∧
        (∫ y, planarLogarithmicKernel x y * fderiv ℝ f y b) =
          ∫ y, planarDipoleKernel x b y * f y := by
  refine ⟨fun R ↦ (log_norm_memLp x R).const_mul (-(2 * Real.pi)⁻¹), ?_⟩
  intro f hf hfc
  obtain ⟨hl, hlc⟩ := laplacian_continuous_compact hf hfc
  refine ⟨log_mul_integrable hl.neg hlc.neg x, log_fundamental hf hfc x, ?_⟩
  intro b
  exact ⟨log_mul_integrable (directional_contDiff hf b).continuous (directional_compact hfc b) x,
    dipole_mul_integrable hf.continuous hfc x b, log_ibp hf hfc x b⟩

end CriticalPoint
