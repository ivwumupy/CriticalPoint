module

public import CriticalPoint.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
# Shrinking planar cutoffs with uniformly bounded derivative energy

Rescaling a fixed smooth bump gives cutoffs equal to one near a marked point,
supported in shrinking disks, whose derivative L2 norms are independent of
scale. Translation invariance and two-dimensional Haar scaling prove the
energy identity. These cutoffs remove finite singularities of a fixed L2
field: its L2 mass on their shrinking supports tends to zero.
-/

public section
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CriticalPoint
namespace PlanarShrinkingCutoff

private def base : ContDiffBump (0 : Plane) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
private def scale (n : ℕ) : ℝ := n + 1
private def cutoff (p : Plane) (n : ℕ) (x : Plane) : ℝ := base (scale n • (x - p))

private lemma scale_pos (n : ℕ) : 0 < scale n := by dsimp [scale]; positivity

private lemma cutoff_smooth (p : Plane) (n : ℕ) : ContDiff ℝ ∞ (cutoff p n) :=
  base.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

private lemma cutoff_zero (p : Plane) (n : ℕ) {x : Plane}
    (hx : (scale n)⁻¹ ≤ dist x p) : cutoff p n x = 0 := by
  apply base.zero_of_le_dist
  change 1 ≤ dist (scale n • (x - p)) 0
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos n), ← dist_eq_norm]
  have h := mul_le_mul_of_nonneg_left hx (scale_pos n).le
  rwa [mul_inv_cancel₀ (scale_pos n).ne'] at h

private lemma cutoff_support (p : Plane) (n : ℕ) :
    tsupport (cutoff p n) ⊆ closedBall p (scale n)⁻¹ := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have hr : (scale n)⁻¹ ≤ dist x p := le_of_lt (not_le.mp hn)
  exact hx (cutoff_zero p n hr)

private lemma cutoff_compact (p : Plane) (n : ℕ) : HasCompactSupport (cutoff p n) :=
  (isCompact_closedBall p _).of_isClosed_subset (isClosed_tsupport _) (cutoff_support p n)

private lemma cutoff_one (p : Plane) (n : ℕ) : cutoff p n =ᶠ[𝓝 p] 1 := by
  have hc : Tendsto (fun x : Plane ↦ scale n • (x - p)) (𝓝 p) (𝓝 0) := by
    have h : Continuous (fun x : Plane ↦ scale n • (x - p)) :=
      by fun_prop
    simpa only [ContinuousAt, sub_self, smul_zero] using (h.continuousAt : ContinuousAt _ p)
  exact hc.eventually base.eventuallyEq_one

private lemma cutoff_deriv (p : Plane) (n : ℕ) (x : Plane) :
    fderiv ℝ (cutoff p n) x = scale n • fderiv ℝ (base : Plane → ℝ) (scale n • (x - p)) := by
  change fderiv ℝ (fun y : Plane => base (scale n • (y - p))) x = _
  have hb : ContDiff ℝ ∞ (base : Plane → ℝ) := base.contDiff
  have h := ((hb.differentiable (by simp) _).hasFDerivAt.comp x
    (((hasFDerivAt_id x).sub_const p).const_smul (scale n))).fderiv
  simpa only [cutoff, Function.comp_def, Pi.smul_apply, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id, id_eq] using h

private lemma cutoff_energy (p : Plane) (n : ℕ) :
    (∫ x : Plane, ‖fderiv ℝ (cutoff p n) x‖ ^ 2) =
      ∫ x : Plane, ‖fderiv ℝ (base : Plane → ℝ) x‖ ^ 2 := by
  simp_rw [cutoff_deriv, norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos n), mul_pow]
  rw [integral_const_mul]
  rw [integral_sub_right_eq_self
    (fun x : Plane ↦ ‖fderiv ℝ (base : Plane → ℝ) (scale n • x)‖ ^ 2) p]
  rw [Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun x : Plane ↦ ‖fderiv ℝ (base : Plane → ℝ) x‖ ^ 2) (scale n)
    (hR := (scale_pos n).le)]
  simp only [Plane, finrank_euclideanSpace_fin, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (scale_pos n).ne'), one_mul]

private lemma cutoff_memLp (p : Plane) (n : ℕ) :
    MemLp (fderiv ℝ (cutoff p n)) 2 (volume : Measure Plane) :=
  ((cutoff_smooth p n).continuous_fderiv (by simp)).memLp_of_hasCompactSupport
    ((cutoff_compact p n).fderiv ℝ)

private lemma cutoff_eventually_zero (p x : Plane) (hx : x ≠ p) :
    ∀ᶠ n : ℕ in atTop, cutoff p n =ᶠ[𝓝 x] 0 := by
  have hr : Tendsto (fun n : ℕ ↦ (scale n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [scale, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  filter_upwards [hr.eventually (gt_mem_nhds (dist_pos.mpr hx))] with n hn
  filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hn]
    with y hy
  exact cutoff_zero p n (le_of_lt hy)

private lemma cutoff_norm (p : Plane) (n : ℕ) :
    eLpNorm (fderiv ℝ (cutoff p n)) 2 volume =
      ENNReal.ofReal ((∫ x : Plane, ‖fderiv ℝ (base : Plane → ℝ) x‖ ^ 2) ^ (2 : ℝ)⁻¹) := by
  rw [(cutoff_memLp p n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [cutoff_energy]

end PlanarShrinkingCutoff

/-- In the plane, smooth cutoffs around a point can have shrinking support and
uniformly bounded derivative L2 norm. They are identically one near the point,
and eventually identically zero near every other point. -/
theorem exists_planar_shrinking_cutoffs (p : Plane) :
    ∃ (χ : ℕ → Plane → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ n, ContDiff ℝ ∞ (χ n)) ∧
      (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ n, χ n =ᶠ[𝓝 p] 1) ∧
      (∀ n, tsupport (χ n) ⊆ closedBall p ((n : ℝ) + 1)⁻¹) ∧
      (∀ n, MemLp (fderiv ℝ (χ n)) 2 volume) ∧
      (∀ n, eLpNorm (fderiv ℝ (χ n)) 2 volume ≤ ENNReal.ofReal C) ∧
      (∀ x, x ≠ p → ∀ᶠ n in atTop, χ n =ᶠ[𝓝 x] 0) := by
  let C : ℝ :=
    (∫ x : Plane, ‖fderiv ℝ (PlanarShrinkingCutoff.base : Plane → ℝ) x‖ ^ 2) ^ (2 : ℝ)⁻¹
  refine ⟨PlanarShrinkingCutoff.cutoff p, C, ?_, PlanarShrinkingCutoff.cutoff_smooth p,
    ?_, PlanarShrinkingCutoff.cutoff_one p, PlanarShrinkingCutoff.cutoff_support p,
    PlanarShrinkingCutoff.cutoff_memLp p, ?_, PlanarShrinkingCutoff.cutoff_eventually_zero p⟩
  · exact Real.rpow_nonneg (integral_nonneg fun x ↦ sq_nonneg _) _
  · intro n x
    exact ⟨PlanarShrinkingCutoff.base.nonneg, PlanarShrinkingCutoff.base.le_one⟩
  · intro n
    exact (PlanarShrinkingCutoff.cutoff_norm p n).le

end CriticalPoint
