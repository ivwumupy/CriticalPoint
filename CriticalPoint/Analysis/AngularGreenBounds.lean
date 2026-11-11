module

public import CriticalPoint.Analysis.AngularKernelRadialDecay
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! Regularity and exterior bounds of the angular kernels in the Green formula of §7.2. -/

public noncomputable section
open Real Complex MeasureTheory Set Filter
open scoped ContDiff Topology
namespace CriticalPoint

/-- The angular integral extends to an entire function of the radial variable. -/
theorem angularRecoveryKernel_contDiff (m j : ℤ) : ContDiff ℝ ∞ (angularRecoveryKernel m j) := by
  let k := m+j-3
  let J := besselJ (k : ℂ)
  let a := fun t : ℝ ↦ ((2 * Real.cos t : ℝ) : ℂ)
  let w := fun t : ℝ ↦ ((Real.sin t * Real.cos t ^ 2 * Real.cos (((m-j : ℤ) : ℝ)*t) : ℝ) : ℂ)
  let F (z : ℂ) (t : ℝ) := J (z * a t) * w t
  let D (z : ℂ) (t : ℝ) := deriv J (z * a t) * a t * w t
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hJ : Differentiable ℂ J := fun z ↦ (analyticAt_besselJ_int k (x := z)).differentiableAt
  have hF (z : ℂ) : Continuous (F z) := (hJ.continuous.comp (continuous_const.mul ha)).mul hw
  have hD : Continuous (Function.uncurry D) :=
    ((hJ.deriv.continuous.comp (continuous_fst.mul (ha.comp continuous_snd))).mul
      (ha.comp continuous_snd)).mul (hw.comp continuous_snd)
  have hd (z : ℂ) (t : ℝ) : HasDerivAt (fun x ↦ F x t) (D z t) z := by
    simpa [F,D] using (((hJ _).hasDerivAt.comp z ((hasDerivAt_id z).mul_const (a t))).mul_const (w t))
  let H (z : ℂ) := ∫ t in (0:ℝ)..π/2, F z t
  have hH : Differentiable ℂ H := by
    intro z
    obtain ⟨B,hB⟩ := ((isCompact_closedBall z 1).prod (isCompact_uIcc (a := 0) (b := π/2)))
      |>.exists_bound_of_continuousOn hD.continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds z zero_lt_one) (Eventually.of_forall fun x ↦ (hF x).aestronglyMeasurable)
      ((hF z).intervalIntegrable ..) (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun t ht x hx ↦ hB (x,t) ⟨hx,uIoc_subset_uIcc ht⟩)
      (intervalIntegrable_const (c := B)) (Eventually.of_forall fun t _ x _ ↦ hd x t)).2.differentiableAt
  have he : angularRecoveryKernel m j = fun r : ℝ ↦ 8 * H (r : ℂ) := by
    funext r
    rw [angularRecoveryKernel, show angularKernelProfile (m-j) =
      fun ρ ↦ ((ρ * Real.cos (((m-j:ℤ):ℝ) * Real.arccos (ρ/2)) : ℝ):ℂ) from rfl,
      hankelTransform_angularKernel]
    simp only [H,F,k,J,a,w, ← Complex.ofReal_mul, show ∀ t, r*(2*Real.cos t) = 2*r*Real.cos t by intro t; ring]
  rw [he]
  exact contDiff_const.mul ((hH.contDiff.restrict_scalars ℝ).comp ofRealCLM.contDiff)

/-- For fixed angular modes the kernel, its first derivative and its
Jacobian-weighted shifted Bessel operator all decay at least as fast as `r^(-3/2)`. -/
theorem angularRecoveryKernel_green_bounds (m j : ℤ) :
    let Z := angularRecoveryKernel m j
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r →
      ‖Z r‖ ≤ B*r^(-3/2 : ℝ) ∧ ‖deriv Z r‖ ≤ B*r^(-3/2 : ℝ) ∧
      ‖(r:ℂ)*deriv (deriv Z) r + deriv Z r + ((r:ℂ)*(4-((m+j-3:ℤ):ℂ)^2/(r:ℂ)^2))*Z r‖
        ≤ B*r^(-3/2 : ℝ) := by
  intro Z
  obtain ⟨C,hC,hv⟩ := angularRecoveryKernel_outer_value j
  obtain ⟨D,hD,hd⟩ := angularRecoveryKernel_outer_deriv j
  obtain ⟨H,hH,ho⟩ := angularRecoveryKernel_outer_radial j
  let b := (1+|(m:ℝ)|)
  let B := max (max (C*b^2) (D*b^2)) (H*b^3)
  have h₁ : C*b^2 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have h₂ : D*b^2 ≤ B := (le_max_right ..).trans (le_max_left ..)
  have h₃ : H*b^3 ≤ B := le_max_right .. 
  refine ⟨B, lt_of_lt_of_le (by dsimp [b]; positivity) h₁, fun r hr ↦ ?_⟩
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hp' : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hex : r^(-3/2 : ℝ) = (r*√r)⁻¹ := by
    rw [show (-3/2 : ℝ) = -(1 + 1/2) by norm_num, Real.rpow_neg hp.le,
      Real.rpow_add hp, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hex, ← div_eq_mul_inv]
  refine ⟨(hv m r hp).trans (by gcongr), (hd m r hr).trans (by gcongr), ?_⟩
  have he : (r:ℂ)*deriv (deriv Z) r + deriv Z r + ((r:ℂ)*(4-((m+j-3:ℤ):ℂ)^2/(r:ℂ)^2))*Z r =
      (r:ℂ)*(deriv (deriv Z) r + (r:ℂ)⁻¹ * deriv Z r + (4-((m+j-3:ℤ):ℂ)^2/(r:ℂ)^2)*Z r) := by
    field_simp
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  calc
    _ ≤ r*(H*b^3/(r^2*√r)) := mul_le_mul_of_nonneg_left (ho m r hp) hp.le
    _ = H*b^3/(r*√r) := by field_simp
    _ ≤ _ := by gcongr

end CriticalPoint
