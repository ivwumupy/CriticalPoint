module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-! Spatial derivatives of the angular projection used in Lemma A.10. -/

@[expose] public noncomputable section
open Complex MeasureTheory Set Filter
open scoped ContDiff Topology Real
namespace CriticalPoint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def spatialD (f : ℂ × ℝ → F) (p : ℂ × ℝ) :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)

private theorem spatialD_smooth (f : ℂ × ℝ → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (spatialD f) := by
  exact (hf.fderiv_right (by simp)).clm_comp contDiff_const

private theorem spatialD_spec (f : ℂ × ℝ → F) (hf : ContDiff ℝ ∞ f) (x : ℂ) (t : ℝ) :
    HasFDerivAt (fun y ↦ f (y,t)) (spatialD f (x,t)) x :=
  ((hf.differentiable (by simp) _).hasFDerivAt).comp x (hasFDerivAt_prodMk_left x t)

private theorem interval_spatialD (f : ℂ × ℝ → F) (hf : ContDiff ℝ ∞ f)
    (a b : ℝ) (x : ℂ) :
    HasFDerivAt (fun y ↦ ∫ t in a..b, f (y,t)) (∫ t in a..b, spatialD f (x,t)) x := by
  have hd := (spatialD_smooth f hf).continuous
  have hF (y : ℂ) : Continuous (fun t ↦ f (y,t)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := a) (b := b)))
    |>.exists_bound_of_continuousOn hd.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y ↦ (hF y).aestronglyMeasurable) ((hF x).intervalIntegrable _ _)
    ((hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    _ (intervalIntegrable_const (c := B))
  · exact Eventually.of_forall fun t y _ ↦ spatialD_spec f hf y t
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht y hy
    exact hB (y,t) ⟨hy, uIoc_subset_uIcc ht⟩

private theorem interval_spatial_smooth (f : ℂ × ℝ → F) (hf : ContDiff ℝ ∞ f) (a b : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ ∫ t in a..b, f (x,t)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
      (interval_spatialD f hf a b x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (interval_spatialD f hf a b x).differentiableAt, by simp, ?_⟩
    rw [funext fun x ↦ (interval_spatialD f hf a b x).fderiv]
    exact ih (spatialD f) (spatialD_smooth f hf)

/-- All spatial derivatives of a smooth two-variable family remain jointly smooth. -/
theorem joint_spatialJet_smooth (f : ℂ × ℝ → F) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ iteratedFDeriv ℝ n (fun y ↦ f (y,p.2)) p.1) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ ℂ F).symm.toContinuousLinearEquiv.contDiff.comp hf
  | succ n ih =>
    let J := fun p : ℂ × ℝ ↦ iteratedFDeriv ℝ n (fun y ↦ f (y,p.2)) p.1
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ ℂ) F).symm
    convert e.toContinuousLinearEquiv.contDiff.comp (spatialD_smooth J ih) using 1
    funext p
    change e (fderiv ℝ (fun y ↦ J (y,p.2)) p.1) = e (spatialD J p)
    rw [(spatialD_spec J ih p.1 p.2).fderiv]

private theorem jet_interval_integral [CompleteSpace F] (f : ℂ × ℝ → F) (hf : ContDiff ℝ ∞ f) (a b : ℝ)
    (n : ℕ) (x : ℂ) :
    iteratedFDeriv ℝ n (fun y ↦ ∫ t in a..b, f (y,t)) x =
      ∫ t in a..b, iteratedFDeriv ℝ n (fun y ↦ f (y,t)) x := by
  induction n generalizing x with
  | zero =>
    exact ((continuousMultilinearCurryFin0 ℝ ℂ F).symm.toLinearIsometry.intervalIntegral_comp_comm
      (fun t ↦ f (x,t))).symm
  | succ n ih =>
    let J := fun p : ℂ × ℝ ↦ iteratedFDeriv ℝ n (fun y ↦ f (y,p.2)) p.1
    have hJ := joint_spatialJet_smooth f hf n
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ ℂ) F).symm
    change e (fderiv ℝ (iteratedFDeriv ℝ n (fun y ↦ ∫ t in a..b, f (y,t))) x) = _
    rw [funext ih, (interval_spatialD J hJ a b x).fderiv]
    trans ∫ t in a..b, e (spatialD J (x,t))
    · exact (e.toLinearIsometry.intervalIntegral_comp_comm (fun t ↦ spatialD J (x,t))).symm
    apply intervalIntegral.integral_congr
    intro t _
    change e (spatialD J (x,t)) = e (fderiv ℝ (fun y ↦ J (y,t)) x)
    rw [(spatialD_spec J hJ x t).fderiv]

/-- Fourier projection of a spatial function under the rotations of its argument. -/
def angularProjector (U : ℂ → ℂ) (m : ℤ) (x : ℂ) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (fun t ↦ U (x * exp (t * I))) m

private def rotationWeight (m : ℤ) (t : ℝ) : ℂ :=
  fourier (-m) (t : AddCircle (2 * π))

private theorem rotationWeight_smooth (m : ℤ) : ContDiff ℝ ∞ (rotationWeight m) := by
  change ContDiff ℝ ∞ (fun t : ℝ ↦ fourier (-m) (t : AddCircle (2 * π)))
  simp_rw [fourier_coe_apply]
  have hor : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := ofRealCLM.contDiff
  fun_prop

private def rotatedIntegrand (U : ℂ → ℂ) (m : ℤ) (p : ℂ × ℝ) : ℂ :=
  rotationWeight m p.2 • U (p.1 * exp (p.2 * I))

private theorem rotatedIntegrand_smooth {U : ℂ → ℂ} (hU : ContDiff ℝ ∞ U) (m : ℤ) :
    ContDiff ℝ ∞ (rotatedIntegrand U m) := by
  unfold rotatedIntegrand
  apply ((rotationWeight_smooth m).comp contDiff_snd).smul
  have hor : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := ofRealCLM.contDiff
  fun_prop

private theorem angularProjector_eq_interval (U : ℂ → ℂ) (m : ℤ) :
    angularProjector U m = (1 / (2 * π) : ℝ) • (fun x ↦
      ∫ t in 0..2 * π, rotatedIntegrand U m (x,t)) := by
  funext x
  simp only [angularProjector, fourierCoeffOn_eq_integral, Pi.smul_apply,
    rotatedIntegrand, rotationWeight, fourier_coe_apply, sub_zero]

theorem angularProjector_contDiff {U : ℂ → ℂ} (hU : ContDiff ℝ ∞ U) (m : ℤ) :
    ContDiff ℝ ∞ (angularProjector U m) := by
  rw [angularProjector_eq_interval]
  exact (interval_spatial_smooth _ (rotatedIntegrand_smooth hU m) 0 (2 * π)).const_smul
    (1 / (2 * π) : ℝ)

/-- The spatial jet of an angular projection is the angular Fourier coefficient of
the corresponding spatial jet of the rotated function. -/
theorem iteratedFDeriv_angularProjector {U : ℂ → ℂ} (hU : ContDiff ℝ ∞ U)
    (m : ℤ) (n : ℕ) (x : ℂ) :
    iteratedFDeriv ℝ n (angularProjector U m) x =
      fourierCoeffOn Real.two_pi_pos
        (fun t ↦ iteratedFDeriv ℝ n (fun y : ℂ ↦ U (y * exp (t * I))) x) m := by
  have hi := rotatedIntegrand_smooth hU m
  rw [angularProjector_eq_interval, iteratedFDeriv_const_smul_apply
    ((interval_spatial_smooth _ hi _ _).contDiffAt.of_le (by simp)),
    jet_interval_integral _ hi, fourierCoeffOn_eq_integral, sub_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [rotatedIntegrand, rotationWeight, fourier_coe_apply]
  exact iteratedFDeriv_const_smul_apply' (𝕜 := ℝ)
    ((hU.comp (contDiff_id.mul contDiff_const)).contDiffAt.of_le (by simp))

end CriticalPoint
