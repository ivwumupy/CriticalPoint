module

public import CriticalPoint.Analysis.HelmholtzEnergyDilation
public import CriticalPoint.Asymptotics.PlanarDilationGradientBounds
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-! The weighted logarithmic derivative on the complex dilation disks in Proposition 6.7. -/

@[expose] public noncomputable section
open Real MeasureTheory Metric Filter Set
open scoped Topology ContDiff Manifold ENNReal
namespace CriticalPoint

/-- The length of the energy derivative divided by the speed and the energy's square root.
This is the weighted log-gradient in (6.5), extended by zero at a critical point. -/
def planarWeightedLogDerivative (u : ℂ → ℝ) (R : ℝ) (z : ℂ) : ℝ :=
  let E := fun y : ℂ ↦ R^2 * u y^2 + ‖fderiv ℝ u y‖^2
  ‖fderiv ℝ E z‖ / (‖fderiv ℝ u z‖ * sqrt (E z))

private theorem norm_derivative_comp_plane (J : ℂ ≃ₗᵢ[ℝ] Plane) (f : Plane → ℝ) (z : ℂ) :
    ‖fderiv ℝ (f ∘ J) z‖ = ‖fderiv ℝ f (J z)‖ := by
  change ‖fderiv ℝ (f ∘ J.toContinuousLinearEquiv) z‖ = _
  rw [J.toContinuousLinearEquiv.comp_right_fderiv]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ J

/-- The amplitude in the normalized eigenfunction cancels out of the weighted
logarithmic derivative, including on the zero set of the speed. -/
theorem planarWeightedLogDerivative_dilation (J : ℂ ≃ₗᵢ[ℝ] Plane)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U) {R : ℝ} (hR : 0 < R) (z : ℂ) :
    let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
    planarWeightedLogDerivative (helmholtzDilation (U ∘ J) R) R z =
      R * ‖fderiv ℝ E (R • J z)‖ / (‖fderiv ℝ U (R • J z)‖ * sqrt (E (R • J z))) := by
  intro E
  let V := U ∘ J
  let u := helmholtzDilation V R
  let m := diskMean (fun z ↦ log (helmholtzEnergy V z)) R
  let b := exp (-m / 2)
  have hb : 0 < b := exp_pos _
  have hb2 : exp (-m) = b^2 := by rw [show -m = -m/2 + -m/2 by ring, exp_add]; ring
  have hV : ContDiff ℝ ∞ V := hU.comp J.toContinuousLinearEquiv.contDiff
  have he : helmholtzEnergy V = E ∘ J := by
    funext y
    simp only [V, helmholtzEnergy, norm_derivative_comp_plane]
    rfl
  have hs : ContDiff ℝ ∞ E := (SphereWavelengthSequence.planar_energy_calculus hU).1
  let T (y : ℂ) := R^2 * u y^2 + ‖fderiv ℝ u y‖^2
  have heq : T = fun y : ℂ ↦ b^2 * (E ∘ J) (R • y) := funext (fun y ↦
    (helmholtzDilation_energy V (hV.differentiable (by simp)) hR y).trans
      (by change exp (-m) * _ = _; rw [hb2, he]))
  have hd : fderiv ℝ u z = b • fderiv ℝ V (R • z) := by
    have hf : DifferentiableAt ℝ (fun y : ℂ ↦ V (R • y)) z :=
      (hV.differentiable (by simp) _).comp z (differentiableAt_id.const_smul R)
    change fderiv ℝ (fun y : ℂ ↦ (b / R) * V (R • y)) z = _
    rw [fderiv_const_mul hf, fderiv_comp_smul, smul_smul, div_mul_cancel₀ _ hR.ne']
  have hcomp : DifferentiableAt ℝ (fun y : ℂ ↦ (E ∘ J) (R • y)) z :=
    ((hs.comp J.contDiff).differentiable (by simp) _).comp z (differentiableAt_id.const_smul R)
  have hT : ‖fderiv ℝ T z‖ = b^2 * (R * ‖fderiv ℝ E (R • J z)‖) := by
    rw [heq, fderiv_const_mul hcomp, fderiv_comp_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hR.le,
      norm_derivative_comp_plane, J.map_smul]
  change ‖fderiv ℝ T z‖ / (‖fderiv ℝ u z‖ * sqrt (T z)) = _
  rw [hT, congrFun heq z, hd, norm_smul, Real.norm_of_nonneg hb.le,
    show ‖fderiv ℝ V (R • z)‖ = _ from norm_derivative_comp_plane J U _, J.map_smul,
    sqrt_mul (sq_nonneg b), sqrt_sq hb.le]
  simp only [Function.comp_apply, J.map_smul]
  rw [show b * ‖fderiv ℝ U (R • J z)‖ * (b * sqrt (E (R • J z))) =
      b^2 * (‖fderiv ℝ U (R • J z)‖ * sqrt (E (R • J z))) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hb.ne')]

/-- At every point the unweighted derivative is dominated by the weighted length.
Subtracting the normalizing disk mean has no effect on the estimate. -/
theorem norm_centered_dilation_derivative_le (J : ℂ ≃ₗᵢ[ℝ] Plane)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U) {R : ℝ} (hR : 0 < R) (m : ℝ) (z : ℂ) :
    ‖fderiv ℝ (fun y : ℂ ↦ log (helmholtzEnergy (U ∘ J) (R • y)) - m) z‖ ≤
      planarWeightedLogDerivative (helmholtzDilation (U ∘ J) R) R z := by
  let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
  let x := R • J z
  have he : helmholtzEnergy (U ∘ J) = E ∘ J := by
    funext y
    simp only [helmholtzEnergy, norm_derivative_comp_plane]
    rfl
  obtain ⟨hs,hzero⟩ := SphereWavelengthSequence.planar_energy_calculus hU
  have hnon (x : Plane) : 0 ≤ E x := by dsimp [E]; positivity
  let V := fun x : Plane ↦ log (E x)
  have hd : ‖fderiv ℝ (fun y : ℂ ↦ log (helmholtzEnergy (U ∘ J) (R • y)) - m) z‖ =
      R * ((E x)⁻¹ * ‖fderiv ℝ E x‖) := by
    rw [he, fderiv_sub_const]
    change ‖fderiv ℝ (fun y : ℂ ↦ (V ∘ J) (R • y)) z‖ = _
    rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg hR.le, norm_derivative_comp_plane,
      J.map_smul, show fderiv ℝ V x = _ from fderiv_log_nonnegative (hs.differentiable (by simp)) hnon x,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hnon x))]
  rw [hd, planarWeightedLogDerivative_dilation J hU hR]
  change R * ((E x)⁻¹ * ‖fderiv ℝ E x‖) ≤ R * ‖fderiv ℝ E x‖ / (‖fderiv ℝ U x‖ * sqrt (E x))
  by_cases hz : fderiv ℝ U x = 0
  · have hEz : fderiv ℝ E x = 0 := hzero _ hz
    simp [hEz, hz]
  have hpos : 0 < E x := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  have hk : ‖fderiv ℝ U x‖ ≤ sqrt (E x) := by
    rw [← sqrt_sq (norm_nonneg (fderiv ℝ U x))]
    exact sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg (U x)))
  have hle : ‖fderiv ℝ U x‖ * sqrt (E x) ≤ E x := by
    simpa only [← sq, sq_sqrt hpos.le] using mul_le_mul_of_nonneg_right hk (sqrt_nonneg (E x))
  rw [show R * ((E x)⁻¹ * ‖fderiv ℝ E x‖) = R * ‖fderiv ℝ E x‖ / E x by ring]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos (norm_pos_iff.mpr hz) (sqrt_pos.mpr hpos)) hle

private theorem complex_gradient_of_plane_bound (J : ℂ ≃ₗᵢ[ℝ] Plane) {U : Plane → ℝ}
    (hU : ContDiff ℝ ∞ U) (r : ℝ) {R : ℝ} (hR : 0 < R) {p B : ℝ≥0∞}
    (hB : B ≠ ⊤)
    (h : let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
      eLpNorm (fun x : Plane ↦ R * ‖fderiv ℝ E (R • x)‖ /
        (‖fderiv ℝ U (R • x)‖ * sqrt (E (R • x)))) p (volume.restrict (ball 0 r)) ≤ B) :
    let u := helmholtzDilation (U ∘ J) R
    let μ := volume.restrict (ball (0 : ℂ) r)
    MemLp (planarWeightedLogDerivative u R) p μ ∧ eLpNorm (planarWeightedLogDerivative u R) p μ ≤ B ∧
      ∀ m : ℝ, eLpNorm (fderiv ℝ (fun z : ℂ ↦ log (helmholtzEnergy (U ∘ J) (R • z)) - m)) p μ ≤ B := by
  intro u μ
  let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
  let F (x : Plane) := R * ‖fderiv ℝ E (R • x)‖ / (‖fderiv ℝ U (R • x)‖ * sqrt (E (R • x)))
  have heq : planarWeightedLogDerivative u R = F ∘ J :=
    funext (planarWeightedLogDerivative_dilation J hU hR)
  have hpre : J ⁻¹' ball (0 : Plane) r = ball (0 : ℂ) r := by ext; simp [mem_ball]
  have hmp : MeasurePreserving J μ (volume.restrict (ball (0 : Plane) r)) := by
    change MeasurePreserving J (volume.restrict (ball (0 : ℂ) r)) _
    rw [← hpre]
    exact J.measurePreserving.restrict_preimage measurableSet_ball
  have hme : Measurable F := by
    have H := (SphereWavelengthSequence.planar_energy_calculus hU).1
    dsimp only [F]
    exact (measurable_const.mul (((measurable_fderiv ℝ E).norm).comp (continuous_const_smul R).measurable)).div
      ((((measurable_fderiv ℝ U).norm).comp (continuous_const_smul R).measurable).mul
        (continuous_sqrt.measurable.comp (H.continuous.measurable.comp (continuous_const_smul R).measurable)))
  have hW : eLpNorm (planarWeightedLogDerivative u R) p μ ≤ B := by
    rw [heq, eLpNorm_comp_measurePreserving hme.aestronglyMeasurable hmp]
    exact h
  refine ⟨hW.trans_lt hB.lt_top, hW, fun m ↦ ?_⟩
  exact (eLpNorm_mono_real (measurable_fderiv ℝ _).aestronglyMeasurable
    (norm_centered_dilation_derivative_le J hU hR m)).trans hW

namespace SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The weighted and ordinary logarithmic gradients of the normalized dilations
have uniformly bounded three-halves norms on each fixed complex disk. -/
theorem complex_dilation_gradient_bounds {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (J : ℂ ≃ₗᵢ[ℝ] Plane) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ R > (0 : ℝ),
      let u := helmholtzDilation (U ∘ J) R
      let μ := volume.restrict (ball (0 : ℂ) r)
      MemLp (planarWeightedLogDerivative u R) (3/2) μ ∧
        eLpNorm (planarWeightedLogDerivative u R) (3/2) μ ≤ ENNReal.ofReal C ∧
        ∀ m : ℝ, eLpNorm (fderiv ℝ (fun z : ℂ ↦ log (helmholtzEnergy (U ∘ J) (R • z)) - m))
          (3/2) μ ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,h⟩ := s.planar_dilation_weighted_gradient_bound hφ hU hu hd hdd r hr
  exact ⟨C,hC,fun R hR ↦ complex_gradient_of_plane_bound J hU r hR ENNReal.ofReal_ne_top (h R hR)⟩

end SphereWavelengthSequence
end CriticalPoint
