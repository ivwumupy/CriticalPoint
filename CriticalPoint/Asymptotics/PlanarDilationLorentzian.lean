module

public import CriticalPoint.Asymptotics.PlanarLimitLorentzian
public import CriticalPoint.Asymptotics.WavelengthSublevel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Scale invariance of the Lorentzian budget (6.5) for the normalized Helmholtz dilations. -/

public section
open Real MeasureTheory Filter Set
open scoped ContDiff Manifold Topology
namespace CriticalPoint

private theorem helmholtzEnergy_differentiable {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U) :
    Differentiable ℝ (helmholtzEnergy U) := by
  let G := fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ U z)
  have hG : ContDiff ℝ ∞ G := (InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff.comp
    (hU.fderiv_right (by simp))
  have hs : ContDiff ℝ ∞ (helmholtzEnergy U) := by
    apply (hU.pow 2).add
    simpa only [G, LinearIsometryEquiv.norm_map] using hG.norm_sq ℝ
  exact hs.differentiable (by simp)

/-- The density of the normalized dilated energy is exactly the original density
with its Lorentzian center translated. Totalized division makes this valid also at
zeros of the gradient. -/
private theorem dilated_lorentzian_density {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    {R : ℝ} (hR : 0 < R) (z : ℂ) :
    let E₀ := helmholtzEnergy U
    let m := diskMean (fun z ↦ log (E₀ z)) R
    let u := helmholtzDilation U R
    let E := fun y ↦ R^2 * u y^2 + ‖fderiv ℝ u y‖^2
    let V := fun y ↦ log (E y)
    E z / ‖fderiv ℝ u z‖^2 * ‖fderiv ℝ V z‖^2 / (1 + V z^2) =
      R^2 * (‖fderiv ℝ E₀ (R • z)‖^2 / (‖fderiv ℝ U (R • z)‖^2 * E₀ (R • z) *
        (1 + (log (E₀ (R • z)) - m)^2))) := by
  intro E₀ m u E V
  let b := exp (-m / 2)
  have hb : 0 < b := exp_pos _
  have hb2 : exp (-m) = b^2 := by rw [show -m = -m/2 + -m/2 by ring, exp_add]; ring
  have he (y : ℂ) : E y = b^2 * E₀ (R • y) :=
    (helmholtzDilation_energy U (hU.differentiable (by simp)) hR y).trans (by rw [← hb2])
  have hd : fderiv ℝ u z = b • fderiv ℝ U (R • z) := by
    have hf : DifferentiableAt ℝ (fun y : ℂ ↦ U (R • y)) z :=
      (hU.differentiable (by simp) (R • z)).comp z (differentiableAt_id.const_smul R)
    change fderiv ℝ (fun y : ℂ ↦ (b / R) * U (R • y)) z = _
    rw [fderiv_const_mul hf, fderiv_comp_smul, smul_smul, div_mul_cancel₀ _ hR.ne']
  by_cases haz : fderiv ℝ U (R • z) = 0
  · rw [hd, haz]
    simp
  have hEpos : 0 < E₀ (R • z) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr haz))
  have hE₀ : Differentiable ℝ E₀ := helmholtzEnergy_differentiable hU
  have hpos : ∀ᶠ y in 𝓝 z, 0 < E₀ (R • y) :=
    (hE₀.continuous.comp (continuous_const_smul R)).continuousAt.eventually (lt_mem_nhds hEpos)
  have heq : V =ᶠ[𝓝 z] fun y ↦ log (E₀ (R • y)) - m := hpos.mono fun y hy ↦
    log_helmholtzDilation_energy U (hU.differentiable (by simp)) hR hy.ne'
  have hf : fderiv ℝ V z = R • ((E₀ (R • z))⁻¹ • fderiv ℝ E₀ (R • z)) := by
    rw [heq.fderiv_eq, fderiv_sub_const]
    change fderiv ℝ (fun y : ℂ ↦ (Real.log ∘ E₀) (R • y)) z = _
    rw [fderiv_comp_smul, ((Real.hasDerivAt_log hEpos.ne').comp_hasFDerivAt _
      (hE₀ _).hasFDerivAt).fderiv]
  rw [he z, hd, hf, heq.self_of_nhds]
  simp only [norm_smul, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg hR.le,
    Real.norm_of_nonneg (inv_nonneg.mpr hEpos.le)]
  field_simp [hb.ne', norm_ne_zero_iff.mpr haz, hEpos.ne',
    show (1 : ℝ) + (log (E₀ (R • z)) - m)^2 ≠ 0 by positivity]

namespace SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The weighted Dirichlet integral on the entire plane is bounded independently
of the radius and of the normalizing disk mean. -/
theorem planar_dilation_lorentzian_bound_of_pointwise {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 ((U ∘ J) x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ (U ∘ J) x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (U ∘ J)) x))) :
    ∃ C : ℝ, 0 < C ∧ ∀ R > (0 : ℝ),
      let u := helmholtzDilation U R
      let E := fun y ↦ R^2 * u y^2 + ‖fderiv ℝ u y‖^2
      let V := fun y ↦ Real.log (E y)
      let H := fun z ↦ E z / ‖fderiv ℝ u z‖^2 * ‖fderiv ℝ V z‖^2 / (1 + V z^2)
      Integrable H ∧ (∫ z, H z) ≤ C := by
  obtain ⟨K,hK,hW⟩ := s.planar_limit_lorentzian_bound (U := U ∘ J) hφ
    ((hU.comp J.toContinuousLinearEquiv.contDiff).of_le (by simp)) hu hd hdd
  let E₀ := helmholtzEnergy U
  have heq : (fun x ↦ (U ∘ J) x^2 + ‖fderiv ℝ (U ∘ J) x‖^2) = E₀ ∘ J := by
    funext x
    rw [norm_fderiv_in_complex_coordinates]
    rfl
  refine ⟨K*Real.pi, mul_pos hK Real.pi_pos, ?_⟩
  intro R hR u E V H
  let m := diskMean (fun z ↦ log (E₀ z)) R
  let W := fun z ↦ ‖fderiv ℝ E₀ z‖^2 / (‖fderiv ℝ U z‖^2 * E₀ z * (1 + (log (E₀ z) - m)^2))
  obtain ⟨hi,hI⟩ := hW m 1 one_pos
  rw [heq] at hi hI
  simp only [norm_fderiv_in_complex_coordinates, Function.comp_apply, one_pow, div_one] at hi hI
  have hm := J.toMeasurableEquiv.measurableEmbedding
  have hWi : Integrable W := (J.measurePreserving.integrable_comp_emb hm).mp hi
  have hWb : (∫ z, W z) ≤ K*Real.pi := (J.measurePreserving.integral_comp hm W).symm.le.trans hI
  have hH : H = fun z ↦ R^2 * W (R • z) := funext (dilated_lorentzian_density hU hR)
  rw [hH, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume W R (hR := hR.le),
    Complex.finrank_real_complex, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hR.ne'), one_mul]
  exact ⟨((integrable_comp_smul_iff volume W hR.ne').mpr hWi).const_mul _, hWb⟩

/-- Lorentzian estimate for the complex wavelength limit in the coordinates of §7. -/
theorem planar_dilation_lorentzian_bound {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    (hj : ∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k (U ∘ J)) atTop K) :
    ∃ C : ℝ, 0 < C ∧ ∀ R > (0 : ℝ),
      let u := helmholtzDilation U R
      let E := fun y ↦ R^2 * u y^2 + ‖fderiv ℝ u y‖^2
      let V := fun y ↦ Real.log (E y)
      let H := fun z ↦ E z / ‖fderiv ℝ u z‖^2 * ‖fderiv ℝ V z‖^2 / (1 + V z^2)
      Integrable H ∧ (∫ z, H z) ≤ C := by
  have hD (x : Plane) := fderiv_limits_of_iteratedFDeriv x
    (fun k hk ↦ (hj {x} isCompact_singleton k hk).tendsto_at (mem_singleton x))
  exact s.planar_dilation_lorentzian_bound_of_pointwise hφ J hU
    (fun x ↦ (hu {x} isCompact_singleton).tendsto_at (mem_singleton x))
    (fun x ↦ (hD x).1) (fun x ↦ (hD x).2)

end SphereWavelengthSequence
end CriticalPoint
