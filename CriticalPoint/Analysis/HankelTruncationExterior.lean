module

public import CriticalPoint.Analysis.InfiniteHankelEnergy
import CriticalPoint.Analysis.RaisedPolarSquare
import CriticalPoint.Analysis.AngularGreenBounds
public import CriticalPoint.Analysis.HelmholtzEnergyDilation
public import CriticalPoint.Analysis.HelmholtzAngularODE
import CriticalPoint.Analysis.HankelAnnularGreen
import Mathlib.Tactic

/-! The exterior integral of a sharp Fourier–Bessel truncation in (7.6). -/

public noncomputable section
open Complex Filter MeasureTheory Set
open scoped ContDiff Topology
namespace CriticalPoint

private theorem hankel_exterior_measure {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℂ}
    (hf : Integrable f hankelMeasure) :
    IntegrableOn (fun r : ℝ ↦ (r : ℂ)*f r) (Ioi R) ∧
      (∫ r in Ioi R, f r ∂hankelMeasure) = ∫ r in Ioi R, (r : ℂ)*f r := by
  have hsub : Ioi R ⊆ Ioi 0 := Ioi_subset_Ioi hR
  have hI : IntegrableOn f (Ioi R) hankelMeasure := hf.integrableOn
  rw [IntegrableOn, hankelMeasure, restrict_withDensity measurableSet_Ioi,
    integrable_withDensity_iff_integrable_smul' ENNReal.measurable_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr hsub] at hI
  have he : (fun r : ℝ ↦ (ENNReal.ofReal r).toReal • f r) =ᵐ[volume.restrict (Ioi R)]
      fun r ↦ (r : ℂ)*f r := (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ by
    simp only [ENNReal.toReal_ofReal (hR.trans (le_of_lt hr)), Complex.real_smul]
  refine ⟨hI.congr he, ?_⟩
  rw [hankelMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul
    ENNReal.measurable_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _
    measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr hsub]
  exact integral_congr_ae he

private theorem exterior_green_estimate {R A B : ℝ} (hR : 1 ≤ R) (hA : 0 ≤ A)
    {f F Z V : ℝ → ℂ}
    (hf : Integrable f hankelMeasure)
    (hF : ∀ r ≥ R, ContDiffAt ℝ ∞ F r) (hZ : ContDiff ℝ ∞ Z) (hV : ContinuousOn V (Ici R))
    (heq : ∀ r ≥ R, ((r:ℂ)*deriv (deriv F) r + deriv F r + V r*F r)*Z r =
      2*((r:ℂ)*f r))
    (hsize : ∀ r ≥ R, ‖F r‖ ≤ A*r^(1/4:ℝ) ∧ ‖deriv F r‖ ≤ A*r^(1/4:ℝ))
    (hker : ∀ r ≥ R, ‖Z r‖ ≤ B*r^(-3/2:ℝ) ∧ ‖deriv Z r‖ ≤ B*r^(-3/2:ℝ) ∧
      ‖(r:ℂ)*deriv (deriv Z) r + deriv Z r + V r*Z r‖ ≤ B*r^(-3/2:ℝ)) :
    ‖∫ r in Ioi R, f r ∂hankelMeasure‖ ≤ 3*A*B*R^(-1/4:ℝ) := by
  obtain ⟨hi, hmeas⟩ := hankel_exterior_measure (zero_le_one.trans hR) hf
  let G := fun r : ℝ ↦ ((r:ℂ)*deriv (deriv F) r + deriv F r + V r*F r)*Z r
  have hcongr : G =ᵐ[volume.restrict (Ioi R)] fun r : ℝ ↦ (2:ℂ)*((r:ℂ)*f r) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ heq _ (le_of_lt hr)
  have hFi (r : ℝ) (hr : R ≤ r) := (hF r hr).derivWithin (m := ∞) (by simp)
  have hZi := (contDiff_infty_iff_deriv.mp hZ).2
  have h := norm_integral_Ioi_radial_green hR hA
    (fun r hr ↦ ((hF r hr).differentiableAt (by simp)).hasDerivAt)
    (fun r hr ↦ ((hFi r hr).differentiableAt (by simp)).hasDerivAt)
    (fun r _ ↦ (hZ.differentiable (by simp) r).hasDerivAt)
    (fun r _ ↦ (hZi.differentiable (by simp) r).hasDerivAt)
    (fun r hr ↦ ((hFi r hr).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt)
    (contDiff_infty_iff_deriv.mp hZi).2.continuous.continuousOn hV
    ((hi.const_mul (2:ℂ)).congr hcongr.symm) hsize
    (fun r hr ↦ ⟨(hker r hr).1,(hker r hr).2.1⟩) (fun r hr ↦ (hker r hr).2.2)
  change ‖∫ r in Ioi R, G r‖ ≤ _ at h
  rw [integral_congr_ae hcongr, integral_const_mul,norm_mul,Complex.norm_two] at h
  rw [hmeas]
  linarith

private theorem circle_energy_quarter_bound {U : ℂ → ℝ} (hU : ContDiff ℝ 1 U) {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ z, helmholtzEnergy U z ≤ B*(1+‖z‖)^(1/4:ℝ))
    {r : ℝ} (hr : 1 ≤ r) :
    Real.circleAverage (fun z ↦ U z^2 + ‖fderiv ℝ U z‖^2) 0 r ≤
      (B*(2:ℝ)^(1/4:ℝ))*r^(1/4:ℝ) := by
  have hE := (hU.continuous.pow 2).add ((hU.continuous_fderiv (by simp)).norm.pow 2)
  apply Real.circleAverage_mono_on_of_le_circle hE.continuousOn.circleIntegrable'
  intro z hz
  have hz' : ‖z‖ = r := by simpa [Metric.mem_sphere,abs_of_nonneg (zero_le_one.trans hr)] using hz
  apply (hg z).trans
  rw [hz',mul_assoc, ← Real.mul_rpow (by norm_num) (zero_le_one.trans hr)]
  gcongr
  linarith


/-- Uniform exterior control of the sharp truncations of the squared energy.
The estimate is the finite-truncation tail in (7.6), after the radial measure is written as
`r dr` and the Green identity is applied to the raised coefficient. -/
theorem finite_radialRecoveryIntegral_exterior
    {U : ℂ → ℝ} (hU : ContDiff ℝ 1 U)
    {c : ℤ → ℂ} (hc : ∀ m r, 0 ≤ r → angularFourierMode U m r = c m * besselJ m r)
    (hsym : ∀ m, c (-m) = (-1 : ℂ)^m * star (c m))
    {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ z, helmholtzEnergy U z ≤ B*(1+‖z‖)^(1/4:ℝ))
    (m j : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ S : Finset ℤ,
      ‖∫ r in Ioi R,
        radialRecoveryIntegrand (finitePolarEnergyCoeff S c (m+j-4)) m j r
          ∂hankelMeasure‖ ≤ C*R^(-1/4:ℝ) := by
  let k : ℤ := m+j-4
  let A : ℝ := B*(2:ℝ)^(1/4:ℝ)
  obtain ⟨K,hK,hgreen⟩ := angularRecoveryKernel_green_bounds m j
  let D : ℝ := 10+(‖(k:ℂ)‖+1)*(2+‖(k:ℂ)‖)
  have hDA : 0 ≤ D*A := by dsimp [D,A]; positivity
  refine ⟨3*(D*A)*K, by positivity, fun R hR S ↦ ?_⟩
  have hcircle (r : ℝ) (hr : 1 ≤ r) :
      Real.circleAverage (fun z ↦ U z^2 + ‖fderiv ℝ U z‖^2) 0 r ≤ A*r^(1/4:ℝ) := by
    dsimp [A]
    exact circle_energy_quarter_bound hU hB hg hr
  have hcoef (r : ℝ) (hr : 1 ≤ r) :
      ‖finitePolarSquareCoeff S c k r‖ ≤ A*r^(1/4:ℝ) ∧
      ‖deriv (finitePolarSquareCoeff S c k) r‖ ≤ 2*(A*r^(1/4:ℝ)) ∧
      ‖finitePolarEnergyCoeff S c k r‖ ≤ 3*(A*r^(1/4:ℝ)) := by
    obtain ⟨h0,h1,h2⟩ := finitePolarCoefficients_le_circle_energy hU hc hsym S k
      (zero_lt_one.trans_le hr)
    exact ⟨h0.trans (hcircle r hr), h1.trans (mul_le_mul_of_nonneg_left (hcircle r hr) (by norm_num)),
      h2.trans (mul_le_mul_of_nonneg_left (hcircle r hr) (by norm_num))⟩
  let F := raisedPolarSquare S c k
  let Z := angularRecoveryKernel m j
  let V : ℝ → ℂ := fun r ↦ (r:ℂ)*(4 - ((k:ℂ)+1)^2/(r:ℂ)^2)
  have hF (r : ℝ) (hr : R ≤ r) : ContDiffAt ℝ ∞ F r :=
    raisedPolarSquare_contDiffAt S c k (by linarith [hR,hr])
  have hZ : ContDiff ℝ ∞ Z := angularRecoveryKernel_contDiff m j
  have hV : ContinuousOn V (Ici R) := by
    refine Complex.continuous_ofReal.continuousOn.mul
      (continuousOn_const.sub (continuousOn_const.div
        (Complex.continuous_ofReal.pow 2).continuousOn ?_))
    intro r hr
    exact pow_ne_zero _ (ofReal_ne_zero.mpr (zero_lt_one.trans_le (hR.trans hr)).ne')
  have hsize (r : ℝ) (hr : R ≤ r) :
      ‖F r‖ ≤ (10+(‖(k:ℂ)‖+1)*(2+‖(k:ℂ)‖))*A*r^(1/4:ℝ) ∧
      ‖deriv F r‖ ≤ (10+(‖(k:ℂ)‖+1)*(2+‖(k:ℂ)‖))*A*r^(1/4:ℝ) := by
    have hr1 : 1 ≤ r := hR.trans hr
    obtain ⟨h0,h1,h2⟩ := hcoef r hr1
    simpa only [F,mul_assoc] using raisedPolarSquare_bounds S c k hr1 h0 h1 h2
  have hker (r : ℝ) (hr : R ≤ r) :
      ‖Z r‖ ≤ K*r^(-3/2:ℝ) ∧ ‖deriv Z r‖ ≤ K*r^(-3/2:ℝ) ∧
      ‖(r:ℂ)*deriv (deriv Z) r + deriv Z r + V r*Z r‖ ≤ K*r^(-3/2:ℝ) := by
    have hr1 : 1 ≤ r := hR.trans hr
    have hk : (k:ℂ)+1 = (m+j-3:ℤ) := by dsimp [k]; push_cast; ring
    simpa only [Z,V,hk] using hgreen r hr1
  have heq (r : ℝ) (hr : R ≤ r) :
      ((r:ℂ)*deriv (deriv F) r + deriv F r + V r*F r)*Z r =
        2*((r:ℂ)*radialRecoveryIntegrand (finitePolarEnergyCoeff S c k) m j r) := by
    have ho := raisedPolarSquare_ode S c k (by linarith [hR,hr])
    have hr' : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans_le (hR.trans hr)).ne'
    change ((r:ℂ)*deriv (deriv F) r + deriv F r +
      ((r:ℂ)*(4-((k:ℂ)+1)^2/(r:ℂ)^2))*F r)*Z r =
      2*((r:ℂ)*((deriv (finitePolarEnergyCoeff S c k) r - (k:ℂ)/r * finitePolarEnergyCoeff S c k r)*Z r))
    calc
      _ = (r:ℂ)*(deriv (deriv F) r + (r:ℂ)⁻¹ * deriv F r +
          (4 - ((k:ℂ)+1)^2/(r:ℂ)^2)*F r)*Z r := by field_simp
      _ = _ := by rw [show deriv (deriv F) r + _ + _ = _ from ho]; ring
  exact exterior_green_estimate hR hDA (integrable_finite_radialRecoveryIntegrand S c m j)
    hF hZ hV heq hsize hker

end CriticalPoint
