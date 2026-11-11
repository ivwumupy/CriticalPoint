module

public import CriticalPoint.Analysis.PolarEnergyRegions
public import CriticalPoint.Analysis.InfiniteHankelEnergy
public import CriticalPoint.Analysis.AngularKernelSquareMass
public import CriticalPoint.Analysis.HankelColumnBounds
public import CriticalPoint.Analysis.HelmholtzEnergyDilation
public import CriticalPoint.Analysis.CircleFourierReconstruction
import Mathlib.Tactic

/-! The bounded-radius contribution in the limiting identity (7.6). -/

public noncomputable section
open Complex MeasureTheory Filter Metric Set
open scoped Topology ContDiff

namespace CriticalPoint

private theorem polarFourierCoeff_sub (E F : ℂ → ℝ) (hE : Continuous E) (hF : Continuous F)
    (k : ℤ) : polarFourierCoeff (E-F) k = polarFourierCoeff E k - polarFourierCoeff F k := by
  funext r
  let w := fun θ : ℝ ↦ (fourier (-k) (θ : AddCircle (2*Real.pi-0)) : ℂ)
  have hw : Continuous w := (fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)
  let A (G : ℂ → ℝ) := fun θ ↦ w θ * (G (circleMap 0 r θ) : ℂ)
  have hi (G : ℂ → ℝ) (hG : Continuous G) : IntervalIntegrable (A G) volume 0 (2*Real.pi) :=
    (hw.mul (continuous_ofReal.comp (hG.comp (continuous_circleMap _ _)))).intervalIntegrable ..
  simp only [polarFourierCoeff, Pi.sub_apply, fourierCoeffOn_eq_integral, smul_eq_mul,
    real_smul, ofReal_sub, mul_sub]
  rw [intervalIntegral.integral_sub (hi E hE) (hi F hF), mul_sub]

private theorem polarEnergyMode_sub (E F : ℂ → ℝ) (hE : ContDiff ℝ ∞ E) (hF : ContDiff ℝ ∞ F)
    (k : ℤ) (r : ℝ) :
    polarEnergyMode (E-F) k r = polarEnergyMode E k r - polarEnergyMode F k r := by
  have hd (G : ℂ → ℝ) (hG : ContDiff ℝ ∞ G) : DifferentiableAt ℝ (polarFourierCoeff G k) r :=
    (angularFourierMode_contDiff hG k).differentiable (by simp) r
  rw [polarEnergyMode, polarFourierCoeff_sub E F hE.continuous hF.continuous,
    deriv_sub (hd E hE) (hd F hF)]
  simp only [Pi.sub_apply, polarEnergyMode]
  ring

/-- Local Dirichlet continuity of the actual Hankel functional in (7.6).
The radial measure and the bound hold on the entire disk, including its center. -/
theorem norm_sub_local_radialRecoveryIntegral_sq_le (E F : ℂ → ℝ)
    (hE : ContDiff ℝ ∞ E) (hF : ContDiff ℝ ∞ F) (m j : ℤ) (R : ℝ) :
    let k := m+j-4
    ‖(∫ r in Iic R, radialRecoveryIntegrand (polarFourierCoeff E k) m j r ∂hankelMeasure) -
      (∫ r in Iic R, radialRecoveryIntegrand (polarFourierCoeff F k) m j r ∂hankelMeasure)‖^2 ≤
      ((2*Real.pi)⁻¹ * ∫ z in closedBall (0 : ℂ) R, ‖fderiv ℝ (E - F) z‖^2) * 4 := by
  intro k
  let Z := angularRecoveryKernel m j
  have hZ : MemLp Z 2 (hankelMeasure.restrict (Iic R)) := (memLp_angularRecoveryKernel m j).restrict _
  have hset : (norm : ℂ → ℝ) ⁻¹' Iic R = closedBall 0 R := by ext; simp
  have hi (G : ℂ → ℝ) (hG : ContDiff ℝ ∞ G) :
      IntegrableOn (fun z ↦ ‖fderiv ℝ G z‖^2) ((norm : ℂ → ℝ) ⁻¹' Iic R) := by
    rw [hset]
    exact ((hG.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall ..)
  have hD (G : ℂ → ℝ) (hG : ContDiff ℝ ∞ G) :=
    memLp_polarEnergyMode_restrict hG measurableSet_Iic (hi G hG) k
  change ‖(∫ r in Iic R, polarEnergyMode E k r * Z r ∂hankelMeasure) -
    (∫ r in Iic R, polarEnergyMode F k r * Z r ∂hankelMeasure)‖^2 ≤ _
  have hprod (G : ℂ → ℝ) (hG : ContDiff ℝ ∞ G) :
      Integrable (fun r ↦ polarEnergyMode G k r * Z r) (hankelMeasure.restrict (Iic R)) :=
    (hD G hG).integrable_mul hZ
  rw [← integral_sub (hprod E hE) (hprod F hF)]
  simp_rw [← sub_mul, ← polarEnergyMode_sub E F hE hF k]
  have hh := integral_polarEnergyMode_finset_le (E := E-F) (hE.sub hF) measurableSet_Iic
    (hi (E-F) (hE.sub hF)) {k}
  have hb : (∫ r in Iic R, ‖Z r‖^2 ∂hankelMeasure) ≤ 4 :=
    (setIntegral_le_integral ((memLp_angularRecoveryKernel m j).integrable_norm_pow
      (by norm_num)) (.of_forall fun _ ↦ sq_nonneg _)).trans (angularRecoveryKernel_square_mass m j)
  apply (norm_integral_radial_mul_sq_le (hD (E-F) (hE.sub hF)) hZ).trans
  exact mul_le_mul (by simpa only [Finset.sum_singleton, hset] using hh.2) hb
    (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)

/-- Uniform convergence of the energy gradients on a closed disk gives convergence
of its contribution to the radial recovery integral. -/
theorem tendsto_local_radialRecoveryIntegral {ι : Type*} {l : Filter ι}
    (E : ι → ℂ → ℝ) (F : ℂ → ℝ) (hE : ∀ i, ContDiff ℝ ∞ (E i)) (hF : ContDiff ℝ ∞ F)
    (m j : ℤ) (R : ℝ) (hd : TendstoUniformlyOn (fun i ↦ fderiv ℝ (E i))
      (fderiv ℝ F) l (closedBall 0 R)) :
    let k := m+j-4
    Tendsto (fun i ↦ ∫ r in Iic R, radialRecoveryIntegrand (polarFourierCoeff (E i) k) m j r
      ∂hankelMeasure) l (𝓝 (∫ r in Iic R,
        radialRecoveryIntegrand (polarFourierCoeff F k) m j r ∂hankelMeasure)) := by
  intro k
  let B := closedBall (0 : ℂ) R
  let C := 1 + 4*(2*Real.pi)⁻¹ * volume.real B
  have hC : 0 < C := by dsimp [C]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / Real.sqrt C
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hC)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hd) δ hδ] with i hi
  have hm (x : ℂ) (hx : x ∈ B) : ‖fderiv ℝ (E i - F) x‖^2 ≤ δ^2 := by
    rw [fderiv_sub ((hE i).differentiable (by simp) x) (hF.differentiable (by simp) x)]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm, norm_sub_rev] using (hi x hx).le) 2
  have hI : (∫ z in B, ‖fderiv ℝ (E i-F) z‖^2) ≤ volume.real B * δ^2 := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on
    · exact ((((hE i).sub hF).continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall ..)
    · exact integrableOn_const (isCompact_closedBall ..).measure_lt_top.ne
    · exact measurableSet_closedBall
    · exact hm
  have h := norm_sub_local_radialRecoveryIntegral_sq_le (E i) F (hE i) hF m j R
  rw [dist_eq_norm]
  have hεsq : ε^2 = δ^2*C := by dsimp [δ]; rw [div_pow, Real.sq_sqrt hC.le]; field_simp
  apply lt_of_not_ge
  intro hb
  have hh := pow_le_pow_left₀ hε.le hb 2
  rw [hεsq] at hh
  dsimp only [C] at hh
  dsimp only at h
  nlinarith [mul_le_mul_of_nonneg_left hI (show 0 ≤ (2*Real.pi)⁻¹ by positivity),
    sq_pos_of_pos hδ]

/-- For a real finite expansion the polar energy in the coefficient pairing is
the ordinary Euclidean energy on every circle of positive radius. -/
theorem finitePolarEnergyCoeff_eq_helmholtz_mode (S : Finset ℤ) (c : ℤ → ℂ)
    {V : ℂ → ℝ} (hV : Differentiable ℝ V)
    (h : ∀ r > (0 : ℝ), ∀ t, finitePolarBesselField S c r t = (V (circleMap 0 r t) : ℂ))
    (k : ℤ) {r : ℝ} (hr : 0 < r) :
    finitePolarEnergyCoeff S c k r = polarFourierCoeff (helmholtzEnergy V) k r := by
  rw [finitePolarEnergyCoeff_eq_integral, polarFourierCoeff, circle_fourier_mode_integral]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show ((-k : ℤ):ℂ)*I*t = -(k:ℂ)*t*I by push_cast; ring]
  congr 1
  let e := circleMap (0:ℂ) 1 t
  let p := circleMap (0:ℂ) r t
  let L := fderiv ℝ V p
  have hline : HasDerivAt (fun s : ℝ ↦ circleMap 0 s t) e r := by
    simpa [e,circleMap] using (ofRealCLM.hasDerivAt (x := r)).mul_const (exp (↑t*I))
  have hrad := ofRealCLM.hasFDerivAt.comp_hasDerivAt r
    ((hV p).hasFDerivAt.comp_hasDerivAt r hline)
  have harg := ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    ((hV p).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap 0 r t))
  have hd : deriv (fun s ↦ finitePolarBesselField S c s t) r = (L e : ℂ) := by
    apply HasDerivAt.deriv
    apply hrad.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with s hs
    exact h s hs t
  have ht : deriv (finitePolarBesselField S c r) t = (L (p*I) : ℂ) := by
    rw [show finitePolarBesselField S c r = fun t ↦ (V (circleMap 0 r t) : ℂ) from funext (h r hr)]
    exact harg.deriv
  have he : p*I = r • (e*I) := by simp [e,p,circleMap,real_smul,mul_assoc]
  have hn := rotated_covector_norm L e (by simp [e])
  rw [finitePolarBesselEnergy_apply, hd, ht, h r hr, he, map_smul, smul_eq_mul,
    Complex.ofReal_mul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  rw [← show p = (r : ℂ) * cexp ((t : ℂ) * I) by simp [p, circleMap]]
  change (V p : ℂ)^2 + (L e : ℂ)^2 + (L (e*I) : ℂ)^2 = ↑(V p^2 + ‖L‖^2)
  exact_mod_cast (show V p^2 + L e^2 + L (e*I)^2 = V p^2 + ‖L‖^2 by linarith)

end CriticalPoint
