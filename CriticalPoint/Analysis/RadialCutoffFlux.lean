module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed flux of a shrinking radial cutoff

An actual native real smooth bump with inner radius `1/4` and outer radius `1` gives
`χᵣ(z) = η(‖z‖²/r²)`. For `r > 0`, continuity of the vector field only on the closed
annulus `r/2 ≤ ‖z‖ ≤ r` suffices for global integrability of its real-gradient pairing,
interval integrability of `2t η'(t²) J(rt)`, and equality of the two signed integrals.
Here `J` is the actual arclength-weighted real Euclidean circular flux. No integrability
of the uncut field at the origin, and no monotonicity of the bump, is assumed.

The proof computes the genuine derivative by the norm-square chain rule. Actual constant
germs give zero gradient off the annulus. Compact annular and rectangular continuity
supply original and joint polar integrability before Fubini is used. Native signed complex
polar coordinates contribute Jacobian `s`; real-angle periodicity shifts a full angular
period to `0..2π`, and scaling `s = rt` produces the exact `2t` weight. All norms, inner
products, gradients, and volumes are the original ones on the complex plane.

The native fundamental theorem of calculus gives the signed weight integral `-1`,
using only the endpoint values of the actual bump. Consequently the literal singular
radial field `z ↦ (‖z‖²)⁻¹ • z` has cutoff pairing integral `-2π`, with both genuine
integrability conclusions obtained from annular continuity, not assumed.

Source: Gu–Yau, `critical-points.pdf`, Proposition 2.2, punctured-domain integration
following (2.7). This is a cutoff replacement for the local boundary-flux step, not a
claim of global Stokes or of the geometric Morse residue. The analytic inputs are
Mathlib's signed `Complex.integral_comp_polarCoord_symm`, product integration, periodic
interval integration, and `intervalIntegral.integral_eq_sub_of_hasDerivAt`.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace CriticalPoint

/-- The literal norm-square cutoff associated with an actual real smooth bump. -/
@[expose] public def radialCutoff (η : ContDiffBump (0 : ℝ)) (r : ℝ) (z : ℂ) : ℝ :=
  η (‖z‖ ^ 2 / r ^ 2)

/-- The signed real Euclidean outward flux on a circle, parametrized by its real angle. -/
@[expose] public def circularFlux (Y : ℂ → ℂ) (s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * Real.pi,
    s * inner ℝ (Y (s • Complex.exp (θ * Complex.I))) (Complex.exp (θ * Complex.I))

private theorem radialCutoff_fderiv (η : ContDiffBump (0 : ℝ)) (r : ℝ) (z : ℂ) :
    fderiv ℝ (radialCutoff η r) z =
      ((2 / r ^ 2) * deriv (η : ℝ → ℝ) (‖z‖ ^ 2 / r ^ 2)) • innerSL ℝ z := by
  have hn : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2 / r ^ 2)
      ((r ^ 2)⁻¹ • (2 • innerSL ℝ z)) z := by
    have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_smul ((r ^ 2)⁻¹)
    change HasFDerivAt (fun w : ℂ ↦ (r ^ 2)⁻¹ * ‖w‖ ^ 2)
      ((r ^ 2)⁻¹ • (2 • innerSL ℝ z)) z at h
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hη : Differentiable ℝ (η : ℝ → ℝ) :=
    (η.contDiff (n := 1)).differentiable one_ne_zero
  change fderiv ℝ ((η : ℝ → ℝ) ∘ (fun w : ℂ ↦ ‖w‖ ^ 2 / r ^ 2)) z = _
  rw [((hη _).hasDerivAt.comp_hasFDerivAt z hn).fderiv]
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, two_smul,
    add_apply, div_eq_mul_inv]
  ring

private theorem radialCutoff_pairing_eq (η : ContDiffBump (0 : ℝ)) (r : ℝ)
    (Y : ℂ → ℂ) (z : ℂ) :
    inner ℝ (Y z) (gradient (radialCutoff η r) z) =
      (2 / r ^ 2) * deriv (η : ℝ → ℝ) (‖z‖ ^ 2 / r ^ 2) * inner ℝ z (Y z) := by
  simp [inner_gradient_right, radialCutoff_fderiv, smul_eq_mul]

private theorem radialCutoff_eq_one (η : ContDiffBump (0 : ℝ)) (hIn : η.rIn = 1 / 4)
    {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r / 2) : radialCutoff η r z = 1 := by
  have hs : ‖z‖ ^ 2 / r ^ 2 ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ (pow_pos hr 2)).2
    nlinarith [mul_self_le_mul_self (norm_nonneg z) hz]
  apply η.one_of_mem_closedBall
  simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg ‖z‖) (sq_nonneg r)), hIn] using hs

private theorem radialCutoff_eq_zero (η : ContDiffBump (0 : ℝ)) (hOut : η.rOut = 1)
    {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : r ≤ ‖z‖) : radialCutoff η r z = 0 := by
  have hs : (1 : ℝ) ≤ ‖z‖ ^ 2 / r ^ 2 := by
    apply (le_div_iff₀ (pow_pos hr 2)).2
    nlinarith [mul_self_le_mul_self hr.le hz]
  apply η.zero_of_le_dist
  simpa only [hOut, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg ‖z‖) (sq_nonneg r))] using hs

private theorem radialCutoff_gradient_eq_zero (η : ContDiffBump (0 : ℝ))
    (hIn : η.rIn = 1 / 4) (hOut : η.rOut = 1) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∉ {w : ℂ | r / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ r}) :
    gradient (radialCutoff η r) z = 0 := by
  by_cases h : ‖z‖ < r / 2
  · have hn : {w : ℂ | ‖w‖ < r / 2} ∈ 𝓝 z :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds h
    have he : radialCutoff η r =ᶠ[𝓝 z] (fun _ : ℂ ↦ (1 : ℝ)) :=
      Filter.Eventually.mono hn fun w hw ↦ radialCutoff_eq_one η hIn hr hw.le
    exact he.gradient_eq.trans (gradient_const z (1 : ℝ))
  · have hz' : r < ‖z‖ := lt_of_not_ge fun hzr ↦ hz ⟨le_of_not_gt h, hzr⟩
    have hn : {w : ℂ | r < ‖w‖} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hz'
    have he : radialCutoff η r =ᶠ[𝓝 z] (fun _ : ℂ ↦ (0 : ℝ)) :=
      Filter.Eventually.mono hn fun w hw ↦ radialCutoff_eq_zero η hOut hr hw.le
    exact he.gradient_eq.trans (gradient_const z (0 : ℝ))

private theorem isCompact_closedAnnulus (a b : ℝ) :
    IsCompact {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} := by
  apply (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  intro z hz
  simpa only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] using hz.2

private theorem radialCutoff_pairing_continuousOn (η : ContDiffBump (0 : ℝ))
    (r : ℝ) (Y : ℂ → ℂ) (s : Set ℂ) (hY : ContinuousOn Y s) :
    ContinuousOn (fun z ↦ inner ℝ (Y z) (gradient (radialCutoff η r) z)) s := by
  have hn : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2 / r ^ 2) := by fun_prop
  have hc : Continuous (fun z : ℂ ↦
      (2 / r ^ 2) * deriv (η : ℝ → ℝ) (‖z‖ ^ 2 / r ^ 2)) :=
    continuous_const.mul ((η.contDiff (n := 1)).continuous_deriv_one.comp hn)
  simp_rw [radialCutoff_pairing_eq]
  exact hc.continuousOn.mul (continuousOn_id.inner hY)

private theorem radialCutoff_pairing_integrable (η : ContDiffBump (0 : ℝ))
    (hIn : η.rIn = 1 / 4) (hOut : η.rOut = 1) (Y : ℂ → ℂ) {r : ℝ} (hr : 0 < r)
    (hY : ContinuousOn Y {z : ℂ | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r}) :
    Integrable (fun z ↦ inner ℝ (Y z) (gradient (radialCutoff η r) z)) volume := by
  have hK := isCompact_closedAnnulus (r / 2) r
  have hi := (radialCutoff_pairing_continuousOn η r Y _ hY).integrableOn_compact
    (μ := volume) hK
  apply (hi.integrable_indicator hK.measurableSet).congr
  exact .of_forall fun z ↦ by
    by_cases hz : z ∈ {w : ℂ | r / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ r}
    · simp only [Set.indicator_of_mem hz]
    · simp only [Set.indicator_of_notMem hz, radialCutoff_gradient_eq_zero η hIn hOut hr hz,
        inner_zero_right]


private theorem polar_symm_eq_exp (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = p.1 • Complex.exp (p.2 * Complex.I) := by
  apply Complex.ext
  · simp [Complex.polarCoord_symm_apply, -Complex.ofReal_cos]
  · simp [Complex.polarCoord_symm_apply, -Complex.ofReal_sin]

private theorem continuous_complex_polar_symm : Continuous Complex.polarCoord.symm := by
  have h : Continuous (fun p : ℝ × ℝ ↦ p.1 • Complex.exp (p.2 * Complex.I)) := by fun_prop
  change Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p)
  simpa only [polar_symm_eq_exp] using h

private theorem polar_angular_integral (q : ℂ → ℝ) (s : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, s * q (Complex.polarCoord.symm (s, θ))) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, s * q (s • Complex.exp (θ * Complex.I)) := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
  simp only [polar_symm_eq_exp]
  have hp : Function.Periodic (fun θ : ℝ ↦ s * q (s • Complex.exp (θ * Complex.I)))
      (2 * Real.pi) := by
    simpa only [Function.comp_def, circleMap, Complex.ofReal_one, one_mul, zero_add] using
      (periodic_circleMap (0 : ℂ) (1 : ℝ)).comp (fun ω : ℂ ↦ s * q (s • ω))
  have hπ : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simpa only [hπ, zero_add] using hp.intervalIntegral_add_eq (-Real.pi) 0

private theorem annular_polar_integral (q : ℂ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hq : ContinuousOn q {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b})
    (hzero : ∀ z : ℂ, z ∉ {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} → q z = 0) :
    IntervalIntegrable
      (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi,
        s * q (s • Complex.exp (θ * Complex.I))) volume a b ∧
    (∫ z : ℂ, q z) =
      ∫ s in a..b, ∫ θ in (0 : ℝ)..2 * Real.pi,
        s * q (s • Complex.exp (θ * Complex.I)) := by
  let S : Set (ℝ × ℝ) := Icc a b ×ˢ Ioo (-Real.pi) Real.pi
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 * q (Complex.polarCoord.symm p)
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Ioo
  have hF : ContinuousOn F (Icc a b ×ˢ Icc (-Real.pi) Real.pi) := by
    apply continuous_fst.continuousOn.mul
      (hq.comp continuous_complex_polar_symm.continuousOn ?_)
    intro p hp
    change a ≤ ‖Complex.polarCoord.symm p‖ ∧ ‖Complex.polarCoord.symm p‖ ≤ b
    rw [Complex.norm_polarCoord_symm, abs_of_pos (ha.trans_le hp.1.1)]
    exact hp.1
  have hFK : IntegrableOn F (Icc a b ×ˢ Icc (-Real.pi) Real.pi) volume :=
    hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hFS : IntegrableOn F S volume :=
    hFK.mono_set fun p hp ↦ ⟨hp.1, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have hFP : IntegrableOn F S ((volume : Measure ℝ).prod volume) := by
    simpa only [Measure.volume_eq_prod] using hFS
  have hFR : Integrable F
      ((volume.restrict (Icc a b)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact hFP
  have hRad : IntegrableOn
      (fun s : ℝ ↦ ∫ θ in Ioo (-Real.pi) Real.pi, F (s, θ)) (Icc a b) volume :=
    hFR.integral_prod_left
  have hRadI : IntervalIntegrable
      (fun s : ℝ ↦ ∫ θ in Ioo (-Real.pi) Real.pi, F (s, θ)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hRad
  have hAng (s : ℝ) :
      (∫ θ in Ioo (-Real.pi) Real.pi, F (s, θ)) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, s * q (s • Complex.exp (θ * Complex.I)) :=
    polar_angular_integral q s
  have hST : S ⊆ polarCoord.target := by
    intro p hp
    change p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioo (-Real.pi) Real.pi
    exact ⟨ha.trans_le hp.1.1, hp.2⟩
  have hEq : EqOn F (S.indicator F) polarCoord.target := by
    intro p hp
    by_cases hps : p ∈ S
    · simp only [Set.indicator_of_mem hps]
    · have hp' : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := by
        simpa only [polarCoord_target] using hp
      have hn : Complex.polarCoord.symm p ∉ {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} := by
        intro hn
        apply hps
        refine ⟨?_, hp'.2⟩
        change a ≤ p.1 ∧ p.1 ≤ b
        simpa only [Set.mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_pos hp'.1] using hn
      simp only [Set.indicator_of_notMem hps, F, hzero _ hn, mul_zero]
  constructor
  · exact IntervalIntegrable.congr (fun s _ ↦ hAng s) hRadI
  · calc
      (∫ z : ℂ, q z) = ∫ p in polarCoord.target, F p := by
        simpa only [F, smul_eq_mul] using (Complex.integral_comp_polarCoord_symm q).symm
      _ = ∫ p in polarCoord.target, S.indicator F p :=
        setIntegral_congr_fun polarCoord.open_target.measurableSet hEq
      _ = ∫ p in S, F p := by
        rw [setIntegral_indicator hS, inter_eq_right.mpr hST]
      _ = ∫ s in Icc a b, ∫ θ in Ioo (-Real.pi) Real.pi, F (s, θ) := by
        simpa only [Measure.volume_eq_prod] using (setIntegral_prod F hFP)
      _ = ∫ s in a..b, ∫ θ in Ioo (-Real.pi) Real.pi, F (s, θ) := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
      _ = ∫ s in a..b, ∫ θ in (0 : ℝ)..2 * Real.pi,
          s * q (s • Complex.exp (θ * Complex.I)) :=
        intervalIntegral.integral_congr fun s _ ↦ hAng s


/-! Assembly of the actual cutoff derivative with annular signed polar integration. -/

private theorem angular_radialCutoff_eq (η : ContDiffBump (0 : ℝ)) (r : ℝ)
    (Y : ℂ → ℂ) (s : ℝ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
      s * inner ℝ (Y (s • Complex.exp (θ * Complex.I)))
        (gradient (radialCutoff η r) (s • Complex.exp (θ * Complex.I)))) =
      (2 * s / r ^ 2) * deriv (η : ℝ → ℝ) (s ^ 2 / r ^ 2) * circularFlux Y s := by
  calc
    _ = ∫ θ in (0 : ℝ)..2 * Real.pi,
        ((2 * s / r ^ 2) * deriv (η : ℝ → ℝ) (s ^ 2 / r ^ 2)) *
          (s * inner ℝ (Y (s • Complex.exp (θ * Complex.I))) (Complex.exp (θ * Complex.I))) := by
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      rw [radialCutoff_pairing_eq η r Y (s • Complex.exp (θ * Complex.I))]
      have hn : ‖s • Complex.exp (θ * Complex.I)‖ ^ 2 = s ^ 2 := by
        simp [Real.norm_eq_abs]
      rw [hn, ← real_inner_comm (s • Complex.exp (θ * Complex.I))
        (Y (s • Complex.exp (θ * Complex.I))), inner_smul_right]
      ring
    _ = _ := by
      simpa only [circularFlux] using
        (intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
          ((2 * s / r ^ 2) * deriv (η : ℝ → ℝ) (s ^ 2 / r ^ 2))
          (fun θ : ℝ ↦ s * inner ℝ (Y (s • Complex.exp (θ * Complex.I)))
            (Complex.exp (θ * Complex.I))))

private theorem rescale_radialCutoff_flux (η : ContDiffBump (0 : ℝ)) (Y : ℂ → ℂ)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    r * ((2 * (r * t) / r ^ 2) * deriv (η : ℝ → ℝ) ((r * t) ^ 2 / r ^ 2) *
      circularFlux Y (r * t)) =
        2 * t * deriv (η : ℝ → ℝ) (t ^ 2) * circularFlux Y (r * t) := by
  have hn : (r * t) ^ 2 / r ^ 2 = t ^ 2 := by
    rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
  have hc : r * (2 * (r * t) / r ^ 2) = 2 * t := by
    calc
      _ = ((2 * t) * r ^ 2) / r ^ 2 := by ring
      _ = 2 * t := mul_div_cancel_right₀ _ (pow_ne_zero 2 hr.ne')
  rw [hn]
  calc
    _ = (r * (2 * (r * t) / r ^ 2)) * deriv (η : ℝ → ℝ) (t ^ 2) *
        circularFlux Y (r * t) := by ring
    _ = _ := by rw [hc]

/-- The actual radial cutoff pairing is integrable and equals the integrable signed radial
average of the actual circular flux. Only closed-annulus continuity of the vector field is
needed. In particular no integrability of the uncut field at the origin is assumed. -/
public theorem integral_radialCutoff_eq_circularFlux (η : ContDiffBump (0 : ℝ))
    (hIn : η.rIn = 1 / 4) (hOut : η.rOut = 1) (Y : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hY : ContinuousOn Y {z : ℂ | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r}) :
    Integrable (fun z ↦ inner ℝ (Y z) (gradient (radialCutoff η r) z)) volume ∧
    IntervalIntegrable
      (fun t : ℝ ↦ 2 * t * deriv (η : ℝ → ℝ) (t ^ 2) * circularFlux Y (r * t))
      volume (1 / 2) 1 ∧
    (∫ z : ℂ, inner ℝ (Y z) (gradient (radialCutoff η r) z)) =
      ∫ t in (1 / 2 : ℝ)..1,
        2 * t * deriv (η : ℝ → ℝ) (t ^ 2) * circularFlux Y (r * t) := by
  let q : ℂ → ℝ := fun z ↦ inner ℝ (Y z) (gradient (radialCutoff η r) z)
  let H : ℝ → ℝ := fun s ↦
    (2 * s / r ^ 2) * deriv (η : ℝ → ℝ) (s ^ 2 / r ^ 2) * circularFlux Y s
  have hq : ContinuousOn q {z : ℂ | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r} :=
    radialCutoff_pairing_continuousOn η r Y _ hY
  have hz : ∀ z : ℂ, z ∉ {w : ℂ | r / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ r} → q z = 0 := by
    intro z hz
    simp only [q, radialCutoff_gradient_eq_zero η hIn hOut hr hz, inner_zero_right]
  obtain ⟨hI, hEq⟩ := annular_polar_integral q (a := r / 2) (b := r)
    (by positivity) (by linarith) hq hz
  have hAng (s : ℝ) :
      (∫ θ in (0 : ℝ)..2 * Real.pi, s * q (s • Complex.exp (θ * Complex.I))) = H s :=
    angular_radialCutoff_eq η r Y s
  have hH : IntervalIntegrable H volume (r / 2) r :=
    IntervalIntegrable.congr (fun s _ ↦ hAng s) hI
  have hhalf : (r / 2) / r = (1 / 2 : ℝ) := by rw [div_right_comm, div_self hr.ne']
  have hRescaled : IntervalIntegrable (fun t : ℝ ↦ r * H (r * t)) volume (1 / 2) 1 := by
    simpa only [hhalf, div_self hr.ne'] using (hH.comp_mul_left (c := r)).const_mul r
  have hscale (t : ℝ) : r * H (r * t) =
      2 * t * deriv (η : ℝ → ℝ) (t ^ 2) * circularFlux Y (r * t) :=
    rescale_radialCutoff_flux η Y hr t
  refine ⟨radialCutoff_pairing_integrable η hIn hOut Y hr hY,
    IntervalIntegrable.congr (fun t _ ↦ hscale t) hRescaled, ?_⟩
  calc
    (∫ z : ℂ, q z) = ∫ s in (r / 2)..r,
        ∫ θ in (0 : ℝ)..2 * Real.pi, s * q (s • Complex.exp (θ * Complex.I)) := hEq
    _ = ∫ s in (r / 2)..r, H s := intervalIntegral.integral_congr fun s _ ↦ hAng s
    _ = r * ∫ t in (1 / 2 : ℝ)..1, H (r * t) := by
      simpa only [smul_eq_mul, mul_one, show r * (1 / 2) = r / 2 by ring] using
        (intervalIntegral.smul_integral_comp_mul_left (a := (1 / 2 : ℝ)) (b := 1) H r).symm
    _ = ∫ t in (1 / 2 : ℝ)..1, r * H (r * t) :=
      (intervalIntegral.integral_const_mul r (fun t : ℝ ↦ H (r * t))).symm
    _ = ∫ t in (1 / 2 : ℝ)..1,
        2 * t * deriv (η : ℝ → ℝ) (t ^ 2) * circularFlux Y (r * t) :=
      intervalIntegral.integral_congr fun t _ ↦ hscale t

open scoped ContDiff

/-- The literal native radial cutoff is globally smooth, including at its center. -/
public theorem radialCutoff_contDiff (η : ContDiffBump (0 : ℝ)) (r : ℝ) :
    ContDiff ℝ ∞ (radialCutoff η r) := by
  change ContDiff ℝ ∞ ((η : ℝ → ℝ) ∘ (fun z : ℂ ↦ ‖z‖ ^ 2 / r ^ 2))
  exact η.contDiff.comp ((contDiff_norm_sq ℝ).div_const (r ^ 2))

/-- The actual signed radial weight is continuous, without any monotonicity assumption. -/
public theorem continuous_radialCutoff_weight (η : ContDiffBump (0 : ℝ)) :
    Continuous (fun t : ℝ ↦ 2 * t * deriv (η : ℝ → ℝ) (t ^ 2)) := by
  exact (continuous_const.mul continuous_id).mul
    ((η.contDiff (n := 1)).continuous_deriv_one.comp (continuous_id.pow 2))

/-- The native bump drops from one to zero across the radial transition, so its signed
radial weight has integral `-1`. -/
public theorem integral_radialCutoff_weight (η : ContDiffBump (0 : ℝ))
    (hIn : η.rIn = 1 / 4) (hOut : η.rOut = 1) :
    (∫ t in (1 / 2 : ℝ)..1, 2 * t * deriv (η : ℝ → ℝ) (t ^ 2)) = -1 := by
  have hd : Differentiable ℝ (η : ℝ → ℝ) :=
    (η.contDiff (n := 1)).differentiable one_ne_zero
  have hderiv (t : ℝ) : HasDerivAt (fun u : ℝ ↦ η (u ^ 2))
      (2 * t * deriv (η : ℝ → ℝ) (t ^ 2)) t := by
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      ((hd (t ^ 2)).hasDerivAt).comp t (hasDerivAt_pow 2 t)
  have h1 : η (1 : ℝ) = 0 :=
    η.zero_of_le_dist (by norm_num [hOut, Real.dist_eq])
  have hq : η (1 / 4 : ℝ) = 1 :=
    η.one_of_mem_closedBall (by norm_num [Metric.mem_closedBall, hIn, Real.dist_eq])
  calc
    _ = η ((1 : ℝ) ^ 2) - η ((1 / 2 : ℝ) ^ 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ η (u ^ 2)) (a := (1 / 2 : ℝ)) (b := 1)
        (fun t _ ↦ hderiv t) ((continuous_radialCutoff_weight η).intervalIntegrable _ _)
    _ = -1 := by norm_num [h1, hq]

private theorem singularRadial_continuousOn (r : ℝ) (hr : 0 < r) :
    ContinuousOn (fun z : ℂ ↦ (‖z‖ ^ 2)⁻¹ • z)
      {z : ℂ | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r} := by
  have hc : ContinuousOn (fun z : ℂ ↦ ‖z‖ ^ 2)
      {z : ℂ | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r} := (continuous_norm.pow 2).continuousOn
  have hn : ∀ z ∈ {z : ℂ | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r}, ‖z‖ ^ 2 ≠ 0 := by
    intro z hz
    exact pow_ne_zero 2 (ne_of_gt ((div_pos hr (by norm_num : (0 : ℝ) < 2)).trans_le hz.1))
  exact (hc.inv₀ hn).smul continuousOn_id

private theorem circularFlux_singularRadial (s : ℝ) (hs : 0 < s) :
    circularFlux (fun z : ℂ ↦ (‖z‖ ^ 2)⁻¹ • z) s = 2 * Real.pi := by
  have hpoint (θ : ℝ) :
      s * inner ℝ ((‖s • Complex.exp (θ * Complex.I)‖ ^ 2)⁻¹ •
        (s • Complex.exp (θ * Complex.I))) (Complex.exp (θ * Complex.I)) = 1 := by
    have hn : ‖Complex.exp (θ * Complex.I)‖ = 1 := by simp
    simp only [real_inner_smul_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs, hn, mul_one, real_inner_self_eq_norm_sq, one_pow]
    calc
      s * ((s ^ 2)⁻¹ * s) = (s ^ 2)⁻¹ * s ^ 2 := by ring
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hs.ne')
  unfold circularFlux
  simp_rw [hpoint]
  simp

/-- A genuine singular-radial consumer: the literal field `z / ‖z‖²` gives cutoff
integral `-2π`, with both actual integrability conclusions and no uncut-field L1 premise. -/
public theorem integral_radialCutoff_singularRadial (η : ContDiffBump (0 : ℝ))
    (hIn : η.rIn = 1 / 4) (hOut : η.rOut = 1) (r : ℝ) (hr : 0 < r) :
    Integrable (fun z : ℂ ↦ inner ℝ ((‖z‖ ^ 2)⁻¹ • z)
      (gradient (radialCutoff η r) z)) volume ∧
    IntervalIntegrable
      (fun t : ℝ ↦ 2 * t * deriv (η : ℝ → ℝ) (t ^ 2) *
        circularFlux (fun z : ℂ ↦ (‖z‖ ^ 2)⁻¹ • z) (r * t)) volume (1 / 2) 1 ∧
    (∫ z : ℂ, inner ℝ ((‖z‖ ^ 2)⁻¹ • z) (gradient (radialCutoff η r) z)) =
      -(2 * Real.pi) := by
  obtain ⟨hI, hR, hEq⟩ := integral_radialCutoff_eq_circularFlux η hIn hOut
    (fun z : ℂ ↦ (‖z‖ ^ 2)⁻¹ • z) r hr (singularRadial_continuousOn r hr)
  refine ⟨hI, hR, hEq.trans ?_⟩
  calc
    _ = ∫ t in (1 / 2 : ℝ)..1,
        (2 * t * deriv (η : ℝ → ℝ) (t ^ 2)) * (2 * Real.pi) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (1 / 2 : ℝ) 1 := by
        simpa only [uIcc_of_le (show (1 / 2 : ℝ) ≤ 1 by norm_num)] using ht
      dsimp only
      rw [circularFlux_singularRadial (r * t)
        (mul_pos hr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ht'.1))]
    _ = (∫ t in (1 / 2 : ℝ)..1, 2 * t * deriv (η : ℝ → ℝ) (t ^ 2)) *
        (2 * Real.pi) := by rw [intervalIntegral.integral_mul_const]
    _ = -(2 * Real.pi) := by rw [integral_radialCutoff_weight η hIn hOut]; ring

end CriticalPoint
