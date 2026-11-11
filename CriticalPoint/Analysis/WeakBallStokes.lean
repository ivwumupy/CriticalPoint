module

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# Weak Stokes on balls from actual compact-test divergence

Let `F : ℂ → ℂ` and `S : ℂ → ℝ` be integrable on an open set `Ω`. If their
actual compact smooth tests satisfy `∫ Dφ(F) = -∫ Sφ`, then for every center in
`Ω` and almost every positive radius whose closed ball is contained in `Ω`,
the actual outward normal coefficient is angularly interval integrable and its
arclength-weighted circular flux equals `∫ball S`. The exceptional radii may
depend on the center. Neither continuity nor finite volume of `Ω` is required.

For a smooth scalar test supported in `(0,R)`, its upper radial primitive
`ψ(z)=∫‖z‖..R g(t)dt` is a genuine smooth compact test: it is constant near the
origin and zero outside the closed ball. Its actual derivative yields the radial
normal coefficient. The latter is bounded by `‖F‖`, hence integrable. Native polar
change of variables and Fubini prove angular slicing and its exact flux pairing.
A second Fubini argument with the actual ball indicator identifies the source
pairing with `∫ g(r) ∫ball(r) S`. The native fundamental lemma then gives equality
almost everywhere in `(0,R)`. Keeping the primitive nonzero at the center detects
possible point-source defects there. Zero extension, actual translated compact
tests, and a countable cover by rational outer radii give the local result.

This supplies the weak ball integration step following the cutoff Jacobian in
Gu–Yau, `critical-points.pdf`, Theorem 5.4, pp. 18–19 (text extraction lines
833–885). Its angular interval `-π..π` and native complex polar normal match the
later zero-flux transfer. It asserts no circle pinching estimate or harmonicity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace CriticalPoint
private noncomputable def radialPrimitive (g : ℝ → ℝ) (R : ℝ) (z : ℂ) : ℝ :=
  ∫ t in ‖z‖..R, g t

private theorem primitive_hasDeriv {g : ℝ → ℝ} (hg : Continuous g) (R t : ℝ) :
    HasDerivAt (fun s ↦ ∫ r in s..R, g r) (-g t) t :=
  intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private theorem primitive_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ ∫ r in s..R, g r) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t ↦ (primitive_hasDeriv hg.continuous R t).differentiableAt, ?_⟩
  have heq : deriv (fun s ↦ ∫ r in s..R, g r) = fun t ↦ -g t := by
    ext t
    exact (primitive_hasDeriv hg.continuous R t).deriv
  rw [heq]
  exact hg.neg

private theorem primitive_eq_zero {g : ℝ → ℝ} {R t : ℝ}
    (hs : tsupport g ⊆ Ioo 0 R) (ht : R ≤ t) : (∫ r in t..R, g r) = 0 := by
  rw [intervalIntegral.integral_symm, neg_eq_zero]
  apply intervalIntegral.integral_zero_ae
  filter_upwards [] with r hr
  rw [uIoc_of_le ht] at hr
  apply image_eq_zero_of_notMem_tsupport
  intro hx
  exact (not_lt_of_ge hr.1.le) (hs hx).2

private theorem radialPrimitive_contDiff {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {R : ℝ} (hs : tsupport g ⊆ Ioo 0 R) :
    ContDiff ℝ (⊤ : ℕ∞) (radialPrimitive g R) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have hzero : (0 : ℝ) ∉ tsupport g := by
      intro h
      exact (lt_irrefl 0) (hs h).1
    have hn : ∀ᶠ t in 𝓝 (0 : ℝ), g t = 0 := notMem_tsupport_iff_eventuallyEq.mp hzero
    obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.mp hn
    have heq : radialPrimitive g R =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ ∫ r in (0 : ℝ)..R, g r := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
      dsimp [radialPrimitive]
      have hzδ : ‖z‖ < δ := by simpa only [mem_ball, dist_zero_right] using hz
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg.continuous.intervalIntegrable 0 ‖z‖) (hg.continuous.intervalIntegrable ‖z‖ R)]
      have hi : (∫ r in (0 : ℝ)..‖z‖, g r) = 0 := by
        apply intervalIntegral.integral_zero_ae
        filter_upwards [] with r hr
        rw [uIoc_of_le (norm_nonneg z)] at hr
        exact hδg (by simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos hr.1] using
          hr.2.trans_lt hzδ)
      rw [hi, zero_add]
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · exact (primitive_contDiff hg R).contDiffAt.comp z (contDiffAt_norm ℝ hz)

private theorem radialPrimitive_support {g : ℝ → ℝ} {R : ℝ}
    (hs : tsupport g ⊆ Ioo 0 R) : tsupport (radialPrimitive g R) ⊆ closedBall (0 : ℂ) R := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hn
  have hnorm : R ≤ ‖z‖ := (not_le.mp (by simpa [mem_closedBall, dist_zero_right] using hn)).le
  exact hz (primitive_eq_zero hs hnorm)

private theorem radialPrimitive_fderiv {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {R : ℝ} (hs : tsupport g ⊆ Ioo 0 R) (z v : ℂ) :
    fderiv ℝ (radialPrimitive g R) z v = -g ‖z‖ * inner ℝ z v / ‖z‖ := by
  by_cases hz : z = 0
  · subst z
    have hg0 : g 0 = 0 := image_eq_zero_of_notMem_tsupport (by
      intro h; exact (lt_irrefl 0) (hs h).1)
    have hd : fderiv ℝ (radialPrimitive g R) 0 = 0 := by
      have hn : g =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp (by
        intro h; exact (lt_irrefl 0) (hs h).1)
      obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.mp hn
      have heq : radialPrimitive g R =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ ∫ r in (0 : ℝ)..R, g r := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
        dsimp [radialPrimitive]
        have hzδ : ‖z‖ < δ := by simpa only [mem_ball, dist_zero_right] using hz
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg.continuous.intervalIntegrable 0 ‖z‖) (hg.continuous.intervalIntegrable ‖z‖ R)]
        have hi : (∫ r in (0 : ℝ)..‖z‖, g r) = 0 := by
          apply intervalIntegral.integral_zero_ae
          filter_upwards [] with r hr
          rw [uIoc_of_le (norm_nonneg z)] at hr
          exact hδg (by simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos hr.1] using
            hr.2.trans_lt hzδ)
        rw [hi, zero_add]
      rw [heq.fderiv_eq]
      exact (hasFDerivAt_const (∫ r in (0 : ℝ)..R, g r) (0 : ℂ)).fderiv
    simp [hg0, hd]
  · have hn : HasFDerivAt (fun w : ℂ ↦ ‖w‖) ((‖z‖)⁻¹ • innerSL ℝ z) z := by
      have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (by positivity : ‖z‖ ^ 2 ≠ 0)
      convert h using 1
      · ext w; simp
      · ext w
        simp only [smul_apply, smul_eq_mul, Real.sqrt_sq (norm_nonneg z)]
        field_simp
        ring
    have hd := (primitive_hasDeriv hg.continuous R ‖z‖).hasFDerivAt.comp z hn
    change fderiv ℝ ((fun s ↦ ∫ r in s..R, g r) ∘ norm) z v = _
    rw [hd.fderiv]
    simp [ContinuousLinearMap.comp_apply, div_eq_mul_inv]
    ring



private theorem stokes_integrable_polar {f : ℂ → ℝ} (hf : Integrable f volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * f (Complex.polarCoord.symm p))
      polarCoord.target volume := by
  let g : ℝ × ℝ → ℝ := f ∘ Complex.measurableEquivRealProd.symm
  have hg : Integrable g volume :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hf
  have hs : IntegrableOn g (polarCoord.symm '' polarCoord.target) volume := by
    rw [polarCoord.symm_image_target_eq_source]
    exact hg.integrableOn
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn g).mp hs
  refine hi.congr_fun (fun p hp ↦ ?_) polarCoord.open_target.measurableSet
  simp only [det_fderivPolarCoordSymm, abs_of_pos (show 0 < p.1 from hp.1), smul_eq_mul, g,
    Function.comp_def, Complex.measurableEquivRealProd_symm_polarCoord_symm_apply]

private noncomputable def radialNormal (F : ℂ → ℂ) (z : ℂ) : ℝ :=
  inner ℝ (F z) ((‖z‖)⁻¹ • z)

private theorem radialNormal_integrable {F : ℂ → ℂ} (hF : Integrable F volume) :
    Integrable (radialNormal F) volume := by
  have hm : AEStronglyMeasurable (fun z : ℂ ↦ (‖z‖)⁻¹ • z) volume :=
    (continuous_norm.measurable (α := ℂ)).inv.aestronglyMeasurable.smul
      (aestronglyMeasurable_id (α := ℂ))
  apply hF.norm.mono' (hF.aestronglyMeasurable.inner hm) ?_
  filter_upwards [] with z
  have hn : ‖(‖z‖)⁻¹ • z‖ ≤ 1 := by
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz]
  exact (norm_inner_le_norm (F z) _).trans (by nlinarith [norm_nonneg (F z)])

private theorem radialNormal_polar (F : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    radialNormal F (Complex.polarCoord.symm (r, θ)) =
      inner ℝ (F (Complex.polarCoord.symm (r, θ))) (Complex.polarCoord.symm (1, θ)) := by
  have hunit : ((‖Complex.polarCoord.symm (r, θ)‖)⁻¹ : ℝ) •
      Complex.polarCoord.symm (r, θ) = Complex.polarCoord.symm (1, θ) := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    apply Complex.ext <;> simp [Complex.polarCoord_symm_apply]
    <;> field_simp
  exact congrArg (inner ℝ (F (Complex.polarCoord.symm (r, θ)))) hunit

private noncomputable def normalFlux (F : ℂ → ℂ) (r : ℝ) : ℝ :=
  r * ∫ θ in (-Real.pi)..Real.pi,
    inner ℝ (F (Complex.polarCoord.symm (r, θ))) (Complex.polarCoord.symm (1, θ))

private theorem normalFlux_integrable {F : ℂ → ℂ} (hF : Integrable F volume) :
    IntegrableOn (normalFlux F) (Ioi (0 : ℝ)) volume ∧
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      IntervalIntegrable (fun θ ↦ inner ℝ (F (Complex.polarCoord.symm (r, θ)))
        (Complex.polarCoord.symm (1, θ))) volume (-Real.pi) Real.pi := by
  have hp := stokes_integrable_polar (radialNormal_integrable hF)
  have hp' : Integrable (fun p : ℝ × ℝ ↦ p.1 * radialNormal F (Complex.polarCoord.symm p))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    change Integrable _ _ at hp
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod, ← polarCoord_target] using hp
  have heq : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ θ in Ioo (-Real.pi) Real.pi, r * radialNormal F (Complex.polarCoord.symm (r, θ))) =
        normalFlux F r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    dsimp [normalFlux]
    rw [integral_const_mul, intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le), ← integral_Ioc_eq_integral_Ioo]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with θ
    exact radialNormal_polar F hr θ
  refine ⟨hp'.integral_prod_left.congr heq, ?_⟩
  filter_upwards [hp'.prod_right_ae, ae_restrict_mem measurableSet_Ioi] with r hr hrpos
  have hri : IntegrableOn (fun θ ↦ inner ℝ (F (Complex.polarCoord.symm (r, θ)))
      (Complex.polarCoord.symm (1, θ))) (Ioo (-Real.pi) Real.pi) volume := by
    apply (hr.const_mul (r⁻¹)).congr
    filter_upwards [] with θ
    simp only [radialNormal_polar F hrpos θ]
    field_simp [ne_of_gt (show 0 < r from hrpos)]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_self Real.pi_pos.le), integrableOn_Ioc_iff_integrableOn_Ioo]
  exact hri

private theorem normalFlux_pairing {F : ℂ → ℂ} (hF : Integrable F volume)
    {g : ℝ → ℝ} (hg : Continuous g) (hK : HasCompactSupport g) :
    (∫ z : ℂ, g ‖z‖ * radialNormal F z) =
      ∫ r in Ioi (0 : ℝ), g r * normalFlux F r := by
  have hq : Integrable (fun z : ℂ ↦ g ‖z‖ * radialNormal F z) := by
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hK
    exact (radialNormal_integrable hF).bdd_mul (hg.comp continuous_norm).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ hC ‖z‖)
  have hp := stokes_integrable_polar hq
  rw [← Complex.integral_comp_polarCoord_symm (fun z ↦ g ‖z‖ * radialNormal F z)]
  simp only [smul_eq_mul]
  rw [polarCoord_target, Measure.volume_eq_prod] at hp ⊢
  rw [setIntegral_prod _ hp]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change _ = g r * (r * ∫ θ in (-Real.pi)..Real.pi,
    inner ℝ (F (Complex.polarCoord.symm (r, θ))) (Complex.polarCoord.symm (1, θ)))
  rw [intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le), integral_Ioc_eq_integral_Ioo]
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [Complex.norm_polarCoord_symm, abs_of_pos hr, radialNormal_polar F hr θ]
  ring




private noncomputable def ballKernel (S : ℂ → ℝ) (p : ℝ × ℂ) : ℝ :=
  if ‖p.2‖ < p.1 then S p.2 else 0

private theorem ballKernel_integrable {S : ℂ → ℝ} (hS : Integrable S volume)
    {R : ℝ} : Integrable (ballKernel S)
      ((volume.restrict (Ioo (0 : ℝ) R)).prod volume) := by
  classical
  have hfi : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioo 0 R)) := integrable_const 1
  have hi := hfi.mul_prod hS.norm
  apply hi.mono' ?_ ?_
  · exact (hS.aestronglyMeasurable.comp_snd).indicator
      (isOpen_lt continuous_snd.norm continuous_fst).measurableSet
  · filter_upwards [] with p
    by_cases hp : ‖p.2‖ < p.1 <;> simp [ballKernel, hp]

private theorem ballIntegral_integrable {S : ℂ → ℝ} (hS : Integrable S volume) (R : ℝ) :
    IntegrableOn (fun r ↦ ∫ z in ball (0 : ℂ) r, S z) (Ioo (0 : ℝ) R) volume := by
  apply (ballKernel_integrable hS (R := R)).integral_prod_left.congr
  filter_upwards [] with r
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : ‖z‖ < r
  · simp [ballKernel, hz]
  · simp [ballKernel, hz]

private theorem source_radial_pairing {S : ℂ → ℝ} (hS : Integrable S volume)
    {g : ℝ → ℝ} (hg : Continuous g)
    {R : ℝ} (hs : tsupport g ⊆ Ioo 0 R) :
    (∫ z : ℂ, S z * (∫ r in ‖z‖..R, g r)) =
      ∫ r in Ioi (0 : ℝ), g r * (∫ z in ball (0 : ℂ) r, S z) := by
  classical
  let K (p : ℝ × ℂ) : ℝ := if ‖p.2‖ < p.1 then g p.1 * S p.2 else 0
  have hgi : IntegrableOn g (Ioo (0 : ℝ) R) volume := hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi : Integrable K ((volume.restrict (Ioo (0 : ℝ) R)).prod volume) := by
    have hib := hgi.norm.mul_prod hS.norm
    apply hib.mono' ?_ ?_
    · exact (hgi.aestronglyMeasurable.comp_fst.mul hS.aestronglyMeasurable.comp_snd).indicator
        (isOpen_lt continuous_snd.norm continuous_fst).measurableSet
    · filter_upwards [] with p
      by_cases hp : ‖p.2‖ < p.1
      · simp [K, hp, norm_mul]
      · simpa [K, hp] using mul_nonneg (abs_nonneg (g p.1)) (abs_nonneg (S p.2))
  have hz (z : ℂ) : (∫ r in Ioo (0 : ℝ) R, K (r, z)) = S z * (∫ r in ‖z‖..R, g r) := by
    by_cases hzR : ‖z‖ < R
    · rw [intervalIntegral.integral_of_le hzR.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards [] with r
      by_cases hr : 0 < r ∧ r < R <;> by_cases hzr : ‖z‖ < r
      · simp [K, hr, hzr, mul_comm]
      · simp [K, hr, hzr]
      · have hnot : ¬ (‖z‖ < r ∧ r < R) := by
          intro h
          exact hr ⟨(norm_nonneg z).trans_lt h.1, h.2⟩
        simp [K, hr, hnot]
      · simp [K, hr, hzr]
    · have hzero : (∫ r in ‖z‖..R, g r) = 0 := by
        rw [intervalIntegral.integral_symm, neg_eq_zero]
        apply intervalIntegral.integral_zero_ae
        filter_upwards [] with r hr
        rw [uIoc_of_le (le_of_not_gt hzR)] at hr
        exact image_eq_zero_of_notMem_tsupport (by
          intro h; exact (not_lt_of_ge hr.1.le) (hs h).2)
      rw [hzero, mul_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hnot : ¬ ‖z‖ < r := by linarith [hr.2]
      simp [K, hnot]
  have hr (r : ℝ) : (∫ z : ℂ, K (r, z)) = g r * (∫ z in ball (0 : ℂ) r, S z) := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [] with z
    simp [K, indicator_apply, mem_ball, dist_zero_right]
  calc
    _ = ∫ z : ℂ, ∫ r in Ioo (0 : ℝ) R, K (r, z) := by simp_rw [hz]
    _ = ∫ r in Ioo (0 : ℝ) R, ∫ z : ℂ, K (r, z) := (integral_integral_swap hi).symm
    _ = ∫ r in Ioo (0 : ℝ) R, g r * (∫ z in ball (0 : ℂ) r, S z) := by simp_rw [hr]
    _ = _ := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards [] with r
      by_cases hr : 0 < r ∧ r < R
      · simp [hr]
      · have hgr : g r = 0 := image_eq_zero_of_notMem_tsupport (by
          intro h; exact hr (hs h))
        simp only [indicator_apply, hgr, zero_mul, ite_self]




private theorem stokes_global_radius
    {Ω : TopologicalSpace.Opens ℂ} {F : ℂ → ℂ} {S : ℂ → ℝ}
    (hF : Integrable F volume) (hS : Integrable S volume)
    (hdiv : ∀ φ : TestFunction Ω ℝ ⊤,
      (∫ z : ℂ, fderiv ℝ (φ : ℂ → ℝ) z (F z)) = -(∫ z : ℂ, S z * φ z))
    {R : ℝ} (_hR : 0 < R) (hball : closedBall (0 : ℂ) R ⊆ (Ω : Set ℂ)) :
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) R), normalFlux F r = ∫ z in ball (0 : ℂ) r, S z := by
  have hfi : IntegrableOn (normalFlux F) (Ioo (0 : ℝ) R) volume :=
    (normalFlux_integrable hF).1.mono_set Ioo_subset_Ioi_self
  have hsi := ballIntegral_integrable hS R
  have htest : ∀ (g : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ Ioo 0 R →
      (∫ r : ℝ, g r * (normalFlux F r - ∫ z in ball (0 : ℂ) r, S z)) = 0 := by
    intro g hg hK hs
    let ψ : TestFunction Ω ℝ ⊤ :=
      ⟨radialPrimitive g R, radialPrimitive_contDiff hg hs,
        (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_tsupport _) (radialPrimitive_support hs),
        (radialPrimitive_support hs).trans hball⟩
    have hi := hdiv ψ
    have hfderiv : (∫ z : ℂ, fderiv ℝ (ψ : ℂ → ℝ) z (F z)) =
        -(∫ r in Ioi (0 : ℝ), g r * normalFlux F r) := by
      rw [← normalFlux_pairing hF hg.continuous hK, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [] with z
      change fderiv ℝ (radialPrimitive g R) z (F z) = _
      rw [radialPrimitive_fderiv hg hs z (F z)]
      simp only [radialNormal, inner_smul_right, real_inner_comm, div_eq_mul_inv]
      ring
    have hsource : (∫ z : ℂ, S z * ψ z) =
        ∫ r in Ioi (0 : ℝ), g r * (∫ z in ball (0 : ℂ) r, S z) :=
      source_radial_pairing hS hg.continuous hs
    rw [hfderiv, hsource, neg_inj] at hi
    have hsupport : ∀ r ∉ Ioo (0 : ℝ) R, g r = 0 := fun r hr ↦
      image_eq_zero_of_notMem_tsupport (fun ht ↦ hr (hs ht))
    have hI (f : ℝ → ℝ) : (∫ r : ℝ, g r * f r) = ∫ r in Ioi (0 : ℝ), g r * f r := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards [] with r
      by_cases hr : 0 < r
      · simp [hr]
      · have hg0 := hsupport r (by simp [hr])
        simp [hr, hg0]
    have hsub : (∫ r in Ioi (0 : ℝ), g r * (normalFlux F r - ∫ z in ball (0 : ℂ) r, S z)) =
        (∫ r in Ioi (0 : ℝ), g r * normalFlux F r) -
        (∫ r in Ioi (0 : ℝ), g r * (∫ z in ball (0 : ℂ) r, S z)) := by
      simp_rw [mul_sub]
      apply integral_sub
      · obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hK
        exact (normalFlux_integrable hF).1.bdd_mul hg.continuous.aestronglyMeasurable.restrict
          (Eventually.of_forall hC)
      · have hsprod : IntegrableOn (fun r ↦ g r * (∫ z in ball (0 : ℂ) r, S z)) (Ioo 0 R) volume := by
          obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hK
          exact hsi.bdd_mul hg.continuous.aestronglyMeasurable.restrict (Eventually.of_forall hC)
        apply ((integrableOn_iff_integrable_of_support_subset ?_).mp hsprod).integrableOn
        intro r hr
        by_contra hn
        exact hr (by simp [hsupport r hn])
    rw [hI, hsub, hi, sub_self]
  have hf : LocallyIntegrableOn (fun r ↦ normalFlux F r - ∫ z in ball (0 : ℂ) r, S z)
      (Ioo (0 : ℝ) R) volume := (hfi.sub hsi).locallyIntegrableOn
  have heq := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf
    (fun g hg hK hs ↦ by simpa only [smul_eq_mul] using htest g hg hK hs)
  filter_upwards [ae_restrict_of_ae heq, ae_restrict_mem measurableSet_Ioo] with r hr hmem
  exact sub_eq_zero.mp (hr hmem)




private theorem stokes_local_radius
    {Ω : TopologicalSpace.Opens ℂ} {F : ℂ → ℂ} {S : ℂ → ℝ}
    (hF : IntegrableOn F (Ω : Set ℂ) volume) (hS : IntegrableOn S (Ω : Set ℂ) volume)
    (hdiv : ∀ φ : TestFunction Ω ℝ ⊤,
      (∫ z in (Ω : Set ℂ), fderiv ℝ (φ : ℂ → ℝ) z (F z)) =
        -(∫ z in (Ω : Set ℂ), S z * φ z))
    (c : ℂ) {R : ℝ} (hR : 0 < R) (hball : closedBall c R ⊆ (Ω : Set ℂ)) :
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) R),
      IntervalIntegrable
        (fun θ ↦ inner ℝ (F (c + Complex.polarCoord.symm (r, θ)))
          (Complex.polarCoord.symm (1, θ))) volume (-Real.pi) Real.pi ∧
      r * (∫ θ in (-Real.pi)..Real.pi,
        inner ℝ (F (c + Complex.polarCoord.symm (r, θ)))
          (Complex.polarCoord.symm (1, θ))) = ∫ z in ball c r, S z := by
  classical
  let F₀ := (Ω : Set ℂ).indicator F
  let S₀ := (Ω : Set ℂ).indicator S
  have hF₀ : Integrable F₀ volume := hF.integrable_indicator Ω.isOpen.measurableSet
  have hS₀ : Integrable S₀ volume := hS.integrable_indicator Ω.isOpen.measurableSet
  have hdiv₀ : ∀ φ : TestFunction Ω ℝ ⊤,
      (∫ z : ℂ, fderiv ℝ (φ : ℂ → ℝ) z (F₀ z)) = -(∫ z : ℂ, S₀ z * φ z) := by
    intro φ
    have hleft : (∫ z : ℂ, fderiv ℝ (φ : ℂ → ℝ) z (F₀ z)) =
        ∫ z in (Ω : Set ℂ), fderiv ℝ (φ : ℂ → ℝ) z (F z) := by
      rw [← integral_indicator Ω.isOpen.measurableSet]
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : z ∈ (Ω : Set ℂ) <;> simp [F₀, hz]
    have hright : (∫ z : ℂ, S₀ z * φ z) = ∫ z in (Ω : Set ℂ), S z * φ z := by
      rw [← integral_indicator Ω.isOpen.measurableSet]
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : z ∈ (Ω : Set ℂ) <;> simp [S₀, hz]
    rw [hleft, hright]
    exact hdiv φ
  let U : TopologicalSpace.Opens ℂ :=
    ⟨(fun z : ℂ ↦ c + z) ⁻¹' (Ω : Set ℂ), Ω.isOpen.preimage (continuous_const.add continuous_id)⟩
  have hdivc : ∀ φ : TestFunction U ℝ ⊤,
      (∫ z : ℂ, fderiv ℝ (φ : ℂ → ℝ) z (F₀ (c + z))) =
        -(∫ z : ℂ, S₀ (c + z) * φ z) := by
    intro φ
    let ψ : TestFunction Ω ℝ ⊤ :=
      ⟨fun z ↦ φ (z - c), φ.contDiff.comp (contDiff_id.sub contDiff_const),
        φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight c), by
          intro z hz
          have hsub := tsupport_comp_subset_preimage (φ : ℂ → ℝ)
            (continuous_id.sub continuous_const) hz
          have hmem := φ.tsupport_subset hsub
          change c + (z - c) ∈ (Ω : Set ℂ) at hmem
          have hz : c + (z - c) = z := by abel
          rwa [hz] at hmem⟩
    have hderiv (z : ℂ) : fderiv ℝ (ψ : ℂ → ℝ) (c + z) = fderiv ℝ (φ : ℂ → ℝ) z := by
      change fderiv ℝ (fun x ↦ φ (x - c)) (c + z) = _
      have hd := ((φ.contDiff.differentiable (by simp)) ((c + z) - c)).hasFDerivAt.comp
        (c + z) ((hasFDerivAt_id (c + z)).sub_const c)
      simpa [Function.comp_def, add_comm c z] using hd.fderiv
    have hi := hdiv₀ ψ
    rw [← integral_add_left_eq_self (fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z (F₀ z)) c,
      ← integral_add_left_eq_self (fun z ↦ S₀ z * ψ z) c] at hi
    have hval (z : ℂ) : ψ (c + z) = φ z := by
      change φ ((c + z) - c) = φ z
      congr 1
      abel
    simpa only [hderiv, hval] using hi
  have hballc : closedBall (0 : ℂ) R ⊆ (U : Set ℂ) := by
    intro z hz
    apply hball
    simpa [mem_closedBall, dist_eq_norm] using hz
  have heq := stokes_global_radius (hF₀.comp_add_left c) (hS₀.comp_add_left c) hdivc hR hballc
  have hint : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) R),
      IntervalIntegrable (fun θ ↦ inner ℝ (F₀ (c + Complex.polarCoord.symm (r, θ)))
        (Complex.polarCoord.symm (1, θ))) volume (-Real.pi) Real.pi :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
      (normalFlux_integrable (hF₀.comp_add_left c)).2
  filter_upwards [heq, hint, ae_restrict_mem measurableSet_Ioo] with r hr hi hmem
  have hFval (θ : ℝ) : F₀ (c + Complex.polarCoord.symm (r, θ)) =
      F (c + Complex.polarCoord.symm (r, θ)) := by
    apply indicator_of_mem
    apply hball
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      Complex.norm_polarCoord_symm, abs_of_pos hmem.1]
    exact hmem.2.le
  have hSint : (∫ z in ball (0 : ℂ) r, S₀ (c + z)) = ∫ z in ball c r, S z := by
    have htranslate : (∫ z in ball (0 : ℂ) r, S₀ (c + z)) = ∫ z in ball c r, S₀ z := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      rw [← integral_add_left_eq_self (fun z ↦ (ball c r).indicator S₀ z) c]
      apply integral_congr_ae
      filter_upwards [] with z
      have hm : c + z ∈ ball c r ↔ z ∈ ball (0 : ℂ) r := by simp [mem_ball, dist_eq_norm]
      by_cases hz : z ∈ ball (0 : ℂ) r <;> simp [hz, hm]
    rw [htranslate]
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    exact indicator_of_mem (hball ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall hmem.2.le)) hz)) S
  simp only [hFval] at hi
  refine ⟨hi, ?_⟩
  change r * (∫ θ in (-Real.pi)..Real.pi, inner ℝ (F₀ (c + Complex.polarCoord.symm (r, θ)))
    (Complex.polarCoord.symm (1, θ))) = _ at hr
  simpa only [hFval, hSint] using hr




/-- The actual compact-test divergence law gives the outward circular flux law
at every center and almost every positive admissible radius. -/
theorem ae_circular_flux_eq_integral_ball_of_weak_divergence
    {Ω : TopologicalSpace.Opens ℂ} {F : ℂ → ℂ} {S : ℂ → ℝ}
    (hF : IntegrableOn F (Ω : Set ℂ) volume) (hS : IntegrableOn S (Ω : Set ℂ) volume)
    (hdiv : ∀ φ : TestFunction Ω ℝ ⊤,
      (∫ z in (Ω : Set ℂ), fderiv ℝ (φ : ℂ → ℝ) z (F z)) =
        -(∫ z in (Ω : Set ℂ), S z * φ z)) :
    ∀ c ∈ (Ω : Set ℂ), ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      closedBall c r ⊆ (Ω : Set ℂ) →
      IntervalIntegrable
        (fun θ ↦ inner ℝ (F (c + Complex.polarCoord.symm (r, θ)))
          (Complex.polarCoord.symm (1, θ))) volume (-Real.pi) Real.pi ∧
      r * (∫ θ in (-Real.pi)..Real.pi,
        inner ℝ (F (c + Complex.polarCoord.symm (r, θ)))
          (Complex.polarCoord.symm (1, θ))) = ∫ z in ball c r, S z := by
  intro c _hc
  let Q := {q : ℚ // 0 < (q : ℝ) ∧ closedBall c (q : ℝ) ⊆ (Ω : Set ℂ)}
  have hq : ∀ q : Q, ∀ᵐ r ∂volume,
      r ∈ Ioo (0 : ℝ) (q.val : ℝ) →
      IntervalIntegrable
        (fun θ ↦ inner ℝ (F (c + Complex.polarCoord.symm (r, θ)))
          (Complex.polarCoord.symm (1, θ))) volume (-Real.pi) Real.pi ∧
      r * (∫ θ in (-Real.pi)..Real.pi,
        inner ℝ (F (c + Complex.polarCoord.symm (r, θ)))
          (Complex.polarCoord.symm (1, θ))) = ∫ z in ball c r, S z := by
    intro q
    exact (ae_restrict_iff' measurableSet_Ioo).mp
      (stokes_local_radius hF hS hdiv c q.property.1 q.property.2)
  have hall := ae_all_iff.mpr hq
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem measurableSet_Ioi] with r hr hrpos hclosed
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open
    Ω.isOpen hclosed
  rw [cthickening_closedBall hδ.le (show 0 ≤ r from hrpos.le)] at hδsub
  obtain ⟨q, hrq, hqδ⟩ := exists_rat_btwn (show r < δ + r by linarith)
  exact hr (⟨q, hrpos.trans hrq, (closedBall_subset_closedBall hqδ.le).trans hδsub⟩ : Q)
    ⟨hrpos, hrq⟩

end CriticalPoint
