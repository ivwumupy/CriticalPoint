module

public import CriticalPoint.Analysis.UnitDiskSecondMoment
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing ball moments imply vanishing distributional divergence

An integrable field `G : ℂ → ℂ` on an open set `Ω` annihilates every smooth
compactly supported test derivative if its actual radial first moment vanishes
on every positive-radius ball whose closed ball lies in `Ω`. The hypothesis is
required at every center in `Ω`; neither smoothness nor a weak derivative of
`G`, nor a distributional conclusion, is assumed.

Extend `G` by zero, and choose a positive margin between the compact test support
and the complement of `Ω`. For smaller radii, multiply the ball identities by
the test and apply Fubini. Absolute integrability follows from the bound
`r * ‖φ c‖ * ‖G x‖`. Translating and scaling to the unit disk, and subtracting
the odd first moment, gives a vanishing integral of
`h⁻¹ * (φ (x + h • z) - φ x) * inner ℝ (G x) z`.

The compactly supported derivative makes the test globally Lipschitz. Thus the
last integrand is bounded by `C * ‖G x‖ * ‖z‖²`, an integrable product majorant.
Dominated convergence gives the integral of `fderiv ℝ φ x z * inner ℝ (G x) z`.
The proved isotropic disk moment is `(Real.pi / 4) * fderiv ℝ φ x (G x)`;
cancelling its positive coefficient proves the claimed derivative pairing.

This is the kernel-transfer step in Gu–Yau, Theorem 5.4, p. 19
(`critical-points.pdf`, extraction lines 1012–1033). Circular flux produces the
ball moments in a separate module. Weyl regularity and the surface theorems
are subsequent tasks, not claims of this module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open Set Filter Metric MeasureTheory
open scoped Topology Pointwise NNReal

namespace CriticalPoint

private theorem ballMoment_test_lipschitz {Ω : TopologicalSpace.Opens ℂ}
    (φ : TestFunction Ω ℝ ⊤) : ∃ C : ℝ≥0, LipschitzWith C (φ : ℂ → ℝ) := by
  obtain ⟨C, hC⟩ := (φ.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨⟨C, hC0⟩, lipschitzWith_of_nnnorm_fderiv_le
    (φ.contDiff.differentiable (by simp)) ?_⟩
  intro x
  exact hC x

private theorem ballMoment_support_margin {Ω : TopologicalSpace.Opens ℂ}
    (φ : TestFunction Ω ℝ ⊤) :
    ∃ δ > 0, ∀ c ∈ tsupport (φ : ℂ → ℝ), closedBall c δ ⊆ (Ω : Set ℂ) := by
  obtain ⟨δ, hδ, hsub⟩ := φ.hasCompactSupport.exists_cthickening_subset_open
    Ω.isOpen φ.tsupport_subset
  refine ⟨δ, hδ, fun c hc x hx ↦ hsub ?_⟩
  exact mem_cthickening_of_dist_le x c δ _ hc hx

private theorem ballMoment_integral_translate (f : ℂ → ℝ) (c : ℂ) (r : ℝ) :
    (∫ y in ball (0 : ℂ) r, f (c + y)) = ∫ y in ball c r, f y := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  rw [← integral_add_left_eq_self (fun y ↦ (ball c r).indicator f y) c]
  apply integral_congr_ae
  filter_upwards with y
  have hm : c + y ∈ ball c r ↔ y ∈ ball (0 : ℂ) r := by
    simp [mem_ball, dist_eq_norm]
  by_cases hy : y ∈ ball (0 : ℂ) r
  · simp [indicator_of_mem, hy, hm.mpr hy]
  · simp [indicator_of_notMem, hy, not_iff_not.mpr hm |>.mpr hy]

private theorem ballMoment_integral_odd (v : ℂ) :
    (∫ z in ball (0 : ℂ) 1, inner ℝ v z) = 0 := by
  let F : ℂ → ℝ := (ball (0 : ℂ) 1).indicator (fun z ↦ inner ℝ v z)
  have hodd : ∀ z, F (-z) = -F z := by
    intro z
    have hm : -z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 := by
      simp [mem_ball, dist_eq_norm]
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [F, indicator_of_mem hz, indicator_of_mem (hm.mpr hz), inner_neg_right]
    · simp [F, hz, not_iff_not.mpr hm |>.mpr hz]
  have hh := Measure.integral_comp_smul volume F (-1 : ℝ)
  norm_num [Complex.finrank_real_complex, hodd, integral_neg] at hh
  have hz : (∫ z, F z) = 0 := by linarith
  simpa only [F, integral_indicator measurableSet_ball] using hz

private theorem ballMoment_integrableOn_ball {f : ℂ → ℝ} (hf : Continuous f)
    (c : ℂ) (r : ℝ) : IntegrableOn f (ball c r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall

private noncomputable def ballMoment_centerKernel (φ : ℂ → ℝ) (G : ℂ → ℂ) (r : ℝ)
    (p : ℂ × ℂ) : ℝ :=
  {q : ℂ × ℂ | dist q.2 q.1 < r}.indicator
    (fun q ↦ φ q.1 * inner ℝ (G q.2) (q.2 - q.1)) p

private theorem ballMoment_centerKernel_integrable {φ : ℂ → ℝ} {G : ℂ → ℂ}
    (hφ : Integrable φ) (hG : Integrable G) {r : ℝ} (hr : 0 < r) :
    Integrable (ballMoment_centerKernel φ G r) (volume.prod volume) := by
  have hS : MeasurableSet {q : ℂ × ℂ | dist q.2 q.1 < r} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hm : AEStronglyMeasurable
      (fun q : ℂ × ℂ ↦ φ q.1 * inner ℝ (G q.2) (q.2 - q.1)) (volume.prod volume) :=
    hφ.aestronglyMeasurable.comp_fst.mul
      (hG.aestronglyMeasurable.comp_snd.inner
        (continuous_snd.sub continuous_fst).aestronglyMeasurable)
  apply ((hφ.norm.mul_prod hG.norm).mul_const r).mono' (hm.indicator hS)
  filter_upwards with p
  change ‖if dist p.2 p.1 < r then φ p.1 * inner ℝ (G p.2) (p.2 - p.1) else 0‖ ≤
    (‖φ p.1‖ * ‖G p.2‖) * r
  by_cases hp : dist p.2 p.1 < r
  · rw [ite_eq_left hp, norm_mul]
    calc
      ‖φ p.1‖ * ‖inner ℝ (G p.2) (p.2 - p.1)‖
          ≤ ‖φ p.1‖ * (‖G p.2‖ * ‖p.2 - p.1‖) := by
            gcongr
            exact norm_inner_le_norm _ _
      _ ≤ (‖φ p.1‖ * ‖G p.2‖) * r := by
        rw [← mul_assoc]
        gcongr
        exact (show ‖p.2 - p.1‖ < r by simpa only [dist_eq_norm] using hp).le
  · rw [ite_eq_right hp, norm_zero]
    positivity

private theorem ballMoment_fubini {φ : ℂ → ℝ} {G : ℂ → ℂ}
    (hφ : Integrable φ) (hG : Integrable G) {r : ℝ} (hr : 0 < r) :
    (∫ c, φ c * ∫ x in ball c r, inner ℝ (G x) (x - c)) =
      -(∫ x, ∫ y in ball (0 : ℂ) r, φ (x + y) * inner ℝ (G x) y) := by
  let F := ballMoment_centerKernel φ G r
  have hc (c : ℂ) : (∫ x, F (c, x)) =
      φ c * ∫ x in ball c r, inner ℝ (G x) (x - c) := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : dist x c < r <;> simp [F, ballMoment_centerKernel, mem_ball, hx]
  have hx (x : ℂ) : (∫ c, F (c, x)) =
      -(∫ y in ball (0 : ℂ) r, φ (x + y) * inner ℝ (G x) y) := by
    have heq : (∫ c, F (c, x)) =
        -(∫ c in ball x r, φ c * inner ℝ (G x) (c - x)) := by
      rw [← integral_neg, ← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      filter_upwards with c
      by_cases hc : dist c x < r
      · have hcx : dist x c < r := by simpa only [dist_comm] using hc
        change (if dist x c < r then φ c * inner ℝ (G x) (x - c) else 0) =
          (if dist c x < r then -(φ c * inner ℝ (G x) (c - x)) else 0)
        rw [ite_eq_left hcx, ite_eq_left hc, ← neg_sub c x, inner_neg_right, mul_neg]
      · have hcx : ¬ dist x c < r := by simpa only [dist_comm] using hc
        simp [F, ballMoment_centerKernel, mem_ball, hc, hcx]
    rw [heq, ← ballMoment_integral_translate (fun c ↦ φ c * inner ℝ (G x) (c - x)) x r]
    congr 1
    apply setIntegral_congr_fun measurableSet_ball
    intro y _hy
    simp only [add_sub_cancel_left]
  calc
    (∫ c, φ c * ∫ x in ball c r, inner ℝ (G x) (x - c))
        = ∫ c, ∫ x, F (c, x) := by simp only [hc]
    _ = ∫ x, ∫ c, F (c, x) :=
      integral_integral_swap (ballMoment_centerKernel_integrable hφ hG hr)
    _ = -(∫ x, ∫ y in ball (0 : ℂ) r, φ (x + y) * inner ℝ (G x) y) := by
      simp only [hx, integral_neg]

private theorem ballMoment_quotient_bound {φ : ℂ → ℝ} {C : ℝ≥0}
    (hφ : LipschitzWith C φ) {h : ℝ} (hh : 0 < h) (x z v : ℂ) :
    ‖(h⁻¹ * (φ (x + h • z) - φ x)) * inner ℝ v z‖ ≤
      (C : ℝ) * ‖v‖ * ‖z‖ ^ 2 := by
  rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
  calc
    (h⁻¹ * ‖φ (x + h • z) - φ x‖) * ‖inner ℝ v z‖
        ≤ (h⁻¹ * ((C : ℝ) * ‖h • z‖)) * (‖v‖ * ‖z‖) := by
          gcongr
          · simpa only [add_sub_cancel_left] using hφ.norm_sub_le (x + h • z) x
          · exact norm_inner_le_norm _ _
    _ = (C : ℝ) * ‖v‖ * ‖z‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      field_simp

private theorem ballMoment_quotient_measurable {φ : ℂ → ℝ} {G : ℂ → ℂ}
    (hφ : Continuous φ) (hG : AEStronglyMeasurable G volume) (h : ℝ) :
    AEStronglyMeasurable
      (fun p : ℂ × ℂ ↦ (h⁻¹ * (φ (p.1 + h • p.2) - φ p.1)) * inner ℝ (G p.1) p.2)
      (volume.prod (volume.restrict (ball (0 : ℂ) 1))) := by
  apply AEStronglyMeasurable.mul
  · apply aestronglyMeasurable_const.mul
    exact (hφ.comp (continuous_fst.add (continuous_snd.const_smul h))).aestronglyMeasurable.sub
      (hφ.comp continuous_fst).aestronglyMeasurable
  · exact hG.comp_fst.inner continuous_snd.aestronglyMeasurable

private theorem ballMoment_majorant_integrable {G : ℂ → ℂ} (hG : Integrable G) (C : ℝ) :
    Integrable (fun p : ℂ × ℂ ↦ C * ‖G p.1‖ * ‖p.2‖ ^ 2)
      (volume.prod (volume.restrict (ball (0 : ℂ) 1))) := by
  exact (hG.norm.const_mul C).mul_prod
    (ballMoment_integrableOn_ball (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop) 0 1)

private theorem ballMoment_quotient_integrable {φ : ℂ → ℝ} {G : ℂ → ℂ} {C : ℝ≥0}
    (hφ : LipschitzWith C φ) (hG : Integrable G) {h : ℝ} (hh : 0 < h) :
    Integrable
      (fun p : ℂ × ℂ ↦ (h⁻¹ * (φ (p.1 + h • p.2) - φ p.1)) * inner ℝ (G p.1) p.2)
      (volume.prod (volume.restrict (ball (0 : ℂ) 1))) := by
  exact (ballMoment_majorant_integrable hG C).mono'
    (ballMoment_quotient_measurable hφ.continuous hG.aestronglyMeasurable h)
    (ae_of_all _ fun p ↦ ballMoment_quotient_bound hφ hh p.1 p.2 (G p.1))

private theorem ballMoment_quotient_limit {φ : ℂ → ℝ} {G : ℂ → ℂ} {C : ℝ≥0}
    (hφ : Differentiable ℝ φ) (hLip : LipschitzWith C φ) (hG : Integrable G) :
    Tendsto
      (fun h : ℝ ↦ ∫ p : ℂ × ℂ,
        (h⁻¹ * (φ (p.1 + h • p.2) - φ p.1)) * inner ℝ (G p.1) p.2
          ∂volume.prod (volume.restrict (ball (0 : ℂ) 1)))
      (𝓝[>] 0)
      (𝓝 (∫ p : ℂ × ℂ, fderiv ℝ φ p.1 p.2 * inner ℝ (G p.1) p.2
        ∂volume.prod (volume.restrict (ball (0 : ℂ) 1)))) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℂ × ℂ ↦ (C : ℝ) * ‖G p.1‖ * ‖p.2‖ ^ 2)
  · exact Eventually.of_forall
      (ballMoment_quotient_measurable hφ.continuous hG.aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact ae_of_all _ fun p ↦ ballMoment_quotient_bound hLip hh p.1 p.2 (G p.1)
  · exact ballMoment_majorant_integrable hG C
  · apply ae_of_all
    intro p
    simpa only [smul_eq_mul] using
      ((hφ p.1).hasFDerivAt.hasLineDerivAt p.2).tendsto_slope_zero_right.mul
        (tendsto_const_nhds (x := inner ℝ (G p.1) p.2))

private theorem ballMoment_linearKernel_integrable {φ : ℂ → ℝ} {G : ℂ → ℂ} {C : ℝ≥0}
    (hdφ : Continuous (fderiv ℝ φ)) (hφ : LipschitzWith C φ) (hG : Integrable G) :
    Integrable (fun p : ℂ × ℂ ↦ fderiv ℝ φ p.1 p.2 * inner ℝ (G p.1) p.2)
      (volume.prod (volume.restrict (ball (0 : ℂ) 1))) := by
  apply (ballMoment_majorant_integrable hG C).mono'
  · exact ((hdφ.comp continuous_fst).clm_apply continuous_snd).aestronglyMeasurable.mul
      (hG.aestronglyMeasurable.comp_fst.inner continuous_snd.aestronglyMeasurable)
  · apply ae_of_all
    intro p
    rw [norm_mul]
    calc
      ‖fderiv ℝ φ p.1 p.2‖ * ‖inner ℝ (G p.1) p.2‖
          ≤ ((C : ℝ) * ‖p.2‖) * (‖G p.1‖ * ‖p.2‖) := by
            gcongr
            · exact ((fderiv ℝ φ p.1).le_opNorm p.2).trans
                (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hφ) (norm_nonneg p.2))
            · exact norm_inner_le_norm _ _
      _ = (C : ℝ) * ‖G p.1‖ * ‖p.2‖ ^ 2 := by ring

private theorem ballMoment_rescale (φ : ℂ → ℝ) (x v : ℂ) {h : ℝ} (hh : 0 < h) :
    (∫ y in ball (0 : ℂ) h, φ (x + y) * inner ℝ v y) =
      h ^ 3 * ∫ z in ball (0 : ℂ) 1, φ (x + h • z) * inner ℝ v z := by
  have hs := Measure.setIntegral_comp_smul_of_pos volume
    (fun y : ℂ ↦ φ (x + y) * inner ℝ v y) (ball (0 : ℂ) 1) hh
  rw [smul_ball hh.ne' (0 : ℂ) 1] at hs
  simp only [smul_zero, Real.norm_eq_abs, abs_of_pos hh, mul_one,
    Complex.finrank_real_complex, smul_eq_mul, inner_smul_right] at hs
  have hleft : (∫ z in ball (0 : ℂ) 1, φ (x + h • z) * (h * inner ℝ v z)) =
      h * ∫ z in ball (0 : ℂ) 1, φ (x + h • z) * inner ℝ v z := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_ball
    intro z _hz
    ring
  rw [hleft] at hs
  field_simp at hs
  nlinarith [hs]

private theorem ballMoment_subtract_odd {φ : ℂ → ℝ} (hφ : Continuous φ)
    (x v : ℂ) (h : ℝ) :
    (∫ z in ball (0 : ℂ) 1,
      (h⁻¹ * (φ (x + h • z) - φ x)) * inner ℝ v z) =
      h⁻¹ * ∫ z in ball (0 : ℂ) 1, φ (x + h • z) * inner ℝ v z := by
  have hfirst : IntegrableOn (fun z : ℂ ↦ φ (x + h • z) * inner ℝ v z) (ball (0 : ℂ) 1) :=
    ballMoment_integrableOn_ball (by fun_prop) 0 1
  have hsecond : IntegrableOn (fun z : ℂ ↦ φ x * inner ℝ v z) (ball (0 : ℂ) 1) :=
    ballMoment_integrableOn_ball (by fun_prop) 0 1
  simp_rw [mul_assoc, sub_mul]
  rw [integral_const_mul, integral_sub hfirst hsecond, integral_const_mul,
    ballMoment_integral_odd, mul_zero, sub_zero]

private theorem ballMoment_quotient_zero {φ : ℂ → ℝ} {G : ℂ → ℂ} {C : ℝ≥0}
    (hLip : LipschitzWith C φ) (hφ : Integrable φ) (hG : Integrable G)
    {h : ℝ} (hh : 0 < h)
    (hrow : ∀ c, φ c * ∫ x in ball c h, inner ℝ (G x) (x - c) = 0) :
    (∫ p : ℂ × ℂ, (h⁻¹ * (φ (p.1 + h • p.2) - φ p.1)) * inner ℝ (G p.1) p.2
      ∂volume.prod (volume.restrict (ball (0 : ℂ) 1))) = 0 := by
  have hJ : (∫ x, ∫ y in ball (0 : ℂ) h, φ (x + y) * inner ℝ (G x) y) = 0 := by
    have hF := ballMoment_fubini hφ hG hh
    simp only [hrow, integral_zero] at hF
    exact neg_eq_zero.mp hF.symm
  simp_rw [ballMoment_rescale φ _ _ hh] at hJ
  rw [integral_const_mul] at hJ
  have hI := (mul_eq_zero.mp hJ).resolve_left (pow_ne_zero _ hh.ne')
  rw [integral_prod _ (ballMoment_quotient_integrable hLip hG hh)]
  simp_rw [ballMoment_subtract_odd hLip.continuous _ _ h]
  rw [integral_const_mul, hI, mul_zero]

/-- An integrable planar field whose radial first moment vanishes on every
admissible ball annihilates the derivative of every compactly supported smooth test. -/
theorem integral_fderiv_apply_eq_zero_of_zero_ball_moments
    {Ω : TopologicalSpace.Opens ℂ} {G : ℂ → ℂ}
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (hball : ∀ c ∈ (Ω : Set ℂ), ∀ r : ℝ, 0 < r →
      closedBall c r ⊆ (Ω : Set ℂ) →
      (∫ x in ball c r, inner ℝ (G x) (x - c)) = 0)
    (φ : TestFunction Ω ℝ ⊤) :
    (∫ x in (Ω : Set ℂ), fderiv ℝ (φ : ℂ → ℝ) x (G x)) = 0 := by
  let G₀ : ℂ → ℂ := (Ω : Set ℂ).indicator G
  have hG₀ : Integrable G₀ := hG.integrable_indicator Ω.isOpen.measurableSet
  obtain ⟨C, hLip⟩ := ballMoment_test_lipschitz φ
  obtain ⟨δ, hδ, hmargin⟩ := ballMoment_support_margin φ
  have hzero : ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∫ p : ℂ × ℂ,
        (h⁻¹ * (φ (p.1 + h • p.2) - φ p.1)) * inner ℝ (G₀ p.1) p.2
          ∂volume.prod (volume.restrict (ball (0 : ℂ) 1))) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    apply ballMoment_quotient_zero hLip
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport) hG₀ hh.1
    intro c
    by_cases hc : c ∈ tsupport (φ : ℂ → ℝ)
    · have hcΩ : c ∈ (Ω : Set ℂ) := φ.tsupport_subset hc
      have hclosed : closedBall c h ⊆ (Ω : Set ℂ) :=
        (closedBall_subset_closedBall hh.2.le).trans (hmargin c hc)
      have hreplace : (∫ x in ball c h, inner ℝ (G₀ x) (x - c)) =
          ∫ x in ball c h, inner ℝ (G x) (x - c) := by
        apply setIntegral_congr_fun measurableSet_ball
        intro x hx
        have hxΩ := hclosed (ball_subset_closedBall hx)
        simp only [G₀, indicator_of_mem hxΩ]
      rw [hreplace, hball c hcΩ h hh.1 hclosed, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hc, zero_mul]
  have hlimit := ballMoment_quotient_limit
    (φ.contDiff.differentiable (by simp)) hLip hG₀
  have hlimitZero :
      (∫ p : ℂ × ℂ, fderiv ℝ (φ : ℂ → ℝ) p.1 p.2 * inner ℝ (G₀ p.1) p.2
        ∂volume.prod (volume.restrict (ball (0 : ℂ) 1))) = 0 :=
    tendsto_nhds_unique (hlimit.congr' hzero) tendsto_const_nhds
  rw [integral_prod _ (ballMoment_linearKernel_integrable
    (φ.contDiff.continuous_fderiv (by simp)) hLip hG₀)] at hlimitZero
  simp_rw [integral_unitDisk_linear_mul_inner, integral_const_mul] at hlimitZero
  have hfull : (∫ x, fderiv ℝ (φ : ℂ → ℝ) x (G₀ x)) = 0 :=
    (mul_eq_zero.mp hlimitZero).resolve_left (by positivity)
  rw [← integral_indicator Ω.isOpen.measurableSet]
  convert hfull using 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ (Ω : Set ℂ) <;> simp [G₀, hx]

end CriticalPoint
