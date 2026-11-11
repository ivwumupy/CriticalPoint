module

public import CriticalPoint.Analysis.PolarWeakSlicing
import CriticalPoint.Analysis.WeakJacobianCutoff
import CriticalPoint.Analysis.WeakBallStokes
import CriticalPoint.Analysis.ZeroCircularFlux
import CriticalPoint.Analysis.SmallMassDiskSubsequence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A harmonic disk from the genuine weak projection system

On a nonempty open subset of the complex plane, let `G` be the actual L1 weak
gradient of the L1 scalar `w`. Assume measurable unit data `a,b` satisfy the
genuine compact-test weak equations `grad a = 2b iG`, `grad b = -2a iG`. Original
strict-sublevel truncated L2 energy grows at most linearly in the integer level
on each relatively compact ball. The principal theorem constructs a disk of
positive radius with closure in the original domain where `G` has zero weak
divergence. Thus the original `w` is weakly harmonic on that disk.

First choose a finite-volume interior ball and restrict the actual weak tests.
Scale a fixed smooth real bump by `n+1`, with plateau radius `n+1`, support radius
`2(n+1)`, and derivative bound `L/(n+1)`. The original energy bound at `3(n+1)`
gives a common `6LC` budget for the actual nonnegative Jacobian errors. This
larger strict sublevel also gives the closed truncations required by the cutoff
identity without changing the original energy hypothesis at its endpoints.
The finite-disk mass theorem selects a fixed interior disk and an increasing
subsequence with every error integral below `pi/2`.

For each center, the proved scalar circular slicing theorem supplies a bounded
AC representative of the original circular `w`. A sufficiently large selected
cutoff is therefore one AE on that circle. The genuine cutoff weak divergence
identity and weak Stokes theorem identify its actual normal flux with its ball
error integral. Periodicity of the actual circle map bridges the angle intervals
`0..2*pi` and `-pi..pi`. The uniform strict margin and the actual projection flux
quantization force zero flux. Countable rational-radius exhaustion gives this
for every center and AE admissible radius. The proved zero-circular-flux transfer
then yields the compact-test weak harmonicity conclusion. No circular identity,
regular original representative, small disk, or flux bound is assumed.

Source: Gu–Yau, `critical-points.pdf`, Theorem5.4 pp18–19, extraction lines805–882.
Weyl smoothness and the subsequent regularity of the weak projection fields are
separate consequences; this module proves the genuine weak harmonic disk step.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace CriticalPoint

private theorem harmonicDisk_weak_gradient_mono
    {Ω U : TopologicalSpace.Opens ℂ} (hU : U ≤ Ω)
    {f : ℂ → ℝ} {H : ℂ → ℂ}
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (H x) v * ψ x)) :
    ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ (H x) v * ψ x) := by
  intro v ψ
  let ψΩ : TestFunction Ω ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hU⟩
  have hl : (∫ x in (Ω : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
      (∫ x in (U : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x v) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hU
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx.2 (ψ.tsupport_subset h))]
    simp
  have hr : (∫ x in (Ω : Set ℂ), inner ℝ (H x) v * ψ x) =
      (∫ x in (U : Set ℂ), inner ℝ (H x) v * ψ x) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hU
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx.2 (ψ.tsupport_subset h))]
    simp
  exact hl.symm.trans ((hgrad v ψΩ).trans (congrArg Neg.neg hr))

private theorem harmonicDisk_unit_integrable
    {Ω : TopologicalSpace.Opens ℂ} (hΩ : volume (Ω : Set ℂ) < ⊤)
    {a b : ℂ → ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ω : Set ℂ)))
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1) :
    IntegrableOn a (Ω : Set ℂ) volume ∧ IntegrableOn b (Ω : Set ℂ) volume := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set ℂ)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hΩ⟩
  constructor
  · apply Integrable.mono' (integrable_const (1 : ℝ)) ha
    filter_upwards [hu] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (b x)]
  · apply Integrable.mono' (integrable_const (1 : ℝ)) hb
    filter_upwards [hu] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (a x)]



private noncomputable def harmonicDisk_bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def harmonicDisk_cutoff (n : ℕ) (t : ℝ) : ℝ :=
  harmonicDisk_bump (t / (n + 1 : ℝ))

private theorem harmonicDisk_cutoff_smooth (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (harmonicDisk_cutoff n) :=
  harmonicDisk_bump.contDiff.comp (contDiff_id.div_const _)

private theorem harmonicDisk_cutoff_range (n : ℕ) (t : ℝ) :
    0 ≤ harmonicDisk_cutoff n t ∧ harmonicDisk_cutoff n t ≤ 1 :=
  ⟨harmonicDisk_bump.nonneg, harmonicDisk_bump.le_one⟩

private theorem harmonicDisk_cutoff_one (n : ℕ) {t : ℝ} (ht : |t| ≤ (n + 1 : ℝ)) :
    harmonicDisk_cutoff n t = 1 := by
  apply harmonicDisk_bump.one_of_mem_closedBall
  change dist (t / (n + 1 : ℝ)) 0 ≤ 1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (show (0 : ℝ) < n + 1 by positivity),
    div_le_one (show (0 : ℝ) < n + 1 by positivity)]
  exact ht

private theorem harmonicDisk_cutoff_zero (n : ℕ) {t : ℝ}
    (ht : 2 * (n + 1 : ℝ) ≤ |t|) : harmonicDisk_cutoff n t = 0 := by
  apply harmonicDisk_bump.zero_of_le_dist
  change 2 ≤ dist (t / (n + 1 : ℝ)) 0
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (show (0 : ℝ) < n + 1 by positivity),
    le_div_iff₀ (show (0 : ℝ) < n + 1 by positivity)]
  exact ht

private theorem harmonicDisk_cutoff_support (n : ℕ) :
    tsupport (harmonicDisk_cutoff n) ⊆ Icc (- (2 * (n + 1 : ℝ))) (2 * (n + 1 : ℝ)) := by
  apply closure_minimal ?_ isClosed_Icc
  intro t ht
  have ht' : |t| < 2 * (n + 1 : ℝ) := by
    by_contra hn
    exact ht (harmonicDisk_cutoff_zero n (le_of_not_gt hn))
  exact ⟨(abs_lt.mp ht').1.le, (abs_lt.mp ht').2.le⟩

private theorem harmonicDisk_cutoff_compact (n : ℕ) :
    HasCompactSupport (harmonicDisk_cutoff n) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (harmonicDisk_cutoff_support n)

private theorem harmonicDisk_cutoff_deriv (n : ℕ) (t : ℝ) :
    deriv (harmonicDisk_cutoff n) t =
      deriv (harmonicDisk_bump : ℝ → ℝ) (t / (n + 1 : ℝ)) / (n + 1 : ℝ) := by
  exact (((harmonicDisk_bump.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp t
    ((hasDerivAt_id t).div_const (n + 1 : ℝ))).deriv.trans (by simp [div_eq_mul_inv])

private theorem harmonicDisk_cutoff_bound : ∃ L : ℝ, 0 ≤ L ∧
    ∀ (n : ℕ) (t : ℝ), |deriv (harmonicDisk_cutoff n) t| ≤ L / (n + 1 : ℝ) := by
  have hdc : Continuous (deriv (harmonicDisk_bump : ℝ → ℝ)) :=
    (harmonicDisk_bump.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hdk : HasCompactSupport (deriv (harmonicDisk_bump : ℝ → ℝ)) :=
    harmonicDisk_bump.hasCompactSupport.deriv
  obtain ⟨M, hM⟩ := hdc.bounded_above_of_compact_support hdk
  refine ⟨max M 0, le_max_right _ _, fun n t ↦ ?_⟩
  rw [harmonicDisk_cutoff_deriv, abs_div,
    abs_of_pos (show (0 : ℝ) < n + 1 by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (hM _).trans (le_max_left _ _)

private theorem harmonicDisk_cutoff_energy
    {U : Set ℂ} (hU : MeasurableSet U) {w : ℂ → ℝ} {G : ℂ → ℂ} {C L : ℝ}
    (hw : AEStronglyMeasurable w (volume.restrict U))
    (hG : AEStronglyMeasurable G (volume.restrict U))
    (hL : 0 ≤ L)
    (hderiv : ∀ (n : ℕ) (t : ℝ), |deriv (harmonicDisk_cutoff n) t| ≤ L / (n + 1 : ℝ))
    (hE : ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (U ∩ {x | |w x| < (m : ℝ)}) volume ∧
      (∫ x in U ∩ {x | |w x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ)) :
    ∀ n : ℕ,
      MemLp ({x | |w x| ≤ 2 * (n + 1 : ℝ)}.indicator G) 2 (volume.restrict U) ∧
      IntegrableOn (fun x ↦ |2 * harmonicDisk_cutoff n (w x) *
        deriv (harmonicDisk_cutoff n) (w x)| * ‖G x‖ ^ 2) U volume ∧
      (∫ x in U, |2 * harmonicDisk_cutoff n (w x) *
        deriv (harmonicDisk_cutoff n) (w x)| * ‖G x‖ ^ 2) ≤ 6 * L * C := by
  intro n
  let N : ℕ := 3 * (n + 1)
  have hN : 0 < N := by dsimp only [N]; positivity
  have hNcast : (N : ℝ) = 3 * (n + 1 : ℝ) := by dsimp only [N]; push_cast; ring
  obtain ⟨hI, hB⟩ := hE N hN
  have hm : NullMeasurableSet {x | |w x| < (N : ℝ)} (volume.restrict U) :=
    hw.norm.nullMeasurableSet_lt aestronglyMeasurable_const
  have hm' : NullMeasurableSet {x | |w x| ≤ 2 * (n + 1 : ℝ)} (volume.restrict U) :=
    hw.norm.nullMeasurableSet_le aestronglyMeasurable_const
  have hI' : IntegrableOn (fun x ↦ ‖G x‖ ^ 2) {x | |w x| < (N : ℝ)}
      (volume.restrict U) := by
    simpa only [IntegrableOn, Measure.restrict_restrict' hU, inter_comm] using hI
  let J : ℂ → ℝ := {x | |w x| < (N : ℝ)}.indicator (fun x ↦ ‖G x‖ ^ 2)
  have hJ : Integrable J (volume.restrict U) := hI'.integrable_indicator₀ hm
  have hJint : (∫ x in U, J x) ≤ C * (N : ℝ) := by
    simpa only [J, integral_indicator₀ hm, Measure.restrict_restrict' hU, inter_comm] using hB
  have htrunc : MemLp ({x | |w x| ≤ 2 * (n + 1 : ℝ)}.indicator G) 2
      (volume.restrict U) := by
    apply (memLp_two_iff_integrable_sq_norm (hG.indicator₀ hm')).mpr
    apply hJ.mono' ((hG.indicator₀ hm').norm.pow 2)
    filter_upwards [] with x
    by_cases hx : |w x| ≤ 2 * (n + 1 : ℝ)
    · have hxN : |w x| < (N : ℝ) := by rw [hNcast]; nlinarith
      simp [J, Pi.pow_apply, Set.indicator_apply, hx, hxN]
    · simp only [Pi.pow_apply, Set.indicator_apply, mem_ofPred_eq, hx, ite_false, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), norm_zero]
      exact indicator_nonneg (fun x _ ↦ sq_nonneg ‖G x‖) _
  let e : ℂ → ℝ := fun x ↦ |2 * harmonicDisk_cutoff n (w x) *
    deriv (harmonicDisk_cutoff n) (w x)| * ‖G x‖ ^ 2
  have heb : ∀ x, ‖e x‖ ≤ (2 * L / (n + 1 : ℝ)) * J x := by
    intro x
    have hn : (0 : ℝ) < n + 1 := by positivity
    by_cases hx : |w x| < (N : ℝ)
    · simp only [e, J, Set.indicator_apply, mem_ofPred_eq, hx, ite_true,
        norm_mul, Real.norm_eq_abs, abs_abs, abs_pow, abs_norm]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        2 * |harmonicDisk_cutoff n (w x)| * |deriv (harmonicDisk_cutoff n) (w x)| ≤
            2 * 1 * (L / (n + 1 : ℝ)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left
              (by simpa only [abs_of_nonneg (harmonicDisk_cutoff_range n (w x)).1] using
                (harmonicDisk_cutoff_range n (w x)).2) (by norm_num)
          · exact hderiv n (w x)
          · exact abs_nonneg _
          · norm_num
        _ = _ := by ring
    · have hz : harmonicDisk_cutoff n (w x) = 0 := by
        apply harmonicDisk_cutoff_zero
        rw [hNcast] at hx
        linarith [le_of_not_gt hx]
      simp [e, hz, J, hx]
  have hem : AEStronglyMeasurable e (volume.restrict U) :=
    (((harmonicDisk_cutoff_smooth n).continuous.comp_aestronglyMeasurable hw).const_mul 2
      |>.mul (((harmonicDisk_cutoff_smooth n).continuous_deriv (by simp)).comp_aestronglyMeasurable hw)
      |>.norm).mul (hG.norm.pow 2)
  have he : Integrable e (volume.restrict U) :=
    (hJ.const_mul (2 * L / (n + 1 : ℝ))).mono' hem (Eventually.of_forall heb)
  refine ⟨htrunc, he, ?_⟩
  calc
    (∫ x in U, e x) ≤ ∫ x in U, (2 * L / (n + 1 : ℝ)) * J x := by
      apply integral_mono_ae he (hJ.const_mul _)
      filter_upwards [] with x
      exact (le_abs_self (e x)).trans (heb x)
    _ = (2 * L / (n + 1 : ℝ)) * ∫ x in U, J x := integral_const_mul _ _
    _ ≤ (2 * L / (n + 1 : ℝ)) * (C * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hJint (by positivity)
    _ = 6 * L * C := by rw [hNcast]; field_simp; ring



private theorem harmonicDisk_polar_circle (c : ℂ) (r t : ℝ) :
    c + Complex.polarCoord.symm (r,t) = circleMap c r t := by
  simp only [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  norm_cast

private theorem harmonicDisk_polar_unit (t : ℝ) :
    Complex.polarCoord.symm (1,t) = Complex.exp (t * Complex.I) := by
  simpa only [circleMap, Complex.ofReal_one, one_mul, zero_add] using
    harmonicDisk_polar_circle 0 1 t

private theorem harmonicDisk_normal_periodic (F : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    Function.Periodic (fun t ↦ inner ℝ (F (circleMap c r t))
      (Complex.exp (t * Complex.I))) (2 * Real.pi) := by
  intro t
  dsimp only
  rw [periodic_circleMap c r t]
  have he : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (t * Complex.I) := by
    simpa only [circleMap, Complex.ofReal_one, one_mul, zero_add] using periodic_circleMap 0 1 t
  rw [he]

private theorem harmonicDisk_normal_shift (F : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    (∫ t in (-Real.pi)..Real.pi, inner ℝ (F (circleMap c r t))
      (Complex.exp (t * Complex.I))) =
      ∫ t in 0..(2 * Real.pi), inner ℝ (F (circleMap c r t))
        (Complex.exp (t * Complex.I)) := by
  have h := (harmonicDisk_normal_periodic F c r).intervalIntegral_add_eq (-Real.pi) 0
  simpa only [zero_add, neg_add_eq_sub, two_mul, sub_self, add_sub_cancel_left] using h


private theorem harmonicDisk_zero_flux_local
    {U : TopologicalSpace.Opens ℂ} (hUvol : volume (U : Set ℂ) < ⊤)
    {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (U : Set ℂ) volume)
    (hG : IntegrableOn G (U : Set ℂ) volume)
    (ha : AEStronglyMeasurable a (volume.restrict (U : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (U : Set ℂ)))
    (hunit : ∀ᵐ x ∂volume.restrict (U : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hgradw : ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ (G x) v * ψ x))
    (hgrada : ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ ((2*b x) • (Complex.I * G x)) v * ψ x))
    (hgradb : ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ (-(2*a x) • (Complex.I * G x)) v * ψ x))
    (htrunc : ∀ n : ℕ, MemLp ({x | |w x| ≤ 2 * (n + 1 : ℝ)}.indicator G) 2
      (volume.restrict (U : Set ℂ)))
    {d : ℂ} {s : ℝ} (hD : closedBall d s ⊆ (U : Set ℂ))
    {m : ℕ → ℕ} (hm : StrictMono m)
    (hsmall : ∀ l, (∫ x in ball d s, |2 * harmonicDisk_cutoff (m l) (w x) *
      deriv (harmonicDisk_cutoff (m l)) (w x)| * ‖G x‖ ^ 2) < Real.pi / 2)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hball : ball c R ⊆ ball d s) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      IntervalIntegrable (fun t ↦ inner ℝ (G (c + Complex.polarCoord.symm (r,t)))
        (Complex.polarCoord.symm (1,t))) volume (-Real.pi) Real.pi ∧
      r * (∫ t in (-Real.pi)..Real.pi, inner ℝ (G (c + Complex.polarCoord.symm (r,t)))
        (Complex.polarCoord.symm (1,t))) = 0 := by
  have hballU : ball c R ⊆ (U : Set ℂ) := hball.trans (ball_subset_closedBall.trans hD)
  obtain ⟨haI, hbI⟩ := harmonicDisk_unit_integrable hUvol ha hb hunit
  have hgb : ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ (-((2*a x) • (Complex.I * G x))) v * ψ x) := by
    simpa only [neg_smul] using hgradb
  let F : ℕ → ℂ → ℂ := fun n x ↦ harmonicDisk_cutoff n (w x) ^ 2 • G x
  let S : ℕ → ℂ → ℝ := fun n x ↦ 2 * harmonicDisk_cutoff n (w x) *
    deriv (harmonicDisk_cutoff n) (w x) * ‖G x‖ ^ 2
  have hcut (n : ℕ) := integrable_divergence_projection_cutoff hUvol hw hG ha hb hunit
    hgradw hgrada hgb (harmonicDisk_cutoff n) (harmonicDisk_cutoff_smooth n)
    (harmonicDisk_cutoff_compact n) (harmonicDisk_cutoff_support n) (htrunc n)
  have hs (n : ℕ) := ae_circular_flux_eq_integral_ball_of_weak_divergence
    (hcut n).1 (hcut n).2.1 (hcut n).2.2 c (hballU (mem_ball_self hR))
  have hsall := ae_all_iff.mpr hs
  have hsrect := ae_restrict_of_ae_restrict_of_subset
    (show Ioo (0 : ℝ) R ⊆ Ioi 0 from fun _ hx ↦ hx.1) hsall
  filter_upwards [ae_exists_periodic_ac_circle_representative_of_weak_gradient
      hw hG hgradw hballU,
    ae_exists_periodic_rotation_of_weak_projection_system
      haI hbI hG hunit hgrada hgradb hballU,
    ae_circle_flux_quantized_of_weak_projection_system
      haI hbI hG hunit hgrada hgradb hballU,
    hsrect, ae_restrict_mem measurableSet_Ioo] with r hwr hrot hquant hst hr
  obtain ⟨W, hW, hWeq, _, _, _⟩ := hwr
  obtain ⟨α, β, _, _, _, _, _, _, _, hq, _⟩ := hrot
  obtain ⟨k, hk⟩ := hquant
  have hclosed : closedBall c r ⊆ (U : Set ℂ) :=
    (closedBall_subset_ball hr.2).trans hballU
  have hWcont : ContinuousOn W (Icc 0 (2 * Real.pi)) := by
    simpa only [uIcc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)] using hW.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hWcont
  obtain ⟨l, hl⟩ := exists_nat_ge B
  have hMl : B ≤ (m l + 1 : ℝ) := by
    exact hl.trans (by exact_mod_cast (hm.id_le l).trans (Nat.le_succ _))
  have hplateau : (fun t ↦ harmonicDisk_cutoff (m l) (w (circleMap c r t)))
      =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] (fun _ ↦ 1) := by
    filter_upwards [hWeq, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    apply harmonicDisk_cutoff_one
    rw [← ht]
    exact (hB t ⟨hmem.1.le, hmem.2.le⟩).trans hMl
  have hpair : (∫ t in 0..(2 * Real.pi), inner ℝ (F (m l) (circleMap c r t))
      (Complex.exp (t * Complex.I))) =
      ∫ t in 0..(2 * Real.pi), inner ℝ (G (circleMap c r t))
        (Complex.exp (t * Complex.I)) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity),
      ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hplateau] with t ht
    simp only [F, ht, one_pow, one_smul]
  obtain ⟨_, hstokes⟩ := hst (m l) hclosed
  have hflux : (∫ t in 0..(2 * Real.pi), r * inner ℝ (G (circleMap c r t))
      (Complex.exp (t * Complex.I))) = ∫ x in ball c r, S (m l) x := by
    rw [intervalIntegral.integral_const_mul, ← hpair, ← harmonicDisk_normal_shift]
    simpa only [F, S, harmonicDisk_polar_circle, harmonicDisk_polar_unit] using hstokes
  have herr : |∫ x in ball c r, S (m l) x| < Real.pi := by
    have hballsub : ball c r ⊆ ball d s := (ball_subset_ball hr.2.le).trans hball
    have hballU' : ball c r ⊆ (U : Set ℂ) := hballsub.trans (ball_subset_closedBall.trans hD)
    have hSI : IntegrableOn (S (m l)) (U : Set ℂ) volume := (hcut (m l)).2.1
    have hSabs : IntegrableOn (fun x ↦ |S (m l) x|) (U : Set ℂ) volume := hSI.abs
    calc
      |∫ x in ball c r, S (m l) x| ≤ ∫ x in ball c r, |S (m l) x| :=
        by simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun x ↦ S (m l) x)
            (μ := volume.restrict (ball c r)))
      _ ≤ ∫ x in ball d s, |S (m l) x| :=
        setIntegral_mono_set (hSabs.mono_set (ball_subset_closedBall.trans hD))
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun x hx ↦ hballsub hx)
      _ = ∫ x in ball d s, |2 * harmonicDisk_cutoff (m l) (w x) *
          deriv (harmonicDisk_cutoff (m l)) (w x)| * ‖G x‖ ^ 2 := by
        simp only [S, abs_mul, abs_of_nonneg (sq_nonneg ‖G _‖)]
      _ < Real.pi / 2 := hsmall l
      _ < Real.pi := by linarith [Real.pi_pos]
  have hkabs : |(k : ℝ)| < 1 := by
    rw [← hflux, hk, abs_mul, abs_of_pos Real.pi_pos] at herr
    nlinarith [Real.pi_pos]
  have hkzero : k = 0 := by exact_mod_cast (Int.abs_lt_one_iff.mp (by exact_mod_cast hkabs))
  have hzero : (∫ t in 0..(2 * Real.pi), r * inner ℝ (G (circleMap c r t))
      (Complex.exp (t * Complex.I))) = 0 := by simpa only [hkzero, Int.cast_zero, zero_mul] using hk
  constructor
  · have hi : IntervalIntegrable (fun t ↦ inner ℝ (G (circleMap c r t))
        (Complex.exp (t * Complex.I))) volume 0 (2 * Real.pi) :=
      (hq.const_mul (r⁻¹)).congr (fun t _ ↦ by
        simp only [← mul_assoc, inv_mul_cancel₀ hr.1.ne', one_mul])
    simpa only [harmonicDisk_polar_circle, harmonicDisk_polar_unit] using
      (harmonicDisk_normal_periodic G c r).intervalIntegrable₀
        (by positivity : 2 * Real.pi ≠ 0) hi (-Real.pi) Real.pi
  · simpa only [harmonicDisk_polar_circle, harmonicDisk_polar_unit,
      harmonicDisk_normal_shift, intervalIntegral.integral_const_mul] using hzero

/-- With a single truncated-energy bound on U, sufficiently many disjoint
disks in U include one on which the weak divergence vanishes. The centers
are prescribed so this applies to disks around putative singular points. -/
theorem exists_regular_center_of_disjoint_disks
    {U : TopologicalSpace.Opens ℂ}
    (hUvol : volume (U : Set ℂ) < ⊤)
    {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (U : Set ℂ) volume)
    (hG : IntegrableOn G (U : Set ℂ) volume)
    (ha : AEStronglyMeasurable a (volume.restrict (U : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (U : Set ℂ)))
    (hunit : ∀ᵐ x ∂volume.restrict (U : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hgradw : ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ (G x) v * ψ x))
    (hgrada : ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ ((2*b x) • (Complex.I * G x)) v * ψ x))
    (hgradb : ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ (-(2*a x) • (Complex.I * G x)) v * ψ x))
    {C : ℝ}
    (hE : ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) ((U : Set ℂ) ∩ {x | |w x| < (m : ℝ)}) volume ∧
      (∫ x in (U : Set ℂ) ∩ {x | |w x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ)) :
    ∃ N : ℕ, ∀ (c : Fin N → ℂ) (s : ℝ), 0 < s →
      (∀ i, closedBall (c i) s ⊆ (U : Set ℂ)) →
      (Pairwise fun i j ↦ Disjoint (closedBall (c i) s) (closedBall (c j) s)) →
      ∃ i, ∀ φ : TestFunction (⟨ball (c i) s, isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤,
        (∫ x in ball (c i) s, fderiv ℝ (φ : ℂ → ℝ) x (G x)) = 0 := by
  obtain ⟨L, hL, hd⟩ := harmonicDisk_cutoff_bound
  have hest := harmonicDisk_cutoff_energy U.isOpen.measurableSet
    hw.aestronglyMeasurable hG.aestronglyMeasurable hL hd hE
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * L * C / (Real.pi / 2))
  refine ⟨N, ?_⟩
  intro centers s _hs hsub hdisj
  obtain ⟨i, m, hm, hsmall⟩ := exists_small_disk_of_disjoint_family
    (fun n ↦ (hest n).2.1)
    (fun n ↦ Eventually.of_forall fun x ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun n ↦ (hest n).2.2) ((div_lt_iff₀ (by positivity : 0 < Real.pi / 2)).mp hN)
    centers s hsub hdisj
  refine ⟨i, ?_⟩
  let d := centers i
  have hD := hsub i
  let D : TopologicalSpace.Opens ℂ := ⟨ball d s, isOpen_ball⟩
  have hDU : (D : Set ℂ) ⊆ (U : Set ℂ) := ball_subset_closedBall.trans hD
  apply integral_fderiv_apply_eq_zero_of_zero_circular_flux (Ω := D) (hG.mono_set hDU)
  intro c hc
  let Q := {q : ℚ // 0 < (q : ℝ) ∧ closedBall c (q : ℝ) ⊆ (D : Set ℂ)}
  have hq : ∀ q : Q, ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo 0 (q.val : ℝ) →
      IntervalIntegrable (fun t ↦ inner ℝ (G (c + Complex.polarCoord.symm (r,t)))
        (Complex.polarCoord.symm (1,t))) volume (-Real.pi) Real.pi ∧
      r * (∫ t in (-Real.pi)..Real.pi, inner ℝ (G (c + Complex.polarCoord.symm (r,t)))
        (Complex.polarCoord.symm (1,t))) = 0 := by
    intro q
    apply (ae_restrict_iff' measurableSet_Ioo).mp
    exact harmonicDisk_zero_flux_local hUvol hw hG ha hb hunit hgradw hgrada hgradb
      (fun n ↦ (hest n).1) hD hm hsmall q.property.1
      (ball_subset_closedBall.trans q.property.2)
  have hall := ae_all_iff.mpr hq
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem measurableSet_Ioi] with r hr hrpos hclosed
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open D.isOpen hclosed
  rw [cthickening_closedBall hδ.le hrpos.le] at hδsub
  obtain ⟨q, hrq, hqδ⟩ := exists_rat_btwn (show r < δ + r by linarith)
  exact hr (⟨q, hrpos.trans hrq, (closedBall_subset_closedBall hqδ.le).trans hδsub⟩ : Q)
    ⟨hrpos, hrq⟩

private theorem harmonicDisk_exists_of_energy
    {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hUvol : volume (U : Set ℂ) < ⊤)
    {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (U : Set ℂ) volume)
    (hG : IntegrableOn G (U : Set ℂ) volume)
    (ha : AEStronglyMeasurable a (volume.restrict (U : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (U : Set ℂ)))
    (hunit : ∀ᵐ x ∂volume.restrict (U : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hgradw : ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ (G x) v * ψ x))
    (hgrada : ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ ((2*b x) • (Complex.I * G x)) v * ψ x))
    (hgradb : ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ (-(2*a x) • (Complex.I * G x)) v * ψ x))
    {C : ℝ}
    (hE : ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) ((U : Set ℂ) ∩ {x | |w x| < (m : ℝ)}) volume ∧
      (∫ x in (U : Set ℂ) ∩ {x | |w x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ)) :
    ∃ (d : ℂ) (s : ℝ), 0 < s ∧ closedBall d s ⊆ (U : Set ℂ) ∧
      ∀ φ : TestFunction (⟨ball d s, isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤,
        (∫ x in ball d s, fderiv ℝ (φ : ℂ → ℝ) x (G x)) = 0 := by
  obtain ⟨N, hN⟩ := exists_regular_center_of_disjoint_disks hUvol hw hG ha hb hunit
    hgradw hgrada hgradb hE
  obtain ⟨c, r, hr, hsub, hdisj⟩ := exists_disjoint_closedBalls_in_open U.isOpen hUne N
  obtain ⟨i, hi⟩ := hN c r hr hsub hdisj
  exact ⟨c i, r, hr, hsub i, hi⟩

/-- The actual planar weak projection system and original local linear truncated
energy bounds imply weak harmonicity on an internally selected nonempty disk. -/
theorem exists_nonempty_disk_weakly_harmonic
    {Ω : TopologicalSpace.Opens ℂ} (hne : (Ω : Set ℂ).Nonempty)
    {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ω : Set ℂ)))
    (hunit : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hgradw : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    (hgrada : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((2*b x) • (Complex.I * G x)) v * ψ x))
    (hgradb : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (-(2*a x) • (Complex.I * G x)) v * ψ x))
    (henergy : ∀ (c : ℂ) (ρ : ℝ), 0 < ρ → closedBall c ρ ⊆ (Ω : Set ℂ) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball c ρ ∩ {x | |w x| < (m : ℝ)}) volume ∧
        (∫ x in ball c ρ ∩ {x | |w x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ)) :
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ closedBall c r ⊆ (Ω : Set ℂ) ∧
      ∀ φ : TestFunction (⟨ball c r, isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤,
        (∫ x in ball c r, fderiv ℝ (φ : ℂ → ℝ) x (G x)) = 0 := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp Ω.isOpen p hp
  let ρ : ℝ := ε / 2
  have hρ : 0 < ρ := half_pos hε
  have hclosed : closedBall p ρ ⊆ (Ω : Set ℂ) :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεsub
  let U : TopologicalSpace.Opens ℂ := ⟨ball p ρ, isOpen_ball⟩
  have hU : U ≤ Ω := ball_subset_closedBall.trans hclosed
  obtain ⟨C, _, hE⟩ := henergy p ρ hρ hclosed
  obtain ⟨c, r, hr, hsub, hH⟩ := harmonicDisk_exists_of_energy (U := U)
    ⟨p, mem_ball_self hρ⟩ (measure_ball_lt_top)
    (hw.mono_set hU) (hG.mono_set hU)
    (ha.mono_measure (Measure.restrict_mono hU le_rfl))
    (hb.mono_measure (Measure.restrict_mono hU le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hU hunit)
    (harmonicDisk_weak_gradient_mono hU hgradw)
    (harmonicDisk_weak_gradient_mono hU hgrada)
    (harmonicDisk_weak_gradient_mono hU hgradb) hE
  exact ⟨c, r, hr, hsub.trans hU, hH⟩



end CriticalPoint
