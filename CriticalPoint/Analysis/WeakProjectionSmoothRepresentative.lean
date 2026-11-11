module

public import CriticalPoint.Analysis.WeakGradientLipschitzRepresentative
public import CriticalPoint.Analysis.ContinuousWeakGradient
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Smooth representatives of the genuine weak projection system

Let `a,b` be measurable real fields on an open planar set, with `a²+b²=1`
almost everywhere. If their genuine compact smooth test equations give the
weak gradients `(2*b) • (I*G)` and `-(2*a) • (I*G)` for the supplied smooth
planar vector field `G`, then they admit smooth representatives on every
interior disk with its doubled closed disk still in the original open set.
The representatives agree almost everywhere with the actual original fields,
have unit norm at every point, and satisfy the actual classical Fréchet
derivative equations with the same coefficient field and Lebesgue volume.
No integrability, Sobolev regularity, continuous representative, classical
PDE, or harmonicity premise is supplied.

Thicken the doubled compact disk inside the original open set. The smooth
coefficient field is bounded on the compact closed thickening; measurability
and the original unit constraint therefore give all local L1 and bounded
weak-gradient estimates. Restrict the original genuine tests to this finite
open thickening and apply the proved weak-gradient Lipschitz representative
theorem. Transfer the actual distributional equations to those continuous
representatives using their original-data almost-everywhere agreement. The
proved continuous weak-gradient theorem then identifies their true Fréchet
derivatives. The explicit coupled formulas simultaneously raise both fields
from C^n to C^(n+1), proving smoothness by induction. Finally, continuity
upgrades their original almost-everywhere unit relation to a pointwise one.

Source: the final regularity bootstrap in Gu–Yau, `critical-points.pdf`,
Theorem 5.4, p. 19. In that application `G` is the actual smooth gradient of
the representative of `w` obtained from Weyl's lemma. The preceding harmonic
disk construction and the later geometric tensor reconstruction are separate.
-/

open MeasureTheory Set Metric Filter ContinuousLinearMap
open scoped Topology

namespace CriticalPoint

private theorem projectionSmooth_restrict_test
    {Ω U : TopologicalSpace.Opens ℂ} (hU : U ≤ Ω)
    {f : ℂ → ℝ} {H : ℂ → ℂ}
    (hweak : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (H x) v * ψ x)) :
    ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ (H x) v * ψ x) := by
  intro v ψ
  let ψΩ : TestFunction Ω ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hU⟩
  have hzero (x : ℂ) (hx : x ∉ (U : Set ℂ)) : ψ x = 0 := ψ.zero_on_compl hx
  have hdzero (x : ℂ) (hx : x ∉ (U : Set ℂ)) : fderiv ℝ (ψ : ℂ → ℝ) x v = 0 := by
    have hx' : x ∉ tsupport (ψ : ℂ → ℝ) := fun h ↦ hx (ψ.tsupport_subset h)
    rw [fderiv_of_notMem_tsupport ℝ hx', zero_apply]
  have hL (s : Set ℂ) (hs : (U : Set ℂ) ⊆ s) :
      (∫ x in s, f x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        ∫ x : ℂ, f x * fderiv ℝ (ψ : ℂ → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hdzero x (fun h ↦ hx (hs h)), mul_zero]
  have hR (s : Set ℂ) (hs : (U : Set ℂ) ⊆ s) :
      (∫ x in s, inner ℝ (H x) v * ψ x) = ∫ x : ℂ, inner ℝ (H x) v * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hzero x (fun h ↦ hx (hs h)), mul_zero]
  have hw := hweak v ψΩ
  change (∫ x in (Ω : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
    -(∫ x in (Ω : Set ℂ), inner ℝ (H x) v * ψ x) at hw
  rw [hL _ hU, hR _ hU] at hw
  rw [hL _ Subset.rfl, hR _ Subset.rfl]
  exact hw

private theorem projectionSmooth_unit_bounds {Ω : Set ℂ} {a b : ℂ → ℝ}
    (hunit : ∀ᵐ x ∂volume.restrict Ω, a x ^ 2 + b x ^ 2 = 1) :
    (∀ᵐ x ∂volume.restrict Ω, ‖a x‖ ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict Ω, ‖b x‖ ≤ 1) := by
  constructor <;> filter_upwards [hunit] with x hx <;>
    rw [Real.norm_eq_abs, abs_le] <;>
    constructor <;> nlinarith [sq_nonneg (a x), sq_nonneg (b x)]

private theorem projectionSmooth_local_envelope
    {Ω : TopologicalSpace.Opens ℂ} {G : ℂ → ℂ}
    (hG : ContinuousOn G (Ω : Set ℂ)) {c : ℂ} {R : ℝ}
    (hclosed : closedBall c (2 * R) ⊆ (Ω : Set ℂ)) :
    ∃ U : TopologicalSpace.Opens ℂ, U ≤ Ω ∧
      closedBall c (2 * R) ⊆ (U : Set ℂ) ∧ volume (U : Set ℂ) < ⊤ ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ (U : Set ℂ), ‖G x‖ ≤ L := by
  obtain ⟨δ, hδ, hδΩ⟩ := (isCompact_closedBall c (2 * R)).exists_cthickening_subset_open
    Ω.isOpen hclosed
  let U : TopologicalSpace.Opens ℂ :=
    ⟨thickening δ (closedBall c (2 * R)), isOpen_thickening⟩
  have hUΩ : U ≤ Ω := (thickening_subset_cthickening _ _).trans hδΩ
  have hK : IsCompact (cthickening δ (closedBall c (2 * R))) :=
    (isCompact_closedBall c (2 * R)).cthickening
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (hG.mono hδΩ)
  refine ⟨U, hUΩ, self_subset_thickening hδ _, ?_, max L 0, le_max_right _ _, ?_⟩
  · exact (measure_mono (thickening_subset_cthickening _ _)).trans_lt hK.measure_lt_top
  · intro x hx
    exact (hL x (thickening_subset_cthickening _ _ hx)).trans (le_max_left _ _)

private theorem projectionSmooth_local_lipschitz
    {Ω : TopologicalSpace.Opens ℂ} {a b : ℂ → ℝ} {G : ℂ → ℂ}
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ω : Set ℂ)))
    (hG : ContinuousOn G (Ω : Set ℂ))
    (hunit : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hwa : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((2 * b x) • (Complex.I * G x)) v * ψ x))
    (hwb : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (-(2 * a x) • (Complex.I * G x)) v * ψ x))
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hclosed : closedBall c (2 * R) ⊆ (Ω : Set ℂ)) :
    ∃ α β : ℂ → ℝ, ContinuousOn α (ball c R) ∧ ContinuousOn β (ball c R) ∧
      α =ᵐ[volume.restrict (ball c R)] a ∧ β =ᵐ[volume.restrict (ball c R)] b := by
  obtain ⟨U, hUΩ, hclosedU, hUfinite, L, hL, hGU⟩ :=
    projectionSmooth_local_envelope hG hclosed
  have hle : volume.restrict (U : Set ℂ) ≤ volume.restrict (Ω : Set ℂ) :=
    Measure.restrict_mono hUΩ le_rfl
  have haU := ha.mono_measure hle
  have hbU := hb.mono_measure hle
  have hunitU : ∀ᵐ x ∂volume.restrict (U : Set ℂ), a x ^ 2 + b x ^ 2 = 1 :=
    hunit.filter_mono (ae_mono hle)
  obtain ⟨ha1, hb1⟩ := projectionSmooth_unit_bounds hunitU
  have hai : IntegrableOn a (U : Set ℂ) volume := IntegrableOn.of_bound hUfinite haU 1 ha1
  have hbi : IntegrableOn b (U : Set ℂ) volume := IntegrableOn.of_bound hUfinite hbU 1 hb1
  have hGUm : AEStronglyMeasurable G (volume.restrict (U : Set ℂ)) :=
    (hG.mono hUΩ).aestronglyMeasurable U.isOpen.measurableSet
  have hGaB : ∀ᵐ x ∂volume.restrict (U : Set ℂ),
      ‖(2 * b x) • (Complex.I * G x)‖ ≤ 2 * L := by
    filter_upwards [hb1, ae_restrict_mem U.isOpen.measurableSet] with x hbx hx
    calc
      _ = 2 * ‖b x‖ * ‖G x‖ := by simp only [norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        Complex.norm_I, one_mul]
      _ ≤ 2 * 1 * L := mul_le_mul (mul_le_mul_of_nonneg_left hbx (by norm_num))
        (hGU x hx) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hGbB : ∀ᵐ x ∂volume.restrict (U : Set ℂ),
      ‖-(2 * a x) • (Complex.I * G x)‖ ≤ 2 * L := by
    filter_upwards [ha1, ae_restrict_mem U.isOpen.measurableSet] with x hax hx
    calc
      _ = 2 * ‖a x‖ * ‖G x‖ := by simp only [norm_smul, norm_neg, norm_mul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Complex.norm_I, one_mul]
      _ ≤ 2 * 1 * L := mul_le_mul (mul_le_mul_of_nonneg_left hax (by norm_num))
        (hGU x hx) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hGa : IntegrableOn (fun x ↦ (2 * b x) • (Complex.I * G x)) (U : Set ℂ) volume :=
    IntegrableOn.of_bound hUfinite ((hbU.const_mul 2).smul (hGUm.const_mul Complex.I)) (2 * L) hGaB
  have hGb : IntegrableOn (fun x ↦ -(2 * a x) • (Complex.I * G x)) (U : Set ℂ) volume :=
    IntegrableOn.of_bound hUfinite (((haU.const_mul 2).neg).smul
      (hGUm.const_mul Complex.I)) (2 * L) hGbB
  obtain ⟨α, hα, hαae⟩ := exists_lipschitzOnWith_ae_eq_of_bounded_weak_gradient hai hGa
    (projectionSmooth_restrict_test hUΩ hwa) (mul_nonneg (by norm_num) hL) hGaB hR hclosedU
  obtain ⟨β, hβ, hβae⟩ := exists_lipschitzOnWith_ae_eq_of_bounded_weak_gradient hbi hGb
    (projectionSmooth_restrict_test hUΩ hwb) (mul_nonneg (by norm_num) hL) hGbB hR hclosedU
  exact ⟨α, β, hα.continuousOn.mono ball_subset_closedBall,
    hβ.continuousOn.mono ball_subset_closedBall, hαae, hβae⟩

private theorem projectionSmooth_bootstrap
    {S : Set ℂ} (hS : IsOpen S) {α β : ℂ → ℝ} {G : ℂ → ℂ}
    (hα : ContinuousOn α S) (hβ : ContinuousOn β S)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G S)
    (hda : ∀ x ∈ S, HasFDerivAt α
      (InnerProductSpace.toDual ℝ ℂ ((2 * β x) • (Complex.I * G x))) x)
    (hdb : ∀ x ∈ S, HasFDerivAt β
      (InnerProductSpace.toDual ℝ ℂ (-(2 * α x) • (Complex.I * G x))) x) :
    ContDiffOn ℝ (⊤ : ℕ∞) α S ∧ ContDiffOn ℝ (⊤ : ℕ∞) β S := by
  have hdiffα : DifferentiableOn ℝ α S := fun x hx ↦ (hda x hx).differentiableAt.differentiableWithinAt
  have hdiffβ : DifferentiableOn ℝ β S := fun x hx ↦ (hdb x hx).differentiableAt.differentiableWithinAt
  have hn : ∀ n : ℕ, ContDiffOn ℝ n α S ∧ ContDiffOn ℝ n β S := by
    intro n
    induction n with
    | zero => exact ⟨contDiffOn_zero.mpr hα, contDiffOn_zero.mpr hβ⟩
    | succ n hn =>
      have hGn : ContDiffOn ℝ n G S := hG.of_le (by simp)
      have hGa : ContDiffOn ℝ n
          (fun x ↦ (InnerProductSpace.toDual ℝ ℂ) ((2 * β x) • (Complex.I * G x))) S :=
        (InnerProductSpace.toDual ℝ ℂ).contDiff.comp_contDiffOn
          ((contDiffOn_const.mul hn.2).smul (contDiffOn_const.mul hGn))
      have hGb : ContDiffOn ℝ n
          (fun x ↦ (InnerProductSpace.toDual ℝ ℂ) (-(2 * α x) • (Complex.I * G x))) S :=
        (InnerProductSpace.toDual ℝ ℂ).contDiff.comp_contDiffOn
          ((contDiffOn_const.mul hn.1).neg.smul (contDiffOn_const.mul hGn))
      simp only [Nat.cast_add, Nat.cast_one]
      constructor
      · apply (contDiffOn_succ_iff_fderiv_of_isOpen hS).mpr
        refine ⟨hdiffα, by simp, ?_⟩
        exact hGa.congr (fun x hx ↦ (hda x hx).fderiv)
      · apply (contDiffOn_succ_iff_fderiv_of_isOpen hS).mpr
        refine ⟨hdiffβ, by simp, ?_⟩
        exact hGb.congr (fun x hx ↦ (hdb x hx).fderiv)
  exact ⟨contDiffOn_infty.mpr (fun n ↦ (hn n).1),
    contDiffOn_infty.mpr (fun n ↦ (hn n).2)⟩

private theorem projectionSmooth_congr_weak
    {Ω : TopologicalSpace.Opens ℂ} {f u : ℂ → ℝ} {H J : ℂ → ℂ}
    (hu : u =ᵐ[volume.restrict (Ω : Set ℂ)] f)
    (hJ : J =ᵐ[volume.restrict (Ω : Set ℂ)] H)
    (hweak : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (H x) v * ψ x)) :
    ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), u x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (J x) v * ψ x) := by
  intro v ψ
  calc
    _ = ∫ x in (Ω : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x v := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx]
    _ = -(∫ x in (Ω : Set ℂ), inner ℝ (H x) v * ψ x) := hweak v ψ
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hJ] with x hx
      rw [hx]

private theorem projectionSmooth_unit_pointwise
    {S : Set ℂ} (hS : IsOpen S) {α β a b : ℂ → ℝ}
    (hα : ContinuousOn α S) (hβ : ContinuousOn β S)
    (hαae : α =ᵐ[volume.restrict S] a) (hβae : β =ᵐ[volume.restrict S] b)
    (hunit : ∀ᵐ x ∂volume.restrict S, a x ^ 2 + b x ^ 2 = 1) :
    ∀ x ∈ S, α x ^ 2 + β x ^ 2 = 1 := by
  have hae : (fun x ↦ α x ^ 2 + β x ^ 2) =ᵐ[volume.restrict S] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hαae, hβae, hunit] with x hax hbx hx
    simpa only [hax, hbx] using hx
  exact Measure.eqOn_open_of_ae_eq hae hS ((hα.pow 2).add (hβ.pow 2)) continuousOn_const

/-- Measurable unit fields satisfying the genuine coupled weak projection
system with smooth coefficients have smooth original-data representatives on
an interior disk, with the actual classical coupled derivative formulas. -/
public theorem exists_smooth_ae_eq_of_weak_projection_system
    {Ω : TopologicalSpace.Opens ℂ} {a b : ℂ → ℝ} {G : ℂ → ℂ}
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ω : Set ℂ)))
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (Ω : Set ℂ))
    (hunit : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hwa : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((2 * b x) • (Complex.I * G x)) v * ψ x))
    (hwb : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (-(2 * a x) • (Complex.I * G x)) v * ψ x))
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hclosed : closedBall c (2 * R) ⊆ (Ω : Set ℂ)) :
    ∃ α β : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) α (ball c R) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) β (ball c R) ∧
      α =ᵐ[volume.restrict (ball c R)] a ∧ β =ᵐ[volume.restrict (ball c R)] b ∧
      (∀ x ∈ ball c R, α x ^ 2 + β x ^ 2 = 1) ∧
      ∀ x ∈ ball c R,
        HasFDerivAt α (InnerProductSpace.toDual ℝ ℂ ((2 * β x) • (Complex.I * G x))) x ∧
        HasFDerivAt β (InnerProductSpace.toDual ℝ ℂ (-(2 * α x) • (Complex.I * G x))) x := by
  have hballΩ : ball c R ⊆ (Ω : Set ℂ) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hclosed
  obtain ⟨α, β, hα, hβ, hαae, hβae⟩ := projectionSmooth_local_lipschitz ha hb
    hG.continuousOn hunit hwa hwb hR hclosed
  let U : TopologicalSpace.Opens ℂ := ⟨ball c R, isOpen_ball⟩
  have hGc : ContinuousOn G (U : Set ℂ) := hG.continuousOn.mono hballΩ
  have hαweak : ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), α x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ ((2 * β x) • (Complex.I * G x)) v * ψ x) := by
    apply projectionSmooth_congr_weak hαae _ (projectionSmooth_restrict_test hballΩ hwa)
    filter_upwards [hβae] with x hx
    rw [hx]
  have hβweak : ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), β x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ (-(2 * α x) • (Complex.I * G x)) v * ψ x) := by
    apply projectionSmooth_congr_weak hβae _ (projectionSmooth_restrict_test hballΩ hwb)
    filter_upwards [hαae] with x hx
    rw [hx]
  have hda (x : ℂ) (hx : x ∈ ball c R) := hasFDerivAt_of_continuous_weak_gradient
    hα ((continuousOn_const.mul hβ).smul (continuousOn_const.mul hGc)) hαweak hx
  have hdb (x : ℂ) (hx : x ∈ ball c R) := hasFDerivAt_of_continuous_weak_gradient
    hβ ((continuousOn_const.mul hα).neg.smul (continuousOn_const.mul hGc)) hβweak hx
  obtain ⟨hαsmooth, hβsmooth⟩ := projectionSmooth_bootstrap isOpen_ball hα hβ (hG.mono hballΩ) hda hdb
  refine ⟨α, β, hαsmooth, hβsmooth, hαae, hβae,
    projectionSmooth_unit_pointwise isOpen_ball hα hβ hαae hβae
      (ae_restrict_of_ae_restrict_of_subset hballΩ hunit), ?_⟩
  exact fun x hx ↦ ⟨hda x hx, hdb x hx⟩

end CriticalPoint
