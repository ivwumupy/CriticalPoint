module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Native coordinate changes and smooth shifts of truncated weak energy

An actual whole-plane L3 scalar and L3/2 weak gradient on the native Euclidean
model plane are transported through a real linear isometry to the complex
plane. Adding an arbitrary smooth real scalar on an open complex domain adds
its actual Euclidean Riesz gradient. The result satisfies every native compact
smooth test identity, with both test integrands genuinely integrable. On each
ball whose closure stays in the domain, the shifted pair is L3/2 and L1.

If the original squared gradient has genuine integrable strict-sublevel energy
at most C*m for every positive integer m, the shifted gradient has the same
local linear bound, with a possibly different constant on each contained ball.
This is the coordinate/smooth-shift transfer used between the original log
energy sequence estimate and Gu–Yau Theorem 5.4 (pp18–19). It assumes no
isothermal chart existence or regularity of the weak scalar.

The isometry preserves the actual planar volume, allowing direct transport of
tests, their derivatives, Lp data, and strict-level integrals. Genuine compact
integration by parts handles the smooth term. On a fixed compact ball choose an
integer k greater than the smooth scalar's norm bound. Its shifted strict level
m lies in the original strict level m+k. The squared norm of the summed gradient
is at most twice the sum of the squared norms. The original energy and the
finite smooth-gradient energy therefore give a linear bound, since m>=1.
-/

public section

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CriticalPoint


private theorem shift_isometry_weak_gradient
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {f : Plane → ℝ} {G : Plane → Plane}
    (hgrad : ∀ (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ x, f x * fderiv ℝ (ψ : Plane → ℝ) x v) =
        -(∫ x, inner ℝ (G x) v * ψ x)) :
    ∀ (v : ℂ) (ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ x, f (J.symm x) * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x, inner ℝ (J (G (J.symm x))) v * ψ x) := by
  intro v ψ
  let η : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ :=
    ⟨(ψ : ℂ → ℝ) ∘ J, ψ.contDiff.comp J.contDiff,
      ψ.hasCompactSupport.comp_homeomorph J.toHomeomorph, subset_univ _⟩
  have hD (x : Plane) : fderiv ℝ (η : Plane → ℝ) x (J.symm v) =
      fderiv ℝ (ψ : ℂ → ℝ) (J x) v := by
    have h := ((ψ.contDiff.differentiable (by simp) (J x)).hasFDerivAt.comp x
      J.hasFDerivAt).fderiv
    change fderiv ℝ ((ψ : ℂ → ℝ) ∘ J) x (J.symm v) = _
    rw [h]
    simp
  have hinner (x : Plane) : inner ℝ (G x) (J.symm v) = inner ℝ (J (G x)) v := by
    rw [← J.inner_map_map]
    simp
  have h := hgrad (J.symm v) η
  simp_rw [hD, hinner] at h
  change (∫ x, f x * fderiv ℝ (ψ : ℂ → ℝ) (J x) v) =
    -(∫ x, inner ℝ (J (G x)) v * ψ (J x)) at h
  have hJ : MeasurePreserving J.symm (volume : Measure ℂ) (volume : Measure Plane) :=
    J.symm.measurePreserving
  rw [← hJ.integral_comp J.symm.toMeasurableEquiv.measurableEmbedding
    (fun x : Plane ↦ f x * fderiv ℝ (ψ : ℂ → ℝ) (J x) v),
    ← hJ.integral_comp J.symm.toMeasurableEquiv.measurableEmbedding
      (fun x : Plane ↦ inner ℝ (J (G x)) v * ψ (J x))] at h
  simpa only [LinearIsometryEquiv.apply_symm_apply, η, Function.comp_apply] using h

private theorem shift_isometry_energy
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {f : Plane → ℝ} {G : Plane → Plane} {C : ℝ}
    (hE : ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) {x | |f x| < (m : ℝ)} volume ∧
      (∫ x in {x | |f x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ)) :
    ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖J (G (J.symm x))‖ ^ 2)
        {x | |f (J.symm x)| < (m : ℝ)} volume ∧
      (∫ x in {x | |f (J.symm x)| < (m : ℝ)}, ‖J (G (J.symm x))‖ ^ 2) ≤ C * (m : ℝ) := by
  intro m hm
  have hJ : MeasurePreserving J.symm (volume : Measure ℂ) (volume : Measure Plane) :=
    J.symm.measurePreserving
  obtain ⟨hI, hB⟩ := hE m hm
  constructor
  · have hI' := (hJ.integrableOn_comp_preimage J.symm.toMeasurableEquiv.measurableEmbedding).mpr hI
    convert hI' using 1
    · ext x; simp
    · rfl
  · have hB' := (hJ.setIntegral_preimage_emb J.symm.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ ‖G x‖ ^ 2) {x | |f x| < (m : ℝ)}).trans_le hB
    convert hB' using 1
    simp



private theorem shift_smooth_weak_gradient
    {Ω : TopologicalSpace.Opens ℂ} {σ : ℂ → ℝ}
    (hσ : ContDiffOn ℝ ∞ σ (Ω : Set ℂ)) :
    ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      Integrable (fun x ↦ σ x * fderiv ℝ (ψ : ℂ → ℝ) x v) volume ∧
      Integrable (fun x ↦ inner ℝ ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ x)) v * ψ x) volume ∧
      (∫ x in (Ω : Set ℂ), σ x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ),
          inner ℝ ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ x)) v * ψ x) := by
  intro v ψ
  have hD : ContinuousOn (fderiv ℝ σ) (Ω : Set ℂ) :=
    hσ.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)
  have hprod (a b : ℂ → ℝ) (ha : ContinuousOn a (Ω : Set ℂ)) (hb : Continuous b)
      (hbs : tsupport b ⊆ (Ω : Set ℂ)) (hbk : HasCompactSupport b) :
      Integrable (fun x ↦ a x * b x) volume := by
    have hs : tsupport (fun x ↦ a x * b x) ⊆ tsupport b := tsupport_mul_subset_right
    have hc : Continuous (fun x ↦ a x * b x) :=
      (ha.mul hb.continuousOn).continuous_of_tsupport_subset Ω.isOpen (hs.trans hbs)
    exact hc.integrable_of_hasCompactSupport (hbk.mul_left)
  have htestD : Continuous (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) :=
    (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have htestDs : tsupport (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) ⊆ tsupport (ψ : ℂ → ℝ) :=
    tsupport_fderiv_apply_subset ℝ _
  have htestDk : HasCompactSupport (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) :=
    ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) htestDs
  have hL := hprod σ _ hσ.continuousOn htestD (htestDs.trans ψ.tsupport_subset) htestDk
  have hR := hprod (fun x ↦ fderiv ℝ σ x v) _
    (hD.clm_apply continuousOn_const) ψ.contDiff.continuous ψ.tsupport_subset ψ.hasCompactSupport
  have hM := hprod σ (ψ : ℂ → ℝ) hσ.continuousOn ψ.contDiff.continuous
    ψ.tsupport_subset ψ.hasCompactSupport
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hR hL hM
    (fun x hx ↦ (hσ.contDiffAt (Ω.isOpen.mem_nhds (ψ.tsupport_subset hx))).differentiableAt (by simp))
    (fun x _ ↦ ψ.contDiff.differentiable (by simp) x)
  have hset (a : ℂ → ℝ) (hs : tsupport a ⊆ tsupport (ψ : ℂ → ℝ)) :
      (∫ x in (Ω : Set ℂ), a x) = ∫ x, a x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (ψ.tsupport_subset (hs h)))
  refine ⟨hL, by simpa only [InnerProductSpace.toDual_symm_apply] using hR, ?_⟩
  rw [hset _ ((tsupport_mul_subset_right).trans htestDs),
    hset _ tsupport_mul_subset_right]
  simpa only [InnerProductSpace.toDual_symm_apply] using h



private theorem shift_local_energy
    {Ω : TopologicalSpace.Opens ℂ} {f σ : ℂ → ℝ} {G H : ℂ → ℂ}
    (hGm : AEStronglyMeasurable G volume)
    (hσ : ContinuousOn σ (Ω : Set ℂ)) (hH : ContinuousOn H (Ω : Set ℂ))
    {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) {x | |f x| < (m : ℝ)} volume ∧
      (∫ x in {x | |f x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ))
    (c : ℂ) (r : ℝ) (hclosed : closedBall c r ⊆ (Ω : Set ℂ)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x + H x‖ ^ 2)
        (ball c r ∩ {x | |f x + σ x| < (m : ℝ)}) volume ∧
      (∫ x in ball c r ∩ {x | |f x + σ x| < (m : ℝ)}, ‖G x + H x‖ ^ 2) ≤ C' * (m : ℝ) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn (hσ.mono hclosed)
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have hK : IntegrableOn (fun x ↦ ‖H x‖ ^ 2) (closedBall c r) volume :=
    ((hH.mono hclosed).norm.pow 2).integrableOn_compact (isCompact_closedBall c r)
  let A : ℝ := ∫ x in closedBall c r, ‖H x‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨2 * C * (k + 1 : ℝ) + 2 * A, by positivity, ?_⟩
  intro m hm
  let S : Set ℂ := ball c r ∩ {x | |f x + σ x| < (m : ℝ)}
  have hSball : S ⊆ closedBall c r := inter_subset_left.trans ball_subset_closedBall
  have hSlevel : S ⊆ {x | |f x| < ((m + k : ℕ) : ℝ)} := by
    intro x hx
    have hx' : |f x + σ x| < (m : ℝ) := hx.2
    have hσB : |σ x| ≤ B := hB x (hSball hx)
    have htri : |f x| ≤ |f x + σ x| + |σ x| := by
      simpa only [add_neg_cancel_right, Real.norm_eq_abs, norm_neg] using
        norm_add_le (f x + σ x) (-σ x)
    change |f x| < ((m + k : ℕ) : ℝ)
    push_cast
    linarith
  have hL := (hE (m + k) (by omega)).1.mono_set hSlevel
  have hR := hK.mono_set hSball
  have hHm : AEStronglyMeasurable H (volume.restrict S) :=
    ((hH.mono hclosed).aestronglyMeasurable isClosed_closedBall.measurableSet).mono_measure
      (Measure.restrict_mono hSball le_rfl)
  have hsum : IntegrableOn (fun x ↦ ‖G x + H x‖ ^ 2) S volume := by
    apply ((hL.const_mul 2).add (hR.const_mul 2)).mono'
      ((hGm.restrict.add hHm).norm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖G x + H x‖ ^ 2 ≤ 2 * ‖G x‖ ^ 2 + 2 * ‖H x‖ ^ 2
    have h := pow_le_pow_left₀ (norm_nonneg (G x + H x)) (norm_add_le (G x) (H x)) 2
    nlinarith [sq_nonneg (‖G x‖ - ‖H x‖)]
  refine ⟨hsum, ?_⟩
  calc
    (∫ x in S, ‖G x + H x‖ ^ 2) ≤ ∫ x in S, 2 * ‖G x‖ ^ 2 + 2 * ‖H x‖ ^ 2 := by
      apply integral_mono_ae hsum ((hL.const_mul 2).add (hR.const_mul 2))
      filter_upwards [] with x
      change ‖G x + H x‖ ^ 2 ≤ 2 * ‖G x‖ ^ 2 + 2 * ‖H x‖ ^ 2
      have h := pow_le_pow_left₀ (norm_nonneg (G x + H x)) (norm_add_le (G x) (H x)) 2
      nlinarith [sq_nonneg (‖G x‖ - ‖H x‖)]
    _ = 2 * (∫ x in S, ‖G x‖ ^ 2) + 2 * (∫ x in S, ‖H x‖ ^ 2) := by
      rw [integral_add (hL.const_mul 2) (hR.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (C * ((m + k : ℕ) : ℝ)) + 2 * A := by
      gcongr
      · exact (setIntegral_mono_set (hE (m + k) (by omega)).1
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hSlevel)).trans
            (hE (m + k) (by omega)).2
      · exact setIntegral_mono_set hK (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hSball)
    _ ≤ (2 * C * (k + 1 : ℝ) + 2 * A) * (m : ℝ) := by
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      push_cast
      nlinarith [mul_nonneg hC (show (0 : ℝ) ≤ k by positivity),
        mul_nonneg hA (sub_nonneg.mpr hm'),
        mul_nonneg (mul_nonneg hC (show (0 : ℝ) ≤ k by positivity)) (sub_nonneg.mpr hm')]


private theorem shift_continuous_memLp_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens ℂ} {F : ℂ → E}
    (hF : ContinuousOn F (Ω : Set ℂ)) (c : ℂ) (r : ℝ)
    (hclosed : closedBall c r ⊆ (Ω : Set ℂ)) (p : ℝ≥0∞) :
    MemLp F p (volume.restrict (ball c r)) := by
  have : IsFiniteMeasure (volume.restrict (ball c r : Set ℂ)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (measure_ball_lt_top (x := c) (r := r))⟩
  obtain ⟨B, hB⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn (hF.mono hclosed)
  have hm : AEStronglyMeasurable F (volume.restrict (ball c r)) :=
    ((hF.mono hclosed).aestronglyMeasurable isClosed_closedBall.measurableSet).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  apply (memLp_top_of_bound hm B ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  exact hB x (ball_subset_closedBall hx)

/-- Native isometric coordinates and a smooth additive scalar preserve the actual
weak gradient, local L3/2 membership, and strict-sublevel linear energy bounds. -/
theorem coordinate_smooth_shift_weak_gradient_truncated_energy
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {f : Plane → ℝ} {G : Plane → Plane}
    (hf : MemLp f 3 volume) (hG : MemLp G (3/2) volume)
    (hgrad : ∀ (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ x, f x * fderiv ℝ (ψ : Plane → ℝ) x v) =
        -(∫ x, inner ℝ (G x) v * ψ x))
    (henergy : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) {x | |f x| < (m : ℝ)} volume ∧
      (∫ x in {x | |f x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ))
    (Ω : TopologicalSpace.Opens ℂ) (σ : ℂ → ℝ) (hσ : ContDiffOn ℝ ∞ σ (Ω : Set ℂ)) :
    let w : ℂ → ℝ := fun x ↦ f (J.symm x) + σ x
    let Gw : ℂ → ℂ := fun x ↦ J (G (J.symm x)) +
      (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ x)
    (∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      IntegrableOn (fun x ↦ w x * fderiv ℝ (ψ : ℂ → ℝ) x v) Ω volume ∧
      IntegrableOn (fun x ↦ inner ℝ (Gw x) v * ψ x) Ω volume ∧
      (∫ x in Ω, w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in Ω, inner ℝ (Gw x) v * ψ x)) ∧
    ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ (Ω : Set ℂ) →
      MemLp w (3/2) (volume.restrict (ball c r)) ∧
      MemLp Gw (3/2) (volume.restrict (ball c r)) ∧
      IntegrableOn w (ball c r) volume ∧ IntegrableOn Gw (ball c r) volume ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun x ↦ ‖Gw x‖ ^ 2) (ball c r ∩ {x | |w x| < (m : ℝ)}) volume ∧
        (∫ x in ball c r ∩ {x | |w x| < (m : ℝ)}, ‖Gw x‖ ^ 2) ≤ C * (m : ℝ) := by
  dsimp only
  have : ENNReal.HolderTriple (3 : ℝ≥0∞) (3/2) 1 :=
    ⟨by
      rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv
        (Or.inr (by norm_num)) (Or.inr (by norm_num)), inv_inv]
      norm_num
      calc
        (3 : ℝ≥0∞)⁻¹ + 2 * 3⁻¹ = (1 + 2) * 3⁻¹ := by rw [add_mul, one_mul]
        _ = 1 := by
          rw [show (1 + 2 : ℝ≥0∞) = 3 by norm_num]
          exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  let F : ℂ → ℝ := fun x ↦ f (J.symm x)
  let V : ℂ → ℂ := fun x ↦ J (G (J.symm x))
  let H : ℂ → ℂ := fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ x)
  have hF : MemLp F 3 volume := hf.comp_measurePreserving J.symm.measurePreserving
  have hV : MemLp V (3/2) volume :=
    J.toContinuousLinearMap.comp_memLp' (hG.comp_measurePreserving J.symm.measurePreserving)
  have hH : ContinuousOn H (Ω : Set ℂ) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_continuousOn
      (hσ.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp))
  constructor
  · intro v ψ
    let ψ₀ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤ :=
      ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩
    have hbase := shift_isometry_weak_gradient J hgrad v ψ₀
    change (∫ x, F x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
      -(∫ x, inner ℝ (V x) v * ψ x) at hbase
    have hDcont : Continuous (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) :=
      (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDs : tsupport (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) ⊆ tsupport (ψ : ℂ → ℝ) :=
      tsupport_fderiv_apply_subset ℝ _
    have hDk := ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hDs
    have hL : Integrable (fun x ↦ F x * fderiv ℝ (ψ : ℂ → ℝ) x v) volume :=
      hF.integrable_mul (hDcont.memLp_of_hasCompactSupport hDk (p := (3/2 : ℝ≥0∞)))
    have hR : Integrable (fun x ↦ inner ℝ (V x) v * ψ x) volume :=
      (hV.inner_const v).integrable_mul
        (ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport (p := (3 : ℝ≥0∞)))
    obtain ⟨hσL, hσR, hσeq⟩ := shift_smooth_weak_gradient hσ v ψ
    have hLset : (∫ x in Ω, F x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        ∫ x, F x * fderiv ℝ (ψ : ℂ → ℝ) x v := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (ψ.tsupport_subset h)), zero_apply, mul_zero]
    have hRset : (∫ x in Ω, inner ℝ (V x) v * ψ x) = ∫ x, inner ℝ (V x) v * ψ x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
    have hLi := (hL.integrableOn (s := (Ω : Set ℂ))).add hσL.integrableOn
    have hRi := (hR.integrableOn (s := (Ω : Set ℂ))).add hσR.integrableOn
    refine ⟨?_, ?_, ?_⟩
    · convert hLi using 1
      ext x
      exact add_mul _ _ _
    · convert hRi using 1
      ext x
      exact (congrArg (fun t : ℝ ↦ t * ψ x) (inner_add_left _ _ _)).trans (add_mul _ _ _)
    · change (∫ x in Ω, (F x + σ x) * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in Ω, inner ℝ (V x + H x) v * ψ x)
      simp_rw [inner_add_left, add_mul]
      rw [integral_add hL.integrableOn hσL.integrableOn,
        integral_add hR.integrableOn hσR.integrableOn, hLset, hRset, hbase, hσeq]
      ring
  · intro c r _hr hclosed
    have : IsFiniteMeasure (volume.restrict (ball c r : Set ℂ)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using (measure_ball_lt_top (x := c) (r := r))⟩
    have hw : MemLp (fun x ↦ F x + σ x) (3/2) (volume.restrict (ball c r)) :=
      ((hF.restrict (ball c r)).mono_exponent (by
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num)).add
        (shift_continuous_memLp_ball hσ.continuousOn c r hclosed _)
    have hGw : MemLp (fun x ↦ V x + H x) (3/2) (volume.restrict (ball c r)) :=
      (hV.restrict (ball c r)).add (shift_continuous_memLp_ball hH c r hclosed _)
    have hp : (1 : ℝ≥0∞) ≤ 3/2 := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
    refine ⟨hw, hGw, hw.integrable hp, hGw.integrable hp, ?_⟩
    obtain ⟨C, hC, hE⟩ := henergy
    exact shift_local_energy hV.aestronglyMeasurable hσ.continuousOn hH hC
      (shift_isometry_energy J hE) c r hclosed

end CriticalPoint
