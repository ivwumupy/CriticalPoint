module

public import CriticalPoint.Defs
import CriticalPoint.Analysis.PlanarShrinkingCutoff
import CriticalPoint.Analysis.L2ShrinkingPairing
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# L² weak divergence across finite planar singular sets

A square-integrable planar vector field whose divergence is an integrable
function away from finitely many marked points satisfies the same weak
identity on the whole open domain. The off-set assumption uses only smooth
compactly supported tests avoiding the marked points. No vanishing-defect,
flux-limit, or capacity assumption is needed.

For one point, multiply a test by one minus a smooth cutoff supported in a
shrinking disk. The actual planar cutoffs have uniformly bounded derivative
L² norm. Hölder's inequality bounds the cutoff error by this fixed constant
times the L² norm of the original field on the shrinking support, which tends
to zero by dominated convergence. The ordinary test and proposed divergence
terms also converge by dominated convergence. Finite-set induction removes
all marked points.

Source role: extension of Gu--Yau, `critical-points.pdf`, Section 3, to the
auxiliary tensor with possible energy-zero singularities. This is the planar
analytic removal step; chart transport and tensor assembly are separate.
-/

@[expose] public section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CriticalPoint

private lemma measurable_pairing {μ : Measure Plane}
    (F : Plane → Plane) (hF : AEStronglyMeasurable F μ)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    AEStronglyMeasurable (fun x ↦ fderiv ℝ φ x (F x)) μ := by
  have hc : Continuous (fun p : (Plane →L[ℝ] ℝ) × Plane ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.comp_aestronglyMeasurable
    ((hφ.continuous_fderiv (by simp)).aestronglyMeasurable.prodMk hF)

private lemma integrable_test_pairing {Ω : TopologicalSpace.Opens Plane}
    (F : Plane → Plane) (hF : MemLp F 2 (volume.restrict (Ω : Set Plane)))
    (ψ : TestFunction Ω ℝ ⊤) :
    Integrable (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x (F x))
      (volume.restrict (Ω : Set Plane)) := by
  have hD : MemLp (fderiv ℝ (ψ : Plane → ℝ)) 2 volume :=
    (ψ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (ψ.hasCompactSupport.fderiv ℝ)
  have hi := (hD.mono_measure Measure.restrict_le_self).norm.integrable_mul hF.norm
  apply hi.mono' (measurable_pairing F hF.aestronglyMeasurable ψ ψ.contDiff)
  exact Eventually.of_forall fun x ↦ (fderiv ℝ (ψ : Plane → ℝ) x).le_opNorm (F x)

private lemma integral_cutoff_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (q : ℕ → α → ℝ) (f : α → ℝ)
    (hq : ∀ n, AEStronglyMeasurable (q n) μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖q n x‖ ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ q n x) atTop (𝓝 1))
    (hf : Integrable f μ) :
    Tendsto (fun n ↦ ∫ x, q n x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
  · exact fun n ↦ (hq n).mul hf.aestronglyMeasurable
  · exact hf.norm
  · intro n
    filter_upwards [hbound n] with x hx
    simpa only [norm_mul, one_mul] using mul_le_mul_of_nonneg_right hx (norm_nonneg (f x))
  · filter_upwards [hlim] with x hx
    simpa using hx.mul_const (f x)

private lemma cutoff_fderiv (ψ χ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hχ : ContDiff ℝ ∞ χ) (x v : Plane) :
    fderiv ℝ (fun y ↦ (1 - χ y) * ψ y) x v =
      (1 - χ x) * fderiv ℝ ψ x v - ψ x * fderiv ℝ χ x v := by
  have h := (((hasFDerivAt_const (1 : ℝ) x).sub
    ((hχ.differentiable (by simp) x).hasFDerivAt)).mul
      ((hψ.differentiable (by simp) x).hasFDerivAt)).fderiv
  change fderiv ℝ (fun y ↦ (1 - χ y) * ψ y) x = _ at h
  rw [h]
  simp only [add_apply, smul_apply,
    sub_apply, zero_apply, smul_eq_mul, Pi.sub_apply]
  ring

private lemma remove_point_with_cutoffs {Ω : TopologicalSpace.Opens Plane}
    (F : Plane → Plane) (hF : MemLp F 2 (volume.restrict (Ω : Set Plane)))
    (d : Plane → ℝ) (hd : IntegrableOn d (Ω : Set Plane) volume)
    (S : Set Plane) (p : Plane)
    (χ : ℕ → Plane → ℝ) (hχ : ∀ n, ContDiff ℝ ∞ (χ n))
    (hχone : ∀ n, χ n =ᶠ[𝓝 p] 1)
    (hχbound : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hχlim : ∀ᵐ x ∂volume.restrict (Ω : Set Plane),
      Tendsto (fun n ↦ χ n x) atTop (𝓝 0))
    (herr : ∀ (ψ : TestFunction Ω ℝ ⊤),
      (∀ n, IntegrableOn (fun x ↦ ψ x * fderiv ℝ (χ n) x (F x))
        (Ω : Set Plane) volume) ∧
      Tendsto (fun n ↦ ∫ x in (Ω : Set Plane), ψ x * fderiv ℝ (χ n) x (F x))
        atTop (𝓝 0))
    (hweak : ∀ (ψ : TestFunction Ω ℝ ⊤),
      (∀ q ∈ insert p S, q ∉ tsupport (ψ : Plane → ℝ)) →
      (∫ x in (Ω : Set Plane), fderiv ℝ (ψ : Plane → ℝ) x (F x)) =
        -(∫ x in (Ω : Set Plane), d x * ψ x)) :
    ∀ (ψ : TestFunction Ω ℝ ⊤),
      (∀ q ∈ S, q ∉ tsupport (ψ : Plane → ℝ)) →
      (∫ x in (Ω : Set Plane), fderiv ℝ (ψ : Plane → ℝ) x (F x)) =
        -(∫ x in (Ω : Set Plane), d x * ψ x) := by
  intro ψ hψS
  let μ := volume.restrict (Ω : Set Plane)
  let q : ℕ → Plane → ℝ := fun n x ↦ 1 - χ n x
  have hqmeas (n : ℕ) : AEStronglyMeasurable (q n) μ :=
    (continuous_const.sub (hχ n).continuous).aestronglyMeasurable
  have hqbound (n : ℕ) : ∀ᵐ x ∂μ, ‖q n x‖ ≤ 1 := by
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by dsimp [q]; linarith [(hχbound n x).2],
      by dsimp [q]; linarith [(hχbound n x).1]⟩
  have hqlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ q n x) atTop (𝓝 1) := by
    filter_upwards [hχlim] with x hx
    simpa only [q, sub_zero] using tendsto_const_nhds.sub hx
  have hleft := integrable_test_pairing F hF ψ
  have hright : Integrable (fun x ↦ d x * ψ x) μ := hd.mul_of_top_left ψ.memLp_top
  have hleftlim := integral_cutoff_limit q _ hqmeas hqbound hqlim hleft
  have hrightlim := integral_cutoff_limit q _ hqmeas hqbound hqlim hright
  obtain ⟨herrorInt, herrorLim⟩ := herr ψ
  have heq (n : ℕ) :
      (∫ x, q n x * fderiv ℝ (ψ : Plane → ℝ) x (F x) ∂μ) -
        (∫ x, ψ x * fderiv ℝ (χ n) x (F x) ∂μ) =
        -(∫ x, q n x * (d x * ψ x) ∂μ) := by
    let η : TestFunction Ω ℝ ⊤ :=
      ⟨fun x ↦ q n x * ψ x, (contDiff_const.sub (hχ n)).mul ψ.contDiff,
        ψ.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans ψ.tsupport_subset⟩
    have hpη : p ∉ tsupport (η : Plane → ℝ) := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [hχone n] with x hx
      change (1 - χ n x) * ψ x = 0
      simp only [Pi.one_apply] at hx
      simp only [hx, sub_self, zero_mul]
    have hηS : ∀ z ∈ insert p S, z ∉ tsupport (η : Plane → ℝ) := by
      intro z hz
      rcases hz with rfl | hz
      · exact hpη
      · exact fun h ↦ hψS z hz (tsupport_mul_subset_right h)
    have h := hweak η hηS
    have hqLp : MemLp (q n) ⊤ μ := memLp_top_of_bound (hqmeas n) 1 (hqbound n)
    have hsplit :
        (∫ x, fderiv ℝ (η : Plane → ℝ) x (F x) ∂μ) =
        (∫ x, q n x * fderiv ℝ (ψ : Plane → ℝ) x (F x) ∂μ) -
          ∫ x, ψ x * fderiv ℝ (χ n) x (F x) ∂μ := by
      have hiq : Integrable (fun x ↦ q n x * fderiv ℝ (ψ : Plane → ℝ) x (F x)) μ :=
        hleft.mul_of_top_right hqLp
      rw [← integral_sub hiq (herrorInt n)]
      apply integral_congr_ae
      filter_upwards with x
      exact cutoff_fderiv ψ (χ n) ψ.contDiff (hχ n) x (F x)
    rw [hsplit] at h
    convert h using 1
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    change q n x * (d x * ψ x) = d x * (q n x * ψ x)
    ring
  have hlim := tendsto_nhds_unique (hleftlim.sub herrorLim)
    (hrightlim.neg.congr' (Eventually.of_forall fun n ↦ (heq n).symm))
  simpa only [sub_zero] using hlim

private lemma remove_point_l2 {Ω : TopologicalSpace.Opens Plane}
    (F : Plane → Plane) (hF : MemLp F 2 (volume.restrict (Ω : Set Plane)))
    (d : Plane → ℝ) (hd : IntegrableOn d (Ω : Set Plane) volume)
    (S : Set Plane) (p : Plane)
    (hweak : ∀ (ψ : TestFunction Ω ℝ ⊤),
      (∀ q ∈ insert p S, q ∉ tsupport (ψ : Plane → ℝ)) →
      (∫ x in (Ω : Set Plane), fderiv ℝ (ψ : Plane → ℝ) x (F x)) =
        -(∫ x in (Ω : Set Plane), d x * ψ x)) :
    ∀ (ψ : TestFunction Ω ℝ ⊤),
      (∀ q ∈ S, q ∉ tsupport (ψ : Plane → ℝ)) →
      (∫ x in (Ω : Set Plane), fderiv ℝ (ψ : Plane → ℝ) x (F x)) =
        -(∫ x in (Ω : Set Plane), d x * ψ x) := by
  obtain ⟨χ, C, hC, hχ, hχbound, hχone, hsupp, hD, hDnorm, hvanish⟩ :=
    exists_planar_shrinking_cutoffs p
  have hne : ∀ᵐ x ∂volume.restrict (Ω : Set Plane), x ≠ p := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton p
  have hχlim : ∀ᵐ x ∂volume.restrict (Ω : Set Plane),
      Tendsto (fun n ↦ χ n x) atTop (𝓝 0) := by
    filter_upwards [hne] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hvanish x hx] with n hn
    exact hn.eq_of_nhds.symm
  apply remove_point_with_cutoffs F hF d hd S p χ hχ hχone hχbound hχlim ?_ hweak
  intro ψ
  let μ := volume.restrict (Ω : Set Plane)
  let A : Plane → ℝ := fun x ↦ ‖ψ x‖ * ‖F x‖
  let D : ℕ → Plane → ℝ := fun n x ↦ ‖fderiv ℝ (χ n) x‖
  let s : ℕ → Set Plane := fun n ↦ Metric.closedBall p ((n : ℝ) + 1)⁻¹
  have hA : MemLp A 2 μ := ψ.memLp_top.norm.mul hF.norm
  have hDn (n : ℕ) : MemLp (D n) 2 μ :=
    ((hD n).mono_measure Measure.restrict_le_self).norm
  have hDs (n : ℕ) (x : Plane) (hx : x ∉ s n) : D n x = 0 := by
    have hz : x ∉ tsupport (χ n) := fun h ↦ hx (hsupp n h)
    simp only [D, fderiv_of_notMem_tsupport ℝ hz, norm_zero]
  have hDsBound (n : ℕ) : eLpNorm (D n) 2 μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_norm _ ((hD n).mono_measure Measure.restrict_le_self).aestronglyMeasurable]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hDnorm n)
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_closedBall
  have hseq : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ s n := by
    filter_upwards [hne] with x hx
    have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
    filter_upwards [hr.eventually (gt_mem_nhds (dist_pos.mpr hx))] with n hn
    exact not_le.mpr hn
  have hmajorLim := tendsto_integral_mul_of_l2_shrinking_support hA hDn
    ENNReal.ofReal_ne_top hDsBound hs hDs hseq
  have hmajorInt (n : ℕ) : Integrable (fun x ↦ A x * D n x) μ :=
    hA.integrable_mul (hDn n)
  have hmajor (n : ℕ) : ∀ᵐ x ∂μ,
      ‖ψ x * fderiv ℝ (χ n) x (F x)‖ ≤ A x * D n x := by
    filter_upwards with x
    rw [norm_mul]
    calc
      ‖ψ x‖ * ‖fderiv ℝ (χ n) x (F x)‖ ≤
          ‖ψ x‖ * (‖fderiv ℝ (χ n) x‖ * ‖F x‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ (χ n) x).le_opNorm _) (norm_nonneg _)
      _ = A x * D n x := by dsimp [A, D]; ring
  refine ⟨?_, squeeze_zero_norm (fun n ↦ norm_integral_le_of_norm_le
    (hmajorInt n) (hmajor n)) hmajorLim⟩
  intro n
  exact (hmajorInt n).mono'
    (ψ.continuous.aestronglyMeasurable.mul
      (measurable_pairing F hF.aestronglyMeasurable (χ n) (hχ n))) (hmajor n)

/-- An L² planar vector field with integrable weak divergence off a finite set
has that weak divergence across the entire open domain. -/
theorem weak_divergence_of_finite_singularities_l2
    {Ω : TopologicalSpace.Opens Plane}
    (F : Plane → Plane) (hF : MemLp F 2 (volume.restrict (Ω : Set Plane)))
    (d : Plane → ℝ) (hd : IntegrableOn d (Ω : Set Plane) volume)
    (S : Set Plane) (hS : S.Finite)
    (hweak : ∀ (ψ : TestFunction Ω ℝ ⊤),
      (∀ q ∈ S, q ∉ tsupport (ψ : Plane → ℝ)) →
      (∫ x in (Ω : Set Plane), fderiv ℝ (ψ : Plane → ℝ) x (F x)) =
        -(∫ x in (Ω : Set Plane), d x * ψ x)) :
    ∀ (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set Plane), fderiv ℝ (ψ : Plane → ℝ) x (F x)) =
        -(∫ x in (Ω : Set Plane), d x * ψ x) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact fun ψ ↦ hweak ψ (by simp)
  | @insert p S hp hS ih =>
      exact ih (remove_point_l2 F hF d hd S p hweak)

end CriticalPoint
