module

public import CriticalPoint.Analysis.WeakProjectionCutoff
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic

/-!
# The weak unit projection system from the scalar divergence balances

On an arbitrary open domain in the complex plane, measurable real coefficients
`a,b` have genuine locally L1 weak gradients `A,B` and satisfy `a²+b²=1` almost
everywhere. For `Q = 1/2 [[1+a,b],[b,1-a]]`, the two scalar equations expressing
`div₀ Q = -(2Q-I)G` imply
`A = 2b • (I*G)` and `B = -2a • (I*G)` almost everywhere. The principal theorem
also returns the exact compact-test equations used by the smooth projection disk
construction. It retains the original fields, real Fréchet derivatives, real
inner product on `ℂ`, and planar Lebesgue measure.

The unit constraint bounds both coefficients by one. To differentiate it, take
a smooth compactly supported scalar function equal to the identity near
`[-1,1]` and apply `weak_chain_product_of_bounded` to each coefficient, using
that coefficient in both factor slots.
Each test is localized to a relatively compact open neighborhood of its support,
where the original local L1 gradients are integrable. Adding the resulting
square identities and using the zero integral of a compact test derivative
shows that every test pairs to zero with `a • A + b • B`. The open-domain
fundamental lemma and a finite orthonormal basis give its almost-everywhere
vanishing. Two scalar linear combinations of the divergence balances then
recover all four gradient components with the source's signs.

Source: Gu–Yau, `critical-points.pdf`, Proposition 5.2, pp. 16–17, using the
rank-one representation (5.1). This is the analytic coordinate step for the
weak projection rigidity assembly. Constructing its scalar divergence inputs
from the original metric and Levi-Civita divergence belongs to that assembly.
-/

@[expose] public section

open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
namespace CriticalPoint

private theorem identity_cutoff :
    ∃ (χ : ℝ → ℝ) (D E : ℝ), ContDiff ℝ ∞ χ ∧ 0 ≤ E ∧
      (∀ t, ‖χ t‖ ≤ D) ∧ (∀ t, ‖deriv χ t‖ ≤ E) ∧
      ∀ t, ‖t‖ ≤ 1 → χ t = t ∧ deriv χ t = 1 := by
  let θ : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let χ : ℝ → ℝ := fun t ↦ θ t * t
  have hs : ContDiff ℝ ∞ χ := θ.contDiff.mul contDiff_id
  have hc : HasCompactSupport χ := θ.hasCompactSupport.mul_right
  have hbound (f : ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖f t‖ ≤ C := by
    obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
    by_cases ht : t ∈ tsupport f
    · exact (hC t ht).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
      exact le_max_right _ _
  obtain ⟨D, _, hD⟩ := hbound χ hs.continuous hc
  obtain ⟨E, hE, hEd⟩ := hbound (deriv χ) (hs.continuous_deriv (by simp)) hc.deriv
  refine ⟨χ, D, E, hs, hE, hD, hEd, fun t ht ↦ ?_⟩
  have htθ : t ∈ ball (0 : ℝ) θ.rIn := by
    change dist t 0 < 2
    rw [dist_zero_right]
    linarith
  have heq : χ =ᶠ[𝓝 t] (fun s : ℝ ↦ s) := by
    filter_upwards [θ.eventuallyEq_one_of_mem_ball htθ] with s hs
    change θ s * s = s
    rw [show θ s = 1 from hs, one_mul]
  exact ⟨heq.eq_of_nhds, by simpa using heq.deriv_eq⟩

private theorem weak_square_integrable
    {Ω : TopologicalSpace.Opens ℂ} {a : ℂ → ℝ} {A : ℂ → ℂ}
    (ha : IntegrableOn a (Ω : Set ℂ) volume)
    (hA : IntegrableOn A (Ω : Set ℂ) volume)
    (hab : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), ‖a x‖ ≤ 1)
    (hweak : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (A x) v * ψ x))
    (v : ℂ) (ψ : TestFunction Ω ℝ ⊤) :
    (∫ x in (Ω : Set ℂ), a x ^ 2 * fderiv ℝ (ψ : ℂ → ℝ) x v) =
      -(∫ x in (Ω : Set ℂ), 2 * inner ℝ (a x • A x) v * ψ x) := by
  obtain ⟨χ, D, E, hχ, hE, hD, hEd, hid⟩ := identity_cutoff
  have h := weak_chain_product_of_bounded ha hA ha hA hweak hweak
    (by norm_num : (0 : ℝ) ≤ 1) hab χ hχ hE hD hEd v ψ
  calc
    _ = ∫ x in (Ω : Set ℂ), χ (a x) * a x * fderiv ℝ (ψ : ℂ → ℝ) x v := by
      apply integral_congr_ae
      filter_upwards [hab] with x hx
      rw [(hid _ hx).1, pow_two]
    _ = _ := h.trans (by
      congr 1
      apply integral_congr_ae
      filter_upwards [hab] with x hx
      rw [(hid _ hx).1, (hid _ hx).2, one_mul, inner_add_left]
      ring)

private theorem restrict_weak_test
    {Ω U : TopologicalSpace.Opens ℂ} (hU : U ≤ Ω)
    {a : ℂ → ℝ} {A : ℂ → ℂ}
    (hweak : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (A x) v * ψ x)) :
    ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ (A x) v * ψ x) := by
  intro v ψ
  let ψΩ : TestFunction Ω ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hU⟩
  have hL (s : Set ℂ) (hs : (U : Set ℂ) ⊆ s) :
      (∫ x in s, a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        ∫ x, a x * fderiv ℝ (ψ : ℂ → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hs (ψ.tsupport_subset h)))]
    simp
  have hR (s : Set ℂ) (hs : (U : Set ℂ) ⊆ s) :
      (∫ x in s, inner ℝ (A x) v * ψ x) = ∫ x, inner ℝ (A x) v * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [ψ.zero_on_compl (fun h ↦ hx (hs h)), Pi.zero_apply, mul_zero]
  have h := hweak v ψΩ
  change (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
    -(∫ x in (Ω : Set ℂ), inner ℝ (A x) v * ψ x) at h
  rw [hL _ hU, hR _ hU] at h
  rw [hL _ Subset.rfl, hR _ Subset.rfl]
  exact h

private theorem weak_square_local
    {Ω : TopologicalSpace.Opens ℂ} {a : ℂ → ℝ} {A : ℂ → ℂ}
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hA : LocallyIntegrableOn A (Ω : Set ℂ) volume)
    (hab : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), ‖a x‖ ≤ 1)
    (hweak : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (A x) v * ψ x))
    (v : ℂ) (ψ : TestFunction Ω ℝ ⊤) :
    (∫ x in (Ω : Set ℂ), a x ^ 2 * fderiv ℝ (ψ : ℂ → ℝ) x v) =
      -(∫ x in (Ω : Set ℂ), 2 * inner ℝ (a x • A x) v * ψ x) := by
  obtain ⟨δ, hδ, hδΩ⟩ := ψ.hasCompactSupport.exists_cthickening_subset_open
    Ω.isOpen ψ.tsupport_subset
  let U : TopologicalSpace.Opens ℂ := ⟨thickening δ (tsupport (ψ : ℂ → ℝ)), isOpen_thickening⟩
  have hUΩ : U ≤ Ω := (thickening_subset_cthickening _ _).trans hδΩ
  have hK : IsCompact (cthickening δ (tsupport (ψ : ℂ → ℝ))) := ψ.hasCompactSupport.cthickening
  have hfinite : volume (U : Set ℂ) < ⊤ :=
    (measure_mono (thickening_subset_cthickening _ _)).trans_lt hK.measure_lt_top
  have hle := Measure.restrict_mono hUΩ (le_refl volume)
  have habU := hab.filter_mono (ae_mono hle)
  have haU : IntegrableOn a (U : Set ℂ) volume :=
    IntegrableOn.of_bound hfinite (ha.mono_measure hle) 1 habU
  have hAU : IntegrableOn A (U : Set ℂ) volume :=
    (hA.integrableOn_compact_subset hδΩ hK).mono_set (thickening_subset_cthickening _ _)
  let ψU : TestFunction U ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, self_subset_thickening hδ _⟩
  have h := weak_square_integrable haU hAU habU (restrict_weak_test hUΩ hweak) v ψU
  have hL (s : Set ℂ) (hs : tsupport (ψ : ℂ → ℝ) ⊆ s) :
      (∫ x in s, a x ^ 2 * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        ∫ x, a x ^ 2 * fderiv ℝ (ψ : ℂ → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hs h))]
    simp
  have hR (s : Set ℂ) (hs : tsupport (ψ : ℂ → ℝ) ⊆ s) :
      (∫ x in s, 2 * inner ℝ (a x • A x) v * ψ x) =
        ∫ x, 2 * inner ℝ (a x • A x) v * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h)), mul_zero]
  change (∫ x in (U : Set ℂ), a x ^ 2 * fderiv ℝ (ψ : ℂ → ℝ) x v) =
    -(∫ x in (U : Set ℂ), 2 * inner ℝ (a x • A x) v * ψ x) at h
  rw [hL _ ψU.tsupport_subset, hR _ ψU.tsupport_subset] at h
  rw [hL _ ψ.tsupport_subset, hR _ ψ.tsupport_subset]
  exact h

private theorem bounded_smul_locally_integrable
    {Ω : TopologicalSpace.Opens ℂ} {a : ℂ → ℝ} {A : ℂ → ℂ}
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hA : LocallyIntegrableOn A (Ω : Set ℂ) volume)
    (hab : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), ‖a x‖ ≤ 1) :
    LocallyIntegrableOn (fun x ↦ a x • A x) (Ω : Set ℂ) volume := by
  apply (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr
  intro K hKΩ hK
  have hle := Measure.restrict_mono hKΩ (le_refl volume)
  exact (hA.integrableOn_compact_subset hKΩ hK).smul_of_top_right
    (memLp_top_of_bound (ha.mono_measure hle) 1 (hab.filter_mono (ae_mono hle)))

private theorem derivative_test_integral
    {Ω : TopologicalSpace.Opens ℂ} (ψ : TestFunction Ω ℝ ⊤) (v : ℂ) :
    Integrable (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) volume ∧
      (∫ x in (Ω : Set ℂ), fderiv ℝ (ψ : ℂ → ℝ) x v) = 0 := by
  let dψ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ v ψ
  have hdψ : (dψ : ℂ → ℝ) = fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v := by
    funext x
    change TestFunction.fderivCLM ℝ ⊤ ⊤ ψ x v = _
    rw [TestFunction.fderivCLM_apply_of_le ψ (by simp)]
  have hi : Integrable (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) volume := by
    rw [← hdψ]
    exact dψ.continuous.integrable_of_hasCompactSupport dψ.hasCompactSupport
  refine ⟨hi, ?_⟩
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ ↦ (1 : ℝ)) (g := (ψ : ℂ → ℝ)) (v := v)
    (by simp)
    (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using
      ψ.continuous.integrable_of_hasCompactSupport (μ := volume) ψ.hasCompactSupport)
    (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ ψ.contDiff.differentiable (by simp) x)
  have heq : (∫ x in (Ω : Set ℂ), fderiv ℝ (ψ : ℂ → ℝ) x v) =
      ∫ x, fderiv ℝ (ψ : ℂ → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (ψ.tsupport_subset h)), zero_apply]
  rw [heq]
  simpa using hb

private theorem unit_gradient_orthogonal
    {Ω : TopologicalSpace.Opens ℂ} {a b : ℂ → ℝ} {A B : ℂ → ℂ}
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ω : Set ℂ)))
    (hA : LocallyIntegrableOn A (Ω : Set ℂ) volume)
    (hB : LocallyIntegrableOn B (Ω : Set ℂ) volume)
    (hunit : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hwa : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (A x) v * ψ x))
    (hwb : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (B x) v * ψ x)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x • A x + b x • B x = 0 := by
  have hab : (∀ᵐ x ∂volume.restrict (Ω : Set ℂ), ‖a x‖ ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set ℂ), ‖b x‖ ≤ 1) := by
    constructor <;> filter_upwards [hunit] with x hx <;>
      rw [Real.norm_eq_abs, abs_le] <;> constructor <;>
      nlinarith [sq_nonneg (a x), sq_nonneg (b x)]
  have haA := bounded_smul_locally_integrable ha hA hab.1
  have hbB := bounded_smul_locally_integrable hb hB hab.2
  have hpair (v : ℂ) : LocallyIntegrableOn
      (fun x ↦ inner ℝ (a x • A x + b x • B x) v) (Ω : Set ℂ) volume := by
    simpa only [Function.comp_def, innerSL_apply_apply, Pi.add_apply, real_inner_comm v] using
      (innerSL ℝ v).locallyIntegrableOn_comp (haA.add hbB)
  have hzero (v : ℂ) : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ),
      inner ℝ (a x • A x + b x • B x) v = 0 := by
    apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hpair v)
    intro κ hκ hκc hκΩ
    let ψ : TestFunction Ω ℝ ⊤ := ⟨κ, hκ, hκc, hκΩ⟩
    have hda := weak_square_local ha hA hab.1 hwa v ψ
    have hdb := weak_square_local hb hB hab.2 hwb v ψ
    have hder := (derivative_test_integral ψ v).1.integrableOn (s := (Ω : Set ℂ))
    have ha2 : MemLp (fun x ↦ a x ^ 2) ⊤ (volume.restrict (Ω : Set ℂ)) := by
      apply memLp_top_of_bound (ha.pow 2) 1
      filter_upwards [hunit] with x hx
      change ‖a x ^ 2‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (b x)]
    have hb2 : MemLp (fun x ↦ b x ^ 2) ⊤ (volume.restrict (Ω : Set ℂ)) := by
      apply memLp_top_of_bound (hb.pow 2) 1
      filter_upwards [hunit] with x hx
      change ‖b x ^ 2‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (a x)]
    have hiA : Integrable (fun x ↦ inner ℝ (a x • A x) v * ψ x) volume := by
      have hl : LocallyIntegrableOn (fun x ↦ inner ℝ (a x • A x) v)
          (Ω : Set ℂ) volume := by
        simpa only [Function.comp_def, innerSL_apply_apply, Pi.add_apply, real_inner_comm v] using
          (innerSL ℝ v).locallyIntegrableOn_comp haA
      simpa only [smul_eq_mul, mul_comm] using ψ.integrable_smul hl
    have hiB : Integrable (fun x ↦ inner ℝ (b x • B x) v * ψ x) volume := by
      have hl : LocallyIntegrableOn (fun x ↦ inner ℝ (b x • B x) v)
          (Ω : Set ℂ) volume := by
        simpa only [Function.comp_def, innerSL_apply_apply, Pi.add_apply, real_inner_comm v] using
          (innerSL ℝ v).locallyIntegrableOn_comp hbB
      simpa only [smul_eq_mul, mul_comm] using ψ.integrable_smul hl
    have hia : IntegrableOn (fun x ↦ a x ^ 2 * fderiv ℝ (ψ : ℂ → ℝ) x v)
        (Ω : Set ℂ) volume := by
      exact (hder.mul_of_top_right ha2).congr (Filter.Eventually.of_forall (fun x ↦ by
        simp only [Pi.mul_apply]))
    have hib : IntegrableOn (fun x ↦ b x ^ 2 * fderiv ℝ (ψ : ℂ → ℝ) x v)
        (Ω : Set ℂ) volume := by
      exact (hder.mul_of_top_right hb2).congr (Filter.Eventually.of_forall (fun x ↦ by
        simp only [Pi.mul_apply]))
    have hsum : (∫ x in (Ω : Set ℂ), a x ^ 2 * fderiv ℝ (ψ : ℂ → ℝ) x v) +
        (∫ x in (Ω : Set ℂ), b x ^ 2 * fderiv ℝ (ψ : ℂ → ℝ) x v) = 0 := by
      rw [← integral_add hia hib]
      calc
        _ = ∫ x in (Ω : Set ℂ), fderiv ℝ (ψ : ℂ → ℝ) x v := by
          apply integral_congr_ae
          filter_upwards [hunit] with x hx
          rw [← add_mul, hx, one_mul]
        _ = 0 := (derivative_test_integral ψ v).2
    have hpairzero : (∫ x in (Ω : Set ℂ),
        inner ℝ (a x • A x + b x • B x) v * ψ x) = 0 := by
      simp_rw [inner_add_left, add_mul]
      rw [integral_add hiA.integrableOn hiB.integrableOn]
      simp_rw [mul_assoc, integral_const_mul] at hda hdb
      linarith
    have heq : (∫ x in (Ω : Set ℂ), inner ℝ (a x • A x + b x • B x) v * ψ x) =
        ∫ x, inner ℝ (a x • A x + b x • B x) v * ψ x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
    rw [heq] at hpairzero
    change (∫ x, κ x * inner ℝ (a x • A x + b x • B x) v) = 0
    change (∫ x, inner ℝ (a x • A x + b x • B x) v * κ x) = 0 at hpairzero
    simpa only [mul_comm] using hpairzero
  let e := stdOrthonormalBasis ℝ ℂ
  have he (i : Fin (Module.finrank ℝ ℂ)) := hzero (e i)
  filter_upwards [ae_all_iff.mpr he] with x hx
  apply InnerProductSpace.ext_inner_right_basis e.toBasis
  intro i
  simpa using hx i

private theorem unit_divergence_algebra
    {a b : ℝ} {A B G : ℂ} (hunit : a ^ 2 + b ^ 2 = 1)
    (hortho : a • A + b • B = 0)
    (hdiv₁ : (A.re + B.im) / 2 = -(a * G.re + b * G.im))
    (hdiv₂ : (B.re - A.im) / 2 = -(b * G.re - a * G.im)) :
    A = (2 * b) • (Complex.I * G) ∧ B = -(2 * a) • (Complex.I * G) := by
  have hox : a * A.re + b * B.re = 0 := by
    simpa using congrArg Complex.re hortho
  have hoy : a * A.im + b * B.im = 0 := by
    simpa using congrArg Complex.im hortho
  have hrx : -b * A.re + a * B.re = 2 * G.im := by
    linear_combination 2 * a * hdiv₂ - 2 * b * hdiv₁ + hoy + 2 * G.im * hunit
  have hry : -b * A.im + a * B.im = -2 * G.re := by
    linear_combination 2 * a * hdiv₁ + 2 * b * hdiv₂ - hox - 2 * G.re * hunit
  constructor
  · apply Complex.ext <;> simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, zero_add]
    · linear_combination a * hox - b * hrx - A.re * hunit
    · linear_combination a * hoy - b * hry - A.im * hunit
  · apply Complex.ext <;> simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, zero_add]
    · linear_combination b * hox + a * hrx - B.re * hunit
    · linear_combination b * hoy + a * hry - B.im * hunit

/-- The genuine local weak gradients of unit projection coefficients satisfy the
coupled planar system whenever the two scalar rank-one divergence balances hold.
The conclusion identifies the original gradients almost everywhere and gives the
literal compact-test equations used by `exists_nonempty_smooth_projection_disk`. -/
theorem weak_unit_projection_system_of_divergence
    {Ω : TopologicalSpace.Opens ℂ} {a b : ℂ → ℝ} {A B G : ℂ → ℂ}
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ω : Set ℂ)))
    (hA : LocallyIntegrableOn A (Ω : Set ℂ) volume)
    (hB : LocallyIntegrableOn B (Ω : Set ℂ) volume)
    (hunit : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hwa : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (A x) v * ψ x))
    (hwb : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (B x) v * ψ x))
    (hdiv : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ),
      ((A x).re + (B x).im) / 2 = -(a x * (G x).re + b x * (G x).im) ∧
      ((B x).re - (A x).im) / 2 = -(b x * (G x).re - a x * (G x).im)) :
    (∀ᵐ x ∂volume.restrict (Ω : Set ℂ),
      A x = (2 * b x) • (Complex.I * G x) ∧
      B x = -(2 * a x) • (Complex.I * G x)) ∧
    (∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((2 * b x) • (Complex.I * G x)) v * ψ x)) ∧
    (∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (-(2 * a x) • (Complex.I * G x)) v * ψ x)) := by
  have hortho := unit_gradient_orthogonal ha hb hA hB hunit hwa hwb
  have heq : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ),
      A x = (2 * b x) • (Complex.I * G x) ∧
      B x = -(2 * a x) • (Complex.I * G x) := by
    filter_upwards [hunit, hortho, hdiv] with x hx ho hd
    exact unit_divergence_algebra hx ho hd.1 hd.2
  refine ⟨heq, ?_, ?_⟩
  · intro v ψ
    rw [hwa v ψ]
    congr 1
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx.1]
  · intro v ψ
    rw [hwb v ψ]
    congr 1
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx.2]

end CriticalPoint
