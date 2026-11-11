module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# A compact vertical primitive of a genuine rectangular test function

A genuine C∞ compactly supported test function on a real rectangle, with zero
integral on every vertical fiber, has a genuine test-function primitive in the
constant direction (0,1), supported inside that same rectangle. The primitive's
joint smoothness and compact support are conclusions, not hypotheses.

Convolve each vertical fiber with the actual indicator of the nonnegative
half-line. This indicator is only locally integrable; it is not assumed smooth.
The projection of the actual joint compact support gives one compact vertical
support bound, uniform in the horizontal parameter. The existing parameterized
convolution theorem therefore proves joint C∞ regularity. Differentiating the
compact smooth convolution factor and the actual compact-support FTC on Iic
identify the derivative with the original test function. Compact support kills
the lower tail; the zero fiber integrals kill the upper tail. Horizontal support
comes from the same compact joint support. Thus the primitive remains a genuine
test on the original open rectangle.

This is a prerequisite for the fundamental-lemma proof of actual Sobolev slicing
used in Gu–Yau, Theorem 5.3, pp. 17–18. It avoids selecting unrelated fiberwise
primitives or intersecting uncountably many per-test exceptional sets. It does
not itself assert the completed slicing result or either final surface theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Convolution Topology

namespace CriticalPoint

private noncomputable def rectangleHalfLine (t : ℝ) : ℝ :=
  (Ici (0 : ℝ)).indicator (fun _ : ℝ ↦ 1) t

private theorem rectangleHalfLine_locallyIntegrable :
    LocallyIntegrable rectangleHalfLine volume :=
  (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ici

private theorem rectangleHalfLine_convolution (f : ℝ → ℝ) (t : ℝ) :
    (rectangleHalfLine ⋆ f) t = ∫ s in Iic t, f s := by
  rw [convolution_lsmul]
  simp only [smul_eq_mul]
  calc
    (∫ s, rectangleHalfLine s * f (t - s)) =
        ∫ s, rectangleHalfLine (t - s) * f s := by
      simpa only [sub_sub_cancel] using
        (integral_sub_left_eq_self
          (fun s : ℝ ↦ rectangleHalfLine s * f (t - s)) volume t).symm
    _ = ∫ s, (Iic t).indicator f s := by
      apply integral_congr_ae
      filter_upwards [] with s
      simp only [rectangleHalfLine, indicator_apply, mem_Ici, mem_Iic, sub_nonneg]
      split_ifs <;> simp
    _ = _ := integral_indicator measurableSet_Iic

/-- Zero vertical fiber integrals yield a genuine supported C∞ vertical primitive. -/
theorem exists_rectangle_test_primitive_of_zero_fiber_integrals
    {A B C D : ℝ} (hAB : A < B) (hCD : C < D)
    (Φ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤)
    (hmean : ∀ r : ℝ, (∫ t : ℝ, Φ (r, t) ∂volume) = 0) :
    ∃ Ψ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤,
      ∀ p : ℝ × ℝ,
        fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1) = Φ p := by
  classical
  let K : Set (ℝ × ℝ) := insert ((A + B) / 2, (C + D) / 2)
    (tsupport (Φ : ℝ × ℝ → ℝ))
  have hK : IsCompact K := Φ.hasCompactSupport.insert _
  have hKne : K.Nonempty := insert_nonempty _ _
  have hKsub : K ⊆ Ioo A B ×ˢ Ioo C D := by
    apply insert_subset_iff.mpr
    refine ⟨?_, Φ.tsupport_subset⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let Kr : Set ℝ := Prod.fst '' K
  let Kt : Set ℝ := Prod.snd '' K
  have hKr : IsCompact Kr := hK.image continuous_fst
  have hKt : IsCompact Kt := hK.image continuous_snd
  have hKtne : Kt.Nonempty := hKne.image Prod.snd
  have hKrsub : Kr ⊆ Ioo A B := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hKsub hp).1
  have hKtsub : Kt ⊆ Ioo C D := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hKsub hp).2
  obtain ⟨L, hL⟩ := hKt.exists_isLeast hKtne
  obtain ⟨U, hU⟩ := hKt.exists_isGreatest hKtne
  have hsΦ : tsupport (Φ : ℝ × ℝ → ℝ) ⊆ Kr ×ˢ Icc L U := by
    intro p hp
    have hpK : p ∈ K := mem_insert_of_mem _ hp
    exact ⟨⟨p, hpK, rfl⟩, hL.2 ⟨p, hpK, rfl⟩, hU.2 ⟨p, hpK, rfl⟩⟩
  have hzero (r t : ℝ) (ht : t ∉ Icc L U) : Φ (r, t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hp
    exact ht (hsΦ hp).2
  have hcompact (r : ℝ) : HasCompactSupport (fun t : ℝ ↦ Φ (r, t)) :=
    HasCompactSupport.intro isCompact_Icc (hzero r)
  have hsmooth (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Φ (r, t)) :=
    Φ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  let P : ℝ × ℝ → ℝ := fun p ↦ (rectangleHalfLine ⋆ fun t : ℝ ↦ Φ (p.1, t)) p.2
  have hPsmooth : ContDiff ℝ (⊤ : ℕ∞) P := by
    have h := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (μ := volume)
      (g := fun (r t : ℝ) ↦ Φ (r, t)) (s := univ) (k := Icc L U) (n := ⊤)
      (lsmul ℝ ℝ) isOpen_univ isCompact_Icc
      (fun r t _ ht ↦ hzero r t ht) rectangleHalfLine_locallyIntegrable
      Φ.contDiff.contDiffOn
    simpa only [univ_prod_univ, contDiffOn_univ] using h
  have hd (r t : ℝ) : HasDerivAt (fun s : ℝ ↦ P (r, s)) (Φ (r, t)) t := by
    change HasDerivAt (rectangleHalfLine ⋆ fun s : ℝ ↦ Φ (r, s)) (Φ (r, t)) t
    have hderiv := (hcompact r).hasDerivAt_convolution_right (lsmul ℝ ℝ)
      rectangleHalfLine_locallyIntegrable ((hsmooth r).of_le (by simp)) t
    have hvalue : (rectangleHalfLine ⋆ deriv (fun s : ℝ ↦ Φ (r, s))) t = Φ (r, t) := by
      rw [rectangleHalfLine_convolution]
      exact HasCompactSupport.integral_Iic_deriv_eq
        ((hsmooth r).of_le (by simp)) (hcompact r) t
    rw [hvalue] at hderiv
    exact hderiv
  have hPzero (p : ℝ × ℝ) (hp : p ∉ Kr ×ˢ Icc L U) : P p = 0 := by
    change (rectangleHalfLine ⋆ fun t : ℝ ↦ Φ (p.1, t)) p.2 = 0
    rw [rectangleHalfLine_convolution]
    by_cases hr : p.1 ∈ Kr
    · have ht : p.2 ∉ Icc L U := fun ht ↦ hp ⟨hr, ht⟩
      by_cases htl : p.2 < L
      · apply setIntegral_eq_zero_of_forall_eq_zero
        intro t ht
        apply image_eq_zero_of_notMem_tsupport
        intro hφ
        exact not_le_of_gt (lt_of_le_of_lt ht htl) (hsΦ hφ).2.1
      · have hLt : L ≤ p.2 := le_of_not_gt htl
        have hUt : U < p.2 := lt_of_not_ge (fun h ↦ ht ⟨hLt, h⟩)
        calc
          (∫ t in Iic p.2, Φ (p.1, t)) = ∫ t, Φ (p.1, t) := by
            apply setIntegral_eq_integral_of_forall_compl_eq_zero
            intro t ht
            apply image_eq_zero_of_notMem_tsupport
            intro hφ
            exact ht ((hsΦ hφ).2.2.trans hUt.le)
          _ = 0 := hmean p.1
    · apply setIntegral_eq_zero_of_forall_eq_zero
      intro t _
      apply image_eq_zero_of_notMem_tsupport
      intro hφ
      exact hr (hsΦ hφ).1
  have hbox : IsCompact (Kr ×ˢ Icc L U) := hKr.prod isCompact_Icc
  have hPcompact : HasCompactSupport P := HasCompactSupport.intro hbox hPzero
  have hsP : tsupport P ⊆ Kr ×ˢ Icc L U :=
    closure_minimal (Function.support_subset_iff'.mpr hPzero) hbox.isClosed
  have hPsub : tsupport P ⊆ Ioo A B ×ˢ Ioo C D := by
    intro p hp
    have hmem := hsP hp
    exact ⟨hKrsub hmem.1, (hKtsub hL.1).1.trans_le hmem.2.1,
      hmem.2.2.trans_lt (hKtsub hU.1).2⟩
  refine ⟨⟨P, hPsmooth, hPcompact, hPsub⟩, ?_⟩
  rintro ⟨r, t⟩
  change fderiv ℝ P (r, t) (0, 1) = Φ (r, t)
  have hcurve : HasDerivAt (fun s : ℝ ↦ (r, s)) (0, 1) t :=
    (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
  have hchain := (hPsmooth.differentiable (by simp) (r, t)).hasFDerivAt.comp_hasDerivAt t hcurve
  exact hchain.unique (hd r t)

end CriticalPoint
