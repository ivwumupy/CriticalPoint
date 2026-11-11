module

public import CriticalPoint.Analysis.RectangleWeakPrimitive
import CriticalPoint.Analysis.WeakVerticalConstancy
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Joint almost-everywhere weak vertical slicing

On a finite open rectangle, actual L1 data `w` and `g` satisfying the weak
vertical derivative identity have one joint almost-everywhere representation
`w (r,t) = c r + weakVerticalPrimitive C g (r,t)`, with `c` genuinely L1 on the
horizontal interval. The primitive is the original-data interval integral.

The proved primitive theorem supplies both its joint L1 property and its weak
identity. Continuous test-derivative weights are bounded on the compact closed
rectangle, so the two integrals split in subtracting the weak laws are genuinely
integrable. Apply the proved zero-derivative constancy theorem exactly once to
`w - weakVerticalPrimitive C g`, and rearrange its single joint AE equality.
No test-dependent null-set intersection or original slice regularity is assumed.

Source: the weak Sobolev slicing step used in Gu–Yau Section 5.3. Polar coordinate
transport, periodic traces and absolute-continuity upgrades are separate results;
none is asserted by this representation theorem alone.
-/

public section

open MeasureTheory Set

namespace CriticalPoint

private theorem verticalSlicing_mul_continuous {A B C D : ℝ} {w v : ℝ × ℝ → ℝ}
    (hw : IntegrableOn w (Ioo A B ×ˢ Ioo C D) volume) (hv : Continuous v) :
    IntegrableOn (fun p ↦ w p * v p) (Ioo A B ×ˢ Ioo C D) volume :=
  hw.mul_continuousOn_of_subset hv.continuousOn (measurableSet_Ioo.prod measurableSet_Ioo)
    (isCompact_Icc.prod isCompact_Icc)
    (fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩)

/-- Genuine weak vertical derivatives give one joint AE original-data primitive representation. -/
theorem exists_ae_eq_verticalPrimitive_of_weak_vertical_derivative
    {A B C D : ℝ} (hAB : A < B) (hCD : C < D) {w g : ℝ × ℝ → ℝ}
    (hw : IntegrableOn w (Ioo A B ×ˢ Ioo C D) volume)
    (hg : IntegrableOn g (Ioo A B ×ˢ Ioo C D) volume)
    (hweak : ∀ Ψ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤,
      (∫ p in Ioo A B ×ˢ Ioo C D,
        w p * fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) =
        -(∫ p in Ioo A B ×ˢ Ioo C D, g p * Ψ p)) :
    ∃ c : ℝ → ℝ, IntegrableOn c (Ioo A B) volume ∧
      w =ᵐ[volume.restrict (Ioo A B ×ˢ Ioo C D)]
        (fun p ↦ c p.1 + weakVerticalPrimitive C g p) := by
  obtain ⟨hP, hPweak⟩ := integrable_weakVerticalPrimitive hAB hCD hg
  have hdiff : IntegrableOn (fun p ↦ w p - weakVerticalPrimitive C g p)
      (Ioo A B ×ˢ Ioo C D) volume := hw.sub hP
  have hzero : ∀ Ψ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤,
      (∫ p in Ioo A B ×ˢ Ioo C D,
        (w p - weakVerticalPrimitive C g p) *
          fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) = 0 := by
    intro Ψ
    have hD : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) :=
      (Ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    simp_rw [sub_mul]
    rw [integral_sub (verticalSlicing_mul_continuous hw hD)
      (verticalSlicing_mul_continuous hP hD), hweak Ψ, hPweak Ψ, sub_self]
  obtain ⟨c, hc, hae⟩ :=
    exists_ae_eq_fiber_const_of_weak_vertical_derivative_zero hAB hCD hdiff hzero
  refine ⟨c, hc, ?_⟩
  filter_upwards [hae] with p hp
  exact sub_eq_iff_eq_add.mp hp

end CriticalPoint
