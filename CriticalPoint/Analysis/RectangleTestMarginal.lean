module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Genuine compact smooth marginals of rectangular tests

An arbitrary genuine C∞ compact test Φ on `(A,B)×(C,D)` has a vertical
Lebesgue marginal represented by a genuine C∞ compact test on `(A,B)`.
The equality holds at every horizontal parameter. No zero-mean condition,
nonemptiness assumption, or supplied marginal regularity is required.

The actual compact joint support has compact horizontal and vertical
projections. The vertical projection is one compact support bound for ALL
fibers, uniform in the horizontal parameter. Convolution with the constant
one function, which is locally L1 but not globally L1, is therefore jointly
C∞ by the actual parameterized convolution theorem. Evaluation at `(r,0)`
and the genuine Lebesgue reflection identity give the marginal. Outside
the horizontal projection every fiber is pointwise zero. The marginal's
topological support is thus compact and contained in the original horizontal
interval. Empty projections cause no exception to this construction.

This is the test-marginal prerequisite for the two-dimensional fundamental-
lemma proof of weak-vertical-zero fiber constancy, then actual Sobolev circle
slicing in Gu–Yau, Theorem 5.3, pp. 17–18. It supplies the actual smooth test,
not a marginal-smoothness assumption or an uncountable intersection of
per-test exceptional sets. It is not itself a final surface theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Convolution Topology

namespace CriticalPoint

/-- The actual vertical marginal of a rectangular test is a compact smooth test. -/
theorem exists_rectangle_test_marginal {A B C D : ℝ}
    (Φ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤) :
    ∃ m : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤,
      ∀ r : ℝ, m r = ∫ t : ℝ, Φ (r, t) ∂volume := by
  classical
  let Kr : Set ℝ := Prod.fst '' tsupport (Φ : ℝ × ℝ → ℝ)
  let Kt : Set ℝ := Prod.snd '' tsupport (Φ : ℝ × ℝ → ℝ)
  have hKr : IsCompact Kr := Φ.hasCompactSupport.image continuous_fst
  have hKt : IsCompact Kt := Φ.hasCompactSupport.image continuous_snd
  have hzero (r t : ℝ) (ht : t ∉ Kt) : Φ (r, t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hp
    exact ht ⟨(r, t), hp, rfl⟩
  have hone : LocallyIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume :=
    locallyIntegrable_const 1
  let P : ℝ × ℝ → ℝ := fun p ↦
    ((fun _ : ℝ ↦ (1 : ℝ)) ⋆ fun t : ℝ ↦ Φ (p.1, t)) p.2
  have hPsmooth : ContDiff ℝ (⊤ : ℕ∞) P := by
    have h := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (μ := volume)
      (g := fun (r t : ℝ) ↦ Φ (r, t)) (s := univ) (k := Kt) (n := ⊤)
      (lsmul ℝ ℝ) isOpen_univ hKt (fun r t _ ht ↦ hzero r t ht) hone
      Φ.contDiff.contDiffOn
    simpa only [univ_prod_univ, contDiffOn_univ] using h
  have hPint (r : ℝ) : P (r, 0) = ∫ t : ℝ, Φ (r, t) ∂volume := by
    change ((fun _ : ℝ ↦ (1 : ℝ)) ⋆ fun t : ℝ ↦ Φ (r, t)) 0 = _
    rw [convolution_lsmul]
    simp only [one_smul]
    exact integral_sub_left_eq_self (fun t : ℝ ↦ Φ (r, t)) volume 0
  let M : ℝ → ℝ := fun r ↦ P (r, 0)
  have hMsmooth : ContDiff ℝ (⊤ : ℕ∞) M :=
    hPsmooth.comp (contDiff_id.prodMk contDiff_const)
  have hMzero (r : ℝ) (hr : r ∉ Kr) : M r = 0 := by
    change P (r, 0) = 0
    rw [hPint]
    apply integral_eq_zero_of_ae
    filter_upwards [] with t
    apply image_eq_zero_of_notMem_tsupport
    intro hp
    exact hr ⟨(r, t), hp, rfl⟩
  have hMcompact : HasCompactSupport M := HasCompactSupport.intro hKr hMzero
  have hsM : tsupport M ⊆ Kr :=
    closure_minimal (Function.support_subset_iff'.mpr hMzero) hKr.isClosed
  have hMsub : tsupport M ⊆ Ioo A B := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := hsM hr
    exact (Φ.tsupport_subset hp).1
  exact ⟨⟨M, hMsmooth, hMcompact, hMsub⟩, hPint⟩

end CriticalPoint
