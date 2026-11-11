module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering an AC representative from an actual weak interval derivative

This is the local one-dimensional weak-derivative fact needed by Gu–Yau,
Theorem 5.3's Sobolev circle slicing. The inputs are actual L1 functions and
integration by parts against genuine C∞ compactly supported interval tests.
An AC representative and its a.e. derivative are conclusions, not assumptions.
Subtract the interval primitive of the given derivative; zero weak derivative
is then constant by zero-mean test primitives and the distributional fundamental
lemma. The imported local a.e. FTC needs no integrability outside the interval.
The closed-interval derivative clause is a.e.; no pointwise endpoint derivative
or periodicity is asserted.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Filter Function Metric
open scoped Topology ContDiff

namespace CriticalPoint

private theorem exists_interval_test_integral_one {A B : ℝ} (hAB : A < B) :
    ∃ ρ : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤,
      (∫ t, ρ t) = 1 := by
  let β : ContDiffBump ((A + B) / 2) :=
    ⟨(B - A) / 8, (B - A) / 4, by linarith, by linarith⟩
  have hs : tsupport (β.normed volume) ⊆ Ioo A B := by
    rw [β.tsupport_normed_eq]
    intro t ht
    rw [mem_closedBall, Real.dist_eq] at ht
    change |t - (A + B) / 2| ≤ (B - A) / 4 at ht
    rcases abs_le.mp ht with ⟨hl, hr⟩
    constructor <;> linarith
  exact ⟨⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, hs⟩,
    β.integral_normed⟩

private theorem exists_interval_test_primitive {A B : ℝ} (hAB : A < B)
    (ψ : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤)
    (hψ : (∫ t, ψ t) = 0) :
    ∃ Φ : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤,
      ∀ t, deriv (Φ : ℝ → ℝ) t = ψ t := by
  let K : Set ℝ := insert ((A + B) / 2) (tsupport (ψ : ℝ → ℝ))
  have hK : IsCompact K := ψ.hasCompactSupport.insert _
  have hKne : K.Nonempty := insert_nonempty _ _
  have hKsub : K ⊆ Ioo A B := by
    apply insert_subset_iff.mpr
    exact ⟨⟨by linarith, by linarith⟩, ψ.tsupport_subset⟩
  obtain ⟨L, hL⟩ := hK.exists_isLeast hKne
  obtain ⟨U, hU⟩ := hK.exists_isGreatest hKne
  have hsψ : tsupport (ψ : ℝ → ℝ) ⊆ Icc L U := by
    intro t ht
    exact ⟨hL.2 (mem_insert_of_mem _ ht), hU.2 (mem_insert_of_mem _ ht)⟩
  let P : ℝ → ℝ := fun t ↦ ∫ s in L..t, ψ s
  have hd (t : ℝ) : HasDerivAt P (ψ t) t :=
    intervalIntegral.integral_hasDerivAt_right (ψ.continuous.intervalIntegrable L t)
      ψ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter ψ.continuous.continuousAt
  have hsm : ContDiff ℝ ∞ P := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
    have hderiv : deriv P = (ψ : ℝ → ℝ) := funext fun t ↦ (hd t).deriv
    rw [hderiv]
    exact ψ.contDiff
  have hz (t : ℝ) (ht : t ∉ Icc L U) : P t = 0 := by
    by_cases htl : t < L
    · have hi : (∫ s in Ioo t L, ψ s) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro s hs
        apply image_eq_zero_of_notMem_tsupport
        intro hsupp
        exact not_le_of_gt hs.2 (hsψ hsupp).1
      change (∫ s in L..t, ψ s) = 0
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le htl.le,
        integral_Ioc_eq_integral_Ioo, hi, neg_zero]
    · have hLt : L ≤ t := le_of_not_gt htl
      have hUt : U < t := lt_of_not_ge (fun h ↦ ht ⟨hLt, h⟩)
      calc
        P t = ∫ s in Icc L t, ψ s := by
          change (∫ s in L..t, ψ s) = ∫ s in Icc L t, ψ s
          rw [intervalIntegral.integral_of_le hLt, integral_Icc_eq_integral_Ioc]
        _ = ∫ s, ψ s := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro s hs
          apply image_eq_zero_of_notMem_tsupport
          intro hsupp
          exact hs ⟨(hsψ hsupp).1, (hsψ hsupp).2.trans hUt.le⟩
        _ = 0 := hψ
  have hsP : tsupport P ⊆ Icc L U :=
    closure_minimal (support_subset_iff'.mpr hz) isClosed_Icc
  have hPcomp : HasCompactSupport P := HasCompactSupport.intro isCompact_Icc hz
  have hPsub : tsupport P ⊆ Ioo A B := by
    intro t ht
    exact ⟨(hKsub hL.1).1.trans_le (hsP ht).1,
      (hsP ht).2.trans_lt (hKsub hU.1).2⟩
  exact ⟨⟨P, hsm, hPcomp, hPsub⟩, fun t ↦ (hd t).deriv⟩

private theorem integrableOn_mul_continuous_interval {A B : ℝ} {h w : ℝ → ℝ}
    (hh : IntegrableOn h (Ioo A B) volume) (hw : Continuous w) :
    IntegrableOn (fun t ↦ h t * w t) (Ioo A B) volume :=
  hh.mul_continuousOn_of_subset hw.continuousOn measurableSet_Ioo isCompact_Icc
    Ioo_subset_Icc_self

private theorem ae_eq_const_of_weak_derivative_zero {A B : ℝ} {h : ℝ → ℝ}
    (hAB : A < B) (hh : IntegrableOn h (Ioo A B) volume)
    (hweak : ∀ Φ : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤,
      (∫ t in Ioo A B, h t * deriv (Φ : ℝ → ℝ) t) = 0) :
    ∃ C : ℝ, ∀ᵐ t, t ∈ Ioo A B → h t = C := by
  obtain ⟨ρ, hρ⟩ := exists_interval_test_integral_one hAB
  let C : ℝ := ∫ t in Ioo A B, h t * ρ t
  have hprod (φ : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤) :
      IntegrableOn (fun t ↦ h t * φ t) (Ioo A B) volume :=
    integrableOn_mul_continuous_interval hh φ.continuous
  have hpair (φ : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤) :
      (∫ t in Ioo A B, h t * φ t) = (∫ t, φ t) * C := by
    let m : ℝ := ∫ t, φ t
    let ψ := φ - m • ρ
    have hφint : Integrable (φ : ℝ → ℝ) volume :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have hρint : Integrable (ρ : ℝ → ℝ) volume :=
      ρ.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport
    have hψ : (∫ t, ψ t) = 0 := by
      change (∫ t, φ t - m * ρ t) = 0
      rw [integral_sub hφint (hρint.const_mul m), integral_const_mul, hρ, mul_one]
      exact sub_self m
    obtain ⟨Φ, hΦ⟩ := exists_interval_test_primitive hAB ψ hψ
    have hderiv : deriv (Φ : ℝ → ℝ) = fun t ↦ φ t - m * ρ t := funext hΦ
    have hi := hweak Φ
    rw [hderiv] at hi
    have heval (t : ℝ) : h t * (φ t - m * ρ t) = h t * φ t - m * (h t * ρ t) := by ring
    simp_rw [heval] at hi
    rw [integral_sub (hprod φ) ((hprod ρ).const_mul m), integral_const_mul] at hi
    exact sub_eq_zero.mp hi
  refine ⟨C, ?_⟩
  have hz : ∀ᵐ t, t ∈ Ioo A B → (h t - C) = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hh.locallyIntegrableOn.sub (locallyIntegrableOn_const C))
    intro ζ hζ hcomp hsub
    let φ : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤ :=
      ⟨ζ, hζ, hcomp, hsub⟩
    have hint : Integrable ζ volume :=
      hζ.continuous.integrable_of_hasCompactSupport hcomp
    have hζzero (t : ℝ) (ht : t ∉ Ioo A B) : ζ t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hts ↦ ht (hsub hts))
    have hset : (∫ t in Ioo A B, ζ t) = ∫ t, ζ t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hζzero
    calc
      (∫ t, ζ t • (h t - C)) = ∫ t in Ioo A B, ζ t * (h t - C) := by
        simp only [smul_eq_mul]
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        rw [hζzero t ht, zero_mul]
      _ = (∫ t in Ioo A B, h t * ζ t) - C * (∫ t in Ioo A B, ζ t) := by
        have heval (t : ℝ) : ζ t * (h t - C) = h t * ζ t - C * ζ t := by ring
        simp_rw [heval]
        rw [integral_sub (integrableOn_mul_continuous_interval hh hζ.continuous)
          (hint.integrableOn.const_mul C), integral_const_mul]
      _ = 0 := by
        rw [hset]
        have hp := hpair φ
        change (∫ t in Ioo A B, h t * ζ t) = (∫ t, ζ t) * C at hp
        rw [hp]
        ring
  filter_upwards [hz] with t ht hmem
  exact sub_eq_zero.mp (ht hmem)

/-- An actual L1 weak interval derivative supplies an AC representative and the
prescribed derivative a.e. on the closed interval. Endpoints are null; no
pointwise endpoint derivatives or periodicity are asserted. -/
theorem exists_ac_representative_of_weak_derivative_interval
    {A B : ℝ} {f g : ℝ → ℝ} (hAB : A < B)
    (hf : IntegrableOn f (Ioo A B) volume) (hg : IntegrableOn g (Ioo A B) volume)
    (hweak : ∀ φ : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤,
      (∫ t in Ioo A B, f t * deriv (φ : ℝ → ℝ) t) =
        -(∫ t in Ioo A B, g t * φ t)) :
    ∃ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F A B ∧
      F =ᵐ[volume.restrict (Ioo A B)] f ∧
      (∀ᵐ t, t ∈ uIcc A B → HasDerivAt F (g t) t) := by
  have hgi : IntervalIntegrable g volume A B :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hAB.le).mpr hg
  let P : ℝ → ℝ := fun t ↦ ∫ s in A..t, g s
  have hPac : AbsolutelyContinuousOnInterval P A B :=
    hgi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hPd : ∀ᵐ t, t ∈ uIcc A B → HasDerivAt P (g t) t := by
    filter_upwards [hgi.ae_hasDerivAt_integral] with t ht hmem
    exact ht hmem A (by simp)
  have hPcont : ContinuousOn P (Icc A B) := by
    simpa only [uIcc_of_le hAB.le] using hPac.continuousOn
  have hPint : IntegrableOn P (Ioo A B) volume :=
    (hPcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hHweak : ∀ φ : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤,
      (∫ t in Ioo A B, (f t - P t) * deriv (φ : ℝ → ℝ) t) = 0 := by
    intro φ
    have hφsmooth : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
    have hφac : AbsolutelyContinuousOnInterval (φ : ℝ → ℝ) A B :=
      hφsmooth.contDiffOn.absolutelyContinuousOnInterval
    have hφA : φ A = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht ↦ (lt_irrefl A) (φ.tsupport_subset ht).1)
    have hφB : φ B = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht ↦ (lt_irrefl B) (φ.tsupport_subset ht).2)
    have hip := hPac.integral_mul_deriv_eq_deriv_mul hφac
    simp only [hφA, hφB, mul_zero, sub_self, zero_sub] at hip
    have hreplace : (∫ t in A..B, deriv P t * φ t) = ∫ t in A..B, g t * φ t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hPd] with t ht hmem
      rw [(ht (uIoc_subset_uIcc hmem)).deriv]
    rw [hreplace] at hip
    simp only [intervalIntegral.integral_of_le hAB.le, integral_Ioc_eq_integral_Ioo] at hip
    have hφderiv : Continuous (deriv (φ : ℝ → ℝ)) := φ.contDiff.continuous_deriv (by simp)
    simp_rw [sub_mul]
    rw [integral_sub (integrableOn_mul_continuous_interval hf hφderiv)
      (integrableOn_mul_continuous_interval hPint hφderiv), hweak φ, hip, sub_self]
  obtain ⟨C, hC⟩ := ae_eq_const_of_weak_derivative_zero hAB (hf.sub hPint) hHweak
  have hCac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ C) A B :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ C)).contDiffOn.absolutelyContinuousOnInterval
  refine ⟨fun t ↦ P t + C, hPac.fun_add hCac, ?_, ?_⟩
  · change ∀ᵐ t ∂volume.restrict (Ioo A B), P t + C = f t
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hC] with t ht hmem
    have heq := ht hmem
    change f t - P t = C at heq
    linarith
  · filter_upwards [hPd] with t ht hmem
    exact (ht hmem).add_const C

end CriticalPoint
