module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic

/-!
# Native weak-gradient cutoff and finite-difference calculus

For a genuine local L2 scalar function `u` and L2 vector weak gradient `G` on an
open subset of a finite-dimensional real Hilbert space, multiplication by a
smooth compact cutoff produces the actual global weak-gradient pair
`χ * u`, `χ • G + u • Riesz(dχ)`. Both functions belong to the original global
Lebesgue L2 spaces and vanish outside the compact topological support of `χ`.

The principal theorem applies this localization to `χ²` and its translated
cutoff. If both the cutoff support and its translate by `h` lie in the original
open domain, subtraction and division by a nonzero real `t` give the literal
pair `χ² * ((u(·+h)-u)/t)` and
`χ² • (t⁻¹ • (G(·+h)-G)) + (2χ * ((u(·+h)-u)/t)) • Riesz(dχ)`.
The conclusion includes actual global L2 membership, separate AE compact-support
statements, and integration by parts against every native global compact smooth
scalar test in every constant direction. No regularity, approximating sequence,
or H2 estimate for `u` is assumed.

The proof zero-extends the local L2 data only to establish integrability of
compactly localized products. Products of genuine native tests transfer the
local weak equation to the global cutoff identity; outside the domain, the
tests and their derivatives vanish. Haar translation invariance transfers the
localized identities, and their difference gives the exact formula, with the
Riesz isometry identifying the scalar differential as the vector gradient.
All statements retain the original Lebesgue measure and the original data.

This is the standard cutoff finite-difference calculus needed to justify the
interior elliptic H2 energy test used in the geometric elliptic realization
behind Gu–Yau, `critical-points.pdf`, Theorem 1.2. Genuine compact H1 test density
and the sharp weak-gradient L2 translation theorem consume the resulting global
pair in separate modules.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

noncomputable section
namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def mulTest {U : TopologicalSpace.Opens E} (χ : E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (ψ : TestFunction U ℝ ⊤) : TestFunction U ℝ ⊤ :=
  ⟨fun x ↦ χ x * ψ x, hχ.mul ψ.contDiff, ψ.hasCompactSupport.mul_left,
    tsupport_mul_subset_right.trans ψ.tsupport_subset⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem mulTest_fderiv {U : TopologicalSpace.Opens E} (χ : E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (ψ : TestFunction U ℝ ⊤) (x v : E) :
    fderiv ℝ (mulTest χ hχ ψ : E → ℝ) x v =
      χ x * fderiv ℝ (ψ : E → ℝ) x v + ψ x * fderiv ℝ χ x v := by
  have h := ((hχ.differentiable (by simp) x).hasFDerivAt.mul
    (ψ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ χ y * ψ y) x v = _
  simpa only [Pi.mul_def, add_apply,
    smul_apply, smul_eq_mul] using congrArg (fun L ↦ L v) h

private theorem cutoff_memLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens E} {f : E → F} (hf : MemLp f 2 (volume.restrict U))
    (χ : E → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) : MemLp (fun x ↦ χ x • f x) 2 volume := by
  have hi : MemLp ((U : Set E).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).mpr hf
  have hm : MemLp (fun x ↦ χ x • (U : Set E).indicator f x) 2 volume :=
    (hχ.memLp_top_of_hasCompactSupport hχc volume).smul hi
  apply MemLp.ae_eq (hf_Lp := hm)
  filter_upwards [] with x
  by_cases hx : x ∈ U
  · simp only [indicator_of_mem hx]
  · have hc : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hχU h))
    simp [hx, hc]

private theorem cutoff_vector_memLp {U : TopologicalSpace.Opens E} {f : E → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (V : E → E)
    (hV : Continuous V) (hVc : HasCompactSupport V) (hVU : tsupport V ⊆ U) :
    MemLp (fun x ↦ f x • V x) 2 volume := by
  have hi : MemLp ((U : Set E).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).mpr hf
  have hm : MemLp (fun x ↦ (U : Set E).indicator f x • V x) 2 volume :=
    hi.smul (hV.memLp_top_of_hasCompactSupport hVc volume)
  apply MemLp.ae_eq (hf_Lp := hm)
  filter_upwards [] with x
  by_cases hx : x ∈ U
  · simp only [indicator_of_mem hx]
  · have hc : V x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hVU h))
    simp [hx, hc]

private theorem integrable_mul_test {f : E → ℝ} (hf : MemLp f 2 volume)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤) :
    Integrable (fun x ↦ f x * ψ x) volume := by
  have hi := ψ.integrable_smul ((hf.locallyIntegrable (by norm_num)).locallyIntegrableOn Set.univ)
  simpa only [smul_eq_mul, mul_comm] using hi

set_option maxHeartbeats 1000000 in
private theorem cutoff_local_weak_gradient
    {U : TopologicalSpace.Opens E} {u : E → ℝ} {G : E → E}
    (hu : MemLp u 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
    (hgrad : ∀ (v : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, inner ℝ (G x) v * ψ x))
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) :
    ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x : E, (χ x * u x) * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x : E, (χ x * inner ℝ (G x) v + u x * fderiv ℝ χ x v) * ψ x) := by
  intro v ψ
  let φ : TestFunction U ℝ ⊤ :=
    ⟨fun x ↦ χ x * ψ x, hχ.mul ψ.contDiff, hχc.mul_right,
      tsupport_mul_subset_left.trans hχU⟩
  have hφ (x : E) : fderiv ℝ (φ : E → ℝ) x v =
      χ x * fderiv ℝ (ψ : E → ℝ) x v + ψ x * fderiv ℝ χ x v :=
    mulTest_fderiv χ hχ ψ x v
  have h0 := hgrad v φ
  have hl : (∫ x in U, u x * fderiv ℝ (φ : E → ℝ) x v) =
      ∫ x : E, u x * fderiv ℝ (φ : E → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hφ0 : fderiv ℝ (φ : E → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ h)))
    simp [hφ0]
  have hr : (∫ x in U, inner ℝ (G x) v * φ x) =
      ∫ x : E, inner ℝ (G x) v * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), mul_zero]
  rw [hl, hr] at h0
  simp_rw [hφ, mul_add] at h0
  have hχu : MemLp (fun x ↦ χ x * u x) 2 volume := by
    simpa only [smul_eq_mul] using cutoff_memLp hu χ hχ.continuous hχc hχU
  let Dψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤ := TestFunction.lineDerivCLM ℝ v ψ
  have hdψ (x : E) : Dψ x = fderiv ℝ (ψ : E → ℝ) x v := by
    simp only [Dψ, TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)]
  have hleft : Integrable (fun x ↦ u x * (χ x * fderiv ℝ (ψ : E → ℝ) x v)) volume := by
    have h := integrable_mul_test hχu Dψ
    simpa only [hdψ, mul_left_comm, mul_assoc] using h
  have hdχ : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ χ x v) :=
    hχ.fderiv_right (by simp) |>.clm_apply contDiff_const
  have hdχc : HasCompactSupport (fun x ↦ fderiv ℝ χ x v) :=
    (hχc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L v) (by simp)
  have hdχU : tsupport (fun x ↦ fderiv ℝ χ x v) ⊆ U :=
    (tsupport_comp_subset (g := fun L : E →L[ℝ] ℝ ↦ L v) (by simp) _).trans
      ((tsupport_fderiv_subset ℝ).trans hχU)
  have hdu : MemLp (fun x ↦ u x * fderiv ℝ χ x v) 2 volume := by
    simpa only [smul_eq_mul, mul_comm] using cutoff_memLp hu _ hdχ.continuous hdχc hdχU
  have hother : Integrable (fun x ↦ u x * (ψ x * fderiv ℝ χ x v)) volume := by
    simpa only [mul_left_comm, mul_assoc, mul_comm (ψ _)] using integrable_mul_test hdu ψ
  have hGχ : MemLp (fun x ↦ χ x * inner ℝ (G x) v) 2 volume := by
    simpa only [smul_eq_mul] using cutoff_memLp (hG.inner_const (𝕜 := ℝ) v) χ hχ.continuous hχc hχU
  have hright := integrable_mul_test hGχ ψ
  have hother' := integrable_mul_test hdu ψ
  rw [integral_add hleft hother] at h0
  have heq : (∫ x : E, inner ℝ (G x) v * φ x) =
      ∫ x : E, (χ x * inner ℝ (G x) v) * ψ x := by
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by dsimp [φ]; ring
  rw [heq] at h0
  have heq' : (∫ x : E, u x * (ψ x * fderiv ℝ χ x v)) =
      ∫ x : E, (u x * fderiv ℝ χ x v) * ψ x := by
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by ring
  rw [heq'] at h0
  simp_rw [add_mul]
  rw [integral_add hright hother']
  have hleft' : (∫ x : E, (χ x * u x) * fderiv ℝ (ψ : E → ℝ) x v) =
      ∫ x : E, u x * (χ x * fderiv ℝ (ψ : E → ℝ) x v) := by
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by ring
  rw [hleft']
  linarith

/-- A genuine local L2 weak-gradient pair can be multiplied by a smooth compact
cutoff supported inside its domain. The displayed Riesz vector is the actual
global weak gradient; both functions belong to the original global L2 space and
vanish almost everywhere outside the cutoff's compact topological support. -/
theorem compact_cutoff_weak_gradient
    {U : TopologicalSpace.Opens E} {u : E → ℝ} {G : E → E}
    (hu : MemLp u 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
    (hgrad : ∀ (v : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, inner ℝ (G x) v * ψ x))
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) :
    MemLp (fun x ↦ χ x * u x) 2 volume ∧
    MemLp (fun x ↦ χ x • G x + u x •
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x)) 2 volume ∧
    (∀ᵐ x ∂volume, x ∉ tsupport χ → χ x * u x = 0) ∧
    (∀ᵐ x ∂volume, x ∉ tsupport χ → χ x • G x + u x •
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x) = 0) ∧
    ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x : E, (χ x * u x) * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x : E, inner ℝ (χ x • G x + u x •
          (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x)) v * ψ x) := by
  let V : E → E := fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x)
  have hV : Continuous V :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ.continuous_fderiv (by simp))
  have hVc : HasCompactSupport V :=
    (hχc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E).symm) (by simp)
  have hVU : tsupport V ⊆ U :=
    (tsupport_comp_subset (g := (InnerProductSpace.toDual ℝ E).symm) (by simp) _).trans
      ((tsupport_fderiv_subset ℝ).trans hχU)
  refine ⟨?_, (cutoff_memLp hG χ hχ.continuous hχc hχU).add
    (cutoff_vector_memLp hu V hV hVc hVU), ?_, ?_, ?_⟩
  · simpa only [smul_eq_mul] using cutoff_memLp hu χ hχ.continuous hχc hχU
  · exact ae_of_all _ fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  · exact ae_of_all _ fun x hx ↦ by
      have hd : fderiv ℝ χ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hx (tsupport_fderiv_subset ℝ h))
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, hd, map_zero, smul_zero, add_zero]
  · intro v ψ
    simpa only [inner_add_left, real_inner_smul_left, InnerProductSpace.toDual_symm_apply] using
      cutoff_local_weak_gradient hu hG hgrad χ hχ hχc hχU v ψ

private def shiftTest (h : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤) :
    TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤ :=
  ⟨fun x ↦ ψ (x + h), ψ.contDiff.comp (contDiff_id.add contDiff_const),
    ψ.hasCompactSupport.comp_isClosedEmbedding
      (Homeomorph.addRight h).isClosedEmbedding, by simp⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem shiftTest_fderiv (h : E)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤) (x v : E) :
    fderiv ℝ (shiftTest h ψ : E → ℝ) x v =
      fderiv ℝ (ψ : E → ℝ) (x + h) v := by
  have hd : HasFDerivAt (fun y : E ↦ y + h) (ContinuousLinearMap.id ℝ E) x := by
    simpa only [id_eq] using (hasFDerivAt_id x).add_const h
  have he := ((ψ.contDiff.differentiable (by simp) (x + h)).hasFDerivAt.comp x hd).fderiv
  change fderiv ℝ (fun y ↦ ψ (y + h)) x v = _
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using congrArg (fun L ↦ L v) he

private theorem translate_weak_gradient {w : E → ℝ} {W : E → E}
    (hgrad : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x : E, w x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x : E, inner ℝ (W x) v * ψ x)) (h : E) :
    ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x : E, w (x + h) * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x : E, inner ℝ (W (x + h)) v * ψ x) := by
  intro v ψ
  have htest := hgrad v (shiftTest (-h) ψ)
  simp only [shiftTest_fderiv] at htest
  change (∫ x : E, w x * fderiv ℝ (ψ : E → ℝ) (x + -h) v) =
    -(∫ x : E, inner ℝ (W x) v * ψ (x + -h)) at htest
  have hleft := integral_add_right_eq_self (μ := volume)
    (fun x : E ↦ w x * fderiv ℝ (ψ : E → ℝ) (x + -h) v) h
  have hright := integral_add_right_eq_self (μ := volume)
    (fun x : E ↦ inner ℝ (W x) v * ψ (x + -h)) h
  simp only [add_neg_cancel_right] at hleft hright
  exact hleft.trans (htest.trans (congrArg Neg.neg hright.symm))

private theorem shifted_cutoff_weak_gradient
    {U : TopologicalSpace.Opens E} {u : E → ℝ} {G : E → E}
    (hu : MemLp u 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
    (hgrad : ∀ (v : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, inner ℝ (G x) v * ψ x))
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (h : E)
    (hχU : (fun x ↦ x + h) '' tsupport χ ⊆ U) :
    MemLp (fun x ↦ χ x * u (x + h)) 2 volume ∧
    MemLp (fun x ↦ χ x • G (x + h) + u (x + h) •
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x)) 2 volume ∧
    ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x : E, (χ x * u (x + h)) * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x : E, inner ℝ (χ x • G (x + h) + u (x + h) •
          (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x)) v * ψ x) := by
  let η : E → ℝ := fun x ↦ χ (x - h)
  have hη : ContDiff ℝ ∞ η := hχ.comp (contDiff_id.sub contDiff_const)
  have hηc : HasCompactSupport η :=
    hχc.comp_isClosedEmbedding (Homeomorph.subRight h).isClosedEmbedding
  have hηU : tsupport η ⊆ U := by
    intro x hx
    have hs : x - h ∈ tsupport χ :=
      tsupport_comp_subset_preimage χ (continuous_id.sub continuous_const) hx
    exact hχU ⟨x - h, hs, sub_add_cancel x h⟩
  have hηd (x : E) : fderiv ℝ η (x + h) = fderiv ℝ χ x := by
    have hd : HasFDerivAt (fun y : E ↦ y - h) (ContinuousLinearMap.id ℝ E) (x + h) := by
      simpa only [id_eq] using (hasFDerivAt_id (x + h)).sub_const h
    have ho : HasFDerivAt χ (fderiv ℝ χ x) (x + h - h) := by
      simpa only [add_sub_cancel_right] using (hχ.differentiable (by simp) x).hasFDerivAt
    have hc := (ho.comp (x + h) hd).fderiv
    simpa only [η, Function.comp_def, ContinuousLinearMap.comp_id] using hc
  obtain ⟨hw, hW, _hws, _hWs, hwg⟩ :=
    compact_cutoff_weak_gradient hu hG hgrad η hη hηc hηU
  refine ⟨?_, ?_, ?_⟩
  · have hm := hw.comp_measurePreserving (measurePreserving_add_right volume h)
    simpa only [Function.comp_def, η, add_sub_cancel_right] using hm
  · have hm := hW.comp_measurePreserving (measurePreserving_add_right volume h)
    simpa only [Function.comp_def, η, hηd, add_sub_cancel_right] using hm
  · have ht := translate_weak_gradient hwg h
    simpa only [η, hηd, add_sub_cancel_right] using ht

private theorem sub_scale_weak_gradient {w₁ w₀ : E → ℝ} {W₁ W₀ : E → E}
    (hw₁ : MemLp w₁ 2 volume) (hw₀ : MemLp w₀ 2 volume)
    (hW₁ : MemLp W₁ 2 volume) (hW₀ : MemLp W₀ 2 volume)
    (hg₁ : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x : E, w₁ x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x : E, inner ℝ (W₁ x) v * ψ x))
    (hg₀ : ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x : E, w₀ x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x : E, inner ℝ (W₀ x) v * ψ x)) (a : ℝ) :
    ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x : E, (a * (w₁ x - w₀ x)) * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x : E, inner ℝ (a • (W₁ x - W₀ x)) v * ψ x) := by
  intro v ψ
  let Dψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤ := TestFunction.lineDerivCLM ℝ v ψ
  have hdψ (x : E) : Dψ x = fderiv ℝ (ψ : E → ℝ) x v := by
    simp only [Dψ, TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)]
  have hl₁ : Integrable (fun x ↦ w₁ x * fderiv ℝ (ψ : E → ℝ) x v) volume := by
    simpa only [hdψ] using integrable_mul_test hw₁ Dψ
  have hl₀ : Integrable (fun x ↦ w₀ x * fderiv ℝ (ψ : E → ℝ) x v) volume := by
    simpa only [hdψ] using integrable_mul_test hw₀ Dψ
  have hr₁ := integrable_mul_test (hW₁.inner_const (𝕜 := ℝ) v) ψ
  have hr₀ := integrable_mul_test (hW₀.inner_const (𝕜 := ℝ) v) ψ
  simp_rw [real_inner_smul_left, inner_sub_left, mul_assoc, sub_mul]
  rw [integral_const_mul, integral_sub hl₁ hl₀, integral_const_mul, integral_sub hr₁ hr₀,
    hg₁, hg₀]
  ring

/-- The exact compact cutoff finite-difference pair has global L2 membership,
compact support, and a genuine weak-gradient identity. Only the original local
L2 pair and native local tests are assumed. The two support inclusions ensure
that every value sampled by the finite difference lies in the original domain. -/
theorem compact_cutoff_difference_weak_gradient
    {U : TopologicalSpace.Opens E} {u : E → ℝ} {G : E → E}
    (hu : MemLp u 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
    (hgrad : ∀ (v : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, inner ℝ (G x) v * ψ x))
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) (h : E)
    (hχhU : (fun x ↦ x + h) '' tsupport χ ⊆ U) (t : ℝ) (ht : t ≠ 0) :
    let w : E → ℝ := fun x ↦ χ x ^ 2 * ((u (x + h) - u x) / t)
    let W : E → E := fun x ↦ χ x ^ 2 • (t⁻¹ • (G (x + h) - G x)) +
      (2 * χ x * ((u (x + h) - u x) / t)) •
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x)
    MemLp w 2 volume ∧ MemLp W 2 volume ∧
    (∀ᵐ x ∂volume, x ∉ tsupport χ → w x = 0) ∧
    (∀ᵐ x ∂volume, x ∉ tsupport χ → W x = 0) ∧
    ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x : E, w x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x : E, inner ℝ (W x) v * ψ x) := by
  dsimp only
  let φ : E → ℝ := fun x ↦ χ x ^ 2
  have hφ : ContDiff ℝ ∞ φ := hχ.pow 2
  have hφc : HasCompactSupport φ :=
    hχc.comp_left (g := fun a : ℝ ↦ a ^ 2) (by norm_num)
  have hφs : tsupport φ ⊆ tsupport χ :=
    tsupport_comp_subset (g := fun a : ℝ ↦ a ^ 2) (by norm_num) χ
  have hdφ (x : E) : fderiv ℝ φ x = (2 * χ x) • fderiv ℝ χ x := by
    have hd := ((hχ.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv
    simpa [φ, two_mul] using hd
  obtain ⟨hw₀, hW₀, _hws₀, _hWs₀, hg₀⟩ :=
    compact_cutoff_weak_gradient hu hG hgrad φ hφ hφc (hφs.trans hχU)
  obtain ⟨hw₁, hW₁, hg₁⟩ := shifted_cutoff_weak_gradient hu hG hgrad φ hφ hφc h
    ((image_mono hφs).trans hχhU)
  let w₀ : E → ℝ := fun x ↦ φ x * u x
  let w₁ : E → ℝ := fun x ↦ φ x * u (x + h)
  let W₀ : E → E := fun x ↦ φ x • G x + u x •
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x)
  let W₁ : E → E := fun x ↦ φ x • G (x + h) + u (x + h) •
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x)
  have hew : (fun x ↦ t⁻¹ * (w₁ x - w₀ x)) =
      fun x ↦ χ x ^ 2 * ((u (x + h) - u x) / t) := by
    funext x
    dsimp [w₁, w₀, φ]
    field_simp
  have heW : (fun x ↦ t⁻¹ • (W₁ x - W₀ x)) =
      fun x ↦ χ x ^ 2 • (t⁻¹ • (G (x + h) - G x)) +
        (2 * χ x * ((u (x + h) - u x) / t)) •
          (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x) := by
    funext x
    dsimp only [W₁, W₀]
    rw [hdφ, (InnerProductSpace.toDual ℝ E).symm.map_smul]
    dsimp only [φ]
    simp only [div_eq_mul_inv, smul_sub, smul_add, smul_smul]
    module
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hew]
    exact (hw₁.sub hw₀).const_mul _
  · rw [← heW]
    exact (hW₁.sub hW₀).const_smul _
  · exact ae_of_all _ fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  · exact ae_of_all _ fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  · have hwq (x : E) := congrFun hew x
    have hWq (x : E) := congrFun heW x
    have hg := sub_scale_weak_gradient (w₁ := w₁) (w₀ := w₀) (W₁ := W₁) (W₀ := W₀)
      hw₁ hw₀ hW₁ hW₀ hg₁ hg₀ t⁻¹
    simpa only [hwq, hWq] using hg

end CriticalPoint
