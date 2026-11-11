module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetry of the actual local weak Hessian

Let `u`, its actual weak gradient `G`, and the actual weak derivative `H` of `G`
belong to L2 on an open subset of a finite-dimensional real Hilbert space, with
respect to its canonical Lebesgue volume. Genuine constant-direction smooth
compact-test identities for both weak derivatives imply that `H x` is symmetric
at almost every point, simultaneously for every pair of directions. The
original functions, field and operator are unchanged; no classical regularity,
representative, Hessian symmetry or uniqueness premise is supplied.

Directional derivatives of a genuine smooth test remain genuine smooth compact
tests. Apply the original scalar weak-gradient identity in both orders. Native
symmetry of the smooth second derivative commutes the mixed test derivatives,
and the original weak-Hessian identities then equate the actual matrix-entry
test pairings. Those entries are locally integrable by their original L2
membership and bounded linear evaluation. The native smooth-test uniqueness
theorem makes each pair of entries equal almost everywhere. A finite orthonormal
basis combines their null sets, and expansion in that basis yields symmetry in
all directions on one common full-measure set, including the zero-dimensional
case. Only the H-entry local integrability is needed in the final uniqueness
step; the original u/G L2 inputs preserve the intended weak-Sobolev contract.

Role/source: standard distributional mixed-derivative commutation for the local
weak-H2 bootstrap used in the variable-coefficient elliptic regularity behind
Gu–Yau, `critical-points.pdf`, Theorems 3.6 and 1.2. This is a scalar-to-vector
weak-derivative compatibility result, separate from elliptic regularity or
constructing any smooth representative.
-/

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology

namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma weakHessian_line_coe {U : TopologicalSpace.Opens E}
    (ψ : TestFunction U ℝ ⊤) (v : E) :
    (TestFunction.lineDerivCLM (k := ⊤) ℝ v ψ : E → ℝ) = fun x ↦ fderiv ℝ (ψ : E → ℝ) x v := by
  funext x
  rw [TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma weakHessian_mixed_comm {U : TopologicalSpace.Opens E}
    (ψ : TestFunction U ℝ ⊤) (v w x : E) :
    fderiv ℝ (TestFunction.lineDerivCLM (k := ⊤) ℝ w ψ : E → ℝ) x v =
      fderiv ℝ (TestFunction.lineDerivCLM (k := ⊤) ℝ v ψ : E → ℝ) x w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (ψ : E → ℝ)) x :=
    (ψ.contDiff.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  rw [weakHessian_line_coe, weakHessian_line_coe,
    fderiv_clm_apply hd (differentiableAt_const w),
    fderiv_clm_apply hd (differentiableAt_const v)]
  simpa using
    (ψ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp) :
      IsSymmSndFDerivAt ℝ (ψ : E → ℝ) x) v w

private lemma weakHessian_pairing_comm
    {U : TopologicalSpace.Opens E} {u : E → ℝ} {G : E → E} {H : E → E →L[ℝ] E}
    (hgrad : ∀ (v : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, inner ℝ (G x) v * ψ x))
    (hHweak : ∀ (v w : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, inner ℝ (G x) w * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, inner ℝ (H x v) w * ψ x))
    (v w : E) (ψ : TestFunction U ℝ ⊤) :
    (∫ x in U, inner ℝ (H x v) w * ψ x) =
      ∫ x in U, inner ℝ (H x w) v * ψ x := by
  have hvw := hgrad w (TestFunction.lineDerivCLM (k := ⊤) ℝ v ψ)
  have hwv := hgrad v (TestFunction.lineDerivCLM (k := ⊤) ℝ w ψ)
  have hmixed : (∫ x in U, u x * fderiv ℝ
      (TestFunction.lineDerivCLM (k := ⊤) ℝ v ψ : E → ℝ) x w) =
      ∫ x in U, u x * fderiv ℝ (TestFunction.lineDerivCLM (k := ⊤) ℝ w ψ : E → ℝ) x v := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ congrArg (fun t : ℝ ↦ u x * t)
      (weakHessian_mixed_comm ψ w v x)
  rw [weakHessian_line_coe] at hvw hwv
  rw [hHweak v w ψ, neg_neg] at hvw
  rw [hHweak w v ψ, neg_neg] at hwv
  exact hvw.symm.trans (hmixed.trans hwv)

private lemma weakHessian_entry_memLp {U : TopologicalSpace.Opens E}
    {H : E → E →L[ℝ] E} (hH : MemLp H 2 (volume.restrict U)) (v w : E) :
    MemLp (fun x ↦ inner ℝ (H x v) w) 2 (volume.restrict U) := by
  have hv := hH.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ E v)
  have hw := hv.continuousLinearMap_comp (innerSL ℝ w)
  change MemLp (fun x ↦ inner ℝ w (H x v)) 2 (volume.restrict U) at hw
  simpa only [real_inner_comm w] using hw

private lemma weakHessian_ae_entry
    {U : TopologicalSpace.Opens E} {u : E → ℝ} {G : E → E} {H : E → E →L[ℝ] E}
    (hH : MemLp H 2 (volume.restrict U))
    (hgrad : ∀ (v : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, inner ℝ (G x) v * ψ x))
    (hHweak : ∀ (v w : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, inner ℝ (G x) w * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, inner ℝ (H x v) w * ψ x)) (v w : E) :
    ∀ᵐ x ∂volume.restrict U, inner ℝ (H x v) w = inner ℝ (H x w) v := by
  let f : E → ℝ := fun x ↦ inner ℝ (H x v) w
  let g : E → ℝ := fun x ↦ inner ℝ (H x w) v
  have hfm : MemLp f 2 (volume.restrict U) := weakHessian_entry_memLp hH v w
  have hgm : MemLp g 2 (volume.restrict U) := weakHessian_entry_memLp hH w v
  have hf : LocallyIntegrableOn f (U : Set E) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hfm.locallyIntegrable (by norm_num))
  have hg : LocallyIntegrableOn g (U : Set E) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hgm.locallyIntegrable (by norm_num))
  have hz := U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg)
  have hae : ∀ᵐ x ∂volume, x ∈ U → (f - g) x = 0 := by
    apply hz
    intro κ hκ hκc hκU
    let ψ : TestFunction U ℝ ⊤ := ⟨κ, hκ, hκc, hκU⟩
    have hfi : Integrable (fun x ↦ ψ x * f x) volume := by
      simpa only [smul_eq_mul] using ψ.integrable_smul hf
    have hgi : Integrable (fun x ↦ ψ x * g x) volume := by
      simpa only [smul_eq_mul] using ψ.integrable_smul hg
    have hfg := weakHessian_pairing_comm hgrad hHweak v w ψ
    have hIntF : (∫ x in U, f x * ψ x) = ∫ x, f x * ψ x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : ψ x = 0 := ψ.zero_on_compl hx
      rw [hz, mul_zero]
    have hIntG : (∫ x in U, g x * ψ x) = ∫ x, g x * ψ x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : ψ x = 0 := ψ.zero_on_compl hx
      rw [hz, mul_zero]
    change (∫ x in U, f x * ψ x) = ∫ x in U, g x * ψ x at hfg
    rw [hIntF, hIntG] at hfg
    change (∫ x, ψ x * (f x - g x)) = 0
    simp_rw [mul_sub]
    rw [integral_sub hfi hgi, sub_eq_zero]
    simpa only [mul_comm] using hfg
  filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).mpr hae] with x hx
  exact sub_eq_zero.mp hx

/-- An actual local weak Hessian is almost everywhere symmetric. -/
public theorem ae_isSymmetric_of_weak_hessian
    {U : TopologicalSpace.Opens E} {u : E → ℝ} {G : E → E} {H : E → E →L[ℝ] E}
    (_hu : MemLp u 2 (volume.restrict U)) (_hG : MemLp G 2 (volume.restrict U))
    (hH : MemLp H 2 (volume.restrict U))
    (hgrad : ∀ (v : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, inner ℝ (G x) v * ψ x))
    (hHweak : ∀ (v w : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, inner ℝ (G x) w * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, inner ℝ (H x v) w * ψ x)) :
    ∀ᵐ x ∂volume.restrict U, ∀ v w, inner ℝ (H x v) w = inner ℝ (H x w) v := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have hentries : ∀ᵐ x ∂volume.restrict U, ∀ i j, inner ℝ (H x (b i)) (b j) =
      inner ℝ (H x (b j)) (b i) := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    exact weakHessian_ae_entry hH hgrad hHweak (b i) (b j)
  filter_upwards [hentries] with x hx
  intro v w
  conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
  conv_rhs => rw [← b.sum_repr w, ← b.sum_repr v]
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hx j i]
  ring

end CriticalPoint
