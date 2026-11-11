module

public import CriticalPoint.Analysis.WeakProjectionCutoff
public import CriticalPoint.Geometry.Surface
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Weak product rule for a scalar times a bounded tensor

On a finite-volume open subset of the native model `Plane`, let `v` belong to
L3 with its genuine weak gradient `G` in L3/2. Let `C` be an a.e. strongly
measurable, uniformly a.e. bounded field in a finite-dimensional real normed
space, with its genuine operator-valued weak derivative `H` in L3/2. Then
`v • C` belongs to L3 and has the L1 weak derivative
`D[a] = (inner G a) • C + v • H[a]`. The theorem proves integrability of both
operator-valued summands and of the actual compact-test pairings. It uses the
original fields, their given norms, real Fréchet derivatives and native planar
Lebesgue measure; it assumes no smooth approximants or product derivative.

For each continuous linear scalar functional of `C`, use Riesz duality only
on the domain to recover its weak gradient. The genuine volume-preserving
linear isometry between `Plane` and `ℂ` transports compact tests and the
existing `weak_chain_product_of_bounded` back to the native plane. Apply that
rule to smooth truncations `χₙ(t) = (n+1) * base(t/(n+1))`, where `base(t)`
is `t` times a compact bump equal to one near zero. Their values are bounded
by `|t|`, their derivatives have one uniform bound, and they eventually agree
with the identity and its derivative at each fixed `t`. Hölder gives
`|v| * ‖H‖` in L1 from L3 and L3/2. This and the boundedness of `C` provide
integrable majorants for both weak-test integrals, so dominated convergence
removes the truncations. The scalar identities are exactly the functional
tests for the displayed operator-valued derivative.

Source: Gu–Yau, `critical-points.pdf`, Propositions 4.4–4.5, pp. 14–15,
especially the distributional product identity for `v∞(I-Q∞)` on p. 15.
This supplies the local analytic product rule for the original projection
balances. The geometric localization, Levi-Civita correction and original
Riemannian volume remain with their geometric assembly; the all-exponent
regularity assertion of Proposition 4.4 is a separate theorem.
-/

@[expose] public section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CriticalPoint.WeakScalarTensorProduct

private def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
private def base (t : ℝ) : ℝ := t * bump t
private def radius (n : ℕ) : ℝ := (n : ℝ) + 1
private def cutoff (n : ℕ) (t : ℝ) : ℝ := radius n * base (t / radius n)

private lemma radius_pos (n : ℕ) : 0 < radius n := by dsimp [radius]; positivity

private lemma base_smooth : ContDiff ℝ ∞ base := contDiff_id.mul bump.contDiff
private lemma base_compact : HasCompactSupport base := bump.hasCompactSupport.mul_left

private lemma cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
  contDiff_const.mul (base_smooth.comp (contDiff_id.div_const _))

private lemma cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n) := by
  have h : HasCompactSupport (fun t : ℝ ↦ base (t / radius n)) := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using
      base_compact.comp_smul (inv_ne_zero (radius_pos n).ne')
  exact h.mul_left

private lemma cutoff_deriv (n : ℕ) (t : ℝ) :
    deriv (cutoff n) t = deriv base (t / radius n) := by
  have hd := ((base_smooth.differentiable (by simp) _).hasDerivAt.comp t
    ((hasDerivAt_id t).div_const (radius n))).const_mul (radius n)
  change HasDerivAt (cutoff n)
    (radius n * (deriv base (t / radius n) * (1 / radius n))) t at hd
  rw [hd.deriv]
  field_simp [(radius_pos n).ne']

private lemma cutoff_value_bound (n : ℕ) (t : ℝ) : ‖cutoff n t‖ ≤ ‖t‖ := by
  have heq : cutoff n t = t * bump (t / radius n) := by
    dsimp [cutoff, base]
    field_simp [(radius_pos n).ne']
  rw [heq, norm_mul]
  have h : ‖bump (t / radius n)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
    exact bump.le_one
  simpa using mul_le_mul_of_nonneg_left h (norm_nonneg t)

private lemma cutoff_eq_eventually (t : ℝ) :
    ∀ᶠ n in atTop, cutoff n t = t ∧ deriv (cutoff n) t = 1 := by
  have hzero : Tendsto (fun n ↦ t / radius n) atTop (𝓝 0) := by
    simpa only [radius, div_eq_mul_inv, one_mul, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
  have hid : base =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [bump.eventuallyEq_one] with s hs
    simp only [base, Pi.one_apply] at *
    simp [hs]
  have hd : deriv base =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ 1) := by
    simpa using hid.deriv
  filter_upwards [hzero.eventually hid, hzero.eventually hd] with n hn hdn
  refine ⟨?_, by rw [cutoff_deriv, hdn]⟩
  simp only [cutoff, hn, id_eq]
  field_simp [(radius_pos n).ne']

private theorem plane_chain_product
    {Ω : TopologicalSpace.Opens Plane} {w a : Plane → ℝ} {G H : Plane → Plane}
    (hw : IntegrableOn w (Ω : Set Plane) volume)
    (hG : IntegrableOn G (Ω : Set Plane) volume)
    (ha : IntegrableOn a (Ω : Set Plane) volume)
    (hH : IntegrableOn H (Ω : Set Plane) volume)
    (hgradw : ∀ (ξ : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set Plane), w x * fderiv ℝ (ψ : Plane → ℝ) x ξ) =
        -(∫ x in (Ω : Set Plane), inner ℝ (G x) ξ * ψ x))
    (hgrada : ∀ (ξ : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set Plane), a x * fderiv ℝ (ψ : Plane → ℝ) x ξ) =
        -(∫ x in (Ω : Set Plane), inner ℝ (H x) ξ * ψ x))
    {B : ℝ} (hB : 0 ≤ B) (hab : ∀ᵐ x ∂volume.restrict (Ω : Set Plane), ‖a x‖ ≤ B)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {P Q : ℝ} (hQ : 0 ≤ Q)
    (hχb : ∀ t, ‖χ t‖ ≤ P) (hχdb : ∀ t, ‖deriv χ t‖ ≤ Q)
    (ξ : Plane) (ψ : TestFunction Ω ℝ ⊤) :
    (∫ x in (Ω : Set Plane), χ (w x) * a x * fderiv ℝ (ψ : Plane → ℝ) x ξ) =
      -(∫ x in (Ω : Set Plane),
        inner ℝ ((deriv χ (w x) * a x) • G x + χ (w x) • H x) ξ * ψ x) := by
  let J : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let U : TopologicalSpace.Opens ℂ :=
    ⟨J.symm ⁻¹' (Ω : Set Plane), Ω.isOpen.preimage J.symm.continuous⟩
  have hJ : MeasurePreserving J.symm (volume.restrict (U : Set ℂ))
      (volume.restrict (Ω : Set Plane)) :=
    J.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  have htransport {f : Plane → ℝ} {K : Plane → Plane}
      (hweak : ∀ (v : Plane) (φ : TestFunction Ω ℝ ⊤),
        (∫ x in (Ω : Set Plane), f x * fderiv ℝ (φ : Plane → ℝ) x v) =
          -(∫ x in (Ω : Set Plane), inner ℝ (K x) v * φ x)) :
      ∀ (v : ℂ) (φ : TestFunction U ℝ ⊤),
        (∫ x in (U : Set ℂ), f (J.symm x) * fderiv ℝ (φ : ℂ → ℝ) x v) =
          -(∫ x in (U : Set ℂ), inner ℝ (J (K (J.symm x))) v * φ x) := by
    intro v φ
    let η : TestFunction Ω ℝ ⊤ :=
      ⟨(φ : ℂ → ℝ) ∘ J, φ.contDiff.comp J.contDiff,
        φ.hasCompactSupport.comp_homeomorph J.toHomeomorph, by
          intro x hx
          have hxU := φ.tsupport_subset
            (tsupport_comp_subset_preimage (φ : ℂ → ℝ) J.continuous hx)
          change J.symm (J x) ∈ (Ω : Set Plane) at hxU
          simpa using hxU⟩
    have hD (x : Plane) : fderiv ℝ (η : Plane → ℝ) x (J.symm v) =
        fderiv ℝ (φ : ℂ → ℝ) (J x) v := by
      have h := ((φ.contDiff.differentiable (by simp) (J x)).hasFDerivAt.comp x
        J.hasFDerivAt).fderiv
      change fderiv ℝ ((φ : ℂ → ℝ) ∘ J) x (J.symm v) = _
      rw [h]
      simp
    have hinner (x : Plane) : inner ℝ (K x) (J.symm v) = inner ℝ (J (K x)) v := by
      rw [← J.inner_map_map]
      simp
    have h := hweak (J.symm v) η
    simp_rw [hD, hinner] at h
    change (∫ x in (Ω : Set Plane), f x * fderiv ℝ (φ : ℂ → ℝ) (J x) v) =
      -(∫ x in (Ω : Set Plane), inner ℝ (J (K x)) v * φ (J x)) at h
    rw [← hJ.integral_comp J.symm.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ f x * fderiv ℝ (φ : ℂ → ℝ) (J x) v),
      ← hJ.integral_comp J.symm.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ inner ℝ (J (K x)) v * φ (J x))] at h
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h
  let η : TestFunction U ℝ ⊤ :=
    ⟨(ψ : Plane → ℝ) ∘ J.symm, ψ.contDiff.comp J.symm.contDiff,
      ψ.hasCompactSupport.comp_homeomorph J.symm.toHomeomorph, by
        intro x hx
        exact ψ.tsupport_subset
          (tsupport_comp_subset_preimage (ψ : Plane → ℝ) J.symm.continuous hx)⟩
  have hD (x : ℂ) : fderiv ℝ (η : ℂ → ℝ) x (J ξ) =
      fderiv ℝ (ψ : Plane → ℝ) (J.symm x) ξ := by
    have h := ((ψ.contDiff.differentiable (by simp) (J.symm x)).hasFDerivAt.comp x
      J.symm.hasFDerivAt).fderiv
    change fderiv ℝ ((ψ : Plane → ℝ) ∘ J.symm) x (J ξ) = _
    rw [h]
    simp
  have h := weak_chain_product_of_bounded
    ((hJ.integrable_comp hw.aestronglyMeasurable).2 hw)
    (J.toContinuousLinearMap.integrable_comp ((hJ.integrable_comp hG.aestronglyMeasurable).2 hG))
    ((hJ.integrable_comp ha.aestronglyMeasurable).2 ha)
    (J.toContinuousLinearMap.integrable_comp ((hJ.integrable_comp hH.aestronglyMeasurable).2 hH))
    (htransport hgradw) (htransport hgrada) hB
    (hJ.quasiMeasurePreserving.ae hab) χ hχ hQ hχb hχdb (J ξ) η
  simp_rw [hD] at h
  have hi (x : ℂ) :
      inner ℝ ((deriv χ (w (J.symm x)) * a (J.symm x)) • J (G (J.symm x)) +
        χ (w (J.symm x)) • J (H (J.symm x))) (J ξ) =
      inner ℝ ((deriv χ (w (J.symm x)) * a (J.symm x)) • G (J.symm x) +
        χ (w (J.symm x)) • H (J.symm x)) ξ := by
    rw [← map_smul, ← map_smul, ← map_add, J.inner_map_map]
  change (∫ x in (U : Set ℂ),
    χ (w (J.symm x)) * a (J.symm x) * fderiv ℝ (ψ : Plane → ℝ) (J.symm x) ξ) =
      -(∫ x in (U : Set ℂ), inner ℝ
        ((deriv χ (w (J.symm x)) * a (J.symm x)) • J (G (J.symm x)) +
          χ (w (J.symm x)) • J (H (J.symm x))) (J ξ) * ψ (J.symm x)) at h
  simp_rw [hi] at h
  rw [hJ.integral_comp J.symm.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ χ (w x) * a x * fderiv ℝ (ψ : Plane → ℝ) x ξ),
    hJ.integral_comp J.symm.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ inner ℝ ((deriv χ (w x) * a x) • G x + χ (w x) • H x) ξ * ψ x)] at h
  exact h

private theorem derivative_test_memLp_top {Ω : TopologicalSpace.Opens Plane}
    (ξ : Plane) (ψ : TestFunction Ω ℝ ⊤) :
    MemLp (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x ξ) ⊤
      (volume.restrict (Ω : Set Plane)) := by
  let dψ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ ξ ψ
  have heq : (dψ : Plane → ℝ) = fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x ξ := by
    funext x
    simp only [dψ, TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)]
  rw [← heq]
  exact dψ.memLp_top

private theorem scalar_product
    {Ω : TopologicalSpace.Opens Plane} {w a : Plane → ℝ} {G H : Plane → Plane}
    (hw : IntegrableOn w (Ω : Set Plane) volume)
    (hG : IntegrableOn G (Ω : Set Plane) volume)
    (ha : IntegrableOn a (Ω : Set Plane) volume)
    (hH : IntegrableOn H (Ω : Set Plane) volume)
    (hwH : IntegrableOn (fun x ↦ ‖w x‖ * ‖H x‖) (Ω : Set Plane) volume)
    (hgradw : ∀ (ξ : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set Plane), w x * fderiv ℝ (ψ : Plane → ℝ) x ξ) =
        -(∫ x in (Ω : Set Plane), inner ℝ (G x) ξ * ψ x))
    (hgrada : ∀ (ξ : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set Plane), a x * fderiv ℝ (ψ : Plane → ℝ) x ξ) =
        -(∫ x in (Ω : Set Plane), inner ℝ (H x) ξ * ψ x))
    {B : ℝ} (hB : 0 ≤ B) (hab : ∀ᵐ x ∂volume.restrict (Ω : Set Plane), ‖a x‖ ≤ B)
    (ξ : Plane) (ψ : TestFunction Ω ℝ ⊤) :
    (∫ x in (Ω : Set Plane), w x * a x * fderiv ℝ (ψ : Plane → ℝ) x ξ) =
      -(∫ x in (Ω : Set Plane), inner ℝ (a x • G x + w x • H x) ξ * ψ x) := by
  let μ := (volume : Measure Plane).restrict (Ω : Set Plane)
  obtain ⟨Q, hQ⟩ := (base_smooth.continuous_deriv (by simp)).bounded_above_of_compact_support
    base_compact.deriv
  have hQ0 : 0 ≤ Q := (norm_nonneg (deriv base 0)).trans (hQ 0)
  have hdb (n : ℕ) (t : ℝ) : ‖deriv (cutoff n) t‖ ≤ Q := by
    rw [cutoff_deriv]
    exact hQ _
  let D : Plane → Plane := fun x ↦ a x • G x + w x • H x
  let Dn : ℕ → Plane → Plane := fun n x ↦
    (deriv (cutoff n) (w x) * a x) • G x + cutoff n (w x) • H x
  have hweak (n : ℕ) :
      (∫ x, cutoff n (w x) * a x * fderiv ℝ (ψ : Plane → ℝ) x ξ ∂μ) =
        -(∫ x, inner ℝ (Dn n x) ξ * ψ x ∂μ) := by
    obtain ⟨P, hP⟩ := (cutoff_smooth n).continuous.bounded_above_of_compact_support
      (cutoff_compact n)
    exact plane_chain_product hw hG ha hH hgradw hgrada hB hab
      (cutoff n) (cutoff_smooth n) hQ0 hP (hdb n) ξ ψ
  have hdψ := derivative_test_memLp_top ξ ψ
  have hleft : Tendsto
      (fun n ↦ ∫ x, cutoff n (w x) * a x * fderiv ℝ (ψ : Plane → ℝ) x ξ ∂μ) atTop
      (𝓝 (∫ x, w x * a x * fderiv ℝ (ψ : Plane → ℝ) x ξ ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x ↦ (‖w x‖ * B) * ‖fderiv ℝ (ψ : Plane → ℝ) x ξ‖)
    · intro n
      exact (((cutoff_smooth n).continuous.comp_aestronglyMeasurable
        hw.aestronglyMeasurable).mul ha.aestronglyMeasurable).mul hdψ.aestronglyMeasurable
    · exact (hw.norm.mul_const B).mul_of_top_left hdψ.norm
    · intro n
      filter_upwards [hab] with x hx
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (cutoff_value_bound n _) hx (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)
    · filter_upwards [] with x
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [cutoff_eq_eventually (w x)] with n hn
      rw [hn.1]
  let M : Plane → ℝ := fun x ↦ (Q * B) * ‖G x‖ + ‖w x‖ * ‖H x‖
  have hM : Integrable M μ := (hG.norm.const_mul (Q * B)).add hwH
  have hDm (n : ℕ) : AEStronglyMeasurable (Dn n) μ :=
    ((((cutoff_smooth n).continuous_deriv (by simp)).comp_aestronglyMeasurable
      hw.aestronglyMeasurable).mul ha.aestronglyMeasurable).smul hG.aestronglyMeasurable |>.add
        (((cutoff_smooth n).continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable).smul
          hH.aestronglyMeasurable)
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖Dn n x‖ ≤ M x := by
    filter_upwards [hab] with x hx
    apply (norm_add_le _ _).trans
    simp only [norm_smul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul (hdb n _) hx (norm_nonneg _) hQ0) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (cutoff_value_bound n _) (norm_nonneg _))
  have hright : Tendsto (fun n ↦ ∫ x, inner ℝ (Dn n x) ξ * ψ x ∂μ) atTop
      (𝓝 (∫ x, inner ℝ (D x) ξ * ψ x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ (M x * ‖ξ‖) * ‖ψ x‖)
    · intro n
      exact ((hDm n).inner aestronglyMeasurable_const).mul ψ.continuous.aestronglyMeasurable
    · exact (hM.mul_const ‖ξ‖).mul_of_top_left ψ.memLp_top.norm
    · intro n
      filter_upwards [hbound n] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm (𝕜 := ℝ) (Dn n x) ξ).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) (norm_nonneg _)
    · filter_upwards [] with x
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [cutoff_eq_eventually (w x)] with n hn
      dsimp only [Dn, D]
      rw [hn.1, hn.2, one_mul]
  have hright' : Tendsto
      (fun n ↦ ∫ x, cutoff n (w x) * a x * fderiv ℝ (ψ : Plane → ℝ) x ξ ∂μ) atTop
      (𝓝 (-(∫ x, inner ℝ (D x) ξ * ψ x ∂μ))) := by
    simpa only [hweak] using hright.neg
  exact tendsto_nhds_unique hleft hright'

end CriticalPoint.WeakScalarTensorProduct

open CriticalPoint.WeakScalarTensorProduct
namespace CriticalPoint

private lemma product_one_le_threeHalves : (1 : ℝ≥0∞) ≤ 3 / 2 := by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num

private instance product_holder_three_threeHalves :
    ENNReal.HolderConjugate (3 : ℝ≥0∞) (3 / 2) := by
  rw [ENNReal.holderConjugate_iff,
    ENNReal.inv_div (by norm_num) (by norm_num), ← one_div, ← ENNReal.add_div]
  norm_num [ENNReal.div_self]

/-- The actual weak derivative of an L3 scalar times a bounded finite-dimensional
tensor with L3/2 weak derivative, including all product and test integrability. -/
theorem weak_derivative_scalar_mul_bounded_tensor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : TopologicalSpace.Opens Plane}
    [IsFiniteMeasure ((volume : Measure Plane).restrict (Ω : Set Plane))]
    {v : Plane → ℝ} {G : Plane → Plane} {C : Plane → E}
    {H : Plane → Plane →L[ℝ] E}
    (hv : MemLp v 3 (volume.restrict (Ω : Set Plane)))
    (hG : MemLp G (3 / 2) (volume.restrict (Ω : Set Plane)))
    (hC : AEStronglyMeasurable C (volume.restrict (Ω : Set Plane)))
    (hH : MemLp H (3 / 2) (volume.restrict (Ω : Set Plane)))
    {B : ℝ} (hB : 0 ≤ B)
    (hCb : ∀ᵐ x ∂volume.restrict (Ω : Set Plane), ‖C x‖ ≤ B)
    (hgradv : ∀ (ξ : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set Plane), v x * fderiv ℝ (ψ : Plane → ℝ) x ξ) =
        -(∫ x in (Ω : Set Plane), inner ℝ (G x) ξ * ψ x))
    (hgradC : ∀ (ell : E →L[ℝ] ℝ) (ξ : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set Plane), ell (C x) * fderiv ℝ (ψ : Plane → ℝ) x ξ) =
        -(∫ x in (Ω : Set Plane), ell (H x ξ) * ψ x)) :
    let D : Plane → Plane →L[ℝ] E := fun x ↦
      ((InnerProductSpace.toDual ℝ Plane) (G x)).smulRight (C x) + v x • H x
    MemLp (fun x ↦ v x • C x) 3 (volume.restrict (Ω : Set Plane)) ∧
      IntegrableOn (fun x ↦ ((InnerProductSpace.toDual ℝ Plane) (G x)).smulRight (C x))
        (Ω : Set Plane) volume ∧
      IntegrableOn (fun x ↦ v x • H x) (Ω : Set Plane) volume ∧
      IntegrableOn D (Ω : Set Plane) volume ∧
      ∀ (ell : E →L[ℝ] ℝ) (ξ : Plane) (ψ : TestFunction Ω ℝ ⊤),
        IntegrableOn (fun x ↦ ell (v x • C x) * fderiv ℝ (ψ : Plane → ℝ) x ξ)
          (Ω : Set Plane) volume ∧
        IntegrableOn (fun x ↦ ell (D x ξ) * ψ x) (Ω : Set Plane) volume ∧
        (∫ x in (Ω : Set Plane), ell (v x • C x) * fderiv ℝ (ψ : Plane → ℝ) x ξ) =
          -(∫ x in (Ω : Set Plane), ell (D x ξ) * ψ x) := by
  let μ := (volume : Measure Plane).restrict (Ω : Set Plane)
  let D : Plane → Plane →L[ℝ] E := fun x ↦
    ((InnerProductSpace.toDual ℝ Plane) (G x)).smulRight (C x) + v x • H x
  have hv1 : Integrable v μ := hv.integrable (by norm_num)
  have hG1 : Integrable G μ := hG.integrable product_one_le_threeHalves
  have hCtop : MemLp C ⊤ μ := memLp_top_of_bound hC B hCb
  have hC1 : Integrable C μ := hCtop.integrable (by simp)
  have hVC : MemLp (fun x ↦ v x • C x) 3 μ := hv.smul hCtop
  have hfirst : Integrable
      (fun x ↦ ((InnerProductSpace.toDual ℝ Plane) (G x)).smulRight (C x)) μ :=
    (ContinuousLinearMap.smulRightL ℝ Plane E).integrable_of_bilin_of_bdd_right B
      ((InnerProductSpace.toDual ℝ Plane).toContinuousLinearMap.integrable_comp hG1) hC hCb
  have hsecond : Integrable (fun x ↦ v x • H x) μ :=
    memLp_one_iff_integrable.mp (hv.smul hH)
  have hD : Integrable D μ := hfirst.add hsecond
  refine ⟨hVC, hfirst, hsecond, hD, ?_⟩
  intro ell ξ ψ
  have hleft : Integrable
      (fun x ↦ ell (v x • C x) * fderiv ℝ (ψ : Plane → ℝ) x ξ) μ :=
    (ell.integrable_comp (hVC.integrable (by norm_num))).mul_of_top_left
      (derivative_test_memLp_top ξ ψ)
  have hright : Integrable (fun x ↦ ell (D x ξ) * ψ x) μ :=
    ((ell.comp (ContinuousLinearMap.apply ℝ E ξ)).integrable_comp hD).mul_of_top_left
      ψ.memLp_top
  refine ⟨hleft, hright, ?_⟩
  let T : (Plane →L[ℝ] E) →L[ℝ] Plane :=
    (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.compL ℝ Plane E ℝ ell)
  let K : Plane → Plane := fun x ↦ T (H x)
  have hK : MemLp K (3 / 2) μ := T.comp_memLp' hH
  have hKinner (x a : Plane) : inner ℝ (K x) a = ell (H x a) := by
    change inner ℝ ((InnerProductSpace.toDual ℝ Plane).symm (ell.comp (H x))) a = _
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hscalar : ∀ (a : Plane) (φ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set Plane), ell (C x) * fderiv ℝ (φ : Plane → ℝ) x a) =
        -(∫ x in (Ω : Set Plane), inner ℝ (K x) a * φ x) := by
    intro a φ
    simpa only [hKinner] using hgradC ell a φ
  have hbound : ∀ᵐ x ∂μ, ‖ell (C x)‖ ≤ ‖ell‖ * B := by
    filter_upwards [hCb] with x hx
    exact (ell.le_opNorm (C x)).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hnormprod : Integrable (fun x ↦ ‖v x‖ * ‖K x‖) μ :=
    memLp_one_iff_integrable.mp (hv.norm.mul hK.norm)
  have hprod := scalar_product hv1 hG1 (ell.integrable_comp hC1)
    (hK.integrable product_one_le_threeHalves) hnormprod hgradv hscalar
    (mul_nonneg (norm_nonneg _) hB) hbound ξ ψ
  have hformula (x : Plane) :
      inner ℝ (ell (C x) • G x + v x • K x) ξ = ell (D x ξ) := by
    simp only [D, inner_add_left, real_inner_smul_left, hKinner,
      add_apply, smulRight_apply, InnerProductSpace.toDual_apply_apply, smul_apply,
      map_add, map_smul, smul_eq_mul]
    ring
  simpa only [hformula, map_smul, smul_eq_mul] using hprod

end CriticalPoint
