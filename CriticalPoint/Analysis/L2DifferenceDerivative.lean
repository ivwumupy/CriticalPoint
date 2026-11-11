module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# L2 weak derivatives from genuine local difference quotients

An actual global L1 and L2 scalar function on a finite-dimensional real inner
product space whose genuine directional difference quotients have a uniform L2
bound on an open set has an L2 weak derivative there, with the same norm bound.
The derivative identity uses native compact scalar tests and the actual volume
restricted to that open set. No differentiability, smooth approximation, quotient
convergence, or weak-limit premise is assumed for the original function.

Haar invariance moves the original difference quotient onto a smooth test. The
test's true directional derivative, its globally bounded compact derivative, and
dominated convergence give the limit of the genuine integral pairing. The actual
quotient L2 bound and Cauchy–Schwarz therefore bound the derivative test functional.
The native test-to-L2 linear map permits descent through its kernel; Hahn–Banach
and Hilbert Riesz representation then produce the actual weak derivative.

This is the standard difference-quotient criterion for Sobolev regularity, used
in the interior elliptic H2 gain behind the geometric elliptic regularity needed
for Gu–Yau, `critical-points.pdf`, Theorem 1.2. The global L1 hypothesis is supplied
there by compact localization of the original L2 weak gradient.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section
namespace CriticalPoint

private theorem exists_inner_representative
    {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : V →ₗ[ℝ] H) (F : V →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v, ‖F v‖ ≤ C * ‖T v‖) :
    ∃ w : H, ‖w‖ ≤ C ∧ ∀ v, inner ℝ w (T v) = F v := by
  have hsurj : Function.Surjective T.rangeRestrict := by
    rintro ⟨x, v, hv⟩
    exact ⟨v, Subtype.ext hv⟩
  have hker : T.rangeRestrict.ker ≤ F.ker := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have hz : T v = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
    simpa only [hz, norm_zero, mul_zero] using hbound v
  let R : T.range →ₗ[ℝ] ℝ := T.rangeRestrict.liftOfSurjective hsurj ⟨F, hker⟩
  have hR (v : V) : R (T.rangeRestrict v) = F v :=
    LinearMap.equivOfSurjective_apply hsurj hker
  have hRbound (x : T.range) : ‖R x‖ ≤ C * ‖x‖ := by
    obtain ⟨v, rfl⟩ := hsurj x
    rw [hR]
    exact hbound v
  let L : StrongDual ℝ T.range := R.mkContinuous C hRbound
  obtain ⟨L', hext, hnorm⟩ := exists_extension_norm_eq T.range L
  refine ⟨(InnerProductSpace.toDual ℝ H).symm L', ?_, ?_⟩
  · rw [(InnerProductSpace.toDual ℝ H).symm.norm_map, hnorm]
    exact R.mkContinuous_norm_le hC hRbound
  · intro v
    rw [InnerProductSpace.toDual_symm_apply]
    exact (hext (T.rangeRestrict v)).trans (hR v)

private def compactTestToLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (Ω : TopologicalSpace.Opens E) : TestFunction Ω ℝ ⊤ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun ψ := (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).toLp ψ
  map_add' ψ φ := MemLp.toLp_add
    (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport)
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
  map_smul' c ψ := MemLp.toLp_const_smul c
    (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport)

private theorem compactTestToLp_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {Ω : TopologicalSpace.Opens E} (ψ : TestFunction Ω ℝ ⊤) :
    (compactTestToLp (μ := μ) Ω ψ : E → ℝ) =ᵐ[μ] ψ :=
  (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).coeFn_toLp

private theorem exists_L2_derivative_of_test_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {Ω : TopologicalSpace.Opens E} {u : E → ℝ} (hu : MemLp u 2 μ)
    (v : E) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ ψ : TestFunction Ω ℝ ⊤,
      |∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v ∂μ| ≤ C * (eLpNorm ψ 2 μ).toReal) :
    ∃ d : Lp ℝ 2 μ, ‖d‖ ≤ C ∧ ∀ ψ : TestFunction Ω ℝ ⊤,
      (∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v ∂μ) = -(∫ x, d x * ψ x ∂μ) := by
  let T := compactTestToLp (μ := μ) Ω
  let D : TestFunction Ω ℝ ⊤ →L[ℝ] TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ v
  let F : TestFunction Ω ℝ ⊤ →ₗ[ℝ] ℝ :=
    -((innerSL ℝ (hu.toLp u)).toLinearMap.comp (T.comp D.toLinearMap))
  have hD (ψ : TestFunction Ω ℝ ⊤) (x : E) : D ψ x = fderiv ℝ (ψ : E → ℝ) x v := by
    simp only [D, TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)]
  have hF (ψ : TestFunction Ω ℝ ⊤) :
      F ψ = -(∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v ∂μ) := by
    change -(inner ℝ (hu.toLp u) (T (D ψ))) = _
    rw [L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, compactTestToLp_ae (μ := μ) (D ψ)] with x hx hy
    rw [hx, hy, hD]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hT (ψ : TestFunction Ω ℝ ⊤) : ‖T ψ‖ = (eLpNorm ψ 2 μ).toReal :=
    Lp.norm_toLp _ (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport)
  have hb (ψ : TestFunction Ω ℝ ⊤) : ‖F ψ‖ ≤ C * ‖T ψ‖ := by
    rw [hF, hT, norm_neg, Real.norm_eq_abs]
    exact hbound ψ
  obtain ⟨d, hd, hid⟩ := exists_inner_representative T F hC hb
  refine ⟨d, hd, fun ψ ↦ ?_⟩
  have hi := hid ψ
  rw [hF] at hi
  have he : inner ℝ d (T ψ) = ∫ x, d x * ψ x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [compactTestToLp_ae (μ := μ) ψ] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [he] at hi
  linarith



private theorem test_quotient_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} (ψ : TestFunction Ω ℝ ⊤) (x v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (x + t • v) - ψ x)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (ψ : E → ℝ) x v)) := by
  have hp : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [zero_add, one_smul, Pi.add_def, id_eq] using
      (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hψ := (ψ.contDiff.differentiable (by simp) x).hasFDerivAt
  have hψ' : HasFDerivAt (ψ : E → ℝ) (fderiv ℝ (ψ : E → ℝ) x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hψ
  have hcomp := hψ'.comp_hasDerivAt (0 : ℝ) hp
  have ht := hcomp.tendsto_slope_zero
  simpa only [Function.comp_def, zero_add, zero_smul, add_zero, smul_eq_mul] using ht

private theorem integral_test_quotient_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : TopologicalSpace.Opens E}
    {u : E → ℝ} (hu : Integrable u volume) (ψ : TestFunction Ω ℝ ⊤) (v : E)
    {s : ℕ → ℝ} (hs : ∀ n, s n ≠ 0) (hlim : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, u x * ((s n)⁻¹ * (ψ (x + s n • v) - ψ x))) atTop
      (𝓝 (∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v)) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (ψ : E → ℝ)) := ψ.contDiff.fderiv_right (by simp)
  obtain ⟨C, hC⟩ := (ψ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hd.continuous
  have hdiff (n : ℕ) (x : E) :
      |(s n)⁻¹ * (ψ (x + s n • v) - ψ x)| ≤ C * ‖v‖ := by
    have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := (Set.univ : Set E)) (fun y _ ↦ ψ.contDiff.differentiable (by simp) y)
      (fun y _ ↦ hC y) convex_univ (Set.mem_univ x) (Set.mem_univ (x + s n • v))
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hb
    rw [← Real.norm_eq_abs, norm_mul, norm_inv]
    have hn := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (norm_nonneg (s n)))
    have hz : |s n| ≠ 0 := abs_ne_zero.mpr (hs n)
    have he : |s n|⁻¹ * (C * (|s n| * ‖v‖)) = C * ‖v‖ := by
      field_simp
    simpa only [Real.norm_eq_abs, he] using hn
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖u x‖ * (C * ‖v‖))
  · exact Filter.Eventually.of_forall fun n ↦ hu.aestronglyMeasurable.mul
      ((continuous_const.mul ((ψ.continuous.comp
        (continuous_id.add continuous_const)).sub ψ.continuous)).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro n
    filter_upwards [] with x
    rw [norm_mul, Real.norm_eq_abs (_ * _)]
    exact mul_le_mul_of_nonneg_left (hdiff n x) (norm_nonneg _)
  · exact hu.norm.mul_const _
  · filter_upwards [] with x
    have ht : Tendsto s atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Filter.Eventually.of_forall (fun n ↦ hs n)⟩
    exact tendsto_const_nhds.mul ((test_quotient_tendsto ψ x v).comp ht)


private theorem finite_difference_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {F ψ : E → ℝ} (h : E)
    (h₁ : Integrable (fun x ↦ F (x + h) * ψ x) volume)
    (h₂ : Integrable (fun x ↦ F x * ψ x) volume) :
    (∫ x : E, (F (x + h) - F x) * ψ x) =
      -(∫ x : E, F x * (ψ x - ψ (x - h))) := by
  have htr := integral_add_right_eq_self (μ := (volume : Measure E))
    (fun x : E ↦ F x * ψ (x - h)) h
  have hi : Integrable (fun x : E ↦ F x * ψ (x - h)) volume := by
    have hj : Integrable (fun x : E ↦ F ((x - h) + h) * ψ (x - h)) volume :=
      h₁.comp_sub_right h
    simpa only [sub_add_cancel] using hj
  simp only [add_sub_cancel_right] at htr
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub h₁ h₂, integral_sub h₂ hi]
  rw [htr]
  ring


/-- Bounded genuine local L2 difference quotients give an actual L2 weak derivative. -/
theorem exists_L2_weak_derivative_of_difference_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : TopologicalSpace.Opens E} {u : E → ℝ}
    (hu : Integrable u volume) (hu2 : MemLp u 2 volume) (v : E)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hbound : ∀ t : ℝ, 0 < t → t < ε →
      eLpNorm (fun x ↦ t⁻¹ * (u (x + t • v) - u x)) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal C) :
    ∃ d : Lp ℝ 2 (volume.restrict Ω), ‖d‖ ≤ C ∧
      ∀ ψ : TestFunction Ω ℝ ⊤,
        (∫ x in Ω, u x * fderiv ℝ (ψ : E → ℝ) x v) =
          -(∫ x in Ω, d x * ψ x) := by
  apply exists_L2_derivative_of_test_bound (hu2.restrict (Ω : Set E)) v hC
  intro ψ
  let s : ℕ → ℝ := fun n ↦ 1 / (n + 1)
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hsn (n : ℕ) : s n ≠ 0 := ne_of_gt (hs n)
  have hslim : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall : ∀ᶠ n in atTop, s n < ε := hslim.eventually (gt_mem_nhds hε)
  let q : ℕ → E → ℝ := fun n x ↦ (s n)⁻¹ * (u (x + s n • v) - u x)
  have hq (n : ℕ) : MemLp (q n) 2 volume := by
    simpa only [q, Function.comp_def, Pi.sub_def, Pi.smul_def, smul_eq_mul] using
      ((hu2.comp_measurePreserving (measurePreserving_add_right volume (s n • v))).sub hu2).const_smul ((s n)⁻¹)
  have hψ : MemLp (ψ : E → ℝ) 2 (volume.restrict Ω) :=
    ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hqpair (n : ℕ) : |∫ x, q n x * ψ x| ≤
      (eLpNorm (q n) 2 (volume.restrict Ω)).toReal * (eLpNorm ψ 2 (volume.restrict Ω)).toReal := by
    have he : (∫ x in Ω, q n x * ψ x) = ∫ x, q n x * ψ x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : ψ x = 0 := by
        apply Function.notMem_support.mp
        intro hm
        exact hx (ψ.tsupport_subset (subset_tsupport _ hm))
      rw [hz, mul_zero]
    rw [← he]
    have hi : (∫ x in Ω, q n x * ψ x) =
        inner ℝ (((hq n).restrict (Ω : Set E)).toLp (q n)) (hψ.toLp ψ) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [((hq n).restrict (Ω : Set E)).coeFn_toLp, hψ.coeFn_toLp] with x hx hy
      rw [hx, hy]
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hi]
    simpa only [Lp.norm_toLp] using
      abs_real_inner_le_norm (((hq n).restrict (Ω : Set E)).toLp (q n)) (hψ.toLp ψ)
  have hqbound : ∀ᶠ n in atTop, |∫ x, q n x * ψ x| ≤
      C * (eLpNorm ψ 2 (volume.restrict Ω)).toReal := by
    filter_upwards [hsmall] with n hn
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound (s n) (hs n) hn)
    rw [ENNReal.toReal_ofReal hC] at hb
    exact (hqpair n).trans (mul_le_mul_of_nonneg_right hb ENNReal.toReal_nonneg)
  have htestlim := integral_test_quotient_tendsto hu ψ (-v) hsn hslim
  have hpid (n : ℕ) : (∫ x, q n x * ψ x) =
      ∫ x, u x * ((s n)⁻¹ * (ψ (x + s n • (-v)) - ψ x)) := by
    have h₁ : Integrable (fun x ↦ u (x + s n • v) * ψ x) volume := by
      have hm := ψ.integrable_smul (hu.comp_add_right (s n • v)).integrableOn.locallyIntegrableOn
      simpa only [smul_eq_mul, mul_comm] using hm
    have h₂ : Integrable (fun x ↦ u x * ψ x) volume := by
      have hm := ψ.integrable_smul hu.integrableOn.locallyIntegrableOn
      simpa only [smul_eq_mul, mul_comm] using hm
    change (∫ x, ((s n)⁻¹ * (u (x + s n • v) - u x)) * ψ x) = _
    simp_rw [mul_assoc]
    rw [integral_const_mul, finite_difference_integration_by_parts (s n • v) h₁ h₂]
    rw [← integral_neg, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [smul_neg, sub_eq_add_neg, mul_neg]
    ring
  have hidlim : Tendsto (fun n ↦ ∫ x, q n x * ψ x) atTop
      (𝓝 (-(∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v))) := by
    simpa only [hpid, map_neg, mul_neg, integral_neg] using htestlim
  have hderiv : (∫ x in Ω, u x * fderiv ℝ (ψ : E → ℝ) x v) =
      ∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : fderiv ℝ (ψ : E → ℝ) x = 0 := by
      apply Function.notMem_support.mp
      intro hm
      exact hx (ψ.tsupport_subset (tsupport_fderiv_subset ℝ (subset_tsupport _ hm)))
    rw [hz, zero_apply, mul_zero]
  rw [hderiv]
  have hb := le_of_tendsto_of_tendsto hidlim.abs tendsto_const_nhds hqbound
  simpa only [abs_neg] using hb

end CriticalPoint
