module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import CriticalPoint.Spectral.IsolatedSimpleComplement
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# C2 branches at an isolated simple Hilbert eigenvalue

For a C2 family of bounded symmetric operators on the given complete real Hilbert
space, `exists_contDiff_simple_eigenbranch` constructs local C2 eigenvalue and unit
eigenvector branches through a prescribed isolated simple eigenpair at zero.
The parameter space may be any real Banach space, including a finite-dimensional
real parameter space. Positive overlap with the original unit eigenvector fixes
the sign. Spectral isolation concerns the full real spectrum at zero.

Proof sketch: apply the Banach implicit function theorem to
`F(t, (v, a)) = (T(t)v - a • v, ‖v‖² - 1)`. Its derivative in the eigenpair
variables is `(w, b) ↦ ((T(0) - μI)w - b • u, 2 * inner ℝ u w)`.
Symmetry and simplicity give injectivity. The bounded reduced inverse constructed
in `IsolatedSimpleComplement` solves the orthogonal component, and the eigenvector
component solves the normalization equation, giving surjectivity. The bounded
inverse theorem then provides the continuous linear isomorphism needed by the
implicit function theorem. Shrink the resulting neighborhood to ensure positive
overlap and C2 regularity of both branches throughout the neighborhood.

Source: the simple-eigenvalue perturbation input for the Uhlenbeck Theorem 8 route
cited on p. 2 of `critical-points.pdf`. This auxiliary Hilbert-space result uses
the original inner product; the conformal eigenfunction construction applies it
to the actual geometric resolvent and supplies the separate spatial regularity.
-/

public section

open Set Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace CriticalPoint

noncomputable section

variable {E P : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

private def eigenpairLinearization (T : E →L[ℝ] E) (μ : ℝ) (u : E) :
    (E × ℝ) →L[ℝ] (E × ℝ) :=
  (((T - μ • ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.fst ℝ E ℝ)) -
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight u).prod
    ((2 : ℝ) • (innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ E ℝ))

private lemma eigenpairLinearization_invertible (T : E →L[ℝ] E)
    (hT : T.IsSymmetric) (μ : ℝ) (u : E) (hu : ‖u‖ = 1)
    (heigen : T u = μ • u)
    (hsimple : Module.End.eigenspace T.toLinearMap μ = Submodule.span ℝ {u})
    (hsolve : ∀ y : E, ⟪u, y⟫ = 0 →
      ∃ v : E, ⟪u, v⟫ = 0 ∧ T v - μ • v = y) :
    (eigenpairLinearization T μ u).IsInvertible := by
  have huu : ⟪u, u⟫ = 1 := by simp [hu]
  have horth (v : E) : ⟪u, T v - μ • v⟫ = 0 := by
    have hs := hT u v
    change ⟪T u, v⟫ = ⟪u, T v⟫ at hs
    rw [inner_sub_right, ← hs, heigen, real_inner_smul_left, real_inner_smul_right]
    exact sub_self _
  let B := eigenpairLinearization T μ u
  have hker : B.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨v, a⟩ hz
    have hv : T v - μ • v - a • u = 0 := congrArg Prod.fst hz
    have ha : 2 * ⟪u, v⟫ = 0 := congrArg Prod.snd hz
    have hav : a = 0 := by
      have h := congrArg (fun w : E ↦ ⟪u, w⟫) hv
      simp only [inner_sub_right, horth, real_inner_smul_right, huu,
        mul_one, zero_sub, inner_zero_right, neg_eq_zero] at h
      exact h
    subst a
    have hmem : v ∈ Module.End.eigenspace T.toLinearMap μ := by
      apply Module.End.mem_eigenspace_iff.mpr
      change T v = μ • v
      simpa only [zero_smul, sub_zero, sub_eq_zero] using hv
    rw [hsimple, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, rfl⟩ := hmem
    have hc : c = 0 := by
      simpa only [real_inner_smul_right, huu, mul_one, mul_eq_zero,
        OfNat.ofNat_ne_zero, false_or] using ha
    simp [hc]
  have hrange : B.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y, r⟩
    obtain ⟨v, hv, hTv⟩ := hsolve (y - ⟪u, y⟫ • u) (by
      simp [inner_sub_right, real_inner_smul_right, hu])
    refine ⟨(v + (r / 2) • u, -⟪u, y⟫), ?_⟩
    apply Prod.ext
    · change T (v + (r / 2) • u) - μ • (v + (r / 2) • u) -
          (-⟪u, y⟫) • u = y
      rw [map_add, map_smul, heigen, smul_add, smul_smul, smul_smul]
      rw [mul_comm (r / 2) μ]
      calc
        _ = (T v - μ • v) + ⟪u, y⟫ • u := by simp only [neg_smul]; abel
        _ = y := by rw [hTv]; abel
    · change 2 * ⟪u, v + (r / 2) • u⟫ = r
      rw [inner_add_right, real_inner_smul_right, hv, huu]
      ring
  exact ⟨ContinuousLinearEquiv.ofBijective B hker hrange, rfl⟩

private def eigenpairEquation (T : P → E →L[ℝ] E) (q : P × (E × ℝ)) : E × ℝ :=
  (T q.1 q.2.1 - q.2.2 • q.2.1, ‖q.2.1‖ ^ 2 - 1)

omit [CompleteSpace E] [CompleteSpace P] in
private lemma eigenpairEquation_contDiffAt (T : P → E →L[ℝ] E)
    (hT : ContDiffAt ℝ 2 T 0) (u : E) (μ : ℝ) :
    ContDiffAt ℝ 2 (eigenpairEquation T) (0, (u, μ)) := by
  unfold eigenpairEquation
  apply ContDiffAt.prodMk
  · exact ((hT.comp (f := fun q : P × (E × ℝ) ↦ q.1) (0, (u, μ))
      contDiffAt_fst).clm_apply contDiffAt_snd.fst).sub
      (contDiffAt_snd.snd.smul contDiffAt_snd.fst)
  · exact (contDiffAt_snd.fst.norm_sq ℝ).sub contDiffAt_const

omit [CompleteSpace E] [CompleteSpace P] in
private lemma eigenpairEquation_partial (T : P → E →L[ℝ] E)
    (hT : ContDiffAt ℝ 2 T 0) (u : E) (μ : ℝ) :
    (fderiv ℝ (eigenpairEquation T) (0, (u, μ))).comp
      (ContinuousLinearMap.inr ℝ P (E × ℝ)) =
      eigenpairLinearization (T 0) μ u := by
  let z : P × (E × ℝ) := (0, (u, μ))
  have ht := (hT.differentiableAt (by norm_num)).hasFDerivAt.comp
    (f := fun q : P × (E × ℝ) ↦ q.1) z hasFDerivAt_fst
  have hv := (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, μ))).comp
    (f := fun q : P × (E × ℝ) ↦ q.2) z hasFDerivAt_snd
  have ha := (hasFDerivAt_snd (𝕜 := ℝ) (p := (u, μ))).comp
    (f := fun q : P × (E × ℝ) ↦ q.2) z hasFDerivAt_snd
  have hf := ((ht.clm_apply hv).sub (ha.smul hv)).prodMk (hv.norm_sq.sub_const 1)
  change HasFDerivAt (eigenpairEquation T) _ z at hf
  rw [hf.fderiv]
  ext q <;> simp [eigenpairLinearization, ContinuousLinearMap.comp_apply, z]

private theorem exists_contDiff_simple_eigenbranch_of_orthogonal_solvability
    (T : P → E →L[ℝ] E) (hT : ContDiffAt ℝ 2 T 0)
    (hsym : (T 0).IsSymmetric) (μ : ℝ) (u : E) (hu : ‖u‖ = 1)
    (heigen : T 0 u = μ • u)
    (hsimple : Module.End.eigenspace (T 0).toLinearMap μ = Submodule.span ℝ {u})
    (hsolve : ∀ y : E, ⟪u, y⟫ = 0 →
      ∃ v : E, ⟪u, v⟫ = 0 ∧ T 0 v - μ • v = y) :
    ∃ (U : Set P) (e : P → ℝ) (v : P → E),
      IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ 2 e U ∧ ContDiffOn ℝ 2 v U ∧
      e 0 = μ ∧ v 0 = u ∧
      ∀ t ∈ U, T t (v t) = e t • v t ∧ ‖v t‖ = 1 ∧ 0 < ⟪u, v t⟫ := by
  let cdf := eigenpairEquation_contDiffAt T hT u μ
  have hinv : ((fderiv ℝ (eigenpairEquation T) (0, (u, μ))).comp
      (ContinuousLinearMap.inr ℝ P (E × ℝ))).IsInvertible := by
    rw [eigenpairEquation_partial T hT]
    exact eigenpairLinearization_invertible (T 0) hsym μ u hu heigen hsimple hsolve
  let φ : P → E × ℝ := cdf.implicitFunction (by norm_num) hinv
  have hbase : φ 0 = (u, μ) := cdf.implicitFunction_apply_self (by norm_num) hinv
  have hc : ContDiffAt ℝ 2 φ 0 := cdf.contDiffAt_implicitFunction (by norm_num) hinv
  have hpos : ∀ᶠ t in 𝓝 (0 : P), 0 < ⟪u, (φ t).1⟫ := by
    apply continuousAt_const.eventually_lt
      ((innerSL ℝ u).continuous.continuousAt.comp hc.continuousAt.fst)
    simp [hbase, hu]
  have hlocal : ∀ᶠ t in 𝓝 (0 : P),
      eigenpairEquation T (t, φ t) = eigenpairEquation T (0, (u, μ)) :=
    cdf.eventually_apply_implicitFunction (by norm_num) hinv
  have hzero : eigenpairEquation T (0, (u, μ)) = 0 := by
    simp [eigenpairEquation, heigen, hu]
  have heq : ∀ᶠ t in 𝓝 (0 : P),
      T t (φ t).1 = (φ t).2 • (φ t).1 ∧ ‖(φ t).1‖ = 1 := by
    filter_upwards [hlocal] with t ht
    rw [hzero] at ht
    have hfirst : T t (φ t).1 - (φ t).2 • (φ t).1 = 0 := congrArg Prod.fst ht
    have hsecond : ‖(φ t).1‖ ^ 2 - 1 = 0 := congrArg Prod.snd ht
    exact ⟨sub_eq_zero.mp hfirst, by nlinarith [norm_nonneg (φ t).1]⟩
  obtain ⟨U, hU, hopen, hmem⟩ :=
    mem_nhds_iff.mp (heq.and (hpos.and (hc.eventually (by norm_num))))
  refine ⟨U, (fun t ↦ (φ t).2), (fun t ↦ (φ t).1), hopen, hmem,
    ?_, ?_, congrArg Prod.snd hbase, congrArg Prod.fst hbase, ?_⟩
  · exact fun t ht ↦ (hU ht).2.2.snd.contDiffWithinAt
  · exact fun t ht ↦ (hU ht).2.2.fst.contDiffWithinAt
  · exact fun t ht ↦ ⟨(hU ht).1.1, (hU ht).1.2, (hU ht).2.1⟩

/-- An isolated simple eigenpair of a C2 symmetric operator family extends to
local C2 eigenvalue and unit-eigenvector branches with positive initial overlap. -/
theorem exists_contDiff_simple_eigenbranch
    (T : P → E →L[ℝ] E) (hT : ContDiffAt ℝ 2 T 0)
    (hsym : ∀ t, (T t).IsSymmetric) (μ : ℝ) (u : E) (hu : ‖u‖ = 1)
    (heigen : T 0 u = μ • u)
    (hsimple : Module.End.eigenspace (T 0).toLinearMap μ = Submodule.span ℝ {u})
    (hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ ν ∈ spectrum ℝ (T 0), ν = μ ∨ δ ≤ |ν - μ|) :
    ∃ (U : Set P) (e : P → ℝ) (v : P → E),
      IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ 2 e U ∧ ContDiffOn ℝ 2 v U ∧
      e 0 = μ ∧ v 0 = u ∧
      ∀ t ∈ U, T t (v t) = e t • v t ∧ ‖v t‖ = 1 ∧ 0 < ⟪u, v t⟫ := by
  obtain ⟨S, _, horth, hright, _⟩ :=
    exists_reduced_inverse_of_isolated_simple_eigenvalue
      (T 0) (hsym 0) μ u hu heigen hsimple hgap
  apply exists_contDiff_simple_eigenbranch_of_orthogonal_solvability
    T hT (hsym 0) μ u hu heigen hsimple
  intro y hy
  refine ⟨S y, horth y, ?_⟩
  simpa only [hy, zero_smul, sub_zero] using hright y

end
end CriticalPoint
