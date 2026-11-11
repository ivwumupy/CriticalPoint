module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded inverse away from an isolated simple eigenvalue

For a bounded symmetric operator on the given complete real Hilbert space,
`exists_reduced_inverse_of_isolated_simple_eigenvalue` constructs its bounded
reduced inverse at a normalized simple eigenvector. The gap hypothesis concerns
the full real spectrum. The inverse vanishes on the eigenvector, takes values
in its orthogonal complement, and satisfies both inverse identities there.

Proof sketch: write `B = A - μI`. For `0 < t < δ/2`, the operator
`H_t = B (B² - t²I)⁻¹` has norm at most `2/δ`. This follows from the real
self-adjoint spectral-radius theorem: a putative spectral value `|z| > 2/δ`
would make `B² - z⁻¹B - t²I` singular, whereas its two real roots are nonzero
and lie strictly inside the spectral gap. Factoring at those roots proves
invertibility. The identity `(H_t B - I)B = t² H_t` and the limit `t → 0+`
give a lower norm bound for `B` on the closure of its range. Symmetry identifies
that closure with the orthogonal complement of its kernel.

Let `P` be the projection onto the unit eigenvector. Simplicity and the norm
bound make `B+P` bounded below. Symmetry makes its range dense, hence closedness
of the range gives surjectivity. The required operator is `(B+P)⁻¹ - P`.

Source: the Hilbert-space spectral prerequisite for the simple eigenbranch
construction used in the Uhlenbeck Theorem 8 route cited on p. 2 of
`critical-points.pdf`. This auxiliary result is not separately numbered in
Gu–Yau; it preserves the original real Hilbert structure and does not require
compactness or a complete eigenbasis.
-/

public section

open scoped RealInnerProductSpace NNReal ENNReal
open Filter Topology

namespace CriticalPoint

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem norm_le_of_spectrum_bound (T : E →L[ℝ] E)
    (hT : IsSelfAdjoint T) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ spectrum ℝ T, |z| ≤ C) : ‖T‖ ≤ C := by
  let c : ℝ≥0 := ⟨C, hC⟩
  have hs : spectralRadius ℝ T ≤ (c : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz => ?_
    rw [ENNReal.coe_le_coe]
    exact_mod_cast (show ‖z‖ ≤ C by simpa only [Real.norm_eq_abs] using h z hz)
  rw [T.spectralRadius_eq_nnnorm hT, ENNReal.coe_le_coe] at hs
  exact_mod_cast hs

omit [CompleteSpace E] in
private theorem gap_quadratic_unit (B : E →L[ℝ] E) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ z ∈ spectrum ℝ B, z = 0 ∨ δ ≤ |z|)
    {q t : ℝ} (hq : |q| < δ / 2) (ht : 0 < t) (htδ : t < δ / 2) :
    IsUnit (B * B - q • B - (t * t) • (1 : E →L[ℝ] E)) := by
  let d := Real.sqrt (q * q + 4 * t * t)
  have hd : d * d = q * q + 4 * t * t := by
    simpa only [d, pow_two] using Real.sq_sqrt (show 0 ≤ q * q + 4 * t * t by nlinarith [sq_nonneg q])
  let a := (q + d) / 2
  let b := (q - d) / 2
  have hab : a + b = q := by dsimp [a, b]; ring
  have hab' : a * b = -(t * t) := by dsimp [a, b]; nlinarith [hd]
  have hroot (z : ℝ) (hz : z * z - q * z - t * t = 0) :
      z ≠ 0 ∧ |z| < δ := by
    constructor
    · intro hz0; subst z; nlinarith
    · by_contra! hn
      have hqz : q * z ≤ |q| * |z| := (le_abs_self _).trans_eq (abs_mul q z)
      have hs : |z| * |z| = z * z := by nlinarith [sq_abs z]
      nlinarith [abs_nonneg z, abs_nonneg q, mul_nonneg (show 0 ≤ |z| - δ by linarith)
        (show 0 ≤ |z| + δ / 2 by positivity)]
  have ha := hroot a (by rw [← hab]; nlinarith only [hab'])
  have hb := hroot b (by rw [← hab]; nlinarith only [hab'])
  have hu (z : ℝ) (hz : z ≠ 0 ∧ |z| < δ) : IsUnit (B - z • (1 : E →L[ℝ] E)) := by
    apply IsUnit.sub_iff.mp
    rw [← Algebra.algebraMap_eq_smul_one]
    apply spectrum.notMem_iff.mp
    intro hzspec
    rcases hgap z hzspec with hzero | hlarge
    · exact hz.1 hzero
    · exact (not_lt_of_ge hlarge) hz.2
  have hfactor : (B - a • 1) * (B - b • 1) =
      B * B - (a + b) • B + (a * b) • 1 := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    module
  have hh := (hu a ha).mul (hu b hb)
  rw [hfactor, hab, hab', neg_smul, ← sub_eq_add_neg] at hh
  exact hh

/-- A rational approximation to the inverse, uniformly bounded across the gap. -/
private theorem exists_gap_regularizer (B : E →L[ℝ] E) (hB : IsSelfAdjoint B)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ z ∈ spectrum ℝ B, z = 0 ∨ δ ≤ |z|)
    {t : ℝ} (ht : 0 < t) (htδ : t < δ / 2) :
    ∃ H : E →L[ℝ] E, ‖H‖ ≤ 2 / δ ∧
      (H * B - 1) * B = (t * t) • H := by
  let Q : E →L[ℝ] E := B * B - (t * t) • 1
  have hQ : IsUnit Q := by
    simpa only [zero_smul, sub_zero] using
      gap_quadratic_unit B hδ hgap (q := 0) (by simpa using half_pos hδ) ht htδ
  have hBQ : Commute B Q := by
    dsimp [Q]
    simp only [Commute, SemiconjBy, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, mul_assoc]
  have hBR : Commute B (Ring.inverse Q) := by
    change B * Ring.inverse Q = Ring.inverse Q * B
    symm
    rw [Ring.inverse_mul_eq_iff_eq_mul _ _ _ hQ]
    rw [← mul_assoc, ← hBQ.eq, mul_assoc, Ring.mul_inverse_cancel Q hQ, mul_one]
  let H := B * Ring.inverse Q
  have hH : IsSelfAdjoint H := by
    apply (hB.commute_iff ?_).mp hBR
    apply IsSelfAdjoint.ringInverse
    have hBB : IsSelfAdjoint (B * B) := by simpa only [pow_two] using hB.pow 2
    exact hBB.sub
      ((show IsSelfAdjoint (t * t) from isSelfAdjoint_iff.mpr (star_trivial _)).smul
        (IsSelfAdjoint.one _))
  have hHQ : H * Q = B := by
    dsimp [H]
    rw [mul_assoc, Ring.inverse_mul_cancel Q hQ, mul_one]
  have hbound : ‖H‖ ≤ 2 / δ := by
    apply norm_le_of_spectrum_bound H hH (by positivity)
    intro z hz
    by_contra! hzlarge
    have hz0 : z ≠ 0 := by
      intro h
      simp only [h, abs_zero] at hzlarge
      have : 0 < 2 / δ := by positivity
      linarith
    have hzsmall : |z⁻¹| < δ / 2 := by
      rw [abs_inv, inv_eq_one_div, div_lt_iff₀ (abs_pos.mpr hz0)]
      have hh := (div_lt_iff₀ hδ).mp hzlarge
      nlinarith
    have hpoly := gap_quadratic_unit B hδ hgap hzsmall ht htδ
    have hid : (algebraMap ℝ (E →L[ℝ] E) z - H) * Q =
        z • (B * B - z⁻¹ • B - (t * t) • 1) := by
      rw [sub_mul, hHQ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      dsimp [Q]
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul]
      module
    apply spectrum.mem_iff.mp hz
    have hun : IsUnit ((algebraMap ℝ (E →L[ℝ] E) z - H) * Q) := by
      rw [hid, Algebra.smul_def]
      exact ((isUnit_iff_ne_zero.mpr hz0).map (algebraMap ℝ (E →L[ℝ] E))).mul hpoly
    simpa only [mul_assoc, Ring.mul_inverse_cancel Q hQ, mul_one] using
      hun.mul hQ.ringInverse
  refine ⟨H, hbound, ?_⟩
  have hHB : H * (B * B - (t * t) • 1) = B := hHQ
  rw [mul_sub, mul_smul_comm, mul_one] at hHB
  calc
    (H * B - 1) * B = H * (B * B) - B := by noncomm_ring
    _ = (t * t) • H := by rw [sub_eq_iff_eq_add] at hHB; rw [hHB]; abel

/-- The rational approximation bounds the inverse first on the range, then its closure. -/
private theorem gap_bound_on_closure_range (B : E →L[ℝ] E) (hB : IsSelfAdjoint B)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ z ∈ spectrum ℝ B, z = 0 ∨ δ ≤ |z|)
    (x : E) (hx : x ∈ B.range.topologicalClosure) : ‖x‖ ≤ (2 / δ) * ‖B x‖ := by
  have hrange (y : E) : ‖B y‖ ≤ (2 / δ) * ‖B (B y)‖ := by
    have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < δ / 2 := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (half_pos hδ)).filter_mono
        nhdsWithin_le_nhds] with t ht htδ
      exact ⟨ht, htδ⟩
    have hineq : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ‖B y‖ ≤ (2 / δ) * ‖B (B y)‖ + (t * t) * (2 / δ) * ‖y‖ := by
      filter_upwards [hevent] with t ht
      obtain ⟨H, hH, hident⟩ := exists_gap_regularizer B hB hδ hgap ht.1 ht.2
      have hi : H (B (B y)) - B y = (t * t) • H y := by
        simpa only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply] using
          congrArg (fun f : E →L[ℝ] E => f y) hident
      have hy : B y = H (B (B y)) - (t * t) • H y := by rw [← hi]; abel
      calc
        ‖B y‖ ≤ ‖H (B (B y))‖ + ‖(t * t) • H y‖ := by
          nth_rw 1 [hy]
          exact norm_sub_le _ _
        _ ≤ (2 / δ) * ‖B (B y)‖ + (t * t) * (2 / δ) * ‖y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg t)]
          have h1 := (H.le_opNorm (B (B y))).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
          have h2 := (H.le_opNorm y).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
          nlinarith [mul_nonneg (mul_self_nonneg t) (sub_nonneg.mpr h2)]
    have hcont : Continuous (fun t : ℝ =>
        (2 / δ) * ‖B (B y)‖ + (t * t) * (2 / δ) * ‖y‖) := by fun_prop
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using ge_of_tendsto hlim hineq
  have hc : IsClosed {x : E | ‖x‖ ≤ (2 / δ) * ‖B x‖} :=
    isClosed_le continuous_norm (continuous_const.mul B.continuous.norm)
  apply closure_minimal (t := {x : E | ‖x‖ ≤ (2 / δ) * ‖B x‖}) ?_ hc hx
  rintro _ ⟨y, rfl⟩
  exact hrange y

/-- A bounded reduced inverse for a simple eigenvalue isolated in the full spectrum. -/
theorem exists_reduced_inverse_of_isolated_simple_eigenvalue
    (A : E →L[ℝ] E) (hA : A.IsSymmetric) (μ : ℝ) (u : E)
    (hu : ‖u‖ = 1) (heigen : A u = μ • u)
    (hsimple : Module.End.eigenspace A.toLinearMap μ = Submodule.span ℝ {u})
    (hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ ν ∈ spectrum ℝ A, ν = μ ∨ δ ≤ |ν - μ|) :
    ∃ S : E →L[ℝ] E, S u = 0 ∧
      (∀ y : E, ⟪u, S y⟫ = 0) ∧
      (∀ y : E, A (S y) - μ • S y = y - ⟪u, y⟫ • u) ∧
      (∀ y : E, S (A y - μ • y) = y - ⟪u, y⟫ • u) := by
  obtain ⟨δ, hδ, hgap⟩ := hgap
  have huu : ⟪u, u⟫ = 1 := by simp [hu]
  let B : E →L[ℝ] E := A - μ • 1
  have hB : IsSelfAdjoint B :=
    hA.isSelfAdjoint.sub ((isSelfAdjoint_iff.mpr (star_trivial μ)).smul (IsSelfAdjoint.one _))
  have hBu : B u = 0 := by simp [B, heigen]
  have horth (x : E) : ⟪u, B x⟫ = 0 := by
    have hs : ⟪B u, x⟫ = ⟪u, B x⟫ := hB.isSymmetric u x
    rw [← hs, hBu, inner_zero_left]
  have hBspec : ∀ z ∈ spectrum ℝ B, z = 0 ∨ δ ≤ |z| := by
    intro z hz
    have hh : z + μ ∈ spectrum ℝ A := by
      apply spectrum.add_mem_iff.mpr
      simpa only [Algebra.algebraMap_eq_smul_one, B, sub_eq_add_neg, add_comm] using hz
    simpa only [add_sub_cancel_right, add_eq_right] using hgap (z + μ) hh
  have hker : B.ker = Submodule.span ℝ {u} := by
    rw [← hsimple]
    ext x
    simp only [LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
    change A x - μ • x = 0 ↔ A x = μ • x
    exact sub_eq_zero
  have hrange : B.range.topologicalClosure = (Submodule.span ℝ {u})ᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hB.isSymmetric.orthogonal_range, hker]
  let P : E →L[ℝ] E := (innerSL ℝ u).smulRight u
  have hP (x : E) : P x = ⟪u, x⟫ • u := rfl
  have hPs : P.IsSymmetric := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe, hP, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm u x, mul_comm]
  -- Adding the kernel projection turns the reduced inversion problem into ordinary inversion.
  let F := B + P
  have hF : IsSelfAdjoint F := hB.add hPs.isSelfAdjoint
  have hFu : F u = u := by
    simp only [F, add_apply, hP, hBu, huu, one_smul, zero_add]
  have hFinner (x : E) : ⟪u, F x⟫ = ⟪u, x⟫ := by
    have hs : ⟪F u, x⟫ = ⟪u, F x⟫ := hF.isSymmetric u x
    simpa only [hFu] using hs.symm
  have hPnorm (x : E) : ‖P x‖ ≤ ‖F x‖ := by
    rw [hP, norm_smul, hu, mul_one, ← hFinner]
    simpa only [hu, one_mul] using norm_inner_le_norm u (F x)
  have hBnorm (x : E) : ‖B x‖ ≤ 2 * ‖F x‖ := by
    have hx : B x = F x - P x := by simp [F]
    calc
      ‖B x‖ ≤ ‖F x‖ + ‖P x‖ := by nth_rw 1 [hx]; exact norm_sub_le _ _
      _ ≤ 2 * ‖F x‖ := by linarith [hPnorm x]
  have hbound (x : E) : ‖x‖ ≤ (2 * (2 / δ) + 1) * ‖F x‖ := by
    have hx : x - P x ∈ B.range.topologicalClosure := by
      rw [hrange, Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [inner_sub_right, hP, real_inner_smul_right, huu, mul_one, sub_self]
    have hb := gap_bound_on_closure_range B hB hδ hBspec (x - P x) hx
    have hbp : B (x - P x) = B x := by simp [hP, hBu]
    rw [hbp] at hb
    have htriangle : ‖x‖ ≤ ‖x - P x‖ + ‖P x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - P x) (P x)
    have hδ' : 0 ≤ 2 / δ := by positivity
    nlinarith [mul_nonneg hδ' (sub_nonneg.mpr (hBnorm x)), hPnorm x]
  let c : ℝ≥0 := ⟨2 * (2 / δ) + 1, by positivity⟩
  have hanti : AntilipschitzWith c F := F.antilipschitz_of_bound hbound
  have hFunit : IsUnit F := by
    rw [ContinuousLinearMap.isUnit_iff_bijective,
      ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
    refine ⟨?_, c, hanti⟩
    rw [Submodule.topologicalClosure_eq_top_iff, hF.isSymmetric.orthogonal_range]
    exact LinearMap.ker_eq_bot.mpr hanti.injective
  let R := Ring.inverse F
  have hRF (x : E) : R (F x) = x := by
    exact congrArg (fun f : E →L[ℝ] E => f x) (Ring.inverse_mul_cancel F hFunit)
  have hFR (x : E) : F (R x) = x := by
    exact congrArg (fun f : E →L[ℝ] E => f x) (Ring.mul_inverse_cancel F hFunit)
  have hRu : R u = u := by simpa only [hFu] using hRF u
  have hRinner (x : E) : ⟪u, R x⟫ = ⟪u, x⟫ := by
    have hs : ⟪R u, x⟫ = ⟪u, R x⟫ := hF.ringInverse.isSymmetric u x
    simpa only [hRu] using hs.symm
  refine ⟨R - P, ?_, ?_, ?_, ?_⟩
  · simp only [sub_apply, hRu, hP, huu, one_smul, sub_self]
  · intro y
    simp only [sub_apply, inner_sub_right, hRinner, hP, real_inner_smul_right, huu,
      mul_one, sub_self]
  · intro y
    change B ((R - P) y) = y - ⟪u, y⟫ • u
    have hh : B (R y) + ⟪u, y⟫ • u = y := by simpa [F, hP, hRinner] using hFR y
    simpa only [sub_apply, map_sub, hP, map_smul, hBu, smul_zero, sub_zero] using
      (eq_sub_iff_add_eq.mpr hh)
  · intro y
    change (R - P) (B y) = y - ⟪u, y⟫ • u
    have hh : R (B y) + ⟪u, y⟫ • u = y := by simpa [F, hP, hRu] using hRF y
    simpa only [sub_apply, hP, horth, zero_smul, sub_zero] using
      (eq_sub_iff_add_eq.mpr hh)

end

end CriticalPoint
