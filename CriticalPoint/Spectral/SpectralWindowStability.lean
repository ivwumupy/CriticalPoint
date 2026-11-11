module

public import CriticalPoint.Spectral.CompactEigenvalues
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Stability of actual finite spectral windows in operator norm

Let `T` and `S` be compact symmetric bounded operators on the same original
complete real Hilbert space. Native complete Hilbert eigenbases are provided
with exact equations for these actual operators. Suppose `μ > 0` is an actual
`T` eigenvalue, `0 < r`, `2*r < μ`, and all original basis eigenvalues other
than `μ` are at distance at least `2*r`. If `‖S-T‖ < r/2`, the actual spectral
window `|ν-μ| < r` for `S` is finite-dimensional with positive dimension equal
to the original literal `μ` eigenspace. Its native orthogonal projection
satisfies the verified operator-norm bound `‖P_S-P_T‖ ≤ (2/r)*‖S-T‖`.
A cohesive corollary proves operator-norm convergence for any converging family
of such actual compact symmetric operators and exact native eigenbases.

`spectralWindow` is intrinsically the closed sum of the literal eigenspaces
of the original operator in the open window; it is not defined using the
supplied basis. `spectralWindowProjection` is its native `starProjection`.
The basis data supplies only the genuine spectral expansion. In particular,
the original metric geometric-resolvent Hilbert basis supplies this input,
and an actual varying-metric L2 isometry transports that basis to the same
original L2 space. No surrogate operator, supplied spectral projection law,
eigenbranch, splitting, or projection differentiability hypothesis is used.

Proof sketch: the original operator's symmetry and exact eigen-equations
identify every coefficient of the operator and of the intrinsic projection.
Native `lp.norm_mono` compares the genuine Hilbert-basis coefficient norms.
The original `2*r` gap implies that every `S` eigenvalue inside the `r` window
is within `ε = ‖S-T‖` of `μ`: otherwise the original shifted operator has a
uniform lower bound greater than `ε`, contradicting its residual on that
actual eigenvector. Hence `‖(S-μ)x‖ ≤ ε‖x‖` on the actual window. The two
complement estimates give `‖(I-P_S)x‖ ≤ (ε/r)‖x‖` on the original eigenspace
and `‖(I-P_T)y‖ ≤ (ε/r)‖y‖` on the perturbed window. Adjoint symmetry and the
triangle inequality prove the projection bound with the exact constant2.
The restrictions of each native projection to the other window are injective.
Compactness gives only finitely many eigenvalues away from zero and finite
actual eigenspaces, so mutual injectivity gives the dimension equality.

Source role: the elementary compact-self-adjoint isolated-cluster stability
input for Uhlenbeck, *Generic properties of eigenfunctions* (1976), cited by
Gu–Yau, `critical-points.pdf`, p. 2, Theorem 1.2. In the eventual actual metric
assembly the gap is derived from the compact spectrum and native eigenbasis;
it is not an additional final metric assumption. Nonscalar derivative
compression, genuine cluster splitting, simple spectrum, and generic
Morse/regular-zero/transversality conclusions remain separate results.
-/

public section

open Module Set
noncomputable section
namespace CriticalPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Literal closed sum of the original operator eigenspaces in the open window. -/
@[expose] def spectralWindow (T : E →L[ℝ] E) (μ r : ℝ) : ClosedSubmodule ℝ E :=
  (⨆ ν : {ν : ℝ // |ν - μ| < r}, Module.End.eigenspace T.toLinearMap (ν : ℝ)).closure

/-- The native orthogonal projection onto the literal closed spectral window. -/
@[expose] def spectralWindowProjection (T : E →L[ℝ] E) (μ r : ℝ) : E →L[ℝ] E :=
  (spectralWindow T μ r).starProjection

omit [CompleteSpace E] in
private lemma eigen_inner (T : E →L[ℝ] E) (hT : T.IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hb : ∀ i, T (b i) = a i • b i) (i : ι) (x : E) :
    inner ℝ (b i) (T x) = a i * inner ℝ (b i) x := by
  have hs := hT (b i) x
  change inner ℝ (T (b i)) x = inner ℝ (b i) (T x) at hs
  rw [← hs, hb, real_inner_smul_left]

omit [CompleteSpace E] in
private lemma window_basis_mem (T : E →L[ℝ] E) {ι : Type*} (b : HilbertBasis ι ℝ E)
    (a : ι → ℝ) (hb : ∀ i, T (b i) = a i • b i) {μ r : ℝ} {i : ι}
    (hi : |a i - μ| < r) : b i ∈ spectralWindow T μ r := by
  change b i ∈ (⨆ ν : {ν : ℝ // |ν - μ| < r},
    Module.End.eigenspace T.toLinearMap (ν : ℝ)).topologicalClosure
  apply Submodule.le_topologicalClosure
  exact Submodule.mem_iSup_of_mem ⟨a i, hi⟩ (Module.End.mem_eigenspace_iff.mpr (hb i))

omit [CompleteSpace E] in
private lemma window_inner_zero (T : E →L[ℝ] E) (hT : T.IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hb : ∀ i, T (b i) = a i • b i) {μ r : ℝ} {i : ι}
    (hi : ¬ |a i - μ| < r) {x : E} (hx : x ∈ spectralWindow T μ r) :
    inner ℝ (b i) x = 0 := by
  have heach : (⨆ ν : {ν : ℝ // |ν - μ| < r},
      Module.End.eigenspace T.toLinearMap (ν : ℝ)) ≤ (innerSL ℝ (b i)).ker := by
    apply iSup_le
    intro ν v hv
    change inner ℝ (b i) v = 0
    have hν : T v = (ν : ℝ) • v := Module.End.mem_eigenspace_iff.mp hv
    have hcoeff := eigen_inner T hT b a hb i v
    rw [hν, real_inner_smul_right] at hcoeff
    have hne : a i ≠ (ν : ℝ) := by
      intro heq
      exact hi (heq.symm ▸ ν.property)
    exact (mul_eq_mul_right_iff.mp hcoeff).resolve_left hne.symm
  exact (Submodule.topologicalClosure_minimal _ heach (innerSL ℝ (b i)).isClosed_ker) hx

private lemma projection_inner (T : E →L[ℝ] E) (hT : T.IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hb : ∀ i, T (b i) = a i • b i) (μ r : ℝ) (i : ι) (x : E) :
    inner ℝ (b i) (spectralWindowProjection T μ r x) =
      if |a i - μ| < r then inner ℝ (b i) x else 0 := by
  classical
  by_cases hi : |a i - μ| < r
  · rw [ite_eq_left hi]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
      ⟨b i, window_basis_mem T b a hb hi⟩ x
  · rw [ite_eq_right hi]
    exact window_inner_zero T hT b a hb hi ((spectralWindow T μ r).starProjection_apply_mem x)

omit [CompleteSpace E] in
private lemma norm_le_of_inner_le {ι : Type*} (b : HilbertBasis ι ℝ E) (x y : E)
    (h : ∀ i, |inner ℝ (b i) x| ≤ |inner ℝ (b i) y|) : ‖x‖ ≤ ‖y‖ := by
  rw [← b.repr.norm_map x, ← b.repr.norm_map y]
  apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
  intro i
  simpa only [b.repr_apply_apply, Real.norm_eq_abs] using h i

private lemma window_mem_iff (T : E →L[ℝ] E) (hT : T.IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hb : ∀ i, T (b i) = a i • b i) (μ r : ℝ) (x : E) :
    x ∈ spectralWindow T μ r ↔ ∀ i, ¬ |a i - μ| < r → inner ℝ (b i) x = 0 := by
  constructor
  · exact fun hx i hi ↦ window_inner_zero T hT b a hb hi hx
  · intro hx
    change x ∈ (spectralWindow T μ r).toSubmodule
    rw [← Submodule.starProjection_eq_self_iff]
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [b.repr_apply_apply, b.repr_apply_apply]
    change inner ℝ (b i) (spectralWindowProjection T μ r x) = inner ℝ (b i) x
    rw [projection_inner T hT b a hb]
    split_ifs with hi
    · rfl
    · exact (hx i hi).symm

omit [CompleteSpace E] in
private lemma diagonal_lower (T : E →L[ℝ] E) (hT : T.IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hb : ∀ i, T (b i) = a i • b i) (lam q : ℝ) (hq : 0 ≤ q)
    (hbound : ∀ i, q ≤ |a i - lam|) (x : E) :
    q * ‖x‖ ≤ ‖T x - lam • x‖ := by
  calc
    q * ‖x‖ = ‖q • x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    _ ≤ ‖T x - lam • x‖ := by
      apply norm_le_of_inner_le b
      intro i
      rw [real_inner_smul_right, inner_sub_right, eigen_inner T hT b a hb,
        real_inner_smul_right, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hq]
      exact mul_le_mul_of_nonneg_right (hbound i) (abs_nonneg _)

omit [CompleteSpace E] in
private lemma window_eigenvalue_close (T S : E →L[ℝ] E) (hT : T.IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hb : ∀ i, T (b i) = a i • b i) {μ r lam : ℝ}
    (hgap : ∀ i, a i = μ ∨ 2 * r ≤ |a i - μ|)
    (hclose : ‖S - T‖ < r) (hlam : |lam - μ| < r) {v : E}
    (hv : v ≠ 0) (heigen : S v = lam • v) : |lam - μ| ≤ ‖S - T‖ := by
  by_contra hbad
  have hε : ‖S - T‖ < |lam - μ| := lt_of_not_ge hbad
  let q := min |lam - μ| r
  have hq : ‖S - T‖ < q := lt_min hε hclose
  have hbound (i : ι) : q ≤ |a i - lam| := by
    rcases hgap i with hi | hi
    · rw [hi, abs_sub_comm]
      exact min_le_left _ _
    · have htri := abs_sub_le (a i) lam μ
      exact (min_le_right _ _).trans (by linarith)
  have hlo := diagonal_lower T hT b a hb lam q (le_trans (norm_nonneg _) hq.le) hbound v
  have hup : ‖T v - lam • v‖ ≤ ‖S - T‖ * ‖v‖ := by
    rw [← heigen, norm_sub_rev]
    exact (S - T).le_opNorm v
  have hn := norm_pos_iff.mpr hv
  exact (mul_lt_mul_of_pos_right hq hn).not_ge (hlo.trans hup)

omit [CompleteSpace E] in
private lemma window_residual (T : E →L[ℝ] E) (hT : T.IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hb : ∀ i, T (b i) = a i • b i) (μ r q : ℝ) (hq : 0 ≤ q)
    (hbound : ∀ i, |a i - μ| < r → |a i - μ| ≤ q)
    {x : E} (hx : x ∈ spectralWindow T μ r) :
    ‖T x - μ • x‖ ≤ q * ‖x‖ := by
  calc
    ‖T x - μ • x‖ ≤ ‖q • x‖ := by
      apply norm_le_of_inner_le b
      intro i
      rw [inner_sub_right, eigen_inner T hT b a hb, real_inner_smul_right,
        real_inner_smul_right, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hq]
      by_cases hi : |a i - μ| < r
      · exact mul_le_mul_of_nonneg_right (hbound i hi) (abs_nonneg _)
      · rw [window_inner_zero T hT b a hb hi hx, abs_zero, mul_zero, mul_zero]
    _ = q * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]

private lemma outside_window_lower (T : E →L[ℝ] E) (hT : T.IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hb : ∀ i, T (b i) = a i • b i) (μ r q : ℝ) (hq : 0 ≤ q)
    (hbound : ∀ i, ¬ |a i - μ| < r → q ≤ |a i - μ|) (x : E) :
    q * ‖x - spectralWindowProjection T μ r x‖ ≤ ‖T x - μ • x‖ := by
  calc
    _ = ‖q • (x - spectralWindowProjection T μ r x)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    _ ≤ ‖T x - μ • x‖ := by
      apply norm_le_of_inner_le b
      intro i
      rw [real_inner_smul_right, inner_sub_right, projection_inner T hT b a hb,
        inner_sub_right, eigen_inner T hT b a hb, real_inner_smul_right, ← sub_mul]
      split_ifs with hi
      · simp only [sub_self, mul_zero, abs_zero]
        exact abs_nonneg _
      · rw [sub_zero, abs_mul, abs_mul, abs_of_nonneg hq]
        exact mul_le_mul_of_nonneg_right (hbound i hi) (abs_nonneg _)

private lemma gap_inside_eq {ι : Type*} (a : ι → ℝ) {μ r : ℝ} (hr : 0 < r)
    (hgap : ∀ i, a i = μ ∨ 2 * r ≤ |a i - μ|) {i : ι} (hi : |a i - μ| < r) :
    a i = μ := by
  rcases hgap i with h | h
  · exact h
  · linarith

omit [CompleteSpace E] in
private lemma window_eq_eigenspace (T : E →L[ℝ] E) (hT : T.IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hb : ∀ i, T (b i) = a i • b i) {μ r : ℝ} (hr : 0 < r)
    (hgap : ∀ i, a i = μ ∨ 2 * r ≤ |a i - μ|) :
    (spectralWindow T μ r).toSubmodule = Module.End.eigenspace T.toLinearMap μ := by
  ext x
  constructor
  · intro hx
    apply Module.End.mem_eigenspace_iff.mpr
    change T x = μ • x
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have h := window_residual T hT b a hb μ r 0 (le_refl _) (fun i hi ↦ by
      rw [gap_inside_eq a hr hgap hi, sub_self, abs_zero]) hx
    simpa only [zero_mul] using h
  · intro hx
    change x ∈ (⨆ ν : {ν : ℝ // |ν - μ| < r},
      Module.End.eigenspace T.toLinearMap (ν : ℝ)).topologicalClosure
    apply Submodule.le_topologicalClosure
    exact Submodule.mem_iSup_of_mem ⟨μ, by simpa using hr⟩ hx

private lemma finite_dimensional_window (T : E →L[ℝ] E) (hTc : IsCompactOperator T)
    (hT : T.IsSymmetric) {μ r : ℝ} (hrμ : r < μ) :
    FiniteDimensional ℝ (spectralWindow T μ r) := by
  classical
  let A := {ν : ℝ | Module.End.HasEigenvalue T.toLinearMap ν ∧ |ν - μ| < r}
  have hA : A.Finite := by
    apply (finite_eigenvalues_away_from_zero T hTc hT (sub_pos.mpr hrμ)).subset
    intro ν hν
    refine ⟨hν.1, ?_⟩
    have hlow := (abs_lt.mp hν.2).1
    exact le_abs_self ν |>.trans' (by linarith)
  let : Finite A := hA.to_subtype
  have hfin (ν : A) : FiniteDimensional ℝ (Module.End.eigenspace T.toLinearMap (ν : ℝ)) := by
    apply ContinuousLinearMap.finite_dimensional_eigenspace hTc (ν : ℝ)
    have hlow := (abs_lt.mp ν.property.2).1
    linarith
  let (ν : A) : FiniteDimensional ℝ (Module.End.eigenspace T.toLinearMap (ν : ℝ)) := hfin ν
  have hsup : (⨆ ν : {ν : ℝ // |ν - μ| < r}, Module.End.eigenspace T.toLinearMap (ν : ℝ)) =
      ⨆ ν : A, Module.End.eigenspace T.toLinearMap (ν : ℝ) := by
    apply le_antisymm
    · apply iSup_le
      intro ν
      by_cases he : Module.End.HasEigenvalue T.toLinearMap (ν : ℝ)
      · exact le_iSup_of_le ⟨ν, he, ν.property⟩ le_rfl
      · have hz : Module.End.eigenspace T.toLinearMap (ν : ℝ) = ⊥ := by
          simpa only [Module.End.hasEigenvalue_iff, not_not] using he
        rw [hz]
        exact bot_le
    · apply iSup_le
      intro ν
      exact le_iSup_of_le ⟨ν, ν.property.2⟩ le_rfl
  have hclosed := (⨆ ν : A, Module.End.eigenspace T.toLinearMap (ν : ℝ)).closed_of_finiteDimensional
  change FiniteDimensional ℝ
    (⨆ ν : {ν : ℝ // |ν - μ| < r}, Module.End.eigenspace T.toLinearMap (ν : ℝ)).topologicalClosure
  rw [hsup, hclosed.submodule_topologicalClosure_eq]
  infer_instance

private lemma window_leak (T S : E →L[ℝ] E) (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    {ι κ : Type*} (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hb : ∀ i, T (b i) = a i • b i) (c : HilbertBasis κ ℝ E) (d : κ → ℝ)
    (hc : ∀ i, S (c i) = d i • c i) {μ r : ℝ} (hr : 0 < r)
    (hgap : ∀ i, a i = μ ∨ 2 * r ≤ |a i - μ|)
    (hclose : ‖S - T‖ < r) :
    (∀ x ∈ spectralWindow T μ r,
      ‖x - spectralWindowProjection S μ r x‖ ≤ (‖S - T‖ / r) * ‖x‖) ∧
    (∀ x ∈ spectralWindow S μ r,
      ‖x - spectralWindowProjection T μ r x‖ ≤ (‖S - T‖ / r) * ‖x‖) := by
  constructor
  · intro x hx
    have hxT : T x = μ • x := Module.End.mem_eigenspace_iff.mp (by
      rw [← window_eq_eigenspace T hT b a hb hr hgap]
      exact hx)
    have hlo := outside_window_lower S hS c d hc μ r r hr.le
      (fun i hi ↦ le_of_not_gt hi) x
    have hup : ‖S x - μ • x‖ ≤ ‖S - T‖ * ‖x‖ := by
      rw [← hxT]
      exact (S - T).le_opNorm x
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hr).mpr
    nlinarith [hlo.trans hup]
  · intro x hx
    have hlo := outside_window_lower T hT b a hb μ r (2 * r) (by positivity)
      (fun i hi ↦ by
        rcases hgap i with h | h
        · exact False.elim (hi (by simpa only [h, sub_self, abs_zero] using hr))
        · exact h) x
    have hres := window_residual S hS c d hc μ r ‖S - T‖ (norm_nonneg _)
      (fun i hi ↦ window_eigenvalue_close T S hT b a hb hgap hclose hi
        (c.orthonormal.ne_zero i) (hc i)) hx
    have hup : ‖T x - μ • x‖ ≤ 2 * (‖S - T‖ * ‖x‖) := by
      calc
        _ = ‖(T - S) x + (S x - μ • x)‖ := by congr 1; simp only [sub_apply]; abel
        _ ≤ ‖(T - S) x‖ + ‖S x - μ • x‖ := norm_add_le _ _
        _ ≤ ‖T - S‖ * ‖x‖ + ‖S - T‖ * ‖x‖ := add_le_add ((T - S).le_opNorm x) hres
        _ = _ := by rw [norm_sub_rev]; ring
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hr).mpr
    nlinarith [hlo.trans hup]

private lemma projection_norm_le (F G : ClosedSubmodule ℝ E) {q : ℝ} (hq : 0 ≤ q)
    (hFG : ∀ x ∈ F, ‖x - G.starProjection x‖ ≤ q * ‖x‖)
    (hGF : ∀ x ∈ G, ‖x - F.starProjection x‖ ≤ q * ‖x‖) :
    ‖G.starProjection - F.starProjection‖ ≤ 2 * q := by
  let P := F.starProjection
  let Q := G.starProjection
  have hP : P.adjoint = P := F.toSubmodule.starProjection_isSymmetric.clm_adjoint_eq
  have hQ : Q.adjoint = Q := G.toSubmodule.starProjection_isSymmetric.clm_adjoint_eq
  have hA : ‖((1 : E →L[ℝ] E) - Q).comp P‖ ≤ q := by
    apply ContinuousLinearMap.opNorm_le_bound _ hq
    intro x
    change ‖P x - Q (P x)‖ ≤ q * ‖x‖
    exact (hFG (P x) (F.toSubmodule.starProjection_apply_mem x)).trans
      (mul_le_mul_of_nonneg_left (F.toSubmodule.norm_starProjection_apply_le x) hq)
  have hB : ‖((1 : E →L[ℝ] E) - P).comp Q‖ ≤ q := by
    apply ContinuousLinearMap.opNorm_le_bound _ hq
    intro x
    change ‖Q x - P (Q x)‖ ≤ q * ‖x‖
    exact (hGF (Q x) (G.toSubmodule.starProjection_apply_mem x)).trans
      (mul_le_mul_of_nonneg_left (G.toSubmodule.norm_starProjection_apply_le x) hq)
  have hid : Q - P = (((1 : E →L[ℝ] E) - P).comp Q).adjoint -
      ((1 : E →L[ℝ] E) - Q).comp P := by
    rw [ContinuousLinearMap.adjoint_comp, map_sub, ContinuousLinearMap.adjoint_one, hP, hQ]
    ext x
    simp only [sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, map_sub]
    abel
  calc
    _ = ‖Q - P‖ := rfl
    _ ≤ ‖(((1 : E →L[ℝ] E) - P).comp Q).adjoint‖ + ‖((1 : E →L[ℝ] E) - Q).comp P‖ := by
      rw [hid]
      exact norm_sub_le _ _
    _ = ‖((1 : E →L[ℝ] E) - P).comp Q‖ + ‖((1 : E →L[ℝ] E) - Q).comp P‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ q + q := add_le_add hB hA
    _ = 2 * q := by ring

private lemma projection_injective (F G : ClosedSubmodule ℝ E) {q : ℝ} (hq : q < 1)
    (hFG : ∀ x ∈ F, ‖x - G.starProjection x‖ ≤ q * ‖x‖) :
    Function.Injective (G.orthogonalProjectionOnto.toLinearMap.comp F.toSubmodule.subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  have hzero : G.starProjection (x : E) = 0 := congrArg Subtype.val hx
  have hnorm := hFG (x : E) x.property
  rw [hzero, sub_zero] at hnorm
  have hn : ‖(x : E)‖ = 0 := by nlinarith [norm_nonneg (x : E)]
  exact norm_eq_zero.mp hn

set_option maxHeartbeats 1000000 in
/-- Norm perturbation preserves the positive isolated spectral window dimension
and controls its actual orthogonal projection by `2 / r` times the perturbation. -/
theorem spectralWindow_stability {ι κ : Type*} (T S : E →L[ℝ] E)
    (hTc : IsCompactOperator T) (hSc : IsCompactOperator S)
    (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (b : HilbertBasis ι ℝ E) (a : ι → ℝ) (hb : ∀ i, T (b i) = a i • b i)
    (c : HilbertBasis κ ℝ E) (d : κ → ℝ) (hc : ∀ i, S (c i) = d i • c i)
    {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) (hrμ : 2 * r < μ)
    (hEigen : Module.End.HasEigenvalue T.toLinearMap μ)
    (hgap : ∀ i, a i = μ ∨ 2 * r ≤ |a i - μ|)
    (hclose : ‖S - T‖ < r / 2) :
    FiniteDimensional ℝ (spectralWindow S μ r) ∧
    0 < Module.finrank ℝ (spectralWindow S μ r) ∧
    Module.finrank ℝ (spectralWindow S μ r) =
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) ∧
    ‖spectralWindowProjection S μ r - spectralWindowProjection T μ r‖ ≤
      (2 / r) * ‖S - T‖ := by
  let F := spectralWindow T μ r
  let G := spectralWindow S μ r
  have hrμ' : r < μ := by linarith
  let : FiniteDimensional ℝ (Module.End.eigenspace T.toLinearMap μ) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hTc μ hμ.ne'
  let : FiniteDimensional ℝ F := by
    change FiniteDimensional ℝ (spectralWindow T μ r).toSubmodule
    rw [window_eq_eigenspace T hT b a hb hr hgap]
    infer_instance
  let : FiniteDimensional ℝ G := finite_dimensional_window S hSc hS hrμ'
  have hclose' : ‖S - T‖ < r := hclose.trans (by linarith)
  obtain ⟨hFG, hGF⟩ := window_leak T S hT hS b a hb c d hc hr hgap hclose'
  have hq : ‖S - T‖ / r < 1 := (div_lt_one hr).mpr hclose'
  have hd₁ : Module.finrank ℝ F ≤ Module.finrank ℝ G :=
    LinearMap.finrank_le_finrank_of_injective (projection_injective F G hq hFG)
  have hd₂ : Module.finrank ℝ G ≤ Module.finrank ℝ F :=
    LinearMap.finrank_le_finrank_of_injective (projection_injective G F hq hGF)
  have hd : Module.finrank ℝ G = Module.finrank ℝ F := le_antisymm hd₂ hd₁
  have hbase : Module.finrank ℝ F =
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) := by
    change Module.finrank ℝ (spectralWindow T μ r).toSubmodule = _
    rw [window_eq_eigenspace T hT b a hb hr hgap]
  have hnontrivial : Nontrivial F := by
    apply Submodule.nontrivial_iff_ne_bot.mpr
    change (spectralWindow T μ r).toSubmodule ≠ ⊥
    rw [window_eq_eigenspace T hT b a hb hr hgap]
    exact Module.End.hasEigenvalue_iff.mp hEigen
  refine ⟨inferInstance, ?_, hd.trans hbase, ?_⟩
  · rw [hd]
    exact Module.finrank_pos_iff.mpr hnontrivial
  · have hproj := projection_norm_le F G (div_nonneg (norm_nonneg _) hr.le) hFG hGF
    calc
      _ ≤ 2 * (‖S - T‖ / r) := hproj
      _ = (2 / r) * ‖S - T‖ := by ring

open Filter in
open scoped Topology in
/-- Norm convergence of actual compact symmetric operators implies operator-norm
convergence of their actual isolated finite-window projections. -/
theorem tendsto_spectralWindowProjection {α ι : Type*} {l : Filter α}
    (T : E →L[ℝ] E) (S : α → E →L[ℝ] E)
    (hTc : IsCompactOperator T) (hSc : ∀ x, IsCompactOperator (S x))
    (hT : T.IsSymmetric) (hS : ∀ x, (S x).IsSymmetric)
    (b : HilbertBasis ι ℝ E) (a : ι → ℝ) (hb : ∀ i, T (b i) = a i • b i)
    (κ : α → Type*) (c : ∀ x, HilbertBasis (κ x) ℝ E) (d : ∀ x, κ x → ℝ)
    (hc : ∀ x i, S x (c x i) = d x i • c x i)
    {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) (hrμ : 2 * r < μ)
    (hEigen : Module.End.HasEigenvalue T.toLinearMap μ)
    (hgap : ∀ i, a i = μ ∨ 2 * r ≤ |a i - μ|)
    (hlim : Tendsto S l (𝓝 T)) :
    Tendsto (fun x ↦ spectralWindowProjection (S x) μ r) l
      (𝓝 (spectralWindowProjection T μ r)) := by
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hsmall : ∀ᶠ x in l, ‖S x - T‖ < r / 2 :=
    hn.eventually (gt_mem_nhds (by positivity))
  have hbound : ∀ᶠ x in l,
      ‖spectralWindowProjection (S x) μ r - spectralWindowProjection T μ r‖ ≤
        (2 / r) * ‖S x - T‖ := by
    filter_upwards [hsmall] with x hx
    exact (spectralWindow_stability T (S x) hTc (hSc x) hT (hS x)
      b a hb (c x) (d x) (hc x) hμ hr hrμ hEigen hgap hx).2.2.2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
  simpa only [mul_zero] using hn.const_mul (2 / r)

end CriticalPoint
