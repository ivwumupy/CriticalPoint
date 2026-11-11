module

public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# A rank-one projection determined by a unit fixed vector

On a two-dimensional real inner-product space, a symmetric continuous linear
map of trace one that fixes a unit vector `n` is the orthogonal projection
onto `n`: it sends `z` to `inner ℝ n z • n`. Idempotence is not needed as an
extra hypothesis, and finite-dimensionality is obtained from the dimension
equality rather than assumed separately.

Extend `n` to an orthonormal basis `(n,e)` using the one-dimensional orthogonal
complement of its span. Symmetry forces the `n` component of `A e` to vanish;
trace one and `A n = n` force its `e` component to vanish. Expanding an
arbitrary vector in this basis gives the result.

Source: Gu–Yau, §5.3, Proposition 5.5, the identification `Q∞ = n ⊗ n` after
normalizing `Q∞ Y`. In that geometric application idempotence supplies the
fixed-vector hypothesis. This module supplies only the independent pointwise
linear algebra, without any manifold, smoothness, or local-frame assumptions.
-/

@[expose] public section

noncomputable section
namespace CriticalPoint

private lemma exists_pair_basis_of_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.finrank ℝ E = 2) (n : E)
    (hn : inner ℝ n n = 1) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ E, b 0 = n := by
  have hn0 : n ≠ 0 := by
    intro hz
    simp [hz] at hn
  let : Fact (Module.finrank ℝ E = 1 + 1) := ⟨hdim⟩
  let bperp := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (E := E) 1 hn0
  let e : E := bperp 0
  have he : inner ℝ e e = 1 := by
    have heNorm : ‖e‖ = 1 := bperp.orthonormal.1 0
    rw [real_inner_self_eq_norm_sq, heNorm]
    simp
  have hne : inner ℝ n e = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bperp 0).property
  let f : Fin 2 → E := ![n, e]
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · exact hn
    · exact hne
    · exact (real_inner_comm e n).symm.trans hne
    · exact he
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    rw [hf.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hdim])]
  refine ⟨OrthonormalBasis.mk hf hsp, ?_⟩
  simp [OrthonormalBasis.coe_mk, f]

/-- In real dimension two, a symmetric trace-one map fixing a unit vector is
orthogonal projection onto that vector. No idempotence hypothesis is needed. -/
theorem rankOneProjection_apply_of_unit_fixed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.finrank ℝ E = 2)
    (A : E →L[ℝ] E)
    (hsym : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (htrace : LinearMap.trace ℝ E A.toLinearMap = 1)
    (n : E) (hn : inner ℝ n n = 1) (hAn : A n = n) (z : E) :
    A z = inner ℝ n z • n := by
  obtain ⟨b, hbn⟩ := exists_pair_basis_of_unit hdim n hn
  have hnb : inner ℝ n (b 1) = 0 := by
    simpa only [hbn] using b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have hA1n : inner ℝ n (A (b 1)) = 0 := by
    rw [← hsym n (b 1), hAn, hnb]
  have hdiag : LinearMap.trace ℝ E A.toLinearMap =
      inner ℝ n (A n) + inner ℝ (b 1) (A (b 1)) := by
    simpa [Fin.sum_univ_two, hbn] using LinearMap.trace_eq_sum_inner A.toLinearMap b
  have hA1 : inner ℝ (b 1) (A (b 1)) = 0 := by
    rw [htrace, hAn, hn] at hdiag
    linarith
  have hAe : A (b 1) = 0 := by
    have h := b.sum_repr' (A (b 1))
    simpa only [Fin.sum_univ_two, hbn, hA1n, hA1, zero_smul, zero_add] using h.symm
  have hz : inner ℝ n z • n + inner ℝ (b 1) z • b 1 = z := by
    simpa only [Fin.sum_univ_two, hbn] using b.sum_repr' z
  calc
    A z = A (inner ℝ n z • n + inner ℝ (b 1) z • b 1) := congrArg A hz.symm
    _ = inner ℝ n z • n := by
      simp only [map_add, map_smul, hAn, hAe, smul_zero, add_zero]

end CriticalPoint
