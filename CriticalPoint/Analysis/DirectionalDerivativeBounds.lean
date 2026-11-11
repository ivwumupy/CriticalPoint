module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Actual iterated derivative bounds imply recursive directional bounds

For a real normed-space function, `HasBoundedDirectionalDerivatives U b n f M`
means that the original function and all successive directional derivatives of
length at most `n` along vectors from `b` have pointwise norm at most `M` on `U`.
Each successor uses the actual Frechet derivative of the preceding function.

On an open set, a smooth original function whose native iterated Frechet
derivatives of orders at most `n` have norm at most `M` satisfies this predicate
for every family of vectors of norm at most one. The same bound is preserved:
evaluation at each direction contracts the iterated derivative norm, and the
native currying isometry identifies the iterated derivative of `fderiv f` with
the next iterated derivative of `f`. Openness keeps these derivative functions
smooth, so induction applies to the original derivatives at every stage.
No inner product, finite dimension, completeness or basis hypothesis is needed.

This is standard coefficient-derivative bookkeeping for the automatic interior
elliptic Sobolev estimates in the geometric regularity underlying Gu–Yau,
`critical-points.pdf`, Theorem 1.2. No recursive derivative bound, weak regularity
or convergence package is supplied as an assumption.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Set
open scoped ContDiff

namespace CriticalPoint
variable {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The original function and every successive actual derivative in the given
directions, to order `n`, have pointwise norm at most `M` on `U`. -/
def HasBoundedDirectionalDerivatives (U : Set E) (b : I → E) :
    ℕ → (E → F) → ℝ → Prop
  | 0, f, M => ∀ x ∈ U, ‖f x‖ ≤ M
  | n + 1, f, M => (∀ x ∈ U, ‖f x‖ ≤ M) ∧
      ∀ i, HasBoundedDirectionalDerivatives U b n (fun x ↦ fderiv ℝ f x (b i)) M

/-- Actual native iterated Frechet derivative bounds give the same recursive
bound for all successive derivatives along vectors of norm at most one. -/
theorem hasBoundedDirectionalDerivatives_of_iteratedFDeriv
    {U : Set E} {b : I → E} {n : ℕ} {f : E → F} {M : ℝ}
    (hU : IsOpen U) (hb : ∀ i, ‖b i‖ ≤ 1) (hf : ContDiffOn ℝ ∞ f U)
    (hbound : ∀ k ≤ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k f x‖ ≤ M) :
    HasBoundedDirectionalDerivatives U b n f M := by
  induction n generalizing f with
  | zero =>
      intro x hx
      simpa only [norm_iteratedFDeriv_zero] using hbound 0 le_rfl x hx
  | succ n ih =>
      refine ⟨?_, fun i ↦ ?_⟩
      · intro x hx
        simpa only [norm_iteratedFDeriv_zero] using hbound 0 (Nat.zero_le _) x hx
      · have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
          hf.fderiv_of_isOpen hU (by simp)
        apply ih (hdf.clm_apply contDiffOn_const)
        intro k hk x hx
        calc
          ‖iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ f x (b i)) x‖ ≤
              ‖b i‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖ :=
            norm_iteratedFDeriv_clm_apply_const (hdf.contDiffAt (hU.mem_nhds hx)) (by simp)
          _ ≤ 1 * ‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖ :=
            mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖ := one_mul _
          _ = ‖iteratedFDeriv ℝ (k + 1) f x‖ := norm_iteratedFDeriv_fderiv
          _ ≤ M := hbound (k + 1) (Nat.succ_le_succ hk) x hx

end CriticalPoint
