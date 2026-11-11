module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# An invertible first derivative isolates its own fiber

If `f : E → F` has an actual Fréchet derivative `A : E ≃L[ℝ] F` at `x`, then
`x` is isolated in the fiber of `f x`: near `x`, the equality `f y = f x`
forces `y = x`. The real normed spaces may be trivial or infinite-dimensional;
no completeness, inner product, or regularity away from `x` is required.
This does not assert that `f` is injective on a whole neighborhood.

Mathlib's `HasFDerivAt.eventually_ne` already derives punctured-neighborhood
fiber separation from the actual derivative's little-o remainder and an
anti-Lipschitz derivative. The continuous linear equivalence supplies that
anti-Lipschitz estimate through its genuine continuous inverse. Rewriting the
punctured-neighborhood statement and taking its contrapositive gives precisely
the own-fiber assertion, without a strict derivative or inverse function theorem.

Source role: the elementary local isolation of Morse critical points used in
Gu–Yau, `critical-points.pdf`, Proposition 2.2 and the finite-critical-set
arguments. The actual recentered gradient/Hessian derivative supplies `A` in
that application; no coordinate trivialization is assumed to be isometric.
-/

public section

open Filter Set
open scoped Topology

namespace CriticalPoint

/-- Pointwise differentiability with a continuous-linear-equivalence derivative
isolates the base point in its own fiber, without neighborhood injectivity. -/
theorem eventually_eq_of_hasFDerivAt_equiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (A : E ≃L[ℝ] F)
    (hf : HasFDerivAt f (A : E →L[ℝ] F) x) :
    ∀ᶠ y in 𝓝 x, f y = f x → y = x := by
  have h := hf.eventually_ne (c := f x) ⟨_, A.antilipschitzWith⟩
  simpa only [mem_compl_iff, mem_singleton_iff, not_imp_not] using
    eventually_nhdsWithin_iff.mp h

end CriticalPoint
