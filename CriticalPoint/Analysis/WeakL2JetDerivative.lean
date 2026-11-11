module

public import CriticalPoint.Analysis.WeakL2Jet
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Original weak derivatives inherit actual L2 jets

Suppose the original scalar `u` has an actual L2 weak jet through order `n+1`
on an open finite-dimensional real Hilbert domain. If another actual L2 function
`w` satisfies the genuine compact-test weak derivative identity for `u` in a
standard orthonormal basis direction, then the original `w` has an order `n`
weak jet with exactly the same bound. No derivative representation or
almost-everywhere identification of `w` is assumed.

Extract the chosen child derivative from the original jet. Both it and `w` are
locally integrable by their L2 membership. Their original weak identities give
equality of all actual compact-test pairings. Support containment identifies
the restricted pairings with the full integrals required by the native
open-domain fundamental lemma. That lemma identifies the two original functions
almost everywhere on the domain, and weak-jet congruence transfers the child jet
to `w` without changing its norm bound or any higher weak identity.

This is standard uniqueness of distributional derivatives, used to identify the
original gradient and Hessian components in the genuine local elliptic Sobolev
bootstrap supporting the geometric regularity behind Gu–Yau,
`critical-points.pdf`, Theorem 1.2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CriticalPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An original L2 weak derivative of a function with an order `n+1` weak jet
inherits the actual order `n` jet with the same bound. -/
theorem HasL2WeakJet.weak_derivative
    {U : TopologicalSpace.Opens E} {n : ℕ} {u w : E → ℝ} {C : ℝ}
    (h : HasL2WeakJet U (n + 1) u C) (hw : MemLp w 2 (volume.restrict U))
    (i : Fin (Module.finrank ℝ E))
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x (stdOrthonormalBasis ℝ E i)) =
        -(∫ x in U, w x * ψ x)) :
    HasL2WeakJet U n w C := by
  obtain ⟨_, _, _, d, hd, hid⟩ := h
  have hdi : LocallyIntegrableOn (d i) (U : Set E) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hd i).memLp.locallyIntegrable (by norm_num))
  have hwi : LocallyIntegrableOn w (U : Set E) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hw.locallyIntegrable (by norm_num))
  have hae : ∀ᵐ x ∂volume, x ∈ U → (d i - w) x = 0 := by
    apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hdi.sub hwi)
    intro κ hκ hκc hκU
    let ψ : TestFunction U ℝ ⊤ := ⟨κ, hκ, hκc, hκU⟩
    have hdψ : Integrable (fun x ↦ ψ x * d i x) volume := by
      simpa only [smul_eq_mul] using ψ.integrable_smul hdi
    have hwψ : Integrable (fun x ↦ ψ x * w x) volume := by
      simpa only [smul_eq_mul] using ψ.integrable_smul hwi
    have hidw : (∫ x in U, d i x * ψ x) = ∫ x in U, w x * ψ x :=
      neg_inj.mp ((hid i ψ).symm.trans (hweak ψ))
    have hIntD : (∫ x in U, d i x * ψ x) = ∫ x, d i x * ψ x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : ψ x = 0 := ψ.zero_on_compl hx
      rw [hz, mul_zero]
    have hIntW : (∫ x in U, w x * ψ x) = ∫ x, w x * ψ x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : ψ x = 0 := ψ.zero_on_compl hx
      rw [hz, mul_zero]
    rw [hIntD, hIntW] at hidw
    change (∫ x, ψ x * (d i x - w x)) = 0
    simp_rw [mul_sub]
    rw [integral_sub hdψ hwψ, sub_eq_zero]
    simpa only [mul_comm] using hidw
  apply (hd i).congr
  filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).mpr hae] with x hx
  exact sub_eq_zero.mp hx

end CriticalPoint
