module

public import Mathlib.Analysis.Distribution.Sobolev

/-!
# Two Sobolev orders from the Euclidean distributional Laplacian

On a finite-dimensional real inner-product space, a tempered distribution `u`
whose native distributional Laplacian `Δ u` has the same Sobolev order `s` as
`u` belongs to the native Sobolev space of order `s + 2`. The codomain can be
any complete complex normed space, in particular a complex Hilbert space.
No inverse operator or prior regularity is assumed.

The proof first identifies the native order-two Bessel potential with
`u - ((2 * π) ^ 2)⁻¹ • Δ u`. This coefficient comes from Mathlib's Fourier
normalization: the Laplacian has symbol `-(2 * π) ^ 2 * ‖ξ‖ ^ 2`, while the
order-two Bessel potential has symbol `1 + ‖ξ‖ ^ 2`. Native Sobolev subtraction
and scalar multiplication preserve order `s`; the native Bessel potential
order-shift theorem then gives `s + 2`.

This is global constant-coefficient Euclidean infrastructure for the scalar
elliptic-regularity step of the geometric spectral realization used in Gu–Yau,
`critical-points.pdf`, Theorem 1.2. It does not assert local regularity for a
variable-coefficient operator or for the actual surface Laplacian. The Bessel
potential definitions and Fourier multiplier identities are those of Mathlib's
`Analysis.Distribution.Sobolev` and `Analysis.Distribution.FourierMultiplier`;
the Sobolev source cites Taylor, *Partial Differential Equations 1*, and McLean,
*Strongly Elliptic Systems and Boundary Integral Equations*.
-/

@[expose] public section

open FourierTransform TemperedDistribution
open scoped SchwartzMap Laplacian Real

noncomputable section
namespace CriticalPoint

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The native Bessel potential of order two is the correctly normalized shifted
Euclidean distributional Laplacian. This identity does not require completeness. -/
theorem besselPotential_two_eq (u : 𝓢'(E, F)) :
    besselPotential E F 2 u =
      u - ((2 * π : ℝ) ^ 2)⁻¹ • (Δ u) := by
  rw [besselPotential, laplacian_eq_fourierMultiplierCLM, smul_smul]
  have hc : ((2 * π : ℝ) ^ 2)⁻¹ * -(2 * π) ^ 2 = -1 := by
    field_simp [Real.pi_ne_zero]
  rw [hc, neg_one_smul, sub_neg_eq_add]
  have hsymbol : (fun x : E ↦ Complex.ofReal ((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2))) =
      (fun _ ↦ (1 : ℂ)) + (fun x ↦ Complex.ofReal (‖x‖ ^ 2)) := by
    funext x
    norm_num
  rw [hsymbol, fourierMultiplierCLM_apply,
    smulLeftCLM_add (by fun_prop) (by fun_prop)]
  simp [fourierMultiplierCLM_apply]

variable [CompleteSpace F]

/-- If a tempered distribution and its actual Euclidean Laplacian have native
Sobolev order `s`, the distribution has native Sobolev order `s + 2`. -/
theorem memSobolev_add_two_of_laplacian {s : ℝ} {u : 𝓢'(E, F)}
    (hu : MemSobolev s 2 u) (hΔu : MemSobolev s 2 (Δ u)) :
    MemSobolev (s + 2) 2 u := by
  have h := hu.sub (hΔu.smul (((2 * π : ℝ) ^ 2)⁻¹ : ℂ))
  have hB : MemSobolev s 2 (besselPotential E F 2 u) := by
    rw [besselPotential_two_eq]
    simpa only [← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_pow] using h
  simpa only [add_comm] using memSobolev_besselPotential_iff.mp hB

end CriticalPoint
