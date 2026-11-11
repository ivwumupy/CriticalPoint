module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.GroupWithZero.Indicator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A nonscalar compression from a genuine quadratic weight

For real L4 functions `u,v` on an arbitrary measure space, with genuinely
integrable `u²` of positive integral, one of the polynomial weights `u*v` or
`u²` makes their actual weighted two-by-two Gram matrix nonscalar. Every one
of its four degree-four entry integrands is integrable. A scalar matrix means
the diagonal matrix `Matrix.scalar (Fin 2) c`, not a constant-entry matrix.
No finite-measure assumption, test-separation principle, unique continuation,
orthogonality, or nonscalar-compression premise is required.

Hölder with exponents4,4,2 and2,2,1 proves every product's integrability.
Positive square mass gives positive fourth-power mass because nonzero powers
have the same support. If `∫u²v²>0`, the weight `u*v` gives a nonzero
off-diagonal. Otherwise that nonnegative integral is zero and the weight `u²`
gives distinct diagonal entries `∫u⁴>0` and `∫u²v²=0`.

Source role: the nonscalar compressed conformal variation in the Uhlenbeck
spectral-genericity route used by Gu–Yau, `critical-points.pdf`, Theorem1.2.
For smooth eigenfunctions these polynomial weights are actual smooth scalar
conformal directions. This is general-measure analysis at its lowest layer,
not a replacement geometric volume or a proof of eigenbranch perturbation,
the compressed-operator derivative, spectral splitting, or genericity.
-/

@[expose] public section

open MeasureTheory

namespace CriticalPoint
variable {α : Type*} [MeasurableSpace α]

/-- The actual weighted Gram matrix of the ordered function pair `u,v`. -/
noncomputable def quadraticCompression (μ : Measure α) (u v φ : α → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j ↦ ∫ x, φ x * ![u, v] i x * ![u, v] j x ∂μ)

private theorem quadraticCompression_four_integrable {μ : Measure α}
    {f g h k : α → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ)
    (hh : MemLp h 4 μ) (hk : MemLp k 4 μ) :
    Integrable (fun x ↦ (f x * g x) * h x * k x) μ := by
  let : ENNReal.HolderTriple 4 4 2 := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
    norm_num [ENNReal.toReal_add]
  have hfg : MemLp (f * g) 2 μ := hf.mul hg
  have hhk : MemLp (h * k) 2 μ := hh.mul hk
  convert hfg.integrable_mul hhk using 1
  funext x
  simp only [Pi.mul_apply]
  ring

private theorem quadraticCompression_fourth_mass_pos {μ : Measure α} {u : α → ℝ}
    (hu₂ : Integrable (fun x ↦ u x ^ 2) μ)
    (hu₄ : Integrable (fun x ↦ u x ^ 4) μ)
    (hmass : 0 < ∫ x, u x ^ 2 ∂μ) : 0 < ∫ x, u x ^ 4 ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ by positivity) hu₄,
    Function.support_pow u (by decide)]
  have h := (integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg (u x)) hu₂).mp hmass
  simpa only [Function.support_pow u (by decide : 2 ≠ 0)] using h

/-- One of `u*v` or `u²` has a genuinely integrable, nonscalar weighted Gram
matrix. Both functions are L4 and the actual L2 mass of `u` is positive. -/
theorem exists_nonscalar_quadratic_weight {μ : Measure α} {u v : α → ℝ}
    (hu₄ : MemLp u 4 μ) (hv₄ : MemLp v 4 μ)
    (hu₂ : Integrable (fun x ↦ u x ^ 2) μ) (hmass : 0 < ∫ x, u x ^ 2 ∂μ) :
    ∃ φ : α → ℝ,
      (φ = (fun x ↦ u x * v x) ∨ φ = (fun x ↦ u x ^ 2)) ∧
      (∀ i j : Fin 2, Integrable (fun x ↦ φ x * ![u, v] i x * ![u, v] j x) μ) ∧
      ∀ c : ℝ, quadraticCompression μ u v φ ≠ Matrix.scalar (Fin 2) c := by
  have hpair : ∀ i : Fin 2, MemLp (![u, v] i) 4 μ := by
    intro i
    fin_cases i <;> assumption
  have hUV (i j : Fin 2) :
      Integrable (fun x ↦ (u x * v x) * ![u, v] i x * ![u, v] j x) μ :=
    quadraticCompression_four_integrable hu₄ hv₄ (hpair i) (hpair j)
  have hUU (i j : Fin 2) :
      Integrable (fun x ↦ (u x * u x) * ![u, v] i x * ![u, v] j x) μ :=
    quadraticCompression_four_integrable hu₄ hu₄ (hpair i) (hpair j)
  have hfour : Integrable (fun x ↦ u x ^ 4) μ := by
    convert quadraticCompression_four_integrable hu₄ hu₄ hu₄ hu₄ using 1
    funext x
    ring
  have hfourpos := quadraticCompression_fourth_mass_pos hu₂ hfour hmass
  by_cases hcross : 0 < ∫ x, u x ^ 2 * v x ^ 2 ∂μ
  · refine ⟨fun x ↦ u x * v x, Or.inl rfl, hUV, ?_⟩
    intro c hc
    have hentry : quadraticCompression μ u v (fun x ↦ u x * v x) 0 1 =
        ∫ x, u x ^ 2 * v x ^ 2 ∂μ := by
      change (∫ x, (u x * v x) * u x * v x ∂μ) = _
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x ↦ by ring)
    have hz : quadraticCompression μ u v (fun x ↦ u x * v x) 0 1 = 0 := by
      rw [hc]
      simp
    exact hcross.ne' (hentry.symm.trans hz)
  · have hzero : (∫ x, u x ^ 2 * v x ^ 2 ∂μ) = 0 :=
      le_antisymm (le_of_not_gt hcross)
        (integral_nonneg (fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine ⟨fun x ↦ u x ^ 2, Or.inr rfl, ?_, ?_⟩
    · intro i j
      simpa only [pow_two] using hUU i j
    · intro c hc
      have hentry₀ : quadraticCompression μ u v (fun x ↦ u x ^ 2) 0 0 =
          ∫ x, u x ^ 4 ∂μ := by
        change (∫ x, u x ^ 2 * u x * u x ∂μ) = _
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x ↦ by ring)
      have hentry₁ : quadraticCompression μ u v (fun x ↦ u x ^ 2) 1 1 =
          ∫ x, u x ^ 2 * v x ^ 2 ∂μ := by
        change (∫ x, u x ^ 2 * v x * v x ∂μ) = _
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x ↦ by ring)
      have hdiag : quadraticCompression μ u v (fun x ↦ u x ^ 2) 0 0 =
          quadraticCompression μ u v (fun x ↦ u x ^ 2) 1 1 := by
        rw [hc]
        simp
      exact hfourpos.ne' (hentry₀.symm.trans (hdiag.trans (hentry₁.trans hzero)))

end CriticalPoint
