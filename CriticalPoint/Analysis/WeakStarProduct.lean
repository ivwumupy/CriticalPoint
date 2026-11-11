module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Tactic.Ring

/-!
# Weak-star / strong-L1 product pairings

Let `Fseq` be uniformly a.e.-bounded measurable fields in a real inner-product
space, converging against every integrable vector test to a bounded measurable
field `F`. If integrable real functions `vseq` converge to `v` in L1, then their
weighted pairings against every bounded measurable vector test `ψ` converge:
`∫ vseq j * ⟪Fseq j, ψ⟫ → ∫ v * ⟪F, ψ⟫`.

The measure is arbitrary. Neither finite measure nor integrability of `ψ` is
assumed, and the vector space need not be finite-dimensional or complete.
Measurability is stated a.e.-strongly; bounds are finite nonnegative constants.
The limit field's measurable/bounded data are explicit, not inferred through a
quotient-space representation of weak-star convergence.

Cauchy–Schwarz and bounded-product integrability justify every scalar integral
and the fixed vector test `v • ψ`. Split the moving-scalar error from the fixed
weak-star test. The former has norm at most `B*C*∫‖vseq j-v‖`, hence tends to zero;
the latter tends to zero by the given weak-star pairings. Integral subtraction
uses the proved integrability, not the default value of a nonintegrable integral.

Source: Gu–Yau, Critical Points on Generic Surfaces, Proposition 4.5, the first
product transfer inside the divergence after (4.6). The source's strong L3
convergence on finite volume supplies strong L1 here. The separate weak-L3/2 /
strong-L3 divergence pairing and the final transverse-rigidity identity remain
distinct results; no distributional product limit is assumed by this module.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology NNReal

namespace CriticalPoint
variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α}

private lemma ae_norm_inner_le {F ψ : α → E} (B C : ℝ≥0)
    (hF : ∀ᵐ x ∂μ, ‖F x‖ ≤ (B : ℝ))
    (hψ : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ (C : ℝ)) :
    ∀ᵐ x ∂μ, ‖inner ℝ (F x) (ψ x)‖ ≤ (B : ℝ) * C := by
  filter_upwards [hF, hψ] with x hFx hψx
  exact (norm_inner_le_norm (F x) (ψ x)).trans
    (mul_le_mul hFx hψx (norm_nonneg _) B.coe_nonneg)

private lemma integrable_mul_inner_of_bounded {v : α → ℝ} {F ψ : α → E}
    (hv : Integrable v μ) (hF : AEStronglyMeasurable F μ)
    (hψ : AEStronglyMeasurable ψ μ) (B C : ℝ≥0)
    (hFb : ∀ᵐ x ∂μ, ‖F x‖ ≤ (B : ℝ))
    (hψb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ (C : ℝ)) :
    Integrable (fun x ↦ v x * inner ℝ (F x) (ψ x)) μ :=
  hv.mul_bdd (hF.inner hψ) (ae_norm_inner_le B C hFb hψb)

/-- Uniform weak-star convergence pairs continuously with strong L1 scalar convergence.
The bounded vector test need not be integrable, and the measure need not be finite. -/
theorem tendsto_integral_mul_inner_of_weakStar_L1
    (μ : Measure α) (Fseq : ℕ → α → E) (F : α → E) (B : ℝ≥0)
    (hFseq : ∀ j, AEStronglyMeasurable (Fseq j) μ)
    (hF : AEStronglyMeasurable F μ)
    (hFseqb : ∀ j, ∀ᵐ x ∂μ, ‖Fseq j x‖ ≤ (B : ℝ))
    (hFb : ∀ᵐ x ∂μ, ‖F x‖ ≤ (B : ℝ))
    (hweak : ∀ W : α → E, Integrable W μ →
      Tendsto (fun j ↦ ∫ x, inner ℝ (Fseq j x) (W x) ∂μ) atTop
        (𝓝 (∫ x, inner ℝ (F x) (W x) ∂μ)))
    (vseq : ℕ → α → ℝ) (v : α → ℝ)
    (hvseq : ∀ j, Integrable (vseq j) μ) (hv : Integrable v μ)
    (hL1 : Tendsto (fun j ↦ ∫ x, ‖vseq j x - v x‖ ∂μ) atTop (𝓝 0))
    (ψ : α → E) (C : ℝ≥0) (hψ : AEStronglyMeasurable ψ μ)
    (hψb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ (C : ℝ)) :
    Tendsto (fun j ↦ ∫ x, vseq j x * inner ℝ (Fseq j x) (ψ x) ∂μ) atTop
      (𝓝 (∫ x, v x * inner ℝ (F x) (ψ x) ∂μ)) := by
  have hi (j : ℕ) : Integrable (fun x ↦ vseq j x * inner ℝ (Fseq j x) (ψ x)) μ :=
    integrable_mul_inner_of_bounded (hvseq j) (hFseq j) hψ B C (hFseqb j) hψb
  have hfixed (j : ℕ) : Integrable (fun x ↦ v x * inner ℝ (Fseq j x) (ψ x)) μ :=
    integrable_mul_inner_of_bounded hv (hFseq j) hψ B C (hFseqb j) hψb
  have hlimit : Integrable (fun x ↦ v x * inner ℝ (F x) (ψ x)) μ :=
    integrable_mul_inner_of_bounded hv hF hψ B C hFb hψb
  have htest : Integrable (fun x ↦ v x • ψ x) μ :=
    hv.smul_bdd C hψ hψb
  let L : ℝ := ∫ x, v x * inner ℝ (F x) (ψ x) ∂μ
  have hpair : Tendsto (fun j ↦ ∫ x, v x * inner ℝ (Fseq j x) (ψ x) ∂μ)
      atTop (𝓝 L) := by
    simpa only [real_inner_smul_right, L] using hweak (fun x ↦ v x • ψ x) htest
  have hdiff (j : ℕ) :
      (∫ x, v x * inner ℝ (Fseq j x) (ψ x) - v x * inner ℝ (F x) (ψ x) ∂μ) =
        (∫ x, v x * inner ℝ (Fseq j x) (ψ x) ∂μ) - L :=
    integral_sub (hfixed j) hlimit
  have hweakDiff : Tendsto
      (fun j ↦ ∫ x, v x * inner ℝ (Fseq j x) (ψ x) -
        v x * inner ℝ (F x) (ψ x) ∂μ) atTop (𝓝 0) := by
    simpa only [hdiff, sub_self] using hpair.sub_const L
  have herrorBound (j : ℕ) :
      ‖∫ x, (vseq j x - v x) * inner ℝ (Fseq j x) (ψ x) ∂μ‖ ≤
        ((B : ℝ) * C) * (∫ x, ‖vseq j x - v x‖ ∂μ) := by
    calc
      ‖∫ x, (vseq j x - v x) * inner ℝ (Fseq j x) (ψ x) ∂μ‖ ≤
          ∫ x, ((B : ℝ) * C) * ‖vseq j x - v x‖ ∂μ := by
        apply norm_integral_le_of_norm_le (((hvseq j).sub hv).norm.const_mul ((B : ℝ) * C))
        filter_upwards [ae_norm_inner_le B C (hFseqb j) hψb] with x hx
        rw [norm_mul]
        calc
          ‖vseq j x - v x‖ * ‖inner ℝ (Fseq j x) (ψ x)‖ ≤
              ‖vseq j x - v x‖ * ((B : ℝ) * C) :=
            mul_le_mul_of_nonneg_left hx (norm_nonneg _)
          _ = ((B : ℝ) * C) * ‖vseq j x - v x‖ := mul_comm _ _
      _ = ((B : ℝ) * C) * (∫ x, ‖vseq j x - v x‖ ∂μ) := integral_const_mul _ _
  have herror : Tendsto
      (fun j ↦ ∫ x, (vseq j x - v x) * inner ℝ (Fseq j x) (ψ x) ∂μ)
      atTop (𝓝 0) :=
    squeeze_zero_norm herrorBound (by simpa only [mul_zero] using hL1.const_mul ((B : ℝ) * C))
  have herrorEq (j : ℕ) :
      (∫ x, (vseq j x - v x) * inner ℝ (Fseq j x) (ψ x) ∂μ) =
        (∫ x, vseq j x * inner ℝ (Fseq j x) (ψ x) ∂μ) -
          (∫ x, v x * inner ℝ (Fseq j x) (ψ x) ∂μ) := by
    simp_rw [sub_mul]
    exact integral_sub (hi j) (hfixed j)
  have hconv : Tendsto (fun j ↦
      (∫ x, (vseq j x - v x) * inner ℝ (Fseq j x) (ψ x) ∂μ) +
        (∫ x, v x * inner ℝ (Fseq j x) (ψ x) - v x * inner ℝ (F x) (ψ x) ∂μ) + L)
      atTop (𝓝 L) := by
    simpa only [zero_add] using (herror.add hweakDiff).add_const L
  apply hconv.congr'
  filter_upwards [] with j
  rw [herrorEq j, hdiff j]
  ring

end CriticalPoint
