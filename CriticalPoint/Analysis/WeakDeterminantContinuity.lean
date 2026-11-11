module

public import CriticalPoint.Analysis.DeterminantProjectionLimit
public import CriticalPoint.Analysis.WeakJacobianCutoff
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic

/-! Distributional limits for the Hessian and trace-free remainder in Proposition A.13. -/

public section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace CriticalPoint

private theorem tendsto_tested_L2_product
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℕ → Lp ℝ 2 μ} {A : Lp ℝ 2 μ} {b : ℕ → Lp ℝ 2 μ} {B : Lp ℝ 2 μ}
    (ha : Tendsto a atTop (𝓝 A))
    (hb : ∀ v : Lp ℝ 2 μ, Tendsto (fun j ↦ ∫ x, v x * b j x ∂μ)
      atTop (𝓝 (∫ x, v x * B x ∂μ)))
    {C : ℝ} (hbound : ∀ j, ‖b j‖ ≤ C)
    {η : α → ℝ} (hη : MemLp η ∞ μ) :
    Tendsto (fun j ↦ ∫ x, a j x * η x * b j x ∂μ)
      atTop (𝓝 (∫ x, A x * η x * B x ∂μ)) := by
  let P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2
  let q : Lp ℝ ∞ μ := hη.toLp η
  let M : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 ∞ 2 |>.flip q
  have hP (v w : Lp ℝ 2 μ) : P v w = ∫ x, v x * w x ∂μ := by
    simpa only [P, ContinuousLinearMap.mul_apply'] using
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral v w
  have hM (v : Lp ℝ 2 μ) : M v =ᵐ[μ] fun x ↦ v x * η x := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) v q,
      hη.coeFn_toLp] with x hx hy
    simpa [M, q, hy] using hx
  have htest (v w : Lp ℝ 2 μ) : P (M v) w = ∫ x, v x * η x * w x ∂μ := by
    rw [hP]
    apply integral_congr_ae
    filter_upwards [hM v] with x hx
    rw [hx]
  have hfixed : Tendsto (fun j ↦ P (M A) (b j)) atTop (𝓝 (P (M A) B)) := by
    simpa only [hP] using hb (M A)
  have hconv : Tendsto (fun j ↦ M (a j) - M A) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using
      ((M.continuous.tendsto A).comp ha).sub_const (M A)
  have herr : Tendsto (fun j ↦ P (M (a j) - M A) (b j)) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun j ↦ ‖P‖ * ‖M (a j) - M A‖ * C) atTop (𝓝 0) := by
      simpa using (hconv.norm.const_mul ‖P‖).mul_const C
    apply squeeze_zero_norm _ hnorm
    intro j
    exact (P.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hbound j) (by positivity))
  simpa only [map_sub, sub_apply, sub_add_cancel, zero_add, htest] using
    herr.add hfixed

/-- The Jacobians of two weak gradients converge against compact smooth tests.
Only the first scalar potential must converge strongly. This applies to the first
partial derivatives of the Poisson potentials in Proposition A.13. -/
theorem tendsto_tested_weak_jacobian
    {Ω : TopologicalSpace.Opens ℂ}
    (hΩ : volume (Ω : Set ℂ) < ∞)
    {a b : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set ℂ))}
    {A B : Lp ℝ 2 (volume.restrict (Ω : Set ℂ))}
    {G H : ℕ → Lp ℂ 2 (volume.restrict (Ω : Set ℂ))}
    {P Q : Lp ℂ 2 (volume.restrict (Ω : Set ℂ))}
    (hga : ∀ (j : ℕ) (d : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a j x * fderiv ℝ (ψ : ℂ → ℝ) x d) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G j x) d * ψ x))
    (hgb : ∀ (j : ℕ) (d : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b j x * fderiv ℝ (ψ : ℂ → ℝ) x d) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (H j x) d * ψ x))
    (hgA : ∀ (d : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), A x * fderiv ℝ (ψ : ℂ → ℝ) x d) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (P x) d * ψ x))
    (hgB : ∀ (d : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), B x * fderiv ℝ (ψ : ℂ → ℝ) x d) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (Q x) d * ψ x))
    (ha : Tendsto a atTop (𝓝 A))
    (hH : ∀ (d : ℂ) (f : Lp ℝ 2 (volume.restrict (Ω : Set ℂ))),
      Tendsto (fun j ↦ ∫ x in (Ω : Set ℂ), f x * inner ℝ (H j x) d) atTop
        (𝓝 (∫ x in (Ω : Set ℂ), f x * inner ℝ (Q x) d)))
    {C : ℝ} (hbound : ∀ j, ‖H j‖ ≤ C)
    (φ : TestFunction Ω ℝ ⊤) (u v : ℂ) :
    Tendsto (fun j ↦ ∫ x in (Ω : Set ℂ), φ x *
      (inner ℝ (G j x) u * inner ℝ (H j x) v -
        inner ℝ (G j x) v * inner ℝ (H j x) u))
      atTop (𝓝 (∫ x in (Ω : Set ℂ), φ x *
        (inner ℝ (P x) u * inner ℝ (Q x) v -
          inner ℝ (P x) v * inner ℝ (Q x) u))) := by
  let μ := volume.restrict (Ω : Set ℂ)
  have hprod (d e : ℂ) :
      Tendsto (fun j ↦ ∫ x, a j x * fderiv ℝ (φ : ℂ → ℝ) x d * inner ℝ (H j x) e ∂μ)
        atTop (𝓝 (∫ x, A x * fderiv ℝ (φ : ℂ → ℝ) x d * inner ℝ (Q x) e ∂μ)) := by
    let L : ℂ →L[ℝ] ℝ := innerSL ℝ e
    let J : Lp ℂ 2 μ → Lp ℝ 2 μ := fun w ↦ L.compLp w
    have hJ (w : Lp ℂ 2 μ) : J w =ᵐ[μ] fun x ↦ inner ℝ (w x) e := by
      filter_upwards [L.coeFn_compLp w] with x hx
      simpa [J, L, real_inner_comm] using hx
    have hweak (f : Lp ℝ 2 μ) :
        Tendsto (fun j ↦ ∫ x, f x * J (H j) x ∂μ) atTop
          (𝓝 (∫ x, f x * J Q x ∂μ)) := by
      have eq (w : Lp ℂ 2 μ) : (∫ x, f x * J w x ∂μ) =
          ∫ x, f x * inner ℝ (w x) e ∂μ := by
        apply integral_congr_ae
        filter_upwards [hJ w] with x hx
        rw [hx]
      simpa only [eq] using hH e f
    have hη : MemLp (fun x ↦ fderiv ℝ (φ : ℂ → ℝ) x d) ∞ μ := by
      let ψ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ d φ
      have hp : (ψ : ℂ → ℝ) = fun x ↦ fderiv ℝ (φ : ℂ → ℝ) x d := by
        funext x
        simp only [ψ, TestFunction.lineDerivCLM_eq_fderivCLM,
          TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) φ (by simp)]
      rw [← hp]
      exact ψ.memLp_top
    have eq (f : Lp ℝ 2 μ) (w : Lp ℂ 2 μ) :
        (∫ x, f x * fderiv ℝ (φ : ℂ → ℝ) x d * J w x ∂μ) =
        ∫ x, f x * fderiv ℝ (φ : ℂ → ℝ) x d * inner ℝ (w x) e ∂μ := by
      apply integral_congr_ae
      filter_upwards [hJ w] with x hx
      rw [hx]
    have ht := tendsto_tested_L2_product ha hweak (C := ‖L‖ * C) (fun j ↦
      (L.norm_compLp_le (H j)).trans (mul_le_mul_of_nonneg_left (hbound j) (norm_nonneg _))) hη
    change Tendsto (fun j ↦ ∫ x, a j x * fderiv ℝ (φ : ℂ → ℝ) x d * J (H j) x ∂μ)
      atTop (𝓝 (∫ x, A x * fderiv ℝ (φ : ℂ → ℝ) x d * J Q x ∂μ)) at ht
    simpa only [eq] using ht
  have hleft (g h : Lp ℂ 2 μ) :
      (∫ x, φ x * (inner ℝ (g x) u * inner ℝ (h x) v -
        inner ℝ (g x) v * inner ℝ (h x) u) ∂μ) =
      (∫ x, inner ℝ (g x) u * φ x * inner ℝ (h x) v ∂μ) -
        (∫ x, inner ℝ (g x) v * φ x * inner ℝ (h x) u ∂μ) := by
    have hm (d e : ℂ) :
        Integrable (fun x ↦ inner ℝ (g x) d * φ x * inner ℝ (h x) e) μ := by
      exact (((Lp.memLp g).inner_const (𝕜 := ℝ) d).mul (r := 2) φ.memLp_top).integrable_mul
        ((Lp.memLp h).inner_const (𝕜 := ℝ) e)
    rw [← integral_sub (hm u v) (hm v u)]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  have hEq (j : ℕ) := integral_weak_jacobian_half hΩ (Lp.memLp (a j)) (Lp.memLp (b j))
    (Lp.memLp (G j)) (Lp.memLp (H j)) (hga j) (hgb j) φ v u
  have hlim := integral_weak_jacobian_half hΩ (Lp.memLp A) (Lp.memLp B)
    (Lp.memLp P) (Lp.memLp Q) hgA hgB φ v u
  change Tendsto (fun j ↦ ∫ x, φ x *
    (inner ℝ (G j x) u * inner ℝ (H j x) v -
      inner ℝ (G j x) v * inner ℝ (H j x) u) ∂μ)
    atTop (𝓝 (∫ x, φ x *
      (inner ℝ (P x) u * inner ℝ (Q x) v -
        inner ℝ (P x) v * inner ℝ (Q x) u) ∂μ))
  simp_rw [hleft]
  rw [hlim]
  exact ((hprod v u).sub (hprod u v)).congr' (Eventually.of_forall fun j ↦ (hEq j).symm)

/-- The determinant limit in the Poisson decomposition of Proposition A.13.
The trace-free remainder has entries `a`, `b`, `b`, and `-a`. The Hessian
has entries `h`, `k`, `k`, and `l`. Its determinant limit is provided by
`tendsto_tested_weak_jacobian` when the Hessians come from weak gradients. -/
theorem tendsto_tested_determinant_of_poisson_decomposition
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b h k l : ℕ → Lp ℝ 2 μ} {A B H K L : Lp ℝ 2 μ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hh : ∀ v : Lp ℝ 2 μ, Tendsto (fun j ↦ ∫ x, v x * h j x ∂μ)
      atTop (𝓝 (∫ x, v x * H x ∂μ)))
    (hk : ∀ v : Lp ℝ 2 μ, Tendsto (fun j ↦ ∫ x, v x * k j x ∂μ)
      atTop (𝓝 (∫ x, v x * K x ∂μ)))
    (hl : ∀ v : Lp ℝ 2 μ, Tendsto (fun j ↦ ∫ x, v x * l j x ∂μ)
      atTop (𝓝 (∫ x, v x * L x ∂μ)))
    {C : ℝ} (hC : ∀ j, ‖h j‖ ≤ C ∧ ‖k j‖ ≤ C ∧ ‖l j‖ ≤ C)
    {φ : α → ℝ} (hφ : MemLp φ ∞ μ)
    (hdet : Tendsto (fun j ↦ ∫ x, φ x * (h j x * l j x - k j x * k j x) ∂μ)
      atTop (𝓝 (∫ x, φ x * (H x * L x - K x * K x) ∂μ))) :
    Tendsto (fun j ↦ ∫ x, φ x *
      (Matrix.det !![a j x + l j x, b j x - k j x; b j x - k j x, h j x - a j x]) ∂μ)
      atTop (𝓝 (∫ x, φ x *
        (Matrix.det !![A x + L x, B x - K x; B x - K x, H x - A x]) ∂μ)) := by
  have heq (a b h k l : Lp ℝ 2 μ) :
      (∫ x, φ x * (Matrix.det !![a x + l x, b x - k x; b x - k x, h x - a x]) ∂μ) =
      (∫ x, φ x * (h x * l x - k x * k x) ∂μ) +
        (∫ x, a x * φ x * h x ∂μ) - (∫ x, a x * φ x * l x ∂μ) +
        2 * (∫ x, b x * φ x * k x ∂μ) -
        (∫ x, a x * φ x * a x ∂μ) - (∫ x, b x * φ x * b x ∂μ) := by
    have hi (v w : Lp ℝ 2 μ) : Integrable (fun x ↦ v x * φ x * w x) μ :=
      (((Lp.memLp v).mul (r := 2) hφ).integrable_mul (Lp.memLp w))
    have hiDet : Integrable (fun x ↦ φ x * (h x * l x - k x * k x)) μ := by
      apply ((hi h l).sub (hi k k)).congr
      filter_upwards [] with x
      dsimp only [Pi.sub_apply]
      ring
    calc
      _ = ∫ x, (φ x * (h x * l x - k x * k x) + a x * φ x * h x - a x * φ x * l x +
          2 * (b x * φ x * k x) - a x * φ x * a x - b x * φ x * b x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      _ = _ := by
        have hi₁ := hiDet.add (hi a h)
        have hi₂ := hi₁.sub (hi a l)
        have hi₃ := hi₂.add ((hi b k).const_mul 2)
        have hi₄ := hi₃.sub (hi a a)
        have e₁ := integral_add hiDet (hi a h)
        have e₂ := integral_sub hi₁ (hi a l)
        have e₃ := integral_add hi₂ ((hi b k).const_mul 2)
        have e₄ := integral_sub hi₃ (hi a a)
        have e₅ := integral_sub hi₄ (hi b b)
        simp only [Pi.add_apply, Pi.sub_apply] at e₂ e₃ e₄ e₅
        rw [e₅, e₄, e₃, e₂, e₁, integral_const_mul]
  have hsq {u : ℕ → Lp ℝ 2 μ} {U : Lp ℝ 2 μ} (hu : Tendsto u atTop (𝓝 U)) :
      Tendsto (fun j ↦ ∫ x, u j x * φ x * u j x ∂μ) atTop
        (𝓝 (∫ x, U x * φ x * U x ∂μ)) := by
    let P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ :=
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2
    have hP (v w : Lp ℝ 2 μ) : P v w = ∫ x, v x * w x ∂μ := by
      simpa only [P, ContinuousLinearMap.mul_apply'] using
        (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral v w
    have hweak (v : Lp ℝ 2 μ) : Tendsto (fun j ↦ ∫ x, v x * u j x ∂μ) atTop
        (𝓝 (∫ x, v x * U x ∂μ)) := by
      have ht : Tendsto (fun j ↦ P v (u j)) atTop (𝓝 (P v U)) :=
        ((P v).continuous.tendsto U).comp hu
      simpa only [hP] using ht
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto u hu).exists_norm_le
    exact tendsto_tested_L2_product hu hweak (fun j ↦ hC _ (mem_range_self j)) hφ
  simp_rw [heq]
  exact ((((hdet.add (tendsto_tested_L2_product ha hh (fun j ↦ (hC j).1) hφ)).sub
    (tendsto_tested_L2_product ha hl (fun j ↦ (hC j).2.2) hφ)).add
      ((tendsto_tested_L2_product hb hk (fun j ↦ (hC j).2.1) hφ).const_mul 2)).sub
      (hsq ha)).sub (hsq hb)

end CriticalPoint
