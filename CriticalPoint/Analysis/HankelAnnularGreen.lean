module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Annular integration by parts in the tail estimate of Proposition 7.6. -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace CriticalPoint

/-- Green's formula for a radial Fourier mode. The potential cancels from the
boundary term, so the statement also applies to the shifted Bessel operator. -/
theorem integral_radial_green {a b : ℝ} (hab : a ≤ b)
    {F F₁ F₂ Z Z₁ Z₂ V : ℝ → ℂ}
    (hF : ∀ r ∈ Icc a b, HasDerivAt F (F₁ r) r)
    (hF₁ : ∀ r ∈ Icc a b, HasDerivAt F₁ (F₂ r) r)
    (hZ : ∀ r ∈ Icc a b, HasDerivAt Z (Z₁ r) r)
    (hZ₁ : ∀ r ∈ Icc a b, HasDerivAt Z₁ (Z₂ r) r)
    (hF₂ : ContinuousOn F₂ (Icc a b)) (hZ₂ : ContinuousOn Z₂ (Icc a b))
    (hV : ContinuousOn V (Icc a b)) :
    (∫ r in a..b, ((r : ℂ)*F₂ r + F₁ r + V r*F r)*Z r) =
      (b : ℂ)*(F₁ b*Z b-F b*Z₁ b) - (a : ℂ)*(F₁ a*Z a-F a*Z₁ a) +
      ∫ r in a..b, F r*((r : ℂ)*Z₂ r + Z₁ r + V r*Z r) := by
  have cF : ContinuousOn F (Icc a b) := fun r hr ↦ (hF r hr).continuousAt.continuousWithinAt
  have cF₁ : ContinuousOn F₁ (Icc a b) := fun r hr ↦ (hF₁ r hr).continuousAt.continuousWithinAt
  have cZ : ContinuousOn Z (Icc a b) := fun r hr ↦ (hZ r hr).continuousAt.continuousWithinAt
  have cZ₁ : ContinuousOn Z₁ (Icc a b) := fun r hr ↦ (hZ₁ r hr).continuousAt.continuousWithinAt
  let A (r : ℝ) := ((r : ℂ)*F₂ r + F₁ r + V r*F r)*Z r
  let B (r : ℝ) := F r*((r : ℂ)*Z₂ r + Z₁ r + V r*Z r)
  have cA : ContinuousOn A (Icc a b) :=
    (((Complex.continuous_ofReal.continuousOn.mul hF₂).add cF₁).add (hV.mul cF)).mul cZ
  have cB : ContinuousOn B (Icc a b) :=
    cF.mul (((Complex.continuous_ofReal.continuousOn.mul hZ₂).add cZ₁).add (hV.mul cZ))
  have hd (r : ℝ) (hr : r ∈ uIcc a b) :
      HasDerivAt (fun x : ℝ ↦ (x : ℂ)*(F₁ x*Z x-F x*Z₁ x)) (A r-B r) r := by
    rw [uIcc_of_le hab] at hr
    have h := Complex.ofRealCLM.hasDerivAt (x := r) |>.mul
      (((hF₁ r hr).mul (hZ r hr)).sub ((hF r hr).mul (hZ₁ r hr)))
    convert h using 1
    · rfl
    · dsimp [A,B]
      ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((cA.sub cB).intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_sub (cA.intervalIntegrable_of_Icc hab)
    (cB.intervalIntegrable_of_Icc hab)] at h
  exact sub_eq_iff_eq_add.mp h

/-- Quantitative exterior Green estimate used in (7.6). The functions `F` and
`F₁` are the raised coefficient of the squared field and its radial derivative.
The last kernel bound includes the radial Jacobian. -/
theorem norm_integral_Ioi_radial_green {R A B : ℝ} (hR : 1 ≤ R) (hA : 0 ≤ A)
    {F F₁ F₂ Z Z₁ Z₂ V : ℝ → ℂ}
    (hF : ∀ r ∈ Ici R, HasDerivAt F (F₁ r) r)
    (hF₁ : ∀ r ∈ Ici R, HasDerivAt F₁ (F₂ r) r)
    (hZ : ∀ r ∈ Ici R, HasDerivAt Z (Z₁ r) r)
    (hZ₁ : ∀ r ∈ Ici R, HasDerivAt Z₁ (Z₂ r) r)
    (hF₂ : ContinuousOn F₂ (Ici R)) (hZ₂ : ContinuousOn Z₂ (Ici R))
    (hV : ContinuousOn V (Ici R))
    (hi : IntegrableOn (fun r : ℝ ↦ ((r : ℂ)*F₂ r + F₁ r + V r*F r)*Z r) (Ioi R))
    (hsize : ∀ r ≥ R, ‖F r‖ ≤ A*r^(1/4 : ℝ) ∧ ‖F₁ r‖ ≤ A*r^(1/4 : ℝ))
    (hkernel : ∀ r ≥ R, ‖Z r‖ ≤ B*r^(-3/2 : ℝ) ∧ ‖Z₁ r‖ ≤ B*r^(-3/2 : ℝ))
    (hshift : ∀ r ≥ R, ‖(r : ℂ)*Z₂ r + Z₁ r + V r*Z r‖ ≤ B*r^(-3/2 : ℝ)) :
    ‖∫ r in Ioi R, ((r : ℂ)*F₂ r + F₁ r + V r*F r)*Z r‖ ≤ 6*A*B*R^(-1/4 : ℝ) := by
  have hR₀ : 0 < R := by linarith
  let W (r : ℝ) := (r : ℂ)*(F₁ r*Z r - F r*Z₁ r)
  let G (r : ℝ) := F r*((r : ℂ)*Z₂ r + Z₁ r + V r*Z r)
  have prod {r : ℝ} (hr : R ≤ r) {u v : ℂ}
      (hu : ‖u‖ ≤ A*r^(1/4 : ℝ)) (hv : ‖v‖ ≤ B*r^(-3/2 : ℝ)) :
      ‖u*v‖ ≤ A*B*r^(-5/4 : ℝ) := by
    have hp := hR₀.trans_le hr
    rw [norm_mul]
    calc
      _ ≤ (A*r^(1/4 : ℝ))*(B*r^(-3/2 : ℝ)) := mul_le_mul hu hv (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show (-5/4 : ℝ) = 1/4 + -3/2 by norm_num, Real.rpow_add hp]; ring
  have hW (r : ℝ) (hr : R ≤ r) : ‖W r‖ ≤ 2*A*B*r^(-1/4 : ℝ) := by
    have hp := hR₀.trans_le hr
    dsimp only [W]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
    calc
      _ ≤ r*(A*B*r^(-5/4 : ℝ) + A*B*r^(-5/4 : ℝ)) := by
        gcongr
        exact (norm_sub_le ..).trans (add_le_add
          (prod hr (hsize r hr).2 (hkernel r hr).1) (prod hr (hsize r hr).1 (hkernel r hr).2))
      _ = _ := by
        rw [show (-1/4 : ℝ) = 1 + -5/4 by norm_num, Real.rpow_add hp, Real.rpow_one]; ring
  have hG (r : ℝ) (hr : R ≤ r) : ‖G r‖ ≤ A*B*r^(-5/4 : ℝ) :=
    prod hr (hsize r hr).1 (hshift r hr)
  have hmajor : IntegrableOn (fun r : ℝ ↦ A*B*r^(-5/4 : ℝ)) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hR₀).const_mul _
  have cF : ContinuousOn F (Ici R) := fun r hr ↦ (hF r hr).continuousAt.continuousWithinAt
  have cZ : ContinuousOn Z (Ici R) := fun r hr ↦ (hZ r hr).continuousAt.continuousWithinAt
  have cZ₁ : ContinuousOn Z₁ (Ici R) := fun r hr ↦ (hZ₁ r hr).continuousAt.continuousWithinAt
  have cG : ContinuousOn G (Ici R) :=
    cF.mul (((Complex.continuous_ofReal.continuousOn.mul hZ₂).add cZ₁).add (hV.mul cZ))
  have hGae := (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := R))).mono
    (fun r hr ↦ hG r (le_of_lt hr))
  have hGi := hmajor.mono' ((cG.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hGae
  have hGint := norm_integral_le_of_norm_le hmajor hGae
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hR₀] at hGint
  norm_num at hGint
  have hdec : Filter.Tendsto W Filter.atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((Filter.eventually_ge_atTop R).mono hW)
    simpa only [mul_zero, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4 : ℝ))).const_mul (2*A*B)
  have he := Filter.Tendsto.congr' (f₁ := fun b : ℝ ↦ W b-W R + ∫ r in R..b, G r)
    ((Filter.eventually_ge_atTop R).mono (fun b hb ↦
      (integral_radial_green hb (fun r hr ↦ hF r hr.1) (fun r hr ↦ hF₁ r hr.1)
        (fun r hr ↦ hZ r hr.1) (fun r hr ↦ hZ₁ r hr.1) (hF₂.mono Icc_subset_Ici_self)
        (hZ₂.mono Icc_subset_Ici_self) (hV.mono Icc_subset_Ici_self)).symm))
    ((hdec.sub_const (W R)).add (intervalIntegral_tendsto_integral_Ioi R hGi Filter.tendsto_id))
  have heq := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi R hi Filter.tendsto_id) he
  rw [heq, zero_sub]
  apply (norm_add_le ..).trans
  rw [norm_neg]
  linarith [hW R le_rfl]

end CriticalPoint
