module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# An L1 Poincare estimate on a real rectangle

A globally continuously differentiable real function on a nondegenerate closed
rectangle differs from its actual rectangle average in L1 by at most the sum
of the two side lengths times the integral of its derivative's operator norm.
The domain is the native real product, with its maximum product norm and its
actual product Lebesgue volume; no Euclidean norm identification is made.

The proof bounds each two-point difference along one horizontal and one
vertical segment by the fundamental theorem of calculus. Both coordinate
directions have product norm one. We average the second point using the
positive rectangle area and then integrate the first point. Continuity on
compact rectangles supplies every integrability hypothesis before subtraction,
comparison, and Fubini are used.

This standard elementary consequence of the fundamental theorem of calculus
and Fubini is a local analytic ingredient for the critical-point development.
It does not assert a global surface Poincare inequality or either final theorem.
-/

public section

open Set MeasureTheory
open scoped Topology

namespace CriticalPoint

private theorem rectangleL1_axis_bound {g B : ℝ → ℝ} {a b x s : ℝ}
    (hg : ContDiff ℝ 1 g) (hB : Continuous B) (hB0 : ∀ u, 0 ≤ B u)
    (hgB : ∀ u, ‖deriv g u‖ ≤ B u) (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) :
    |g x - g s| ≤ ∫ u in Icc a b, B u := by
  have hstep {l r : ℝ} (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ b) :
      ‖g r - g l‖ ≤ ∫ u in Icc a b, B u := by
    have hFTC := norm_sub_le_integral_of_norm_deriv_le_of_le hlr
      hg.continuous.continuousOn (hg.differentiable one_ne_zero).differentiableOn
      (Filter.Eventually.of_forall (fun u _hu ↦ hgB u)) (hB.intervalIntegrable l r)
    refine hFTC.trans ?_
    calc
      (∫ u in l..r, B u) ≤ ∫ u in a..b, B u :=
        intervalIntegral.integral_mono_interval hl hlr hr
          (Filter.Eventually.of_forall hB0) (hB.intervalIntegrable a b)
      _ = ∫ u in Icc a b, B u := by
        rw [intervalIntegral.integral_of_le (hl.trans (hlr.trans hr)),
          ← integral_Icc_eq_integral_Ioc]
  by_cases hsx : s ≤ x
  · simpa only [Real.norm_eq_abs] using hstep hs.1 hsx hx.2
  · have h := hstep hx.1 (le_of_not_ge hsx) hs.2
    rw [Real.norm_eq_abs, abs_sub_comm] at h
    exact h

theorem rectangleL1_point_bound {a b c d : ℝ}
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (z w : ℝ × ℝ)
    (hz : z ∈ Icc a b ×ˢ Icc c d) (hw : w ∈ Icc a b ×ˢ Icc c d) :
    |f z - f w| ≤ (∫ u in Icc a b, ‖fderiv ℝ f (u, z.2)‖) +
      ∫ v in Icc c d, ‖fderiv ℝ f (w.1, v)‖ := by
  rcases z with ⟨x, y⟩
  rcases w with ⟨s, t⟩
  have hD : Continuous (fun q : ℝ × ℝ ↦ ‖fderiv ℝ f q‖) :=
    (hf.continuous_fderiv one_ne_zero).norm
  have hH : ContDiff ℝ 1 (fun u : ℝ ↦ f (u, y)) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  have hV : ContDiff ℝ 1 (fun v : ℝ ↦ f (s, v)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have hHd (u : ℝ) : deriv (fun r : ℝ ↦ f (r, y)) u =
      fderiv ℝ f (u, y) (1, 0) := by
    exact ((hf.differentiable one_ne_zero (u, y)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u y))).deriv
  have hVd (v : ℝ) : deriv (fun r : ℝ ↦ f (s, r)) v =
      fderiv ℝ f (s, v) (0, 1) := by
    exact ((hf.differentiable one_ne_zero (s, v)).hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_const v s).prodMk (hasDerivAt_id v))).deriv
  have hHbound : |f (x, y) - f (s, y)| ≤ ∫ u in Icc a b, ‖fderiv ℝ f (u, y)‖ := by
    apply rectangleL1_axis_bound hH (hD.comp (continuous_id.prodMk continuous_const))
      (fun u ↦ norm_nonneg _) _ hz.1 hw.1
    intro u
    rw [hHd]
    simpa using (fderiv ℝ f (u, y)).le_opNorm (1, 0)
  have hVbound : |f (s, y) - f (s, t)| ≤ ∫ v in Icc c d, ‖fderiv ℝ f (s, v)‖ := by
    apply rectangleL1_axis_bound hV (hD.comp (continuous_const.prodMk continuous_id))
      (fun v ↦ norm_nonneg _) _ hz.2 hw.2
    intro v
    rw [hVd]
    simpa using (fderiv ℝ f (s, v)).le_opNorm (0, 1)
  exact (abs_sub_le (f (x, y)) (f (s, y)) (f (s, t))).trans (add_le_add hHbound hVbound)

private theorem rectangleL1_volume {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (Icc a b ×ˢ Icc c d) = (b - a) * (d - c) := by
  simp only [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

private theorem rectangleL1_marginals {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (D : ℝ × ℝ → ℝ) (hD : Continuous D) :
    IntegrableOn (fun z : ℝ × ℝ ↦ ∫ x in Icc a b, D (x, z.2))
        (Icc a b ×ˢ Icc c d) volume ∧
      IntegrableOn (fun z : ℝ × ℝ ↦ ∫ y in Icc c d, D (z.1, y))
        (Icc a b ×ˢ Icc c d) volume ∧
      (∫ z in Icc a b ×ˢ Icc c d, ∫ x in Icc a b, D (x, z.2)) =
        (b - a) * (∫ z in Icc a b ×ˢ Icc c d, D z) ∧
      (∫ z in Icc a b ×ˢ Icc c d, ∫ y in Icc c d, D (z.1, y)) =
        (d - c) * (∫ z in Icc a b ×ˢ Icc c d, D z) := by
  let R := Icc a b ×ˢ Icc c d
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let ν : Measure ℝ := volume.restrict (Icc c d)
  let A : ℝ → ℝ := fun y ↦ ∫ x in Icc a b, D (x, y)
  let B : ℝ → ℝ := fun x ↦ ∫ y in Icc c d, D (x, y)
  have hDR : IntegrableOn D R volume :=
    hD.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hDprod : Integrable D (μ.prod ν) := by
    simpa only [μ, ν, R, IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using hDR
  have hA : Integrable A ν := hDprod.integral_prod_right
  have hB : Integrable B μ := hDprod.integral_prod_left
  have h1x : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := continuous_const.integrableOn_Icc
  have h1y : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν := continuous_const.integrableOn_Icc
  have hAR : IntegrableOn (fun z : ℝ × ℝ ↦ A z.2) R volume := by
    simpa only [μ, ν, R, IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod, one_mul]
      using h1x.mul_prod hA
  have hBR : IntegrableOn (fun z : ℝ × ℝ ↦ B z.1) R volume := by
    simpa only [μ, ν, R, IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod, mul_one]
      using hB.mul_prod h1y
  have hAeq : (∫ y in Icc c d, A y) = ∫ z in R, D z := by
    simpa only [A, μ, ν, R, Measure.prod_restrict, Measure.volume_eq_prod]
      using (integral_prod_symm D hDprod).symm
  have hBeq : (∫ x in Icc a b, B x) = ∫ z in R, D z := by
    simpa only [B, μ, ν, R, Measure.prod_restrict, Measure.volume_eq_prod]
      using (integral_prod D hDprod).symm
  change IntegrableOn (fun z : ℝ × ℝ ↦ A z.2) R volume ∧
    IntegrableOn (fun z : ℝ × ℝ ↦ B z.1) R volume ∧
    (∫ z in R, A z.2) = (b - a) * (∫ z in R, D z) ∧
    (∫ z in R, B z.1) = (d - c) * (∫ z in R, D z)
  refine ⟨hAR, hBR, ?_, ?_⟩
  · calc
      (∫ z in R, A z.2) =
          (∫ x in Icc a b, (1 : ℝ)) * (∫ y in Icc c d, A y) := by
        simpa only [R, Measure.volume_eq_prod, one_mul] using
          (setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
            (fun _ : ℝ ↦ (1 : ℝ)) A (Icc a b) (Icc c d))
      _ = (b - a) * (∫ z in R, D z) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_one, hAeq]
  · calc
      (∫ z in R, B z.1) =
          (∫ x in Icc a b, B x) * (∫ y in Icc c d, (1 : ℝ)) := by
        simpa only [R, Measure.volume_eq_prod, mul_one] using
          (setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
            B (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b) (Icc c d))
      _ = (d - c) * (∫ z in R, D z) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hcd, smul_eq_mul, mul_one, hBeq,
          mul_comm]

/-- The L1 oscillation from the actual rectangle average is controlled by the
sum of the side lengths times the integral of the derivative's operator norm. -/
theorem integral_abs_sub_rectangle_average_le {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ z in Icc a b ×ˢ Icc c d,
      |f z - (∫ w in Icc a b ×ˢ Icc c d, f w) / ((b - a) * (d - c))|) ≤
      ((b - a) + (d - c)) * (∫ z in Icc a b ×ˢ Icc c d, ‖fderiv ℝ f z‖) := by
  let R := Icc a b ×ˢ Icc c d
  let q := (b - a) * (d - c)
  let m := (∫ z in R, f z) / q
  let D : ℝ × ℝ → ℝ := fun z ↦ ‖fderiv ℝ f z‖
  let A : ℝ → ℝ := fun y ↦ ∫ x in Icc a b, D (x, y)
  let B : ℝ → ℝ := fun x ↦ ∫ y in Icc c d, D (x, y)
  let J := ∫ z in R, D z
  have hq : 0 < q := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have harea : volume.real R = q := rectangleL1_volume hab.le hcd.le
  have hconst (k : ℝ) : IntegrableOn (fun _ : ℝ × ℝ ↦ k) R volume :=
    continuous_const.continuousOn.integrableOn_compact hR
  have hfi : IntegrableOn f R volume := hf.continuous.continuousOn.integrableOn_compact hR
  have hD : Continuous D := (hf.continuous_fderiv one_ne_zero).norm
  have hmarg := rectangleL1_marginals hab.le hcd.le D hD
  have hAR : IntegrableOn (fun z : ℝ × ℝ ↦ A z.2) R volume := hmarg.1
  have hBR : IntegrableOn (fun z : ℝ × ℝ ↦ B z.1) R volume := hmarg.2.1
  have hAeq : (∫ z in R, A z.2) = (b - a) * J := hmarg.2.2.1
  have hBeq : (∫ z in R, B z.1) = (d - c) * J := hmarg.2.2.2
  let H : ℝ × ℝ → ℝ := fun z ↦ q⁻¹ * (q * A z.2 + (d - c) * J)
  have hHi : IntegrableOn H R volume :=
    ((hAR.const_mul q).add (hconst ((d - c) * J))).const_mul q⁻¹
  have hosc : IntegrableOn (fun z : ℝ × ℝ ↦ |f z - m|) R volume :=
    (hf.continuous.sub continuous_const).abs.continuousOn.integrableOn_compact hR
  have hpoint (z : ℝ × ℝ) (hz : z ∈ R) : |f z - m| ≤ H z := by
    have hdiff : IntegrableOn (fun w : ℝ × ℝ ↦ f z - f w) R volume :=
      (hconst (f z)).sub hfi
    have hdiffabs : IntegrableOn (fun w : ℝ × ℝ ↦ |f z - f w|) R volume := by
      simpa only [IntegrableOn, Real.norm_eq_abs] using hdiff.norm
    have havg : f z - m = q⁻¹ * (∫ w in R, f z - f w) := by
      rw [integral_sub (hconst (f z)) hfi, setIntegral_const, harea, smul_eq_mul]
      dsimp only [m]
      field_simp [hq.ne']
    have hn : |∫ w in R, f z - f w| ≤ ∫ w in R, |f z - f w| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict R) (fun w ↦ f z - f w))
    have hupper : (∫ w in R, |f z - f w|) ≤ q * A z.2 + (d - c) * J := by
      calc
        (∫ w in R, |f z - f w|) ≤ ∫ w in R, A z.2 + B w.1 := by
          apply setIntegral_mono_on hdiffabs ((hconst (A z.2)).add hBR) hRm
          intro w hw
          exact rectangleL1_point_bound f hf z w hz hw
        _ = q * A z.2 + (d - c) * J := by
          rw [integral_add (hconst (A z.2)) hBR, setIntegral_const, harea, smul_eq_mul, hBeq]
    calc
      |f z - m| = q⁻¹ * |∫ w in R, f z - f w| := by
        rw [havg, abs_mul, abs_of_pos (inv_pos.mpr hq)]
      _ ≤ q⁻¹ * (∫ w in R, |f z - f w|) :=
        mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hq.le)
      _ ≤ H z := mul_le_mul_of_nonneg_left hupper (inv_nonneg.mpr hq.le)
  change (∫ z in R, |f z - m|) ≤ ((b - a) + (d - c)) * J
  calc
    (∫ z in R, |f z - m|) ≤ ∫ z in R, H z :=
      setIntegral_mono_on hosc hHi hRm hpoint
    _ = ((b - a) + (d - c)) * J := by
      dsimp only [H]
      rw [integral_const_mul, integral_add (hAR.const_mul q) (hconst ((d - c) * J)),
        integral_const_mul, hAeq, setIntegral_const, harea, smul_eq_mul]
      field_simp [hq.ne']

end CriticalPoint
