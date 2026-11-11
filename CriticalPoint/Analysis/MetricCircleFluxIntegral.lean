module

public import CriticalPoint.Analysis.LinearEllipseIntegral
public import CriticalPoint.Analysis.MetricCircleFluxBlowup
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp

/-!
# The angular integral of the actual varying-metric circle flux

The original real-complex fields V,W,G and signed weight κ are continuous on
one genuine open neighborhood of zero. The vector fields vanish at zero and
have actual point derivatives A and c·id; A and the point-norm comparison T
are arbitrary real continuous linear equivalences. Only G(0)(v,v)=‖Tv‖² is
assumed. The actual angular flux is eventually interval integrable, and its
integral tends to κ(0)c·2π/|det(A.trans T)| as the radius tends to zero positively.
The scalar c and the weight may vanish or have either sign.

First apply the public metric blowup theorem to the genuine identity test
field and constant weight one. On the unit sphere its positive limit has an
explicit lower bound from the operator norm of A.trans T. Uniform convergence
therefore excludes a zero actual denominator, without adding nearby metric
positivity or using a private bilinear estimate. Small circles lie in the
original open neighborhood. Its four continuity hypotheses then give genuine
angular continuity and integrability. Point derivatives alone would not do so.

The actual uniform blowup for W and κ pulls back along exp(θI). The native
uniform-convergence theorem for finite interval integrals permits integration.
The limiting kernel is independently continuous and integrable; the public
arbitrary-linear ellipse integral evaluates it with the absolute determinant.
No chart isometry or orientation restriction is imposed.

Source: Gu–Yau, Proposition 2.2, the small-circle step following (2.7). This is
only the analytic integral step, not the geometric Hessian/density identification,
punctured-boundary orientation, global Stokes formula or weighted estimate.
-/

open Filter Set Metric MeasureTheory
open scoped Topology

namespace CriticalPoint

private lemma metricCircleFlux_denominator_ne_zero {V : ℂ → ℂ}
    (A T : ℂ ≃L[ℝ] ℂ) (G : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hV : HasFDerivAt V (A : ℂ →L[ℝ] ℂ) 0) (hV0 : V 0 = 0)
    (hG : ContinuousAt G 0) (hG0 : ∀ v : ℂ, G 0 v v = ‖T v‖ ^ 2) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ξ ∈ sphere (0 : ℂ) 1,
      G (r • ξ) (V (r • ξ)) (V (r • ξ)) ≠ 0 := by
  have hu := tendstoUniformly_metric_circle_flux_of_hasFDerivAt
    (V := V) (W := id) A T (ContinuousLinearMap.id ℝ ℂ) G (fun _ : ℂ ↦ (1 : ℝ))
    hV (hasFDerivAt_id (0 : ℂ)) hV0 rfl hG hG0 continuousAt_const
  let L : ℝ := ‖((A.trans T) : ℂ →L[ℝ] ℂ)‖ + 1
  have hL : 0 < L := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hm : 0 < 1 / L ^ 2 := one_div_pos.mpr (pow_pos hL 2)
  have hnear := Metric.tendstoUniformlyOn_iff.mp hu ((1 / L ^ 2) / 2) (half_pos hm)
  filter_upwards [hnear] with r hr ξ hξ
  have hn : ‖ξ‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hξ
  have hξ0 : ξ ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  have ha : T (A ξ) ≠ 0 := by
    simpa only [map_zero, ContinuousLinearEquiv.trans_apply] using (A.trans T).injective.ne hξ0
  have hp : 0 < ‖T (A ξ)‖ ^ 2 := pow_pos (norm_pos_iff.mpr ha) 2
  have hbound : ‖T (A ξ)‖ ≤ L := by
    have hb : ‖T (A ξ)‖ ≤ ‖((A.trans T) : ℂ →L[ℝ] ℂ)‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply, hn, mul_one]
        using ((A.trans T) : ℂ →L[ℝ] ℂ).le_opNorm ξ
    exact hb.trans (le_add_of_nonneg_right zero_le_one)
  have hlower : 1 / L ^ 2 ≤ 1 / ‖T (A ξ)‖ ^ 2 :=
    one_div_le_one_div_of_le hp (pow_le_pow_left₀ (norm_nonneg _) hbound 2)
  intro hz
  have hsmall : 1 / ‖T (A ξ)‖ ^ 2 < (1 / L ^ 2) / 2 := by
    simpa only [ContinuousLinearMap.id_apply, one_mul, real_inner_self_eq_norm_sq, hn,
      one_pow, hz, div_zero, Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hp)]
      using hr ξ hξ
  exact (not_lt_of_ge hlower) (hsmall.trans (half_lt_self hm))

private lemma metricCircleFlux_limit_integrable_value (A T : ℂ ≃L[ℝ] ℂ) (k c : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ k * c / ‖T (A (Complex.exp (θ * Complex.I)))‖ ^ 2)
      volume 0 (2 * Real.pi) ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), k * c / ‖T (A (Complex.exp (θ * Complex.I)))‖ ^ 2) =
      k * c * (2 * Real.pi / |LinearMap.det (A.trans T).toLinearMap|) := by
  have hn (θ : ℝ) : ‖T (A (Complex.exp (θ * Complex.I)))‖ ^ 2 ≠ 0 := by
    have hv : T (A (Complex.exp (θ * Complex.I))) ≠ 0 := by
      simpa only [ContinuousLinearEquiv.trans_apply, map_zero] using
        (A.trans T).injective.ne (Complex.exp_ne_zero (θ * Complex.I))
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  constructor
  · have hc : Continuous (fun θ : ℝ ↦ ‖T (A (Complex.exp (θ * Complex.I)))‖ ^ 2) := by
      fun_prop
    exact (continuous_const.div hc hn).intervalIntegrable _ _
  · calc
      (∫ θ in (0 : ℝ)..(2 * Real.pi), k * c / ‖T (A (Complex.exp (θ * Complex.I)))‖ ^ 2) =
          k * c * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (‖(A.trans T) (Complex.exp (θ * Complex.I))‖ ^ 2)⁻¹) := by
        simp only [ContinuousLinearEquiv.trans_apply, div_eq_mul_inv,
          intervalIntegral.integral_const_mul]
      _ = k * c * (2 * Real.pi / |LinearMap.det (A.trans T).toLinearMap|) :=
        congrArg (fun q : ℝ ↦ k * c * q) (integral_inv_norm_sq_linearEquiv (A.trans T))

public theorem tendsto_integral_metric_circle_flux
    {U : Set ℂ} {V W : ℂ → ℂ} (A T : ℂ ≃L[ℝ] ℂ) (c : ℝ)
    (G : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (κ : ℂ → ℝ)
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hVc : ContinuousOn V U) (hWc : ContinuousOn W U)
    (hGc : ContinuousOn G U) (hκc : ContinuousOn κ U)
    (hV : HasFDerivAt V (A : ℂ →L[ℝ] ℂ) 0)
    (hW : HasFDerivAt W (c • ContinuousLinearMap.id ℝ ℂ) 0)
    (hV0 : V 0 = 0) (hW0 : W 0 = 0) (hG0 : ∀ v : ℂ, G 0 v v = ‖T v‖ ^ 2) :
    (∀ᶠ r : ℝ in 𝓝[>] 0,
      IntervalIntegrable (fun θ : ℝ ↦
        κ (r • Complex.exp (θ * Complex.I)) * r *
          inner ℝ (W (r • Complex.exp (θ * Complex.I))) (Complex.exp (θ * Complex.I)) /
        G (r • Complex.exp (θ * Complex.I)) (V (r • Complex.exp (θ * Complex.I)))
          (V (r • Complex.exp (θ * Complex.I)))) volume 0 (2 * Real.pi)) ∧
    Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      κ (r • Complex.exp (θ * Complex.I)) * r *
        inner ℝ (W (r • Complex.exp (θ * Complex.I))) (Complex.exp (θ * Complex.I)) /
      G (r • Complex.exp (θ * Complex.I)) (V (r • Complex.exp (θ * Complex.I)))
        (V (r • Complex.exp (θ * Complex.I))))
      (𝓝[>] (0 : ℝ)) (𝓝 (κ 0 * c * (2 * Real.pi / |LinearMap.det (A.trans T).toLinearMap|))) := by
  let ω : ℝ → ℂ := fun θ ↦ Complex.exp (θ * Complex.I)
  let F : ℝ → ℝ → ℝ := fun r θ ↦ κ (r • ω θ) * r * inner ℝ (W (r • ω θ)) (ω θ) /
    G (r • ω θ) (V (r • ω θ)) (V (r • ω θ))
  let g : ℝ → ℝ := fun θ ↦ κ 0 * c / ‖T (A (ω θ))‖ ^ 2
  change (∀ᶠ r : ℝ in 𝓝[>] 0, IntervalIntegrable (F r) volume 0 (2 * Real.pi)) ∧
    Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F r θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (κ 0 * c * (2 * Real.pi / |LinearMap.det (A.trans T).toLinearMap|)))
  have hω : Continuous ω := by fun_prop
  have hωn (θ : ℝ) : ‖ω θ‖ = 1 := by simp [ω, Complex.norm_exp]
  have hωs (θ : ℝ) : ω θ ∈ sphere (0 : ℂ) 1 := by
    simpa only [mem_sphere, dist_zero_right] using hωn θ
  have hG : ContinuousAt G 0 := hGc.continuousAt (hU.mem_nhds h0)
  have hκ : ContinuousAt κ 0 := hκc.continuousAt (hU.mem_nhds h0)
  have hden := metricCircleFlux_denominator_ne_zero A T G hV hV0 hG hG0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hrδ : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  have hcont : ∀ᶠ r : ℝ in 𝓝[>] 0, Continuous (F r) := by
    filter_upwards [hden, hrpos, hrδ] with r hd hr hrδ
    have hc : Continuous (fun θ : ℝ ↦ r • ω θ) := (continuous_const (y := r)).smul hω
    have hmem (θ : ℝ) : r • ω θ ∈ U := by
      apply hball
      change dist (r • ω θ) (0 : ℂ) < δ
      simpa only [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hωn θ, mul_one]
        using hrδ
    have hVr : Continuous (fun θ : ℝ ↦ V (r • ω θ)) := hVc.comp_continuous hc hmem
    have hWr : Continuous (fun θ : ℝ ↦ W (r • ω θ)) := hWc.comp_continuous hc hmem
    have hGr : Continuous (fun θ : ℝ ↦ G (r • ω θ)) := hGc.comp_continuous hc hmem
    have hκr : Continuous (fun θ : ℝ ↦ κ (r • ω θ)) := hκc.comp_continuous hc hmem
    exact ((hκr.mul continuous_const).mul (hWr.inner hω)).div
      ((hGr.clm_apply hVr).clm_apply hVr) (fun θ ↦ hd (ω θ) (hωs θ))
  have hu := tendstoUniformly_metric_circle_flux_of_hasFDerivAt A T
    (c • ContinuousLinearMap.id ℝ ℂ) G κ hV hW hV0 hW0 hG hG0 hκ
  have huang : TendstoUniformlyOn F g (𝓝[>] (0 : ℝ)) (uIcc 0 (2 * Real.pi)) := by
    have hpull := (hu.comp ω).mono
      (show uIcc (0 : ℝ) (2 * Real.pi) ⊆ ω ⁻¹' sphere (0 : ℂ) 1 from fun θ _ ↦ hωs θ)
    simpa only [F, g, Function.comp_def, smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hωn, one_pow, mul_one] using hpull
  have hint := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn (μ := volume)
    (hcont.mono fun _ hc ↦ hc.continuousOn) huang
  have hvalue : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) =
      κ 0 * c * (2 * Real.pi / |LinearMap.det (A.trans T).toLinearMap|) :=
    (metricCircleFlux_limit_integrable_value A T (κ 0) c).2
  refine ⟨hcont.mono (fun _ hc ↦ hc.intervalIntegrable _ _), ?_⟩
  simpa only [hvalue] using hint

end CriticalPoint
