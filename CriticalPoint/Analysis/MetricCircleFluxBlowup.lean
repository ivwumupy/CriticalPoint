module

public import CriticalPoint.Analysis.CircleFluxBlowup
import CriticalPoint.Analysis.InverseFiberIsolation
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Uniform circle flux with a varying metric quadratic form

The fields V,W vanish at the origin and have actual real Frechet derivatives
A,B there. The derivative A and the point-norm comparison T are arbitrary
continuous linear equivalences. The continuous bilinear family G is only
continuous at zero and satisfies G(0)(v,v) = norm(Tv)^2. A real weight is also
only continuous at zero and may have either sign. The actual weighted radial
flux with denominator G(r*xi)(V(r*xi),V(r*xi)) converges uniformly on the unit
circle to the asserted point-linearized expression as r tends to zero positively.

Apply the public Euclidean blowup theorem to T composed with V and to W;
its derivative is A.trans T. Public own-fiber isolation for the genuine
invertible derivative supplies punctured V-nonvanishing, without neighborhood
injectivity. The bilinear operator norm and the norm of T's inverse give
`abs(G(z)(v,v)-norm(Tv)^2) <= norm(G(z)-G(0))*norm(T.symm)^2*norm(Tv)^2`.
This relative bound proves uniform convergence of the quadratic quotient to
one and genuine nearby positivity. Inversion and multiplication of locally
uniform limits, followed by compactness of the circle, include the relative
quotient and the signed weight. All underlying complex data and norms remain
unchanged; T is not an assertion that canonical charts are isometric.

Source: Gu-Yau, `critical-points.pdf`, Proposition 2.2, the small-circle step
following (2.7). This supplies varying-coordinate-metric control without
postulating normal coordinates or uniform Taylor estimates. Pointwise
Frechet differentiability does not supply angular integrability or local
smoothness, and neither an angular integral nor a geometric residue is claimed.
-/

public section

open Filter Set Metric
open scoped Topology

namespace CriticalPoint

private lemma metricFlux_radial_eventually {P : ℂ → Prop} (hP : ∀ᶠ z in 𝓝 0, P z) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ξ ∈ sphere (0 : ℂ) 1, P (r • ξ) := by
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp hP
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hrδ : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  filter_upwards [hrpos, hrδ] with r hr hrδ ξ hξ
  apply hbound
  have hnξ : ‖ξ‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hξ
  simpa only [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hnξ, mul_one]
    using hrδ

private lemma metricFlux_radial_uniform {E : Type*} [PseudoMetricSpace E]
    {F : ℂ → E} (hF : ContinuousAt F 0) :
    TendstoUniformlyOn (fun (r : ℝ) (ξ : ℂ) ↦ F (r • ξ)) (fun _ ↦ F 0)
      (𝓝[>] (0 : ℝ)) (sphere (0 : ℂ) 1) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  have h := metricFlux_radial_eventually (hF.eventually (ball_mem_nhds (F 0) hε))
  filter_upwards [h] with r hr ξ hξ
  simpa only [mem_ball, dist_comm] using hr ξ hξ

private lemma metricFlux_nonzero_uniform {V : ℂ → ℂ} (A : ℂ ≃L[ℝ] ℂ)
    (hV : HasFDerivAt V (A : ℂ →L[ℝ] ℂ) 0) (hV0 : V 0 = 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ξ ∈ sphere (0 : ℂ) 1, V (r • ξ) ≠ 0 := by
  have hi := metricFlux_radial_eventually (eventually_eq_of_hasFDerivAt_equiv A hV)
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [hi, hrpos] with r hi hr ξ hξ
  intro hz
  have heq : r • ξ = 0 := hi ξ hξ (hz.trans hV0.symm)
  have hnξ : ‖ξ‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hξ
  have hnorm : ‖r • ξ‖ = r := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hnξ, mul_one]
  rw [heq, norm_zero] at hnorm
  exact hr.ne' hnorm.symm

private lemma metricFlux_quadratic_error
    (G : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (T : ℂ ≃L[ℝ] ℂ)
    (hG0 : ∀ v : ℂ, G 0 v v = ‖T v‖ ^ 2) (z v : ℂ) :
    |G z v v - ‖T v‖ ^ 2| ≤
      ‖G z - G 0‖ * ‖(T.symm : ℂ →L[ℝ] ℂ)‖ ^ 2 * ‖T v‖ ^ 2 := by
  have ht : ‖v‖ ≤ ‖(T.symm : ℂ →L[ℝ] ℂ)‖ * ‖T v‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, T.symm_apply_apply] using
      (T.symm : ℂ →L[ℝ] ℂ).le_opNorm (T v)
  have hs : ‖v‖ ^ 2 ≤ ‖(T.symm : ℂ →L[ℝ] ℂ)‖ ^ 2 * ‖T v‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg v) ht 2
  calc
    |G z v v - ‖T v‖ ^ 2| = ‖(G z - G 0) v v‖ := by
      simp only [sub_apply, Real.norm_eq_abs, hG0]
    _ ≤ ‖G z - G 0‖ * ‖v‖ * ‖v‖ := (G z - G 0).le_opNorm₂ v v
    _ = ‖G z - G 0‖ * ‖v‖ ^ 2 := by ring
    _ ≤ ‖G z - G 0‖ * (‖(T.symm : ℂ →L[ℝ] ℂ)‖ ^ 2 * ‖T v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hs (norm_nonneg (G z - G 0))
    _ = _ := by ring

private lemma metricFlux_relative_uniform {V : ℂ → ℂ}
    (A T : ℂ ≃L[ℝ] ℂ) (G : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hV : HasFDerivAt V (A : ℂ →L[ℝ] ℂ) 0) (hV0 : V 0 = 0)
    (hG : ContinuousAt G 0) (hG0 : ∀ v : ℂ, G 0 v v = ‖T v‖ ^ 2) :
    TendstoUniformlyOn
        (fun (r : ℝ) (ξ : ℂ) ↦ G (r • ξ) (V (r • ξ)) (V (r • ξ)) /
          ‖T (V (r • ξ))‖ ^ 2)
        (fun _ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ)) (sphere (0 : ℂ) 1) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ξ ∈ sphere (0 : ℂ) 1,
        0 < G (r • ξ) (V (r • ξ)) (V (r • ξ)) := by
  have hVne := metricFlux_nonzero_uniform A hV hV0
  have hc : 0 < ‖(T.symm : ℂ →L[ℝ] ℂ)‖ ^ 2 := pow_pos T.norm_symm_pos 2
  have hq : TendstoUniformlyOn
      (fun (r : ℝ) (ξ : ℂ) ↦ G (r • ξ) (V (r • ξ)) (V (r • ξ)) /
        ‖T (V (r • ξ))‖ ^ 2)
      (fun _ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ)) (sphere (0 : ℂ) 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    have hnear := Metric.tendstoUniformlyOn_iff.mp (metricFlux_radial_uniform (F := G) hG)
      (ε / ‖(T.symm : ℂ →L[ℝ] ℂ)‖ ^ 2) (div_pos hε hc)
    filter_upwards [hnear, hVne] with r hr hv ξ hξ
    have hTv : T (V (r • ξ)) ≠ 0 := by simpa using T.injective.ne (hv ξ hξ)
    have hn : 0 < ‖T (V (r • ξ))‖ ^ 2 := pow_pos (norm_pos_iff.mpr hTv) 2
    have hsmall : ‖G (r • ξ) - G 0‖ < ε / ‖(T.symm : ℂ →L[ℝ] ℂ)‖ ^ 2 := by
      have hh := hr ξ hξ
      rw [dist_eq_norm' (G 0) (G (r • ξ))] at hh
      exact hh
    have heq : G (r • ξ) (V (r • ξ)) (V (r • ξ)) / ‖T (V (r • ξ))‖ ^ 2 - 1 =
        (G (r • ξ) (V (r • ξ)) (V (r • ξ)) - ‖T (V (r • ξ))‖ ^ 2) /
          ‖T (V (r • ξ))‖ ^ 2 := by field_simp
    rw [dist_eq_norm', Real.norm_eq_abs, heq, abs_div, abs_of_pos hn]
    calc
      _ ≤ (‖G (r • ξ) - G 0‖ * ‖(T.symm : ℂ →L[ℝ] ℂ)‖ ^ 2 *
          ‖T (V (r • ξ))‖ ^ 2) / ‖T (V (r • ξ))‖ ^ 2 :=
        div_le_div_of_nonneg_right (metricFlux_quadratic_error G T hG0 _ _) hn.le
      _ = ‖G (r • ξ) - G 0‖ * ‖(T.symm : ℂ →L[ℝ] ℂ)‖ ^ 2 :=
        mul_div_cancel_right₀ _ hn.ne'
      _ < (ε / ‖(T.symm : ℂ →L[ℝ] ℂ)‖ ^ 2) * ‖(T.symm : ℂ →L[ℝ] ℂ)‖ ^ 2 :=
        mul_lt_mul_of_pos_right hsmall hc
      _ = ε := div_mul_cancel₀ ε hc.ne'
  refine ⟨hq, ?_⟩
  have hnear := Metric.tendstoUniformlyOn_iff.mp hq (1 / 2) (by norm_num)
  filter_upwards [hnear, hVne] with r hr hv ξ hξ
  have hTv : T (V (r • ξ)) ≠ 0 := by simpa using T.injective.ne (hv ξ hξ)
  have hn : 0 < ‖T (V (r • ξ))‖ ^ 2 := pow_pos (norm_pos_iff.mpr hTv) 2
  have hdist : |1 - G (r • ξ) (V (r • ξ)) (V (r • ξ)) /
      ‖T (V (r • ξ))‖ ^ 2| < 1 / 2 := by simpa only [Real.dist_eq] using hr ξ hξ
  have hp : 0 < G (r • ξ) (V (r • ξ)) (V (r • ξ)) / ‖T (V (r • ξ))‖ ^ 2 := by
    linarith [(abs_lt.mp hdist).2]
  have hprod := mul_pos hp hn
  rwa [div_mul_cancel₀ _ hn.ne'] at hprod

/-- Uniform weighted circle flux for a metric quadratic form continuous at the center. -/
theorem tendstoUniformly_metric_circle_flux_of_hasFDerivAt
    {V W : ℂ → ℂ} (A T : ℂ ≃L[ℝ] ℂ) (B : ℂ →L[ℝ] ℂ)
    (G : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (κ : ℂ → ℝ)
    (hV : HasFDerivAt V (A : ℂ →L[ℝ] ℂ) 0) (hW : HasFDerivAt W B 0)
    (hV0 : V 0 = 0) (hW0 : W 0 = 0)
    (hG : ContinuousAt G 0) (hG0 : ∀ v : ℂ, G 0 v v = ‖T v‖ ^ 2)
    (hκ : ContinuousAt κ 0) :
    TendstoUniformlyOn
      (fun (r : ℝ) (ξ : ℂ) ↦ κ (r • ξ) * r * inner ℝ (W (r • ξ)) ξ /
        G (r • ξ) (V (r • ξ)) (V (r • ξ)))
      (fun ξ ↦ κ 0 * inner ℝ (B ξ) ξ / ‖T (A ξ)‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (sphere (0 : ℂ) 1) := by
  have hd : HasFDerivAt (fun z ↦ T (V z)) ((A.trans T) : ℂ →L[ℝ] ℂ) 0 :=
    T.hasFDerivAt.comp 0 hV
  have hflat := tendstoUniformly_circle_flux_of_hasFDerivAt (A.trans T) B
    hd hW (by simp [hV0]) hW0
  obtain ⟨hq, hGpos⟩ := metricFlux_relative_uniform A T G hV hV0 hG hG0
  have hqinv := hq.tendstoLocallyUniformlyOn.inv₀ continuousOn_const
    (by intro ξ hξ; exact one_ne_zero)
  have hden : ∀ ξ ∈ sphere (0 : ℂ) 1, ‖T (A ξ)‖ ^ 2 ≠ 0 := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by
      have hnξ : ‖ξ‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hξ
      intro hz
      simp [hz] at hnξ
    have hTA : T (A ξ) ≠ 0 := by simpa using (A.trans T).injective.ne hξ0
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hTA)
  have hfcont : ContinuousOn
      (fun ξ : ℂ ↦ inner ℝ (B ξ) ξ / ‖T (A ξ)‖ ^ 2) (sphere (0 : ℂ) 1) :=
    (B.continuous.inner continuous_id).continuousOn.div
      ((T.continuous.comp A.continuous).norm.pow 2).continuousOn hden
  have hprod := hflat.tendstoLocallyUniformlyOn.mul₀ hqinv hfcont continuousOn_const
  have hκunif := metricFlux_radial_uniform (F := κ) hκ
  have htotal := hκunif.tendstoLocallyUniformlyOn.mul₀ hprod continuousOn_const
    (hfcont.mul continuousOn_const)
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_sphere (0 : ℂ) 1)).mp htotal
  have hfinal : TendstoUniformlyOn
      (fun (r : ℝ) (ξ : ℂ) ↦ κ (r • ξ) *
        ((r * inner ℝ (W (r • ξ)) ξ / ‖T (V (r • ξ))‖ ^ 2) *
          (G (r • ξ) (V (r • ξ)) (V (r • ξ)) / ‖T (V (r • ξ))‖ ^ 2)⁻¹))
      (fun ξ ↦ κ 0 * inner ℝ (B ξ) ξ / ‖T (A ξ)‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (sphere (0 : ℂ) 1) := by
    simpa only [Pi.mul_def, Pi.inv_def, inv_one, mul_one, mul_div_assoc,
      ContinuousLinearEquiv.trans_apply] using hu
  apply hfinal.congr
  filter_upwards [metricFlux_nonzero_uniform A hV hV0, hGpos] with r hv hg ξ hξ
  have hTv : T (V (r • ξ)) ≠ 0 := by simpa using T.injective.ne (hv ξ hξ)
  have hn : ‖T (V (r • ξ))‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hTv)
  have hg' : G (r • ξ) (V (r • ξ)) (V (r • ξ)) ≠ 0 := (hg ξ hξ).ne'
  field_simp

end CriticalPoint
