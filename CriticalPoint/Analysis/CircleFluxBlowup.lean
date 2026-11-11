module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform small-circle flux blowup

For real-planar fields `V,W : ℂ → ℂ` vanishing at the origin, genuine Fréchet
differentiability there gives uniform convergence of `r⁻¹ • V (r • ξ)` and
`r⁻¹ • W (r • ξ)` on the unit circle to their linearizations. If the derivative
`A` of `V` is an actual continuous linear equivalence, then the radial flux
density converges uniformly to `inner ℝ (B ξ) ξ / ‖A ξ‖ ^ 2` as `r → 0+`.

The derivative's little-o estimate is applied with one radius valid for every
unit direction. The inverse operator norm supplies the positive lower bound
`‖A.symm‖⁻¹`, and uniform rescaling transfers half that bound to the rescaled
field. Cauchy–Schwarz gives the numerator limit. Norm convergence, locally
uniform multiplication and division, and compactness of the circle give the
quotient limit; exact radial algebra recovers the original density.

Source: Gu–Yau, Proposition 2.2, the small-circle calculation following (2.7).
This is its analytic blowup step, proved directly from first derivatives rather
than assumed Taylor remainders, uniformity, or a denominator bound. In the source
application `A` is the nondegenerate Hessian and `B = -2 * det A` times the identity.
Constructing those geometric derivatives, weights, boundary arclength, passage
to the flux integral, and evaluation of the ellipse integral are separate steps.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open Filter Set Metric
open scoped Topology

namespace CriticalPoint

private theorem rescale_uniform {F : ℂ → ℂ} {D : ℂ →L[ℝ] ℂ}
    (hF : HasFDerivAt F D 0) (hF0 : F 0 = 0) :
    TendstoUniformlyOn (fun (r : ℝ) (ξ : ℂ) ↦ r⁻¹ • F (r • ξ)) D
      (𝓝[>] (0 : ℝ)) (sphere (0 : ℂ) 1) := by
  have ho : (fun x ↦ F x - D x) =o[𝓝 (0 : ℂ)] (fun x ↦ x) := by
    simpa only [zero_add, hF0, sub_zero] using
      hasFDerivAt_iff_isLittleO_nhds_zero.mp hF
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp (ho.bound (half_pos hε))
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hrδ : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  filter_upwards [hrpos, hrδ] with r hr hrδ
  intro ξ hξ
  have hnξ : ‖ξ‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hξ
  have hsmall : dist (r • ξ) 0 < δ := by
    simpa only [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hnξ, mul_one]
      using hrδ
  have hb : ‖F (r • ξ) - D (r • ξ)‖ ≤ ε / 2 * r := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hnξ, mul_one] using hbound hsmall
  calc
    dist (D ξ) (r⁻¹ • F (r • ξ)) = ‖r⁻¹ • (F (r • ξ) - D (r • ξ))‖ := by
      rw [dist_eq_norm', smul_sub, map_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    _ = r⁻¹ * ‖F (r • ξ) - D (r • ξ)‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    _ ≤ r⁻¹ * (ε / 2 * r) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hr.le)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private theorem sphere_and_rescale_lower_bound {V : ℂ → ℂ}
    (A : ℂ ≃L[ℝ] ℂ) (hV : HasFDerivAt V (A : ℂ →L[ℝ] ℂ) 0) (hV0 : V 0 = 0) :
    ∃ c > 0, (∀ ξ ∈ sphere (0 : ℂ) 1, c ≤ ‖A ξ‖) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ξ ∈ sphere (0 : ℂ) 1,
        c / 2 ≤ ‖r⁻¹ • V (r • ξ)‖ := by
  let c : ℝ := ‖(A.symm : ℂ →L[ℝ] ℂ)‖⁻¹
  have hc : 0 < c := inv_pos.mpr A.norm_symm_pos
  have hA : ∀ ξ ∈ sphere (0 : ℂ) 1, c ≤ ‖A ξ‖ := by
    intro ξ hξ
    have hnξ : ‖ξ‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hξ
    dsimp only [c]
    rw [inv_le_iff_one_le_mul₀' A.norm_symm_pos]
    simpa only [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply, hnξ] using
      (A.symm : ℂ →L[ℝ] ℂ).le_opNorm (A ξ)
  refine ⟨c, hc, hA, ?_⟩
  have hnear := Metric.tendstoUniformlyOn_iff.mp (rescale_uniform hV hV0)
    (c / 2) (half_pos hc)
  filter_upwards [hnear] with r hr ξ hξ
  have he : ‖A ξ - r⁻¹ • V (r • ξ)‖ < c / 2 := by
    simpa only [dist_eq_norm, ContinuousLinearEquiv.coe_coe] using hr ξ hξ
  have hnorm := norm_sub_norm_le (A ξ) (r⁻¹ • V (r • ξ))
  have hAlower := hA ξ hξ
  linarith

private theorem inner_rescale_uniform {W : ℂ → ℂ} {B : ℂ →L[ℝ] ℂ}
    (hW : HasFDerivAt W B 0) (hW0 : W 0 = 0) :
    TendstoUniformlyOn (fun (r : ℝ) (ξ : ℂ) ↦ inner ℝ (r⁻¹ • W (r • ξ)) ξ)
      (fun ξ ↦ inner ℝ (B ξ) ξ) (𝓝[>] (0 : ℝ)) (sphere (0 : ℂ) 1) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (rescale_uniform hW hW0) ε hε]
    with r hr ξ hξ
  have hnξ : ‖ξ‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hξ
  calc
    dist (inner ℝ (B ξ) ξ) (inner ℝ (r⁻¹ • W (r • ξ)) ξ) =
        ‖inner ℝ (B ξ - r⁻¹ • W (r • ξ)) ξ‖ := by rw [dist_eq_norm, inner_sub_left]
    _ ≤ ‖B ξ - r⁻¹ • W (r • ξ)‖ * ‖ξ‖ := norm_inner_le_norm _ _
    _ = dist (B ξ) (r⁻¹ • W (r • ξ)) := by rw [hnξ, mul_one, dist_eq_norm]
    _ < ε := hr ξ hξ

/-- The actual radial flux density has the uniform linearized limit on the unit
circle. Only Fréchet derivatives at the origin, their zero values, and genuine
invertibility of the derivative of `V` are required. -/
theorem tendstoUniformly_circle_flux_of_hasFDerivAt {V W : ℂ → ℂ}
    (A : ℂ ≃L[ℝ] ℂ) (B : ℂ →L[ℝ] ℂ)
    (hV : HasFDerivAt V (A : ℂ →L[ℝ] ℂ) 0) (hW : HasFDerivAt W B 0)
    (hV0 : V 0 = 0) (hW0 : W 0 = 0) :
    TendstoUniformlyOn
      (fun (r : ℝ) (ξ : ℂ) ↦ r * inner ℝ (W (r • ξ)) ξ / ‖V (r • ξ)‖ ^ 2)
      (fun ξ ↦ inner ℝ (B ξ) ξ / ‖A ξ‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (sphere (0 : ℂ) 1) := by
  obtain ⟨c, hc, hA, hVlower⟩ := sphere_and_rescale_lower_bound A hV hV0
  have hvn : TendstoUniformlyOn (fun (r : ℝ) (ξ : ℂ) ↦ ‖r⁻¹ • V (r • ξ)‖)
      (fun ξ ↦ ‖A ξ‖) (𝓝[>] (0 : ℝ)) (sphere (0 : ℂ) 1) :=
    uniformContinuous_norm.comp_tendstoUniformlyOn (rescale_uniform hV hV0)
  have hvsq : TendstoLocallyUniformlyOn
      (fun (r : ℝ) (ξ : ℂ) ↦ ‖r⁻¹ • V (r • ξ)‖ ^ 2)
      (fun ξ ↦ ‖A ξ‖ ^ 2) (𝓝[>] (0 : ℝ)) (sphere (0 : ℂ) 1) := by
    simpa only [pow_two, Pi.mul_def] using
      hvn.tendstoLocallyUniformlyOn.mul₀ hvn.tendstoLocallyUniformlyOn
        A.continuous.norm.continuousOn A.continuous.norm.continuousOn
  have hnonzero : ∀ ξ ∈ sphere (0 : ℂ) 1, ‖A ξ‖ ^ 2 ≠ 0 := by
    intro ξ hξ
    exact pow_ne_zero 2 (ne_of_gt (hc.trans_le (hA ξ hξ)))
  have hloc := (inner_rescale_uniform hW hW0).tendstoLocallyUniformlyOn.div₀ hvsq
    (B.continuous.inner continuous_id).continuousOn
    (A.continuous.norm.pow 2).continuousOn hnonzero
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_sphere (0 : ℂ) 1)).mp hloc
  apply hunif.congr
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [hVlower, hrpos] with r hlower hr
  intro ξ hξ
  have hvnorm : ‖V (r • ξ)‖ ≠ 0 := by
    intro hv
    have hpositive := (half_pos hc).trans_le (hlower ξ hξ)
    simp only [norm_smul, hv, mul_zero, lt_self_iff_false] at hpositive
  simp only [Pi.div_apply, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hr]
  field_simp [hr.ne', hvnorm]

end CriticalPoint
