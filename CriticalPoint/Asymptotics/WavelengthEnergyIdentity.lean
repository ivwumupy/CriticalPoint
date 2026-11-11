module

public import CriticalPoint.Asymptotics.SphereWavelengthSequence
import Mathlib.Tactic

/-! Energy and logarithmic energy under the wavelength rescaling in §6.1. -/

public section
open Bundle Filter
open scoped Manifold ContDiff

namespace CriticalPoint

private theorem norm_comp_conformal_sq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : E →L[ℝ] F) (hsurj : Function.Surjective D) {a : ℝ} (ha : 0 < a)
    (hmetric : ∀ v : E, ‖D v‖ ^ 2 = a * ‖v‖ ^ 2) (L : F →L[ℝ] ℝ) :
    ‖L.comp D‖ ^ 2 = a * ‖L‖ ^ 2 := by
  let r := Real.sqrt a
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hr₂ : r ^ 2 = a := Real.sq_sqrt ha.le
  let I : E →ₗᵢ[ℝ] F := {
    toLinearMap := r⁻¹ • D.toLinearMap
    norm_map' := fun v ↦ by
      change ‖r⁻¹ • D v‖ = ‖v‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div,
        div_eq_iff hr.ne']
      apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hr.le)).mp
      rw [mul_pow, hr₂, hmetric, mul_comm] }
  have hI : Function.Surjective I := by
    intro v
    obtain ⟨w, hw⟩ := hsurj (r • v)
    exact ⟨w, show r⁻¹ • D w = v by rw [hw, inv_smul_smul₀ hr.ne']⟩
  let e := LinearIsometryEquiv.ofSurjective I hI
  have he : D = r • (e : E →L[ℝ] F) := by
    ext v
    change D v = r • (r⁻¹ • D v)
    rw [smul_inv_smul₀ hr.ne']
  rw [he, ContinuousLinearMap.comp_smul, norm_smul, L.opNorm_comp_linearIsometryEquiv,
    Real.norm_eq_abs, abs_of_pos hr, mul_pow, hr₂]

namespace SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- In a wavelength chart, the squared Euclidean differential of any smooth scalar
is the squared surface gradient multiplied by the metric density. -/
theorem eventually_norm_fderiv_pullback_sq :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ j in atTop, ∀ u : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ u →
      ∀ x ∈ (s.chart j).source,
        ‖fderiv ℝ (u ∘ s.chart j) x‖ ^ 2 =
          (s.ρ j x / s.lam j) * ‖gradient u (s.chart j x)‖ ^ 2 := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  filter_upwards [s.metric, s.eigenvalue_limit.eventually_gt_atTop 0] with j hm hpos
  intro u hu x hx
  let Φ := s.chart j
  let D := (mfderiv model model Φ x).comp (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap
  let L := mvfderiv model u (Φ x)
  have hsurj : Function.Surjective D := ((Φ.isLocalDiffeomorphAt model model ∞ hx
    |>.mfderivToContinuousLinearEquiv (by simp)).surjective).comp
    (NormedSpace.fromTangentSpace x).symm.surjective
  have hmetric (v : Plane) : ‖D v‖ ^ 2 = (s.ρ j x / s.lam j) * ‖v‖ ^ 2 := by
    have h := hm x hx v v
    change inner ℝ (D v) (D v) = _ at h
    simpa only [real_inner_self_eq_norm_sq] using h
  have hcomp : fderiv ℝ (u ∘ Φ) x = L.comp D := by
    have h := mfderiv_comp x ((hu (Φ x)).mdifferentiableAt (by simp))
      (Φ.mdifferentiableAt (by simp) hx)
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hL : ‖L‖ = ‖gradient u (Φ x)‖ := by
    change _ = ‖(InnerProductSpace.toDual ℝ _).symm L‖
    rw [LinearIsometryEquiv.norm_map]
  have h := norm_comp_conformal_sq D hsurj (div_pos (s.factor_pos j x) hpos) hmetric L
  rw [← hcomp, hL] at h
  exact h

/-- The actual Euclidean energy in the rescaled metric is the original energy
times the square of the normalization constant divided by the eigenvalue. -/
theorem eventually_rescaled_energy :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ j in atTop, ∀ x ∈ (s.chart j).source,
      s.rescaled j x ^ 2 + ‖fderiv ℝ (s.rescaled j) x‖ ^ 2 / s.ρ j x =
      (s.scale j ^ 2 / s.lam j) *
        energy (s.lam j) (s.u j (s.chart j x)) (gradient (s.u j) (s.chart j x)) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  filter_upwards [s.eventually_norm_fderiv_pullback_sq, s.eigenvalue_limit.eventually_gt_atTop 0] with j hm hpos
  intro x hx
  let Φ := s.chart j
  let u := s.u j
  have h := hm u (s.eigen j).1 x hx
  have hdiff := (((s.eigen j).1.comp_contMDiffOn Φ.contMDiffOn).contDiffOn x hx).contDiffAt
    (Φ.open_source.mem_nhds hx)
  have hder := (hdiff.differentiableAt (by simp)).hasFDerivAt.const_mul (s.scale j)
  change (s.scale j * u (Φ x)) ^ 2 + ‖fderiv ℝ (fun y ↦ s.scale j * (u ∘ Φ) y) x‖ ^ 2 /
    s.ρ j x = _ * (‖gradient u (Φ x)‖ ^ 2 + s.lam j * u (Φ x) ^ 2)
  rw [hder.fderiv, norm_smul, Real.norm_eq_abs, mul_pow |s.scale j|, sq_abs, h]
  field_simp [(s.factor_pos j x).ne', hpos.ne']
  ring

/-- Off the zero set the rescaled log energy differs by a spatial constant. -/
theorem eventually_rescaled_log_energy :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ j in atTop, ∀ x ∈ (s.chart j).source,
      let E := energy (s.lam j) (s.u j (s.chart j x)) (gradient (s.u j) (s.chart j x))
      E ≠ 0 → Real.log (s.rescaled j x ^ 2 + ‖fderiv ℝ (s.rescaled j) x‖ ^ 2 / s.ρ j x) =
        Real.log E + Real.log (s.scale j ^ 2 / s.lam j) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  filter_upwards [s.eventually_rescaled_energy, s.eigenvalue_limit.eventually_gt_atTop 0]
    with j h hpos x hx E hE
  rw [h x hx, Real.log_mul (div_ne_zero (pow_ne_zero _ (s.scale_pos j).ne') hpos.ne') hE, add_comm]

end SphereWavelengthSequence
end CriticalPoint
