module

public import CriticalPoint.Analysis.PlanarDilationDivergencePointwise
public import CriticalPoint.Asymptotics.PlanarDilationComplexGradient
public import CriticalPoint.Asymptotics.PlanarDilationTruncatedEnergy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-! The diskwise divergence estimate of Corollary 3.2 for the dilations of Proposition 6.8. -/

public noncomputable section
open Filter MeasureTheory Metric Set
open scoped Manifold ContDiff Topology ENNReal
namespace CriticalPoint

theorem planarWeightedComplementDiv_measurable (u : ℂ → ℝ) (R : ℝ) (i : Fin 2) :
    Measurable (planarWeightedComplementDiv u R i) := by
  classical
  unfold planarWeightedComplementDiv
  apply Measurable.ite (measurableSet_eq_fun (measurable_fderiv ℝ u) measurable_const)
    measurable_const
  exact Finset.measurable_fun_sum _ (fun j _ ↦
    measurable_fderiv_apply_const ℝ (planarWeightedComplementEntry u R i j) (planarCoordinateAxis j))

/-- The factor in the regular-point formula of Corollary 3.2 is the weighted
logarithmic derivative, with the same totalization at zero energy. -/
theorem planarWeightedLogDerivative_eq_log_factor {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (R : ℝ) (z : ℂ) :
    let E := fun x ↦ R^2 * u x^2 + ‖fderiv ℝ u x‖^2
    planarWeightedLogDerivative u R z = Real.sqrt (E z) / ‖fderiv ℝ u z‖ *
      ‖fderiv ℝ (fun y ↦ Real.log (E y)) z‖ := by
  intro E
  have hE : ContDiff ℝ ∞ E := by
    have h := ((InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff.comp
      (hu.fderiv_right (m := ∞) (by simp))).norm_sq ℝ
    apply (contDiff_const.mul (hu.pow 2)).add
    simpa only [Function.comp_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.norm_map] using h
  have h0 (x : ℂ) : 0 ≤ E x := by dsimp [E]; positivity
  rw [fderiv_log_nonnegative (hE.differentiable (by simp)) h0, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (h0 z))]
  change ‖fderiv ℝ E z‖ / (‖fderiv ℝ u z‖ * Real.sqrt (E z)) = _
  by_cases hg : ‖fderiv ℝ u z‖ = 0
  · simp [hg]
  by_cases hEz : E z = 0
  · simp [hEz]
  have hs : Real.sqrt (E z) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (h0 z) (Ne.symm hEz))).ne'
  field_simp
  rw [Real.sq_sqrt (h0 z)]

/-- The pointwise bound controls the local `Lᵖ` seminorm for every exponent. -/
theorem planarWeightedComplementDiv_eLpNorm_le {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (R : ℝ) (he : ∀ x, -Laplacian.laplacian u x = R^2 * u x) (i : Fin 2)
    (p : ℝ≥0∞) (μ : Measure ℂ) :
    eLpNorm (planarWeightedComplementDiv u R i) p μ ≤
      ENNReal.ofReal 3 * eLpNorm (planarWeightedLogDerivative u R) p μ := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (planarWeightedComplementDiv_measurable ..).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  have h := planarWeightedComplement_div_bound hu R he i z
  rw [mul_assoc, ← planarWeightedLogDerivative_eq_log_factor hu R z] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

namespace SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

theorem complex_dilation_divergence_bounds {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (J : ℂ ≃ₗᵢ[ℝ] Plane)
    (he : ∀ z, -Laplacian.laplacian (U ∘ J) z = (U ∘ J) z) (r : ℝ) (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ R > (0 : ℝ), ∀ i : Fin 2,
      let D := planarWeightedComplementDiv (helmholtzDilation (U ∘ J) R) R i
      let μ := volume.restrict (ball (0 : ℂ) r)
      MemLp D (3 / 2) μ ∧ eLpNorm D (3 / 2) μ ≤ ENNReal.ofReal B := by
  obtain ⟨C,hC,hW⟩ := s.complex_dilation_gradient_bounds hφ hU hu hd hdd J r hr
  refine ⟨3 * C, by positivity, ?_⟩
  intro R hR i D μ
  let u := helmholtzDilation (U ∘ J) R
  have hUJ := hU.comp J.toContinuousLinearEquiv.contDiff
  have hreg : ContDiff ℝ ∞ u := contDiff_const.mul (hUJ.comp (contDiff_id.const_smul R))
  have hb : eLpNorm D (3 / 2) μ ≤ ENNReal.ofReal (3 * C) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact (planarWeightedComplementDiv_eLpNorm_le hreg R
      (helmholtzDilation_equation (U ∘ J) hUJ he R) i _ μ).trans
        (mul_le_mul_right (hW R hR).2.1 _)
  exact ⟨hb.trans_lt ENNReal.ofReal_lt_top, hb⟩

end SphereWavelengthSequence

/-- A compact test times the row divergence is integrable over the whole plane. -/
theorem integrable_test_mul_planarWeightedComplementDiv (u : ℂ → ℝ) (R : ℝ) (i : Fin 2)
    (hD : ∀ r > 0, MemLp (planarWeightedComplementDiv u R i) (3/2)
      (volume.restrict (ball 0 r))) {ψ : ℂ → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z ↦ ψ z * planarWeightedComplementDiv u R i z) := by
  obtain ⟨r, hr, hsub⟩ := hc.isBounded.subset_ball_lt 0 0
  let μ := volume.restrict (ball (0 : ℂ) r)
  let : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ := (volume : Measure ℂ)) (x := 0) (r := r))⟩
  have hi : Integrable (planarWeightedComplementDiv u R i) μ :=
    (hD r hr).integrable (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num)
  have hloc : IntegrableOn (fun z ↦ ψ z * planarWeightedComplementDiv u R i z) (ball 0 r) :=
    hi.mul_of_top_right (hψ.memLp_top_of_hasCompactSupport hc μ)
  exact hloc.integrable_of_forall_notMem_eq_zero (fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsub h))])

end CriticalPoint
