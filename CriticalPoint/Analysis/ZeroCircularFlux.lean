module

public import CriticalPoint.Analysis.BallMomentDivergence
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Zero circular flux implies vanishing distributional divergence

An actual L1 planar field has zero distributional divergence if its normal
circular flux vanishes at every center and almost every admissible positive
radius. Gu–Yau, Theorem 5.4, obtains this condition for the weak gradient on a
selected disk; no gradient representation is needed in this lower theorem.

The scalar ball moment is integrable, bounded by the radius times the field
norm. Extend it by zero, translate the center, and prove integrability of its
polar transform using the area-preserving real-product equivalence and the
Jacobian change-of-variables theorem. Fubini expresses the ball moment as the
radial integral of radius times circular flux, hence it vanishes. Apply the
proved ball-moment kernel transfer to actual compactly supported TestFunctions.

Every center is essential, and the radius exceptional set may depend on that
center. Slice interval integrability remains explicit; no smoothness of the
field or final distributional conclusion is assumed. The circle interval
-pi..pi matches Mathlib's polar coordinates, with the positive radius as its
arclength factor. Sobolev slicing and Weyl regularity are separate steps.
Source: Gu–Yau, Theorem 5.4, p. 19, extraction lines 1012–1033.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Metric
open scoped Real Topology

namespace CriticalPoint

/-- Integrability of the polar pullback, including the radial Jacobian. -/
theorem integrable_complex_polar {f : ℂ → ℝ} (hf : Integrable f volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * f (Complex.polarCoord.symm p))
      polarCoord.target volume := by
  let g : ℝ × ℝ → ℝ := f ∘ Complex.measurableEquivRealProd.symm
  have hg : Integrable g volume :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hf
  have hs : IntegrableOn g (polarCoord.symm '' polarCoord.target) volume := by
    rw [polarCoord.symm_image_target_eq_source]
    exact hg.integrableOn
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn g).mp hs
  refine hi.congr_fun (fun p hp ↦ ?_) polarCoord.open_target.measurableSet
  simp only [det_fderivPolarCoordSymm, abs_of_pos hp.1, smul_eq_mul, g,
    Function.comp_def, Complex.measurableEquivRealProd_symm_polarCoord_symm_apply]

private theorem integrableOn_ball_moment {G : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hG : IntegrableOn G (ball c R) volume) :
    IntegrableOn (fun x ↦ inner ℝ (G x) (x - c)) (ball c R) volume := by
  refine (hG.norm.mul_const R).mono'
    (hG.aestronglyMeasurable.inner
      (continuous_id.sub continuous_const).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact (norm_inner_le_norm (G x) (x - c)).trans
    (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hx).le (norm_nonneg _))

private theorem ball_moment_eq_zero_of_zero_circular_flux
    {G : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hG : IntegrableOn G (ball c R) volume)
    (hflux : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r < R →
      r * (∫ θ in (-Real.pi)..Real.pi,
        inner ℝ (G (c + Complex.polarCoord.symm (r, θ)))
          (Complex.polarCoord.symm (1, θ))) = 0) :
    (∫ x in ball c R, inner ℝ (G x) (x - c)) = 0 := by
  let f : ℂ → ℝ := (ball c R).indicator (fun x ↦ inner ℝ (G x) (x - c))
  have hf : Integrable f volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_ball_moment hG)
  have hp := integrable_complex_polar (hf.comp_add_left c)
  have heval (r θ : ℝ) (hr : 0 < r) (hrR : r < R) :
      f (c + Complex.polarCoord.symm (r, θ)) =
        r * inner ℝ (G (c + Complex.polarCoord.symm (r, θ)))
          (Complex.polarCoord.symm (1, θ)) := by
    have hmem : c + Complex.polarCoord.symm (r, θ) ∈ ball c R := by
      simpa [mem_ball_iff_norm, Complex.norm_polarCoord_symm, abs_of_pos hr] using hrR
    have hscale : Complex.polarCoord.symm (r, θ) =
        r • Complex.polarCoord.symm (1, θ) := by
      simp only [Complex.polarCoord_symm_apply, Complex.ofReal_one, one_mul, Complex.real_smul]
    calc
      _ = inner ℝ (G (c + Complex.polarCoord.symm (r, θ)))
          (Complex.polarCoord.symm (r, θ)) := by
        simp only [f, indicator_of_mem hmem, add_sub_cancel_left]
      _ = _ := by
        simpa only [inner_smul_right, smul_eq_mul] using
          congrArg (fun v ↦ inner ℝ (G (c + Complex.polarCoord.symm (r, θ))) v) hscale
  calc
    _ = ∫ y, f (c + y) := by
      rw [integral_add_left_eq_self]
      exact (integral_indicator measurableSet_ball).symm
    _ = ∫ p in polarCoord.target, p.1 * f (c + Complex.polarCoord.symm p) := by
      simpa only [smul_eq_mul] using
        (Complex.integral_comp_polarCoord_symm (fun y ↦ f (c + y))).symm
    _ = ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi,
        r * f (c + Complex.polarCoord.symm (r, θ)) := by
      rw [polarCoord_target, Measure.volume_eq_prod] at hp ⊢
      exact setIntegral_prod _ hp
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hflux, ae_restrict_mem measurableSet_Ioi] with r hfr hr
      by_cases hrR : r < R
      · calc
          _ = r * (r * (∫ θ in (-Real.pi)..Real.pi,
              inner ℝ (G (c + Complex.polarCoord.symm (r, θ)))
                (Complex.polarCoord.symm (1, θ)))) := by
            simp_rw [heval r _ hr hrR]
            rw [integral_const_mul, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
          _ = 0 := by rw [hfr hrR, mul_zero]
      · have hz (θ : ℝ) : f (c + Complex.polarCoord.symm (r, θ)) = 0 := by
          have hnot : c + Complex.polarCoord.symm (r, θ) ∉ ball c R := by
            simpa [mem_ball_iff_norm, Complex.norm_polarCoord_symm, abs_of_pos hr] using hrR
          simp only [f, indicator_of_notMem hnot]
        simp_rw [hz, mul_zero]
        exact integral_zero ℝ ℝ

/-- Zero circular flux at every center and almost every admissible positive
radius forces the distributional divergence of an actual integrable field to vanish. -/
theorem integral_fderiv_apply_eq_zero_of_zero_circular_flux
    {Ω : TopologicalSpace.Opens ℂ} {G : ℂ → ℂ}
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (hflux : ∀ c ∈ (Ω : Set ℂ), ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      closedBall c r ⊆ (Ω : Set ℂ) →
      IntervalIntegrable
        (fun θ ↦ inner ℝ (G (c + Complex.polarCoord.symm (r, θ)))
          (Complex.polarCoord.symm (1, θ))) volume (-Real.pi) Real.pi ∧
      r * (∫ θ in (-Real.pi)..Real.pi,
        inner ℝ (G (c + Complex.polarCoord.symm (r, θ)))
          (Complex.polarCoord.symm (1, θ))) = 0)
    (φ : TestFunction Ω ℝ ⊤) :
    (∫ x in (Ω : Set ℂ), fderiv ℝ (φ : ℂ → ℝ) x (G x)) = 0 := by
  apply integral_fderiv_apply_eq_zero_of_zero_ball_moments hG ?_ φ
  intro c hc R _hR hclosed
  apply ball_moment_eq_zero_of_zero_circular_flux
    (hG.mono_set (ball_subset_closedBall.trans hclosed))
  filter_upwards [hflux c hc] with r hr hrR
  exact (hr ((closedBall_subset_closedBall hrR.le).trans hclosed)).2

end CriticalPoint
