module

public import CriticalPoint.Analysis.WeakBallStokes
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import CriticalPoint.Analysis.SmoothL2WeakJet
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! The radial derivative integral of a smooth function on a planar disk. -/

public section
open MeasureTheory Set Metric Laplacian
open scoped ContDiff Topology

namespace CriticalPoint

/-- The radial flux through almost every circle equals the integral of the
Euclidean Laplacian over the enclosed disk. -/
theorem ae_smooth_radial_flux_eq_integral_laplacian {f : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : ∀ x ∈ closedBall c R, ContDiffAt ℝ ∞ f x) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      r * (∫ θ in (-Real.pi)..Real.pi,
        fderiv ℝ f (c + Complex.polarCoord.symm (r, θ)) (Complex.polarCoord.symm (1, θ))) =
      ∫ z in ball c r, Δ f z := by
  let Ω : TopologicalSpace.Opens ℂ := ⟨ball c R, isOpen_ball⟩
  let G (x : ℂ) := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ f x)
  let D (v : ℂ) (x : ℂ) := fderiv ℝ f x v
  let H (v : ℂ) (x : ℂ) := fderiv ℝ (D v) x v
  have hD (v : ℂ) (x : ℂ) (hx : x ∈ closedBall c R) : ContDiffAt ℝ ∞ (D v) x :=
    ((hf x hx).fderiv_right (by simp)).clm_apply contDiffAt_const
  have hH (v : ℂ) : ContinuousOn (H v) (closedBall c R) :=
    fun x hx ↦ (((hD v x hx).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      |>.continuousAt.continuousWithinAt)
  have hΔ (x : ℂ) (hx : x ∈ closedBall c R) :
      Δ f x = H 1 x + H Complex.I x := by
    have hd := ((hf x hx).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    dsimp only [H, D]
    simp [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const (1 : ℂ)),
      fderiv_clm_apply hd (differentiableAt_const Complex.I)]
  have hG : IntegrableOn G (Ω : Set ℂ) := by
    apply IntegrableOn.mono_set (t := closedBall c R) _ ball_subset_closedBall
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall ..)
    exact fun x hx ↦ ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.continuousAt.comp
      ((hf x hx).continuousAt_fderiv (by simp))).continuousWithinAt
  have hS : IntegrableOn (Δ f) (Ω : Set ℂ) :=
    (((hH 1).add (hH Complex.I)).congr hΔ).integrableOn_compact
      (isCompact_closedBall ..) |>.mono_set ball_subset_closedBall
  have hdiv (φ : TestFunction Ω ℝ ⊤) :
      (∫ z in (Ω : Set ℂ), fderiv ℝ (φ : ℂ → ℝ) z (G z)) =
        -(∫ z in (Ω : Set ℂ), Δ f z * φ z) := by
    let dφ (v z : ℂ) := fderiv ℝ (φ : ℂ → ℝ) z v
    have hdφ (v : ℂ) : Continuous (dφ v) :=
      (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hiL (v : ℂ) : IntegrableOn (fun z ↦ D v z * dφ v z) (Ω : Set ℂ) := by
      have hc : ContinuousOn (D v) (closedBall c R) :=
        fun x hx ↦ (hD v x hx).continuousAt.continuousWithinAt
      exact (hc.mul (hdφ v).continuousOn).integrableOn_compact
        (isCompact_closedBall ..) |>.mono_set ball_subset_closedBall
    have hiR (v : ℂ) : IntegrableOn (fun z ↦ H v z * φ z) (Ω : Set ℂ) :=
      ((hH v).mul φ.continuous.continuousOn).integrableOn_compact
        (isCompact_closedBall ..) |>.mono_set ball_subset_closedBall
    have hcomp (x : ℂ) : fderiv ℝ (φ : ℂ → ℝ) x (G x) =
        D 1 x * dφ 1 x + D Complex.I x * dφ Complex.I x := by
      have h (v : ℂ) : inner ℝ (G x) v = D v x := InnerProductSpace.toDual_symm_apply
      have hvec : G x = D 1 x • (1 : ℂ) + D Complex.I x • Complex.I := by
        rw [← h, ← h]
        apply Complex.ext <;> simp [Complex.inner]
      rw [hvec, map_add, map_smul, map_smul]
      rfl
    have hpart (v : ℂ) := integral_mul_fderiv_test_on_open
      (U := Ω) (f := D v) (fun x hx ↦ (hD v x (ball_subset_closedBall hx)).contDiffWithinAt) φ v
    simp_rw [hcomp]
    rw [integral_add (hiL 1) (hiL Complex.I), hpart 1, hpart Complex.I, ← neg_add]
    apply congrArg Neg.neg
    rw [← integral_add (hiR 1) (hiR Complex.I)]
    apply setIntegral_congr_fun Ω.isOpen.measurableSet
    intro x hx
    dsimp only
    rw [hΔ x (ball_subset_closedBall hx), add_mul]
  have hflux := ae_circular_flux_eq_integral_ball_of_weak_divergence hG hS hdiv c
    (mem_ball_self hR)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hflux,
    ae_restrict_mem measurableSet_Ioo] with r hr hr'
  have h (z v : ℂ) : inner ℝ (G z) v = fderiv ℝ f z v :=
    InnerProductSpace.toDual_symm_apply
  simpa only [h] using (hr (closedBall_subset_ball hr'.2)).2

/-- A pointwise Laplacian lower bound gives the corresponding bound for
the angular integral of the radial derivative. -/
theorem ae_radial_derivative_integral_ge {f : ℂ → ℝ} {c : ℂ} {R C : ℝ}
    (hR : 0 < R) (hf : ∀ x ∈ closedBall c R, ContDiffAt ℝ ∞ f x)
    (hbound : ∀ x ∈ ball c R, -C ≤ Δ f x) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      -C * Real.pi * r ≤ ∫ θ in (-Real.pi)..Real.pi,
        fderiv ℝ f (c + Complex.polarCoord.symm (r, θ)) (Complex.polarCoord.symm (1, θ)) := by
  filter_upwards [ae_smooth_radial_flux_eq_integral_laplacian hR hf,
    ae_restrict_mem measurableSet_Ioo] with r hflux hr
  have hΔc : ContinuousOn (Δ f) (closedBall c r) := by
    intro x hx
    have hx' := hf x (closedBall_subset_closedBall hr.2.le hx)
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    have he (v : Fin 2 → ℂ) := (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 2 ↦ ℂ) ℝ v).continuous.continuousAt.comp
        (hx'.continuousAt_iteratedFDeriv (k := 2) (by simp))
    exact ((he ![1, 1]).add (he ![Complex.I, Complex.I])).continuousWithinAt
  have hi := setIntegral_mono_on (f := fun _ : ℂ ↦ -C) (g := Δ f)
    (integrableOn_const (measure_ball_ne_top (μ := volume)))
    ((hΔc.integrableOn_compact (isCompact_closedBall ..)).mono_set ball_subset_closedBall)
    measurableSet_ball (fun x hx ↦ hbound x (ball_subset_ball hr.2.le hx))
  rw [setIntegral_const, Measure.real, Complex.volume_ball, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.1.le] at hi
  change r ^ 2 * Real.pi * -C ≤ _ at hi
  rw [← hflux] at hi
  apply le_of_mul_le_mul_left (a := r) _ hr.1
  linarith only [hi]

end CriticalPoint
