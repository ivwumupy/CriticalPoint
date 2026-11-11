module

public import CriticalPoint.RevisedStatements
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Deck transformations preserve the Euclidean metric of the flat conformal cover. -/

public section
open Bundle Filter
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

/-- A deck transformation is smooth in the charts of a smooth local diffeomorphism. -/
theorem contDiff_deck_of_localDiffeomorph {p : Plane → M}
    (hp : IsLocalDiffeomorph model model ∞ p) {f : Plane → Plane}
    (hf : Continuous f) (hdeck : ∀ z, p (f z) = p z) : ContDiff ℝ ∞ f := by
  apply contMDiff_iff_contDiff.mp
  intro z
  have hinv := (hp (f z)).contMDiffAt_localInverse
  rw [hdeck z] at hinv
  apply (hinv.comp z (hp.contMDiff z)).congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually (hp (f z)).localInverse_eventuallyEq_left] with w hw
  simpa only [Function.comp_apply, hdeck, id_eq] using hw.symm

/-- A deck homeomorphism of a conformally Euclidean cover is a Euclidean isometry
when the conformal factor descends to the base. -/
theorem isometry_deck_of_conformal_cover [IsManifold model ∞ M] (g : SmoothMetric M) (p : Plane → M)
    (hp : IsLocalDiffeomorph model model ∞ p) (v : M → ℝ)
    (hg : ∀ z a b : Plane,
      let D := mfderiv model model p z
      let ι := (NormedSpace.fromTangentSpace z).symm
      g.inner (p z) (D (ι a)) (D (ι b)) = Real.exp (-2 * v (p z)) * inner ℝ a b)
    (f : Plane ≃ₜ Plane) (hdeck : ∀ z, p (f z) = p z) : Isometry f := by
  have bound (F : Plane → Plane) (hF : Continuous F) (h : ∀ z, p (F z) = p z) :
      LipschitzWith 1 F := by
    have hs := contDiff_deck_of_localDiffeomorph hp hF h
    have hd := hs.differentiable (by simp)
    apply lipschitzWith_of_nnnorm_fderiv_le hd
    intro z
    change ‖fderiv ℝ F z‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro a
    have heq : p ∘ F = p := funext h
    let ι := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
    have hmetric :
        g.inner ((p ∘ F) z) (mfderiv model model (p ∘ F) z (ι a))
          (mfderiv model model (p ∘ F) z (ι a)) =
        Real.exp (-2 * v (p z)) * inner ℝ a a := by
      rw [heq]
      exact hg z a a
    rw [mfderiv_comp z ((hp.contMDiff _).mdifferentiableAt (by simp))
      ((hd z).mdifferentiableAt), mfderiv_eq_fderiv] at hmetric
    simp only [ContinuousLinearMap.comp_apply, ι, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply] at hmetric
    rw [hg, h z] at hmetric
    have hnorm := mul_left_cancel₀ (Real.exp_ne_zero _) hmetric
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hnorm
    rw [one_mul]
    nlinarith [norm_nonneg (fderiv ℝ F z a), norm_nonneg a]
  have h₁ := bound f f.continuous hdeck
  have h₂ := bound f.symm f.symm.continuous (fun z ↦ by simpa using (hdeck (f.symm z)).symm)
  intro x y
  exact le_antisymm (by simpa using h₁ x y) (by simpa using h₂ (f x) (f y))

end CriticalPoint
