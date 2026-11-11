module

public import CriticalPoint.Asymptotics.PlanarDilationRegularizedLorentzian
public import CriticalPoint.Analysis.SquareSubcriticalSobolev
public import CriticalPoint.Analysis.LocalWeightedGradientBounds
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic

/-! Local subcritical gradient and logarithm estimates for the dilations in Proposition 6.7. -/

public section
open Real MeasureTheory Set Metric Filter
open scoped ENNReal Manifold ContDiff Topology
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

private theorem planar_regularized_dilation_square {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (r : ℝ) (hr : 0 < r) :
    let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
    ∃ (K : Set Plane) (C : ℝ), IsCompact K ∧ ball 0 r ⊆ K ∧ 0 < C ∧
      ∀ R > (0 : ℝ), ∀ ε > 0,
        let v := fun x : Plane ↦ log (E (R • x) + ε)
        let A := fun x : Plane ↦ R * ‖fderiv ℝ E (R • x)‖ /
          (‖fderiv ℝ U (R • x)‖ * √(E (R • x) + ε))
        Measurable A ∧ eLpNorm A (3/2) (volume.restrict K) ≤ ENNReal.ofReal C ∧
          eLpNorm (fun x ↦ v x - ⨍ y in K, v y) 6 (volume.restrict K) ≤ ENNReal.ofReal C := by
  intro E
  obtain ⟨C₀,hC₀,hW⟩ := s.planar_dilation_regularized_weighted hφ hU hu hd hdd
  obtain ⟨K,S,hK,hDK,hS,hs⟩ := exists_enclosing_square_sobolev_three_halves r hr
  obtain ⟨C,hC,hA⟩ := local_weighted_gradient_three_halves hK hS hC₀ hs
  refine ⟨K,C,hK,hDK,hC,fun R hR ε hε ↦ ?_⟩
  obtain ⟨hv,hm,hdv,hw⟩ := hW R hR ε hε
  exact ⟨hm,hA _ _ hv hm hdv hw⟩

/-- All smooth logarithmic dilations have uniform centered sixth moments on the
same enclosing square. -/
theorem planar_regularized_dilation_six_square {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (r : ℝ) (hr : 0 < r) :
    let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
    ∃ (K : Set Plane) (C : ℝ), IsCompact K ∧ ball 0 r ⊆ K ∧ 0 < C ∧
      ∀ R > (0 : ℝ), ∀ ε > 0,
        let v := fun x : Plane ↦ log (E (R • x) + ε)
        eLpNorm (fun x ↦ v x - ⨍ y in K, v y) 6 (volume.restrict K) ≤ ENNReal.ofReal C := by
  intro E
  obtain ⟨K,C,hK,hD,hC,h⟩ := s.planar_regularized_dilation_square hφ hU hu hd hdd r hr
  exact ⟨K,C,hK,hD,hC,fun R hR ε hε ↦ (h R hR ε hε).2.2⟩

/-- Fatou's lemma transfers the subcritical bound to the genuine weighted
gradient. At a critical point all the regularized quotients are zero. -/
theorem planar_dilation_weighted_gradient_bound {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (r : ℝ) (hr : 0 < r) :
    let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
    ∃ C : ℝ, 0 < C ∧ ∀ R > (0 : ℝ),
      eLpNorm (fun x : Plane ↦ R * ‖fderiv ℝ E (R • x)‖ /
        (‖fderiv ℝ U (R • x)‖ * √(E (R • x)))) (3/2)
          (volume.restrict (ball 0 r)) ≤ ENNReal.ofReal C := by
  intro E
  obtain ⟨K,C,_,hD,hC,h⟩ := s.planar_regularized_dilation_square hφ hU hu hd hdd r hr
  refine ⟨C,hC,fun R hR ↦ ?_⟩
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have he0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A (t : ℝ) (x : Plane) := R * ‖fderiv ℝ E (R • x)‖ /
    (‖fderiv ℝ U (R • x)‖ * √(E (R • x) + t))
  have hm (n : ℕ) : Measurable (A (ε n)) := (h R hR (ε n) (he n)).1
  have hlim (x : Plane) : Tendsto (fun n ↦ A (ε n) x) atTop (𝓝 (A 0 x)) := by
    by_cases hz : fderiv ℝ U (R • x) = 0
    · simp [A,hz]
    have hpos : 0 < E (R • x) := add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_pos (norm_pos_iff.mpr hz))
    have hg : Tendsto (fun n ↦ E (R • x) + ε n) atTop (𝓝 (E (R • x))) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := E (R • x))).add he0
    dsimp only [A]
    rw [add_zero]
    exact tendsto_const_nhds.div (tendsto_const_nhds.mul hg.sqrt)
      (mul_ne_zero (norm_ne_zero_iff.mpr hz) (sqrt_pos.mpr hpos).ne')
  have hf : eLpNorm (A 0) (3/2) (volume.restrict K) ≤ ENNReal.ofReal C := by
    apply Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun n ↦ (h R hR (ε n) (he n)).2.1)
      (fun n ↦ (hm n).aestronglyMeasurable) _ (.of_forall hlim)
    exact aestronglyMeasurable_of_tendsto_ae (u := atTop) (fun n ↦ (hm n).aestronglyMeasurable)
      (.of_forall hlim)
  simpa only [A, add_zero] using
    (eLpNorm_mono_measure (A 0) (Measure.restrict_mono hD le_rfl)).trans hf

end CriticalPoint.SphereWavelengthSequence
