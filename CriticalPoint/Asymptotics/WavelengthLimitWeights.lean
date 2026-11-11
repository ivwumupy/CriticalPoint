module

public import CriticalPoint.Asymptotics.WavelengthWeightedEnergy
public import CriticalPoint.Asymptotics.WavelengthEnergyJetLimit
public import CriticalPoint.Analysis.PlanarWeightedFatou
public import CriticalPoint.Analysis.EnergySublevelGradient
import Mathlib.Tactic

/-! The energy-variable form of (6.4) and the sublevel bound (7.1). -/

public section
open Filter Metric MeasureTheory Set
open scoped Topology ContDiff Manifold
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

theorem exists_weighted_energy_limit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) :
    let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F → F 0 = 0 → ∀ c : ℝ, 0 ≤ c →
        (∀ t ≥ 0, 0 ≤ F t ∧ F t ≤ c ∧ 0 ≤ deriv F t) →
        let W := fun x ↦ deriv F (E x) * (‖fderiv ℝ E x‖ ^ 2 / ‖fderiv ℝ U x‖ ^ 2)
        Integrable W ∧ (∫ x, W x) ≤ K * c) ∧
      ∀ b > 0, IntegrableOn (fun x ↦ ‖fderiv ℝ E x‖ ^ 2) {x | E x ≤ b} ∧
        (∫ x in {x | E x ≤ b}, ‖fderiv ℝ E x‖ ^ 2) ≤ K * (b ^ 2 / 2) := by
  intro E
  obtain ⟨K, hK, hbound⟩ := s.exists_uniform_weighted_energy_disk
  refine ⟨K, hK, ?_⟩
  suffices h : ∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F → F 0 = 0 → ∀ c : ℝ, 0 ≤ c →
      (∀ t ≥ 0, 0 ≤ F t ∧ F t ≤ c ∧ 0 ≤ deriv F t) →
      let W := fun x ↦ deriv F (E x) * (‖fderiv ℝ E x‖ ^ 2 / ‖fderiv ℝ U x‖ ^ 2)
      Integrable W ∧ (∫ x, W x) ≤ K * c by
    exact ⟨h, fun _ hb ↦ planar_energy_sublevel_gradient_bound U hU hb h⟩
  intro F hF hF₀ c hc hFc W
  let w := fun t ↦ deriv F (max t 0)
  have he (x : Plane) : 0 ≤ E x := by dsimp [E]; positivity
  have hj (x : Plane) := s.rescaledEnergy_jet_tendsto hφ x
    (hU.contDiffAt.of_le (by simp)) (hu x) (hd x) (hdd x)
  let L := (InnerProductSpace.toDual ℝ Plane).symm
  have hg : ContDiff ℝ ∞ (fun x ↦ L (fderiv ℝ U x)) :=
    L.toContinuousLinearEquiv.contDiff.comp (hU.fderiv_right (by simp))
  have hE : ContDiff ℝ ∞ E := by
    simpa only [LinearIsometryEquiv.norm_map] using (hU.pow 2).add (hg.norm_sq (𝕜 := ℝ))
  have h := planar_weighted_energy_fatou
    (Ej := fun n ↦ s.rescaledEnergy (φ n)) (Uj := fun n ↦ s.rescaled (φ n))
    (ρ := fun n ↦ s.ρ (φ n)) (E := E) (U := U) (C := K*c) (w := w)
    ((hF.continuous_deriv (by simp)).comp (continuous_id.max continuous_const))
    (fun t ↦ (hFc _ (le_max_right t 0)).2.2)
    (hE.of_le (by simp)) (hU.of_le (by simp)) (fun x ↦ (hj x).1) (fun x ↦ (hj x).2) hd
    (fun x ↦ ((s.factor_limit ‖x‖).tendsto_at (show x ∈ closedBall (0 : Plane) ‖x‖ by simp)).comp hφ)
    (fun n x ↦ (s.factor_pos (φ n) x).le) (fun R ↦ ?_)
  · simpa only [W, w, max_eq_left (he _), mul_div_assoc] using h
  · filter_upwards [hφ.eventually (hbound R)] with n hn
    simpa only [w, max_eq_left (s.rescaledEnergy_nonneg _ _), mul_div_assoc] using
      hn F c hF hF₀ hc hFc

end CriticalPoint.SphereWavelengthSequence
