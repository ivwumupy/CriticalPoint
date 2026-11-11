module

public import CriticalPoint.Asymptotics.WavelengthWeightedLogGradient
public import CriticalPoint.Asymptotics.WavelengthEnergyJetLimit
public import CriticalPoint.Analysis.PlanarLorentzianFatou
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-! The Lorentzian-weight case of (6.4) for the planar limit of Proposition 6.5. -/

@[expose] public noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology Manifold ContDiff

namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The full-plane weighted Dirichlet bound for every Lorentzian weight. The
ratio equals zero at a critical point by totalized division. -/
theorem planar_limit_regularized_lorentzian_bound {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ 2 U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hDu : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hDDu : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) :
    let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
    ∃ K : ℝ, 0 < K ∧ ∀ ε ≥ 0, ∀ m : ℝ, ∀ H > 0,
      let W := fun x ↦ ‖fderiv ℝ E x‖ ^ 2 /
        (‖fderiv ℝ U x‖ ^ 2 * (E x + ε) * (H ^ 2 + (Real.log (E x + ε) - m) ^ 2))
      Integrable W volume ∧ (∫ x, W x) ≤ K * Real.pi / H := by
  let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
  let I := (InnerProductSpace.toDual ℝ Plane).symm
  have hG : ContDiff ℝ 1 (fun x ↦ I (fderiv ℝ U x)) :=
    I.toContinuousLinearEquiv.contDiff.comp (hU.fderiv_right (m := 1) (by norm_num))
  have hCE : ContDiff ℝ 1 E := by
    simpa only [E, Function.comp_def, LinearIsometryEquiv.norm_map] using
      ((hU.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).pow 2).add (hG.norm_sq ℝ)
  obtain ⟨K, hK, hbound⟩ := s.exists_uniform_weightedEnergyDensity_bound
  refine ⟨K, hK, ?_⟩
  intro ε hε₀ m H hH
  let eps (j : ℕ) := ε + 1 / ((j : ℝ) + 1)
  have hε (j) : 0 < eps j := by dsimp [eps]; positivity
  let W := fun x ↦ ‖fderiv ℝ E x‖ ^ 2 /
    (‖fderiv ℝ U x‖ ^ 2 * (E x + ε) * (H ^ 2 + (Real.log (E x + ε) - m) ^ 2))
  change Integrable W volume ∧ _
  apply integral_le_of_lorentzian_disk_limits (fun j ↦ s.weightedEnergyDensity (φ j) (eps j) m H)
      W (by positivity)
  · have hDE := (hCE.continuous_fderiv (by norm_num)).measurable
    have hDU := (hU.continuous_fderiv (by norm_num)).measurable
    have hA := hCE.continuous.measurable.add_const ε
    exact ((hDE.norm.pow_const 2).div (((hDU.norm.pow_const 2).mul hA).mul
      (measurable_const.add ((hA.log.sub measurable_const).pow_const 2)))).aestronglyMeasurable
  · intro x
    dsimp [W, E]
    positivity
  · exact Eventually.of_forall fun j x ↦ by
      dsimp only [weightedEnergyDensity]
      have := s.factor_pos (φ j) x
      have := s.rescaledEnergy_nonneg (φ j) x
      have := hε j
      positivity
  · intro R
    exact (hφ.eventually (hbound R)).mono fun j hj ↦ hj (eps j) (hε j) m H hH
  · intro x hx
    have hgrad : ‖fderiv ℝ U x‖ ≠ 0 := by
      intro hz
      simp [W, hz] at hx
    have hE : 0 < E x := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hgrad)
    have hA := add_pos_of_pos_of_nonneg hE hε₀
    have hden : ‖fderiv ℝ U x‖ ^ 2 * (E x + ε) * (H ^ 2 + (Real.log (E x + ε) - m) ^ 2) ≠ 0 := by positivity
    have hxR : x ∈ closedBall (0 : Plane) ‖x‖ := by simp
    have hρ := ((s.factor_limit ‖x‖).tendsto_at hxR).comp hφ
    obtain ⟨hv, hd⟩ := s.rescaledEnergy_jet_tendsto hφ x hU.contDiffAt (hu x) (hDu x) (hDDu x)
    have heps : Tendsto eps atTop (𝓝 ε) := by
      simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add ε
    have ha := hv.add heps
    have hl := (Real.continuousAt_log hA.ne').tendsto.comp ha
    have h := (hρ.mul (hd.norm.pow 2)).div
      ((((hDu x).norm.pow 2).mul ha).mul (tendsto_const_nhds.add ((hl.sub_const m).pow 2))) hden
    simpa only [weightedEnergyDensity, Function.comp_def, Pi.div_def, one_mul, W, E] using h

/-- The Lorentzian-weight estimate for the singular energy of the same limit. -/
theorem planar_limit_lorentzian_bound {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ 2 U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hDu : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hDDu : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) :
    let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℝ, ∀ H > 0,
      let W := fun x ↦ ‖fderiv ℝ E x‖ ^ 2 /
        (‖fderiv ℝ U x‖ ^ 2 * E x * (H ^ 2 + (Real.log (E x) - m) ^ 2))
      Integrable W volume ∧ (∫ x, W x) ≤ K * Real.pi / H := by
  obtain ⟨K, hK, h⟩ := s.planar_limit_regularized_lorentzian_bound hφ hU hu hDu hDDu
  exact ⟨K, hK, by simpa only [add_zero] using h 0 le_rfl⟩

end CriticalPoint.SphereWavelengthSequence
