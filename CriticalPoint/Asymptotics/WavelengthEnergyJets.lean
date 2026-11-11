module

public import CriticalPoint.Asymptotics.WavelengthEnergyJetLimit

/-! Passage from the multilinear jets of Proposition 6.5 to the energy jets of §6.2. -/

public section
open Filter
open scoped Topology Manifold ContDiff

namespace CriticalPoint.SphereWavelengthSequence

/-- Evaluation and currying of the first two jets at a fixed point. -/
theorem fderiv_limits_of_iteratedFDeriv {u : ℕ → Plane → ℝ} {U : Plane → ℝ} (x : Plane)
    (hjet : ∀ k ≤ 2, Tendsto (fun j ↦ iteratedFDeriv ℝ k (u j) x)
      atTop (𝓝 (iteratedFDeriv ℝ k U x))) :
    Tendsto (fun j ↦ fderiv ℝ (u j) x) atTop (𝓝 (fderiv ℝ U x)) ∧
    Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (u j)) x) atTop (𝓝 (fderiv ℝ (fderiv ℝ U) x)) := by
  let cur {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :=
    continuousMultilinearCurryFin1 ℝ Plane F
  have hcur {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Plane → F) :
      cur (iteratedFDeriv ℝ 1 f x) = fderiv ℝ f x := by
    ext v
    simp [cur, continuousMultilinearCurryFin1_apply]
  have hd := ((cur (F := ℝ)).continuous.tendsto _).comp (hjet 1 (by decide))
  simp only [Function.comp_def, hcur] at hd
  let T := continuousMultilinearCurryRightEquiv' ℝ 1 Plane ℝ
  have hT (f : Plane → ℝ) : T (iteratedFDeriv ℝ 2 f x) =
      iteratedFDeriv ℝ 1 (fderiv ℝ f) x := by
    change T (iteratedFDeriv ℝ (1 + 1) f x) = _
    rw [iteratedFDeriv_succ_eq_comp_right]
    exact T.apply_symm_apply _
  have h₂ := ((cur (F := Plane →L[ℝ] ℝ)).continuous.tendsto _).comp
    ((T.continuous.tendsto _).comp (hjet 2 le_rfl))
  simp only [Function.comp_def, hT, hcur] at h₂
  exact ⟨hd, h₂⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The compactness conclusion in Proposition 6.5 controls both differentials appearing
in the weighted energy quotient at each fixed point. -/
theorem energy_jets_of_iteratedFDeriv_limit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (x : Plane) (hU : ContDiffAt ℝ 2 U x)
    (hu : Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hjet : ∀ k ≤ 2, Tendsto (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j)) x)
      atTop (𝓝 (iteratedFDeriv ℝ k U x))) :
    let E := fun y ↦ U y ^ 2 + ‖fderiv ℝ U y‖ ^ 2
    Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)) ∧
    Tendsto (fun j ↦ s.rescaledEnergy (φ j) x) atTop (𝓝 (E x)) ∧
    Tendsto (fun j ↦ fderiv ℝ (s.rescaledEnergy (φ j)) x) atTop (𝓝 (fderiv ℝ E x)) := by
  obtain ⟨hd, h₂⟩ := fderiv_limits_of_iteratedFDeriv x hjet
  exact ⟨hd, s.rescaledEnergy_jet_tendsto hφ x hU hu hd h₂⟩

end CriticalPoint.SphereWavelengthSequence
