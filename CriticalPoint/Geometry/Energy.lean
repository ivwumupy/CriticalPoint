module

public import CriticalPoint.Geometry.Surface
public import CriticalPoint.Algebra.Energy

/-!
# Positivity of eigenfunction energy on a surface

The metric dual of a differential vanishes exactly when the differential
vanishes. Surjectivity of the differential at every zero of a real function
therefore rules out a simultaneous zero of the function and its gradient.
For a positive spectral parameter the energy is consequently positive at
every point, so its logarithm is well defined in the usual analytic sense.

Source: Gu–Yau, `critical-points.pdf`, §2.1–2.2. The eigenfunction equation
is not needed for this particular consequence of regularity.
-/

public section

open Bundle
open scoped Manifold ContDiff
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]

theorem gradient_eq_zero_iff (u : M → ℝ) (x : M) :
    gradient u x = 0 ↔ mfderiv model 𝓘(ℝ, ℝ) u x = 0 := by
  exact (InnerProductSpace.toDual ℝ (TangentSpace model x)).symm.map_eq_zero_iff

theorem gradient_ne_zero_of_regular_zero {u : M → ℝ}
    (hreg : ZeroIsRegular u) {x : M} (hx : u x = 0) : gradient u x ≠ 0 := by
  intro hg
  have hd := (gradient_eq_zero_iff u x).mp hg
  obtain ⟨v, hv⟩ := hreg x hx ((NormedSpace.fromTangentSpace (u x)).symm (1 : ℝ))
  have hh := congrArg (NormedSpace.fromTangentSpace (u x)) hv
  simp [hd] at hh

theorem energy_pos_on_surface {u : M → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hreg : ZeroIsRegular u) (x : M) :
    0 < energy lam (u x) (gradient u x) := by
  exact energy_pos_of_regular_zero hlam (gradient_ne_zero_of_regular_zero hreg)

end CriticalPoint
