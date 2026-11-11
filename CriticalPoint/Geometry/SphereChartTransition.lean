module

public import CriticalPoint.Geometry.SphereComplexCharts
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The tangent transition between the complex charts of the two-sphere. -/

@[expose] public section

open Filter
open scoped ContDiff Manifold Topology

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

/-- Pullback of a fiber pairing through the north and south stereographic charts
on their overlap. The transition is complex inversion, whose derivative is
multiplication by `-(z ^ 2)⁻¹`. -/
theorem sphereChart_pairing_overlap {A : Type*} (F : TwoSphere → M)
    (hF : ContMDiff model model ∞ F) (B : ∀ p : M,
      TangentSpace model p → TangentSpace model p → A)
    {z : ℂ} (hz : z ≠ 0) (v w : ℂ) :
    B (F (sphereNorthChart z))
        (mfderiv 𝓘(ℝ, ℂ) model (F ∘ sphereNorthChart) z v)
        (mfderiv 𝓘(ℝ, ℂ) model (F ∘ sphereNorthChart) z w) =
      B (F (sphereSouthChart z⁻¹))
        (mfderiv 𝓘(ℝ, ℂ) model (F ∘ sphereSouthChart) z⁻¹ (-(z ^ 2)⁻¹ * v))
        (mfderiv 𝓘(ℝ, ℂ) model (F ∘ sphereSouthChart) z⁻¹ (-(z ^ 2)⁻¹ * w)) := by
  have hL : (F ∘ sphereNorthChart) =ᶠ[𝓝 z]
      (F ∘ sphereSouthChart) ∘ (fun x : ℂ ↦ x⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with x hx
    exact congrArg F (sphereNorthChart_overlap hx)
  have hinv := (hasFDerivAt_inv hz).restrictScalars ℝ
  have hSouth : MDifferentiableAt 𝓘(ℝ, ℂ) model (F ∘ sphereSouthChart) z⁻¹ :=
    ((hF.comp sphereSouthChart_smooth) z⁻¹).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (x := z) hSouth hinv.hasMFDerivAt.mdifferentiableAt
  have hD := hL.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := model)
  rw [hcomp, mfderiv_eq_fderiv, hinv.fderiv] at hD
  have ht (a : ℂ) :
      (mfderiv 𝓘(ℝ, ℂ) model (F ∘ sphereNorthChart) z a : Plane) =
      (mfderiv 𝓘(ℝ, ℂ) model (F ∘ sphereSouthChart) z⁻¹ (-(z ^ 2)⁻¹ * a) : Plane) := by
    have h := congrArg (fun f : ℂ →L[ℝ] Plane ↦ f a) hD
    change (mfderiv 𝓘(ℝ, ℂ) model (F ∘ sphereNorthChart) z a : Plane) =
      (mfderiv 𝓘(ℝ, ℂ) model (F ∘ sphereSouthChart) z⁻¹ (a * (-(z ^ 2)⁻¹)) : Plane) at h
    rwa [mul_comm a] at h
  change B (F (sphereNorthChart z)) (_ : Plane) (_ : Plane) =
    B (F (sphereSouthChart z⁻¹)) (_ : Plane) (_ : Plane)
  rw [ht v, ht w, sphereNorthChart_overlap hz]

end CriticalPoint
