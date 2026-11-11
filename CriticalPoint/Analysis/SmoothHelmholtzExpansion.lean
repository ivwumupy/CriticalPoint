module

public import CriticalPoint.Analysis.SmoothAngularExpansion
public import CriticalPoint.Analysis.HelmholtzBesselExpansion
import Mathlib.Tactic

/-! The spatial Fourier–Bessel series of Lemma A.10 converges in local smooth topology. -/

public noncomputable section
open Complex Filter Set
open scoped Topology ContDiff
namespace CriticalPoint

/-- The polar expression is defined also at zero, where `arg 0 = 0`. -/
def spatialBesselMode (c : ℤ → ℂ) (m : ℤ) (x : ℂ) : ℂ :=
  c m * besselJ m ‖x‖ * exp (x.arg * I) ^ m

theorem angularProjector_eq_spatialBesselMode (U : ℂ → ℝ) (c : ℤ → ℂ)
    (hc : ∀ r : ℝ, 0 ≤ r → ∀ z : ℂ, ‖z‖ = 1 →
      HasSum (fun m : ℤ ↦ c m * besselJ m r * z ^ m) (U ((r : ℂ)*z) : ℂ))
    (m : ℤ) : angularProjector (fun y ↦ (U y : ℂ)) m = spatialBesselMode c m := by
  funext x
  let r := ‖x‖
  let z := exp (x.arg * I)
  have hz : ‖z‖ = 1 := by simp [z, norm_exp]
  have hx : (r : ℂ) * z = x := norm_mul_exp_arg_mul_I x
  let V := fun w ↦ U (z * w)
  let d := fun k : ℤ ↦ c k * z^k
  have hV (w : ℂ) (hw : ‖w‖ = 1) :
      HasSum (fun k : ℤ ↦ d k * besselJ k r * w ^ k) (V ((r : ℂ)*w) : ℂ) := by
    have h := hc r (norm_nonneg x) (z*w) (by rw [norm_mul,hz,hw,one_mul])
    rw [← mul_assoc, mul_comm (r : ℂ) z, mul_assoc] at h
    exact h.congr_fun (fun k ↦ by simp only [d, mul_zpow]; ring)
  have coeff := angularFourierMode_eq_of_bessel_series V d r hV m
  have hid : angularFourierMode V m r = angularProjector (fun y ↦ (U y : ℂ)) m x := by
    unfold angularFourierMode angularProjector
    congr 1
    funext t
    simp only [V,circleMap,zero_add]
    rw [← mul_assoc, mul_comm z (r : ℂ), hx]
  rw [← hid, coeff]
  dsimp only [d, spatialBesselMode, r, z]
  ring

/-- Lemma A.10, including smoothness of each mode through the origin and
uniform convergence of every spatial derivative on compact subsets of the plane. -/
theorem exists_smooth_spatialBesselMode_expansion (U : ℂ → ℝ) (hU : ContDiff ℝ ∞ U)
    (hΔ : ∀ x, -Laplacian.laplacian U x = U x) :
    ∃ c : ℤ → ℂ, (∀ m, c (-m) = (-1 : ℂ)^m * star (c m)) ∧
      (∀ m, ContDiff ℝ ∞ (spatialBesselMode c m)) ∧
      ∀ (K : Set ℂ), IsCompact K → ∀ n : ℕ,
        TendstoUniformlyOn (fun s : Finset ℤ ↦ iteratedFDeriv ℝ n (∑ m ∈ s, spatialBesselMode c m))
          (iteratedFDeriv ℝ n (fun x ↦ (U x : ℂ))) atTop K := by
  obtain ⟨c, hc, -⟩ := existsUnique_helmholtz_bessel_coefficients U hU hΔ
  have hV : ContDiff ℝ ∞ (fun x ↦ (U x : ℂ)) := ofRealCLM.contDiff.comp hU
  have he := angularProjector_eq_spatialBesselMode U c hc.2.2
  refine ⟨c, hc.2.1, fun m ↦ he m ▸ angularProjector_contDiff hV m, ?_⟩
  intro K hK n
  simpa only [he] using tendstoUniformlyOn_angularProjector_jets _ hV K hK n

end CriticalPoint
