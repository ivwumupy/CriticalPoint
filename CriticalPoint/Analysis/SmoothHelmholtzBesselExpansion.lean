module

public import CriticalPoint.Analysis.HelmholtzBesselExpansion
public import CriticalPoint.Analysis.SmoothAngularExpansion
import Mathlib.Tactic

/-! Local smooth convergence of the Fourier–Bessel expansion in Lemma A.10. -/

public section
open Complex Set Filter
open scoped ContDiff Topology
namespace CriticalPoint

/-- The Bessel terms extend smoothly through the origin. Their finite sums and all
their spatial derivatives converge uniformly on compact subsets of the plane. -/
theorem exists_smooth_helmholtz_bessel_expansion (U : ℂ → ℝ) (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z) :
    ∃ (c : ℤ → ℂ) (F : ℤ → ℂ → ℂ),
      (∀ m, c (-m) = (-1 : ℂ) ^ m * star (c m)) ∧
      (∀ m, ContDiff ℝ ∞ (F m)) ∧
      (∀ m (r : ℝ), 0 ≤ r → ∀ z : ℂ, ‖z‖ = 1 →
        F m ((r : ℂ) * z) = c m * besselJ m r * z^m) ∧
      ∀ (K : Set ℂ), IsCompact K → ∀ n : ℕ,
        TendstoUniformlyOn (fun S : Finset ℤ ↦ iteratedFDeriv ℝ n (∑ m ∈ S, F m))
          (iteratedFDeriv ℝ n (fun x ↦ (U x : ℂ))) atTop K := by
  obtain ⟨c, hc, -⟩ := existsUnique_helmholtz_bessel_coefficients U hU he
  let V (x : ℂ) := (U x : ℂ)
  have hV : ContDiff ℝ ∞ V := ofRealCLM.contDiff.comp hU
  refine ⟨c, angularProjector V, hc.2.1, angularProjector_contDiff hV, ?_,
    fun K hK n ↦ tendstoUniformlyOn_angularProjector_jets V hV K hK n⟩
  intro m r hr z hz
  let W (x : ℂ) := U (z*x)
  let a (n : ℤ) := c n * z^n
  have hs (w : ℂ) (hw : ‖w‖ = 1) :
      HasSum (fun n : ℤ ↦ a n * besselJ n r * w^n) (W ((r : ℂ)*w) : ℂ) := by
    have h := hc.2.2 r hr (z*w) (by rw [norm_mul, hz, hw, one_mul])
    rw [show (r : ℂ)*(z*w) = z*(r*w) by ring] at h
    apply h.congr_fun
    intro n
    simp only [a, mul_zpow]
    ring
  have h := angularFourierMode_eq_of_bessel_series W a r hs m
  have hF : angularProjector V m ((r : ℂ)*z) = angularFourierMode W m r := by
    unfold angularProjector angularFourierMode
    congr 1
    funext t
    simp only [V, W, circleMap, zero_add]
    congr 2
    ring
  rw [hF, h]
  dsimp [a]
  ring

end CriticalPoint
