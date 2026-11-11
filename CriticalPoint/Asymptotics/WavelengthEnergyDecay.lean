module

public import CriticalPoint.Asymptotics.WavelengthLimitEnergyGrowth
public import CriticalPoint.Analysis.DiskBesselEnergy
import Mathlib.Tactic

/-! The annular step of Proposition 7.8, from the disk energy to pointwise decay. -/

public section
open Filter Metric Set Real MeasureTheory
open scoped Manifold ContDiff Topology
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The coefficient bound of Proposition 7.7, with exponent δ, yields
pointwise decay of the full energy with exponent −1 + 2δ. The good circles
are the ones supplied by Lemma 7.1. -/
theorem energy_decay_of_coefficient_heads {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z)
    (hlim : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    {c : ℤ → ℂ} (hc : ∀ m r, 0 ≤ r → angularFourierMode U m r = c m * Complex.besselJ m r)
    (hsym : ∀ m, c (-m) = (-1 : ℂ)^m * star (c m))
    {δ A : ℝ} (hδ : δ ≤ 2) (hA : 0 ≤ A)
    (hhead : ∀ R : ℝ, 1 ≤ R → ∀ T : Finset ℤ, (∀ m ∈ T, |(m:ℝ)| ≤ R) →
      ∑ m ∈ T, ‖c m‖^2 ≤ A * R^δ)
    {a : ℝ} (ha : 0 ≤ a)
    (hcircle : ∀ R ≥ 1, ∃ r ∈ Ioo R (2*R), ∀ z : ℂ, ‖z‖ = r →
      helmholtzEnergy U z ≤ a * (∫ w in ball 0 (2*R), helmholtzEnergy U w) / R^2) :
    ∃ C > (0 : ℝ), ∀ z, helmholtzEnergy U z ≤ C * (1+‖z‖)^(-1+2*δ) := by
  obtain ⟨B,hB,hI⟩ := disk_bessel_energy_of_coefficient_heads (hU.of_le (by simp))
    hc hsym hδ hA hhead
  let K := a * B * (2:ℝ)^(1+2*δ)
  let p := (-1+2*δ)/2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hR (n : ℕ) : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  choose r hr hb using fun n ↦ hcircle ((2:ℝ)^n) (hR n)
  obtain ⟨D,hD,hUbd⟩ := s.rpow_bound_of_dyadic_circle_bounds hφ
    (hU.continuous.comp J.continuous) hlim r
    (fun n ↦ ⟨(hr n).1, by simpa only [pow_succ'] using (hr n).2⟩)
    (C := √K) (ε := p) (sqrt_nonneg _) (fun n x hx ↦ by
      let R := (2:ℝ)^n
      have hRpos : 0 < R := zero_lt_one.trans_le (hR n)
      have hI' := hI (2*R) (by linarith [hR n])
      change (∫ w in ball 0 (2*R), helmholtzEnergy U w) ≤ _ at hI'
      have hsq : U (J x)^2 ≤ K * R^(-1+2*δ) := calc
        _ ≤ helmholtzEnergy U (J x) := le_add_of_nonneg_right (sq_nonneg _)
        _ ≤ _ := hb n (J x) (by simpa using hx)
        _ ≤ a * (B * (2*R)^(1+2*δ)) / R^2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hI' ha) (sq_nonneg R)
        _ = K * R^(-1+2*δ) := by
          rw [div_eq_iff (pow_ne_zero _ hRpos.ne'), Real.mul_rpow (by norm_num) hRpos.le]
          rw [show (R^2 : ℝ) = R^(2:ℝ) by rw [Real.rpow_two]]
          dsimp only [K]
          rw [mul_assoc (a * B * _), ← Real.rpow_add hRpos]
          ring_nf
      have hpp : (R^p)^2 = R^(-1+2*δ) := by
        rw [sq, ← Real.rpow_add hRpos, show p+p = -1+2*δ by dsimp [p]; ring]
      change |U (J x)| ≤ √K * R^p
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs, mul_pow, Real.sq_sqrt hK, hpp]
      exact hsq)
  have hUbd' (z : ℂ) : |U z| ≤ D * (1+‖z‖)^p := by simpa using hUbd (J.symm z)
  simpa only [show p+p = -1+2*δ by dsimp [p]; ring] using
    helmholtz_energy_of_power_bound hU he hD hUbd'

end CriticalPoint.SphereWavelengthSequence
