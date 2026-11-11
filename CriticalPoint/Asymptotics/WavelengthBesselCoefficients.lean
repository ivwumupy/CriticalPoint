module

public import CriticalPoint.Asymptotics.SphereHelmholtzLimit
public import CriticalPoint.Asymptotics.WavelengthIsotropicCenter
public import CriticalPoint.Asymptotics.WavelengthBesselObstruction
public import CriticalPoint.Analysis.HelmholtzCoefficientRecovery
public import CriticalPoint.Analysis.HelmholtzBesselExpansion
import Mathlib.Tactic

/-! Fourier–Bessel coefficients and recovery columns of the normalized sphere limit. -/

public noncomputable section
open Complex Filter Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint

private theorem laplacian_in_complex_coordinates (U : Plane → ℝ) (hU : ContDiff ℝ ∞ U)
    (z : ℂ) :
    let J := Complex.orthonormalBasisOneI.repr
    Laplacian.laplacian (U ∘ J) z = Laplacian.laplacian U (J z) := by
  intro J
  let B := Complex.orthonormalBasisOneI
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ B,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis U (B.map J)]
  have h := J.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right
    hU z (i := 2) (by simp)
  change (∑ i, iteratedFDeriv ℝ 2 (U ∘ J.toContinuousLinearEquiv.toContinuousLinearMap) z
    ![B i, B i]) = _
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply congrArg (iteratedFDeriv ℝ 2 U (J z))
  funext j
  fin_cases j <;> rfl

/-- The normalized limit in the complex coordinates used for the Bessel expansion,
with the same subsequence for the values and the first two jets. -/
theorem exists_sphere_complex_helmholtz_limit
    {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] (g : SmoothMetric M) (hM : IsSphereSurface M)
    (hb : HasFiniteCriticalSequence g) :
    let J := Complex.orthonormalBasisOneI.repr.symm
    ∃ (s : SphereWavelengthSequence g) (φ : ℕ → ℕ) (U : ℂ → ℝ),
      StrictMono φ ∧ ContDiff ℝ ∞ U ∧ (∀ z, -Laplacian.laplacian U z = U z) ∧ U ≠ 0 ∧
      (∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K) ∧
      (∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
        (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k (U ∘ J)) atTop K) := by
  intro J
  obtain ⟨s, φ, V, hφ, hV, hv, hj, he, _, hn⟩ := exists_sphere_helmholtz_limit g hM hb
  let U := V ∘ Complex.orthonormalBasisOneI.repr
  have hUV : U ∘ J = V := by
    funext x
    exact congrArg V (Complex.orthonormalBasisOneI.repr.apply_symm_apply x)
  refine ⟨s, φ, U, hφ, hV.comp Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff,
    fun z ↦ ?_, fun hz ↦ hn ?_, hUV ▸ hv, hUV ▸ hj⟩
  · rw [show Laplacian.laplacian U z = _ from laplacian_in_complex_coordinates V hV z]
    exact he _
  · rw [← hUV, hz]
    rfl

namespace SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- Corollary 6.6 excludes the rotated complex exponentials in Proposition 7.4. -/
theorem limit_ne_rotated_wave {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {U : ℂ → ℝ} (hn : U ≠ 0)
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    (hj : ∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k (U ∘ J)) atTop K)
    (ζ A : ℂ) (hζ : ‖ζ‖ = 1) :
    ¬ ∀ w : ℂ, U (ζ*w) = 2 * (A * exp (w.im * I)).re := by
  intro hw
  have he (z : ℂ) : ζ * (ζ⁻¹ * z) = z := by
    rw [← mul_assoc, mul_inv_cancel₀ (show ζ ≠ 0 by intro h; simp [h] at hζ), one_mul]
  have hA : A ≠ 0 := by
    rintro rfl
    apply hn
    funext z
    simpa [he] using hw (ζ⁻¹*z)
  let ξ := J.symm (ζ*I)
  have hξ : ‖ξ‖ = 1 := by simp [ξ, hζ]
  apply s.limit_ne_planeWave hφ hu hj (2*‖A‖) A.arg (mul_ne_zero (by norm_num)
    (norm_ne_zero_iff.mpr hA)) ξ hξ
  funext y
  have hphase : inner ℝ ξ y = (ζ⁻¹ * J y).im := by
    rw [← J.inner_map_map, show J ξ = ζ*I from J.apply_symm_apply _, Complex.inv_eq_conj hζ,
      real_inner_eq_re_inner ℂ, RCLike.inner_apply']
    simp [Complex.mul_re, Complex.mul_im]
    ring
  change U (J y) = _
  rw [← he (J y), hw, hphase]
  conv_lhs => rw [← norm_mul_exp_arg_mul_I A, mul_assoc, ← Complex.exp_add]
  rw [show (A.arg : ℂ)*I + ↑(ζ⁻¹ * J y).im*I = ↑((ζ⁻¹ * J y).im + A.arg)*I by push_cast; ring,
    Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, mul_assoc]

/-- The coefficients recovered from the actual limit are nonzero, and the
sublinear bound on its square gives the finite column representation of (7.3). -/
theorem exists_limit_bessel_coefficients {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z) (hn : U ≠ 0)
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    (hj : ∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k (U ∘ J)) atTop K) :
    ∃ c : ℤ → ℂ, c ≠ 0 ∧
      (∀ m r, 0 ≤ r → angularFourierMode U m r = c m * besselJ m r) ∧
      (∀ m, c (-m) = (-1 : ℂ)^m * star (c m)) ∧
      (∀ r : ℝ, 0 ≤ r → ∀ z : ℂ, ‖z‖ = 1 →
        HasSum (fun m : ℤ ↦ c m * besselJ m r * z^m) (U (r*z) : ℂ)) ∧
      ((∃ C : ℝ, 0 ≤ C ∧ ∀ w, U w ^ 2 ≤ C*(1+‖w‖)) →
        ∃ (n : ℕ) (_ : n ≤ 3) (j : Fin n → ℤ) (η : Fin n → ℂ),
          ∀ m, c m = ∑ i, η i * angularProductColumn c (j i) m) := by
  obtain ⟨c, ⟨hc, hs, hexp⟩, _⟩ := existsUnique_helmholtz_bessel_coefficients U hU he
  have hne : c ≠ 0 := by
    rintro rfl
    apply hn
    funext w
    have h := hexp ‖w‖ (norm_nonneg _) (exp (w.arg*I)) (by simp [norm_exp])
    rw [norm_mul_exp_arg_mul_I] at h
    simpa using h.tsum_eq.symm
  exact ⟨c, hne, hc, hs, hexp, fun hg ↦ helmholtz_angular_coefficient_recovery U c hne hs hexp hg
    (s.limit_ne_rotated_wave hφ J hn hu hj)⟩

end SphereWavelengthSequence
end CriticalPoint
