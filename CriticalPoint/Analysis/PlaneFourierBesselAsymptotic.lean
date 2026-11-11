module

public import CriticalPoint.Analysis.FourierBesselRadialAsymptotic
public import CriticalPoint.Analysis.ConjugateAngularPhase
import CriticalPoint.Analysis.BesselTurningPointBound
import CriticalPoint.Analysis.BesselFixedOrderAsymptotic
import Mathlib.Tactic

/-! The real cosine form of Proposition 7.11 in the wavelength coordinates. -/

public section
open Complex Filter Metric Set
open scoped Topology ComplexConjugate
namespace CriticalPoint

theorem plane_cosine_asymptotic_of_bessel_tail (U : Plane → ℝ) (c : ℤ → ℂ)
    (hne : c ≠ 0) (hsym : ∀ m, c (-m) = (-1 : ℂ)^m * star (c m))
    (hU : ∀ r : ℝ, 0 < r → ∀ z : Circle,
      HasSum (fun m : ℤ ↦ c m * besselJ m r * (z : ℂ)^m)
        (U (r • Complex.orthonormalBasisOneI.repr (z : ℂ)) : ℂ))
    {C : ℝ} (hC : 0 ≤ C) (hsq : ∀ M : ℝ, 1 ≤ M → ∀ T : Finset ℤ,
      (∀ m ∈ T, M < |(m : ℝ)|) → ∑ m ∈ T, ‖c m‖ ^ 2 ≤ C * M ^ (-(3/2) : ℝ))
    :
    ∃ p ψ : sphere (0 : Plane) 1 → ℝ, Continuous p ∧ (∃ z, p z ≠ 0) ∧
      ContinuousOn ψ {z | p z ≠ 0} ∧ ∀ ε > 0, ∀ᶠ r : ℝ in atTop,
        ∀ z : sphere (0 : Plane) 1,
          |√r * U (r • (z : Plane)) - p z * Real.cos (r + ψ z)| < ε := by
  let e := Complex.orthonormalBasisOneI.repr
  let d (x : sphere (0 : Plane) 1) : Circle := ⟨e.symm x,
    mem_sphere_zero_iff_norm.mpr ((e.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
  have hc : Summable c := ((angular_norm_tail_of_sq_tail c (ε := 1/4) (by norm_num) hC
    (by norm_num; exact hsq)).1).of_norm
  obtain ⟨K,hK,hJ⟩ := besselJ_uniform_bound_of_two_mul_order_le
  have h := uniform_fourier_bessel_asymptotic c _ hsym hU hC hsq hK.le
    (Eventually.of_forall fun r m hm ↦ hJ m r (by linarith)) tendsto_besselJ_fixed_order
  refine exists_cosine_asymptotic_of_antipodal_conj U (fourierBesselAmplitude c ∘ d)
    ((fourierBesselAmplitude_continuous c hc).comp
      ((e.symm.continuous.comp continuous_subtype_val).subtype_mk _))
    ?_ (√(2/Real.pi)) (by positivity) (-(Real.pi/4)) ?_ ?_
  · intro x
    change fourierBesselAmplitude c (d (-x)) = conj (fourierBesselAmplitude c (d x))
    rw [show d (-x) = -(d x) from Subtype.ext (e.symm.map_neg _)]
    exact fourierBesselAmplitude_antipodal c hsym _
  · obtain ⟨z,hz⟩ := fourierBesselAmplitude_exists_ne_zero c hc hne
    let x : sphere (0 : Plane) 1 := ⟨e (z : ℂ), mem_sphere_zero_iff_norm.mpr
      ((e.norm_map _).trans z.norm_coe)⟩
    exact ⟨x, by simpa only [Function.comp_apply, show d x = z from
      Subtype.ext (e.symm_apply_apply _)] using hz⟩
  · intro ε hε
    filter_upwards [h ε hε] with r hr x
    have ht := hr (d x)
    change ‖(√r : ℂ) * (U (r • e (e.symm (x : Plane))) : ℂ) - _‖ < ε at ht
    rw [e.apply_symm_apply, ← ofReal_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs] at ht
    simpa only [Function.comp_apply, ofReal_neg, ← sub_eq_add_neg, ofReal_sub, ofReal_div, ofReal_ofNat] using ht

end CriticalPoint
