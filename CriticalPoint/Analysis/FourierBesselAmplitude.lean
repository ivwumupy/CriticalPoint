module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! The angular amplitude in the leading term of Proposition 7.11. -/

@[expose] public noncomputable section
open Complex MeasureTheory
open scoped ComplexConjugate
namespace CriticalPoint

/-- The amplitude obtained by applying the fixed-order Bessel phase to each mode. -/
def fourierBesselAmplitude (c : ℤ → ℂ) (z : Circle) : ℂ :=
  ∑' m : ℤ, (-I) ^ m * c m * (z : ℂ) ^ m

theorem fourierBesselAmplitude_continuous (c : ℤ → ℂ) (hc : Summable c) :
    Continuous (fourierBesselAmplitude c) := by
  refine continuous_tsum (u := fun m ↦ ‖c m‖) ?_ hc.norm ?_
  · intro m
    exact continuous_const.mul (continuous_subtype_val.zpow₀ m (fun z : Circle ↦ Or.inl z.coe_ne_zero))
  · intro m z
    simp

theorem fourierBesselAmplitude_antipodal (c : ℤ → ℂ)
    (hs : ∀ m, c (-m) = (-1 : ℂ) ^ m * star (c m)) (z : Circle) :
    fourierBesselAmplitude c (-z) = conj (fourierBesselAmplitude c z) := by
  unfold fourierBesselAmplitude
  rw [Complex.conj_tsum]
  rw [← (Equiv.neg ℤ).tsum_eq (fun m : ℤ ↦ conj ((-I)^m * c m * (z : ℂ)^m))]
  apply tsum_congr
  intro m
  simp only [Equiv.neg_apply, hs, map_mul, map_zpow₀, map_neg,
    Circle.coe_neg, map_one, starRingEnd_apply, star_star]
  have hi : I⁻¹ = -I := by rw [inv_eq_of_mul_eq_one_right]; simp
  have hz : star (z : ℂ) = (z : ℂ)⁻¹ := (Complex.inv_eq_conj z.norm_coe).symm
  rw [hz]
  rw [show -(z : ℂ) = (-1 : ℂ) * z by ring, mul_zpow]
  simp only [zpow_neg, inv_zpow, inv_inv]
  rw [show star I = -I from Complex.conj_I, neg_neg, ← inv_zpow, hi]
  ring

/-- Fourier orthogonality recovers every coefficient from the continuous amplitude. -/
theorem fourierCoeff_fourierBesselAmplitude (c : ℤ → ℂ) (hc : Summable c) (n : ℤ) :
    fourierCoeff (fun x : AddCircle (1 : ℝ) ↦ fourierBesselAmplitude c x.toCircle) n =
      (-I)^n * c n := by
  let μ := @AddCircle.haarAddCircle 1 inferInstance
  let F (m : ℤ) (x : AddCircle (1 : ℝ)) : ℂ :=
    fourier (-n) x * ((-I)^m * c m * fourier m x)
  have hnorm (m : ℤ) (x : AddCircle (1 : ℝ)) : ‖F m x‖ = ‖c m‖ := by
    simp [F, fourier_apply]
  have hcont (m : ℤ) : Continuous (F m) :=
    (fourier (-n)).continuous.mul (continuous_const.mul (fourier m).continuous)
  have hFi (m) : Integrable (F m) μ :=
    (hcont m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsumInt : Summable (fun m ↦ ∫ x, ‖F m x‖ ∂μ) := by
    simpa only [hnorm, integral_const, probReal_univ, one_smul] using hc.norm
  have hser (x : AddCircle (1 : ℝ)) : HasSum (fun m ↦ F m x)
      (fourier (-n) x * fourierBesselAmplitude c x.toCircle) := by
    have hm : Summable (fun m : ℤ ↦ (-I)^m * c m * (x.toCircle : ℂ)^m) := by
      apply Summable.of_norm
      simpa [norm_mul] using hc.norm
    apply (hm.hasSum.mul_left (fourier (-n) x)).congr_fun
    intro m
    simp [F, fourier_apply, AddCircle.toCircle_zsmul]
  change (∫ x, fourier (-n) x * fourierBesselAmplitude c x.toCircle ∂μ) = _
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hser x).tsum_eq.symm),
    ← integral_tsum_of_summable_integral_norm hFi hsumInt]
  have hterm (m : ℤ) : (∫ x, F m x ∂μ) =
      ((-I)^m * c m) * ((Pi.single m 1 : ℤ → ℂ) n) := by
    rw [← fourierCoeff_fourier (T := (1 : ℝ)) m, ← fourierCoeff.const_mul]
    rfl
  simp_rw [hterm]
  simp [Pi.single_apply]

theorem fourierBesselAmplitude_exists_ne_zero (c : ℤ → ℂ) (hc : Summable c) (hne : c ≠ 0) :
    ∃ z, fourierBesselAmplitude c z ≠ 0 := by
  by_contra! h
  apply hne
  funext n
  have he := fourierCoeff_fourierBesselAmplitude c hc n
  simp [h, fourierCoeff] at he
  exact he.resolve_left (zpow_ne_zero _ (neg_ne_zero.mpr I_ne_zero))

end CriticalPoint
