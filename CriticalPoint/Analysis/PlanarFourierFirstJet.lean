module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Quantitative planar first-derivative evaluation

A fixed positive constant controls the norm of the real Fréchet derivative of
any complex-valued planar Schwartz function at any point by the actual L² norm
of its Fourier transform weighted by (1+|ξ|²)². This is a quantitative order-four
Sobolev evaluation bound, expressed entirely through native Schwartz/Fourier/Lp
objects, with no regularity or elliptic-estimate premise.

The principal theorem supplies the final evaluation step in the coefficient-
freezing construction of a noncritical local elliptic-harmonic coordinate in
Section 5 of the source paper. The interior elliptic estimates that make this
weighted norm small are separate mathematical results.

Native differentiation of the Fourier integral bounds the derivative by its
first frequency moment. On the plane, (1+|ξ|²)⁻¹ is square integrable, so native
Cauchy–Schwarz bounds that moment by the weighted Fourier L² norm. Fourier
inversion and reflection recover the derivative of the original function. The
proof uses the actual Haar volume, not a surrogate norm or distribution model.
-/

@[expose] public noncomputable section
open MeasureTheory FourierTransform
open scoped SchwartzMap Real ENNReal

namespace CriticalPoint

private theorem planar_invweight_memLp :
    MemLp (fun z : ℂ ↦ (1 + ‖z‖ ^ 2)⁻¹) 2 volume := by
  have hc : Continuous (fun z : ℂ ↦ (1 + ‖z‖ ^ 2)⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    intro z
    positivity
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  convert integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℂ)) (r := 4)
    (by simp only [Complex.finrank_real_complex]; norm_num) using 1
  ext z
  norm_num [Real.rpow_neg (by positivity : 0 ≤ (1 : ℝ) + ‖z‖ ^ 2)]

private def planarFourierWeight (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ)) (𝓕 f)

private theorem norm_fderiv_fourier_le_firstMoment (f : 𝓢(ℂ, ℂ)) (x : ℂ) :
    ‖fderiv ℝ (𝓕 (f : ℂ → ℂ)) x‖ ≤ 2 * π * ∫ z : ℂ, ‖z‖ * ‖f z‖ := by
  have hm : Integrable (fun z : ℂ ↦ ‖z‖ * ‖f z‖) := by
    simpa only [pow_one] using f.integrable_pow_mul volume 1
  rw [Real.fderiv_fourier f.integrable hm]
  apply (Real.norm_fourier_le_integral_norm _ x).trans
  have hn : ∀ z : ℂ, ‖VectorFourier.fourierSMulRight (innerSL ℝ) (f : ℂ → ℂ) z‖ =
      2 * π * (‖z‖ * ‖f z‖) := by
    intro z
    rw [VectorFourier.norm_fourierSMulRight, innerSL_apply_norm, mul_assoc]
  simp_rw [hn]
  rw [integral_const_mul]

private theorem firstMoment_le_weightedFourier (f : 𝓢(ℂ, ℂ)) :
    (∫ z : ℂ, ‖z‖ * ‖𝓕 f z‖) ≤
      (∫ z : ℂ, ‖(1 + ‖z‖ ^ 2)⁻¹‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        ‖(planarFourierWeight f).toLp 2‖ := by
  let w := planarFourierWeight f
  let m : ℂ → ℝ := fun z ↦ (1 + ‖z‖ ^ 2)⁻¹
  have hw (z : ℂ) : ‖w z‖ = (1 + ‖z‖ ^ 2) ^ 2 * ‖𝓕 f z‖ := by
    dsimp only [w, planarFourierWeight]
    rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hm := planar_invweight_memLp
  have hwlp := (w.memLp 2 volume).norm
  have hip : Integrable (fun z : ℂ ↦ m z * ‖w z‖) := hm.integrable_mul hwlp
  have hpq : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have hH := integral_mul_norm_le_Lp_mul_Lq (f := m) (g := fun z ↦ ‖w z‖)
    hpq (by simpa using hm) (by simpa using hwlp)
  have hwnorm : ‖w.toLp 2‖ = (∫ z : ℂ, ‖w z‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat, one_div] using
      (SchwartzMap.norm_toLp' (f := w) (p := 2) (μ := (volume : Measure ℂ))
        (by norm_num) (by simp))
  have hfM : Integrable (fun z : ℂ ↦ ‖z‖ * ‖(𝓕 f : 𝓢(ℂ, ℂ)) z‖) := by
    simpa only [pow_one] using
      ((𝓕 f : 𝓢(ℂ, ℂ)).integrable_pow_mul volume 1)
  have hpoint (z : ℂ) : ‖z‖ * ‖(𝓕 f : 𝓢(ℂ, ℂ)) z‖ ≤ m z * ‖w z‖ := by
    rw [hw]
    have hd : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hbound : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
    dsimp only [m]
    rw [← mul_assoc]
    have hcancel : (1 + ‖z‖ ^ 2)⁻¹ * (1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := by
      field_simp
    rw [hcancel]
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  have him := MeasureTheory.integral_mono hfM hip hpoint
  apply him.trans
  rw [hwnorm]
  change (∫ x : ℂ, m x * ‖w x‖) ≤
    (∫ x : ℂ, ‖m x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
      (∫ x : ℂ, ‖w x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hmn : ∀ z : ℂ, ‖m z‖ = m z := fun z ↦ Real.norm_of_nonneg (by dsimp only [m]; positivity)
  simpa only [hmn, norm_norm] using hH

private theorem norm_fderiv_le_fourierFirstMoment (f : 𝓢(ℂ, ℂ)) (x : ℂ) :
    ‖fderiv ℝ (f : ℂ → ℂ) x‖ ≤ 2 * π * ∫ z : ℂ, ‖z‖ * ‖(𝓕 f : 𝓢(ℂ, ℂ)) z‖ := by
  let g : 𝓢(ℂ, ℂ) := 𝓕 f
  have hm : Integrable (fun z : ℂ ↦ ‖z‖ * ‖g z‖) := by
    simpa only [pow_one] using g.integrable_pow_mul volume 1
  have hd := (Real.hasFDerivAt_fourier g.integrable hm (-x)).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).neg)
  have heq : (fun y : ℂ ↦ (𝓕 (g : ℂ → ℂ)) (-y)) = (f : ℂ → ℂ) := by
    funext y
    rw [← Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourierInv_coe,
      show g = 𝓕 f from rfl, fourierInv_fourier_eq]
  have hd' : HasFDerivAt (f : ℂ → ℂ)
      ((fderiv ℝ (𝓕 (g : ℂ → ℂ)) (-x)).comp (-ContinuousLinearMap.id ℝ ℂ)) x := by
    simpa only [heq, Function.comp_def, ← Real.fderiv_fourier g.integrable hm] using hd
  rw [hd'.fderiv]
  calc
    ‖(fderiv ℝ (𝓕 (g : ℂ → ℂ)) (-x)).comp (-ContinuousLinearMap.id ℝ ℂ)‖ ≤
        ‖fderiv ℝ (𝓕 (g : ℂ → ℂ)) (-x)‖ * ‖(-ContinuousLinearMap.id ℝ ℂ)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ (𝓕 (g : ℂ → ℂ)) (-x)‖ := by
      rw [norm_neg, ContinuousLinearMap.norm_id, mul_one]
    _ ≤ _ := norm_fderiv_fourier_le_firstMoment g (-x)

/-- A fixed quantitative bound for first derivative evaluation on the plane
from the actual order-four weighted Fourier L² norm. -/
theorem exists_planar_fourier_first_jet_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(ℂ, ℂ), ∀ x : ℂ,
      ‖fderiv ℝ (f : ℂ → ℂ) x‖ ≤
        C * ‖(SchwartzMap.smulLeftCLM ℂ
          (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ)) (𝓕 f)).toLp 2‖ := by
  let K : ℝ := (∫ z : ℂ, ‖(1 + ‖z‖ ^ 2)⁻¹‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨2 * π * K + 1, by positivity, ?_⟩
  intro f x
  calc
    ‖fderiv ℝ (f : ℂ → ℂ) x‖ ≤ 2 * π * ∫ z : ℂ, ‖z‖ * ‖(𝓕 f : 𝓢(ℂ, ℂ)) z‖ :=
      norm_fderiv_le_fourierFirstMoment f x
    _ ≤ 2 * π * (K * ‖(planarFourierWeight f).toLp 2‖) := by
      exact mul_le_mul_of_nonneg_left (firstMoment_le_weightedFourier f) (by positivity)
    _ ≤ _ := by
      have hn := norm_nonneg ((planarFourierWeight f).toLp 2)
      dsimp only [planarFourierWeight] at hn ⊢
      nlinarith

end CriticalPoint
