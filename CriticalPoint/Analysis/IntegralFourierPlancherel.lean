module

public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic

/-! Plancherel for the integral Fourier transform of an integrable, square-integrable
function. This identifies the ordinary transform used in the polar calculation of
Gu–Yau, Lemma A.5, with mathlib's unitary Fourier transform. -/

public section
open MeasureTheory FourierTransform
open scoped SchwartzMap ContDiff ComplexInnerProductSpace

namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integral_fourier_ae_eq_L2 {f : E → ℂ} (h₁ : Integrable f)
    (h₂ : MemLp f 2) : 𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure E)) := by
  let u := h₂.toLp f
  have hcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (L := innerₗ E) continuous_inner h₁
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num))
  intro φ hφ hcφ
  let ψ : 𝓢(E, ℂ) := (hcφ.comp_left (by simp : Complex.ofReal (0 : ℝ) = 0)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  have h := congrArg (fun T : 𝓢'(E, ℂ) ↦ T ψ) (Lp.fourier_toTemperedDistribution_eq u)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure E)) (ν := (volume : Measure E))
    (L := innerₗ E) Real.continuous_fourierChar continuous_inner ψ.integrable h₁
  have he : (∫ x, (𝓕 ψ) x • f x) = ∫ x, ψ x • (𝓕 f) x := by
    simpa [SchwartzMap.fourier_coe, Real.fourier_eq, innerₗ_apply_apply,
      VectorFourier.fourierIntegral, LinearMap.flip_apply, real_inner_comm] using hswap
  have hu : (∫ x, (𝓕 ψ) x • f x) = ∫ x, (𝓕 ψ) x • u x :=
    integral_congr_ae (h₂.coeFn_toLp.symm.mono fun x hx ↦ congrArg ((𝓕 ψ x) • ·) hx)
  simpa [ψ, Complex.coe_smul, Function.comp_def] using he.symm.trans (hu.trans h)

/-- Integral form of Plancherel with the standard Euclidean Fourier character. -/
theorem integral_fourier_plancherel {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  let u := h₂.toLp f
  let v : Lp ℂ 2 (volume : Measure E) := 𝓕 u
  have hae := integral_fourier_ae_eq_L2 h₁ h₂
  refine ⟨(Lp.memLp v).ae_eq hae.symm, ?_⟩
  have hh := Lp.inner_fourier_eq u u
  rw [L2.inner_def, L2.inner_def] at hh
  apply Complex.ofRealLI.injective
  rw [← LinearIsometry.integral_comp_comm, ← LinearIsometry.integral_comp_comm]
  change (∫ x, ((‖𝓕 f x‖ ^ 2 : ℝ) : ℂ)) = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ)
  calc
    _ = ∫ x, inner ℂ (v x) (v x) := integral_congr_ae (hae.mono fun x hx ↦ by
      change ((‖𝓕 f x‖ ^ 2 : ℝ) : ℂ) = inner ℂ (v x) (v x)
      rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl)
    _ = ∫ x, inner ℂ (u x) (u x) := hh
    _ = _ := integral_congr_ae (h₂.coeFn_toLp.mono fun x hx ↦ by
      change inner ℂ (h₂.toLp f x) (h₂.toLp f x) = _
      rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl)

end CriticalPoint
