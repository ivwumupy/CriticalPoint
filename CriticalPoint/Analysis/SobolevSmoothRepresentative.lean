module

public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Smooth representatives from all native Sobolev orders

A tempered distribution on a finite-dimensional real inner-product space that
belongs to every native Sobolev space `H^s` has a genuine globally smooth
representative with values in a complex Hilbert space. The principal theorem
`exists_smooth_representative_of_all_memSobolev` identifies its action on every
actual Schwartz test with the integral against this representative. The wrapper
`exists_smooth_ae_eq_of_all_memSobolev` identifies the smooth representative
almost everywhere with a supplied actual native L2 function.

Native Sobolev embedding first provides a single L1 representative of the
Fourier transform. Applying the same embedding to all even Bessel shifts gives
L1 representatives for its polynomial weights. Uniqueness from compact smooth
test integrals identifies each weighted representative with the weight times
the original one, so that one Fourier representative has integrable moments
of every order. Native differentiation under the Fourier integral makes its
inverse transform smooth. The Fourier integral swap proves the Schwartz-test
representation, and local-integrability uniqueness gives the L2 wrapper.

This module supplies the final Euclidean Sobolev embedding step for scalar
elliptic regularity in the geometric spectral realization used by Gu–Yau,
`critical-points.pdf`, Theorem 1.2. It does not assert local regularity for a
surface operator: the required Sobolev estimates remain separate. The proof
uses Mathlib's actual Bessel potential and Fourier definitions throughout;
the native Sobolev source cites Taylor, *Partial Differential Equations 1*,
and McLean, *Strongly Elliptic Systems and Boundary Integral Equations*.
-/

@[expose] public section

open FourierTransform TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff

noncomputable section
namespace CriticalPoint

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem smulLeft_eq_L1_ae {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (v w : Lp F 1 (volume : Measure E))
    (h : smulLeftCLM F g v = (w : 𝓢'(E, F))) :
    (fun x ↦ g x • v x) =ᵐ[volume] (w : E → F) := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp v).locallyIntegrable le_rfl |>.continuous_smul hg.1.continuous)
    ((Lp.memLp w).locallyIntegrable le_rfl)
  intro φ hφ hcφ
  let ψ : 𝓢(E, ℂ) := (hcφ.comp_left (by simp : Complex.ofReal (0 : ℝ) = 0)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  have hh := congrArg (fun T : 𝓢'(E, F) ↦ T ψ) h
  simp only [← Complex.coe_smul, smul_smul]
  simpa [Lp.toTemperedDistribution_apply, smulLeftCLM_apply_apply,
    SchwartzMap.smulLeftCLM_apply hg, ψ, mul_comm, Function.comp_def] using hh

private theorem allOrders_fourier_moments {u : 𝓢'(E, F)}
    (hu : ∀ s : ℝ, MemSobolev s 2 u) :
    ∃ v : Lp F 1 (volume : Measure E),
      𝓕 u = (v : 𝓢'(E, F)) ∧
      ∀ n : ℕ, Integrable (fun x ↦ ‖x‖ ^ n * ‖v x‖) := by
  let d : ℝ := Module.finrank ℝ E + 1
  have hd : (Module.finrank ℝ E : ℝ) < 2 * d := by
    dsimp only [d]
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  obtain ⟨v, hv⟩ := (hu d).fourier_memL1 hd
  refine ⟨v, hv, ?_⟩
  intro n
  have hB : MemSobolev d 2 (besselPotential E F (2 * n) u) :=
    memSobolev_besselPotential_iff.mpr (hu (2 * n + d))
  obtain ⟨w, hw⟩ := hB.fourier_memL1 hd
  let a : E → ℂ := fun x ↦ Complex.ofReal ((1 + ‖x‖ ^ 2) ^ n)
  have ha : a.HasTemperateGrowth := by dsimp only [a]; fun_prop
  have haeq : (fun x : E ↦ Complex.ofReal ((1 + ‖x‖ ^ 2) ^ ((2 * n : ℝ) / 2))) = a := by
    funext x
    simp [a, Real.rpow_natCast]
  have hw' : smulLeftCLM F a v = (w : 𝓢'(E, F)) := by
    rw [← hv, ← haeq, ← fourier_besselPotential_eq_smulLeftCLM_fourier_apply]
    exact hw
  have hw_ae := smulLeft_eq_L1_ae ha v w hw'
  have hwi : Integrable (fun x ↦ a x • v x) :=
    (memLp_one_iff_integrable.mp (Lp.memLp w)).congr hw_ae.symm
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖x‖ ^ n * ‖v x‖) :=
    (continuous_norm.pow n).aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable.norm
  apply hwi.norm.mono' hmeas
  filter_upwards with x
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg x) n),
    abs_norm, norm_smul, a, Complex.norm_real,
    abs_of_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2) n)]
  gcongr
  nlinarith [sq_nonneg (‖x‖ - 1)]

/-- All native Sobolev orders give a genuine smooth Euclidean representative,
identified by its actual integral against every Schwartz test. -/
theorem exists_smooth_representative_of_all_memSobolev {u : 𝓢'(E, F)}
    (hu : ∀ s : ℝ, MemSobolev s 2 u) :
    ∃ f : E → F, ContDiff ℝ ∞ f ∧
      ∀ φ : 𝓢(E, ℂ), u φ = ∫ x, φ x • f x := by
  obtain ⟨v, hv, hm⟩ := allOrders_fourier_moments hu
  let f : E → F := 𝓕⁻ (v : E → F)
  have hfsmooth : ContDiff ℝ ∞ f := by
    rw [show f = (𝓕 (v : E → F)) ∘ (fun x ↦ -x) by
      funext x; exact Real.fourierInv_eq_fourier_neg _ x]
    exact (Real.contDiff_fourier (fun n _ ↦ hm n)).comp (contDiff_id.neg)
  refine ⟨f, hfsmooth, ?_⟩
  intro φ
  have hu' : u = 𝓕⁻ (v : 𝓢'(E, F)) := by
    rw [← hv, fourierInv_fourier_eq]
  rw [hu', TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
  have hvi : Integrable (v : E → F) := memLp_one_iff_integrable.mp (Lp.memLp v)
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure E)) (ν := (volume : Measure E))
    (L := -innerₗ E) Real.continuous_fourierChar continuous_inner.neg φ.integrable hvi
  simpa [f, SchwartzMap.fourierInv_coe, Real.fourierInv_eq, innerₗ_apply_apply,
    VectorFourier.fourierIntegral, LinearMap.neg_apply, LinearMap.flip_apply,
    real_inner_comm] using hswap

/-- If an actual native L2 function has every Sobolev order as a tempered
distribution, it agrees almost everywhere with a genuine smooth function. -/
theorem exists_smooth_ae_eq_of_all_memSobolev
    (v : Lp F 2 (volume : Measure E))
    (hv : ∀ s : ℝ, MemSobolev s 2 (v : 𝓢'(E, F))) :
    ∃ f : E → F, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] (v : E → F) := by
  obtain ⟨f, hf, hrep⟩ := exists_smooth_representative_of_all_memSobolev hv
  refine ⟨f, hf, ?_⟩
  apply ae_eq_of_integral_contDiff_smul_eq hf.continuous.locallyIntegrable
    ((Lp.memLp v).locallyIntegrable (by norm_num))
  intro φ hφ hcφ
  let ψ : 𝓢(E, ℂ) := (hcφ.comp_left (by simp : Complex.ofReal (0 : ℝ) = 0)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  simpa [ψ, Lp.toTemperedDistribution_apply, Function.comp_def, Complex.coe_smul] using
    (hrep ψ).symm

end CriticalPoint
