module

public import CriticalPoint.Analysis.WeakUnitProjectionSystem
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic

/-!
# Scalar components of a genuine weak projection

For an L1 real-linear endomorphism field `P` on an arbitrary open complex
domain, assume an L1 operator-valued weak derivative `J`, almost-everywhere
idempotence, trace one and Euclidean self-adjointness. If the literal
derivative/output contraction of `J` equals `-(2P-id)G`, then the ORIGINAL
field has the representation `P = 1/2 [[1+a,b],[b,1-a]]`, with measurable
`a,b`, `a²+b²=1` almost everywhere, and the compact-test equations
`grad a = 2b • (I*G)` and `grad b = -2a • (I*G)`.

Take `a = 2*(P 1).re-1` and `b = 2*(P 1).im`. Pointwise projection algebra
gives their unit constraint and the literal matrix representation. Continuous
linear coordinate functionals composed with `J`, followed by the Riesz map,
give genuine L1 weak gradients. To identify the divergence, test the constant
trace and the vanishing skew component of `P`: the zero integral of a compact
test derivative and open-domain weak uniqueness imply the corresponding
trace-zero and symmetry identities for `J` in each fixed direction. These
identities identify the actual contraction with
`((a_x+b_y)/2, (b_x-a_y)/2)`. The imported
`weak_unit_projection_system_of_divergence` then gives both scalar equations.

This is the tensor-to-scalar analytic step in the weak projection rigidity
assembly. All derivatives, Euclidean inner products, the basis `1,I`, and
Lebesgue measure are the production objects. The original manifold metric and
Levi-Civita divergence enter through the separately proved isothermal transfer.
Source: Gu–Yau, `critical-points.pdf`, equation (5.1) and Propositions 5.1–5.2,
pp. 16–17.
-/

@[expose] public section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
namespace CriticalPoint

local instance : NormedAddCommGroup (ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedSpace

private theorem derivative_test_integral
    {D : TopologicalSpace.Opens ℂ} (ψ : TestFunction D ℝ ⊤) (v : ℂ) :
    Integrable (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) volume ∧
      (∫ x in (D : Set ℂ), fderiv ℝ (ψ : ℂ → ℝ) x v) = 0 := by
  let dψ : TestFunction D ℝ ⊤ := TestFunction.lineDerivCLM ℝ v ψ
  have hdψ : (dψ : ℂ → ℝ) = fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v := by
    funext x
    change TestFunction.fderivCLM ℝ ⊤ ⊤ ψ x v = _
    rw [TestFunction.fderivCLM_apply_of_le ψ (by simp)]
  have hi : Integrable (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) volume := by
    rw [← hdψ]
    exact dψ.continuous.integrable_of_hasCompactSupport dψ.hasCompactSupport
  refine ⟨hi, ?_⟩
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ ↦ (1 : ℝ)) (g := (ψ : ℂ → ℝ)) (v := v)
    (by simp)
    (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using
      ψ.continuous.integrable_of_hasCompactSupport (μ := volume) ψ.hasCompactSupport)
    (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ ψ.contDiff.differentiable (by simp) x)
  have heq : (∫ x in (D : Set ℂ), fderiv ℝ (ψ : ℂ → ℝ) x v) =
      ∫ x, fderiv ℝ (ψ : ℂ → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (ψ.tsupport_subset h)), zero_apply]
  rw [heq]
  simpa using hb

private theorem weak_constant_derivative
    {D : TopologicalSpace.Opens ℂ}
    {P : ℂ → ℂ →L[ℝ] ℂ} {J : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}
    (hJ : IntegrableOn J (D : Set ℂ) volume)
    (hweak : ∀ (ell : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ) (q : ℂ) (ψ : TestFunction D ℝ ⊤),
      (∫ y in (D : Set ℂ), ell (P y) * fderiv ℝ (ψ : ℂ → ℝ) y q) =
        -(∫ y in (D : Set ℂ), ell (J y q) * ψ y))
    (ell : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ) (c : ℝ)
    (hconst : ∀ᵐ y ∂volume.restrict (D : Set ℂ), ell (P y) = c)
    (q : ℂ) : ∀ᵐ y ∂volume.restrict (D : Set ℂ), ell (J y q) = 0 := by
  have hi : IntegrableOn (fun y ↦ ell (J y q)) (D : Set ℂ) volume :=
    (ell.comp (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℂ) q)).integrable_comp hJ
  apply (ae_restrict_iff' D.isOpen.measurableSet).mpr
  apply D.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
  intro κ hκ hκc hκD
  let ψ : TestFunction D ℝ ⊤ := ⟨κ, hκ, hκc, hκD⟩
  have hleft : (∫ y in (D : Set ℂ), ell (P y) * fderiv ℝ (ψ : ℂ → ℝ) y q) = 0 := by
    calc
      _ = ∫ y in (D : Set ℂ), c * fderiv ℝ (ψ : ℂ → ℝ) y q := by
        apply integral_congr_ae
        filter_upwards [hconst] with y hy
        rw [hy]
      _ = 0 := by rw [integral_const_mul, (derivative_test_integral ψ q).2, mul_zero]
  have hright : (∫ y in (D : Set ℂ), ell (J y q) * ψ y) = 0 := by
    linarith [hweak ell q ψ]
  have hset : (∫ y in (D : Set ℂ), ell (J y q) * ψ y) =
      ∫ y, ell (J y q) * ψ y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp only [ψ.zero_on_compl hy, Pi.zero_apply, mul_zero]
  rw [hset] at hright
  change (∫ y, κ y * ell (J y q)) = 0
  change (∫ y, ell (J y q) * κ y) = 0 at hright
  simpa only [mul_comm] using hright

private theorem complex_clm_apply (T : ℂ →L[ℝ] ℂ) (z : ℂ) :
    T z = z.re • T 1 + z.im • T Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz, map_add, map_smul, map_smul]

private theorem complex_trace (T : ℂ →L[ℝ] ℂ) :
    LinearMap.trace ℝ ℂ T.toLinearMap = (T 1).re + (T Complex.I).im := by
  rw [LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI]
  simp [Fin.sum_univ_two, Complex.orthonormalBasisOneI, Complex.inner]

private theorem projection_matrix
    (P : ℂ →L[ℝ] ℂ) (hid : P.comp P = P)
    (htr : LinearMap.trace ℝ ℂ P.toLinearMap = 1)
    (hsym : ∀ q s : ℂ, inner ℝ (P q) s = inner ℝ q (P s)) :
    (2 * (P 1).re - 1) ^ 2 + (2 * (P 1).im) ^ 2 = 1 ∧
    P =
      Complex.reCLM.smulRight (((1 + (2 * (P 1).re - 1)) / 2) • (1 : ℂ) +
        ((2 * (P 1).im) / 2) • Complex.I) +
      Complex.imCLM.smulRight (((2 * (P 1).im) / 2) • (1 : ℂ) +
        ((1 - (2 * (P 1).re - 1)) / 2) • Complex.I) := by
  have ht : (P 1).re + (P Complex.I).im = 1 := by
    rwa [complex_trace] at htr
  have hs : (P 1).im = (P Complex.I).re := by
    simpa [Complex.inner] using hsym 1 Complex.I
  have hp : (P (P 1)).re = (P 1).re :=
    congrArg (fun T : ℂ →L[ℝ] ℂ ↦ (T 1).re) hid
  rw [complex_clm_apply P (P 1)] at hp
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at hp
  constructor
  · rw [← hs] at hp
    nlinarith
  · apply ContinuousLinearMap.ext
    intro z
    rw [complex_clm_apply P z]
    have hti : (P Complex.I).im = 1 - (P 1).re := by linarith
    apply Complex.ext <;>
      simp only [add_apply, smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add, ← hs, hti] <;> ring

private theorem affine_component_test
    {D : TopologicalSpace.Opens ℂ}
    {P : ℂ → ℂ →L[ℝ] ℂ} {J : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}
    (hP : IntegrableOn P (D : Set ℂ) volume)
    (hweak : ∀ (ell : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ) (q : ℂ) (ψ : TestFunction D ℝ ⊤),
      (∫ y in (D : Set ℂ), ell (P y) * fderiv ℝ (ψ : ℂ → ℝ) y q) =
        -(∫ y in (D : Set ℂ), ell (J y q) * ψ y))
    (ell : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ) (c : ℝ) (q : ℂ) (ψ : TestFunction D ℝ ⊤) :
    (∫ y in (D : Set ℂ), (ell (P y) - c) * fderiv ℝ (ψ : ℂ → ℝ) y q) =
      -(∫ y in (D : Set ℂ), ell (J y q) * ψ y) := by
  let dψ : TestFunction D ℝ ⊤ := TestFunction.lineDerivCLM ℝ q ψ
  have hdψ (y : ℂ) : dψ y = fderiv ℝ (ψ : ℂ → ℝ) y q := by
    change TestFunction.fderivCLM ℝ ⊤ ⊤ ψ y q = _
    rw [TestFunction.fderivCLM_apply_of_le ψ (by simp)]
  have hi : IntegrableOn (fun y ↦ ell (P y) * fderiv ℝ (ψ : ℂ → ℝ) y q)
      (D : Set ℂ) volume := by
    have hel : IntegrableOn (fun y ↦ ell (P y)) (D : Set ℂ) volume := ell.integrable_comp hP
    have h := dψ.integrable_smul hel.locallyIntegrableOn
    simpa only [smul_eq_mul, hdψ, mul_comm] using h.integrableOn (s := (D : Set ℂ))
  simp_rw [sub_mul]
  rw [integral_sub hi ((derivative_test_integral ψ q).1.const_mul c).integrableOn,
    integral_const_mul, (derivative_test_integral ψ q).2, mul_zero, sub_zero]
  exact hweak ell q ψ

/-- Scalar projection components and their genuine weak equations, obtained
from the original operator-valued weak derivative and divergence balance. -/
theorem weak_projection_components_of_tensor_balance
    (D : TopologicalSpace.Opens ℂ)
    (P : ℂ → ℂ →L[ℝ] ℂ) (J : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (G : ℂ → ℂ)
    (hP : IntegrableOn P (D : Set ℂ) volume)
    (hJ : IntegrableOn J (D : Set ℂ) volume)
    (hweak : ∀ (ell : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ) (q : ℂ) (ψ : TestFunction D ℝ ⊤),
      (∫ y in (D : Set ℂ), ell (P y) * fderiv ℝ (ψ : ℂ → ℝ) y q) =
        -(∫ y in (D : Set ℂ), ell (J y q) * ψ y))
    (hproj : ∀ᵐ y ∂volume.restrict (D : Set ℂ),
      (P y).comp (P y) = P y ∧ LinearMap.trace ℝ ℂ (P y).toLinearMap = 1 ∧
        ∀ q s : ℂ, inner ℝ (P y q) s = inner ℝ q (P y s))
    (hdiv : ∀ᵐ y ∂volume.restrict (D : Set ℂ),
      let b := Complex.orthonormalBasisOneI
      (∑ k : Fin 2, (∑ i : Fin 2, inner ℝ (b i) (J y (b i) (b k))) • b k) =
        -(((2 : ℝ) • P y - ContinuousLinearMap.id ℝ ℂ) (G y))) :
    ∃ a b : ℂ → ℝ,
      AEStronglyMeasurable a (volume.restrict (D : Set ℂ)) ∧
      AEStronglyMeasurable b (volume.restrict (D : Set ℂ)) ∧
      (∀ᵐ y ∂volume.restrict (D : Set ℂ), a y ^ 2 + b y ^ 2 = 1) ∧
      (∀ᵐ y ∂volume.restrict (D : Set ℂ),
        P y =
          Complex.reCLM.smulRight (((1 + a y) / 2) • (1 : ℂ) + (b y / 2) • Complex.I) +
          Complex.imCLM.smulRight ((b y / 2) • (1 : ℂ) + ((1 - a y) / 2) • Complex.I)) ∧
      (∀ (q : ℂ) (ψ : TestFunction D ℝ ⊤),
        (∫ y in (D : Set ℂ), a y * fderiv ℝ (ψ : ℂ → ℝ) y q) =
          -(∫ y in (D : Set ℂ), inner ℝ ((2 * b y) • (Complex.I * G y)) q * ψ y)) ∧
      (∀ (q : ℂ) (ψ : TestFunction D ℝ ⊤),
        (∫ y in (D : Set ℂ), b y * fderiv ℝ (ψ : ℂ → ℝ) y q) =
          -(∫ y in (D : Set ℂ), inner ℝ (-(2 * a y) • (Complex.I * G y)) q * ψ y)) := by
  let e₁ : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ :=
    (2 : ℝ) • (Complex.reCLM.comp (ContinuousLinearMap.apply ℝ ℂ 1))
  let e₂ : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ :=
    (2 : ℝ) • (Complex.imCLM.comp (ContinuousLinearMap.apply ℝ ℂ 1))
  let a : ℂ → ℝ := fun y ↦ e₁ (P y) - 1
  let b : ℂ → ℝ := fun y ↦ e₂ (P y)
  let A : ℂ → ℂ := fun y ↦ (InnerProductSpace.toDual ℝ ℂ).symm (e₁.comp (J y))
  let B : ℂ → ℂ := fun y ↦ (InnerProductSpace.toDual ℝ ℂ).symm (e₂.comp (J y))
  have hAi (y q : ℂ) : inner ℝ (A y) q = 2 * (J y q 1).re :=
    InnerProductSpace.toDual_symm_apply
  have hBi (y q : ℂ) : inner ℝ (B y) q = 2 * (J y q 1).im :=
    InnerProductSpace.toDual_symm_apply
  have ha : AEStronglyMeasurable a (volume.restrict (D : Set ℂ)) :=
    (e₁.integrable_comp hP).aestronglyMeasurable.sub aestronglyMeasurable_const
  have hb : AEStronglyMeasurable b (volume.restrict (D : Set ℂ)) :=
    (e₂.integrable_comp hP).aestronglyMeasurable
  have hA : IntegrableOn A (D : Set ℂ) volume :=
    (InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      (((ContinuousLinearMap.compL ℝ ℂ (ℂ →L[ℝ] ℂ) ℝ) e₁).integrable_comp hJ)
  have hB : IntegrableOn B (D : Set ℂ) volume :=
    (InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      (((ContinuousLinearMap.compL ℝ ℂ (ℂ →L[ℝ] ℂ) ℝ) e₂).integrable_comp hJ)
  have hwa (q : ℂ) (ψ : TestFunction D ℝ ⊤) :
      (∫ y in (D : Set ℂ), a y * fderiv ℝ (ψ : ℂ → ℝ) y q) =
        -(∫ y in (D : Set ℂ), inner ℝ (A y) q * ψ y) := by
    simpa only [a, A, InnerProductSpace.toDual_symm_apply, comp_apply] using
      affine_component_test hP hweak e₁ 1 q ψ
  have hwb (q : ℂ) (ψ : TestFunction D ℝ ⊤) :
      (∫ y in (D : Set ℂ), b y * fderiv ℝ (ψ : ℂ → ℝ) y q) =
        -(∫ y in (D : Set ℂ), inner ℝ (B y) q * ψ y) := by
    simpa only [b, B, InnerProductSpace.toDual_symm_apply, comp_apply] using hweak e₂ q ψ
  have hmatrix : ∀ᵐ y ∂volume.restrict (D : Set ℂ),
      a y ^ 2 + b y ^ 2 = 1 ∧
      P y =
        Complex.reCLM.smulRight (((1 + a y) / 2) • (1 : ℂ) + (b y / 2) • Complex.I) +
        Complex.imCLM.smulRight ((b y / 2) • (1 : ℂ) + ((1 - a y) / 2) • Complex.I) := by
    filter_upwards [hproj] with y hy
    exact projection_matrix (P y) hy.1 hy.2.1 hy.2.2
  let tr : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.apply ℝ ℂ 1) +
      Complex.imCLM.comp (ContinuousLinearMap.apply ℝ ℂ Complex.I)
  let skew : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ :=
    Complex.imCLM.comp (ContinuousLinearMap.apply ℝ ℂ 1) -
      Complex.reCLM.comp (ContinuousLinearMap.apply ℝ ℂ Complex.I)
  have htr : ∀ᵐ y ∂volume.restrict (D : Set ℂ), tr (P y) = 1 := by
    filter_upwards [hproj] with y hy
    exact (complex_trace (P y)).symm.trans hy.2.1
  have hskew : ∀ᵐ y ∂volume.restrict (D : Set ℂ), skew (P y) = 0 := by
    filter_upwards [hproj] with y hy
    change (P y 1).im - (P y Complex.I).re = 0
    have h := hy.2.2 1 Complex.I
    simpa [Complex.inner, sub_eq_zero] using h
  -- These identities follow from genuine weak tests, with no regularity of P assumed.
  have hJtr (q : ℂ) := weak_constant_derivative hJ hweak tr 1 htr q
  have hJsym (q : ℂ) := weak_constant_derivative hJ hweak skew 0 hskew q
  have hscalar : ∀ᵐ y ∂volume.restrict (D : Set ℂ),
      ((A y).re + (B y).im) / 2 = -(a y * (G y).re + b y * (G y).im) ∧
      ((B y).re - (A y).im) / 2 = -(b y * (G y).re - a y * (G y).im) := by
    filter_upwards [hdiv, hmatrix, hJtr Complex.I, hJsym 1] with y hd hm ht hs
    have hAx : (A y).re = 2 * (J y 1 1).re := by simpa [Complex.inner] using hAi y 1
    have hAy : (A y).im = 2 * (J y Complex.I 1).re := by
      simpa [Complex.inner] using hAi y Complex.I
    have hBx : (B y).re = 2 * (J y 1 1).im := by simpa [Complex.inner] using hBi y 1
    have hBy : (B y).im = 2 * (J y Complex.I 1).im := by
      simpa [Complex.inner] using hBi y Complex.I
    change (J y Complex.I 1).re + (J y Complex.I Complex.I).im = 0 at ht
    change (J y 1 1).im - (J y 1 Complex.I).re = 0 at hs
    have hdx := congrArg Complex.re hd
    have hdy := congrArg Complex.im hd
    simp [Fin.sum_univ_two, Complex.orthonormalBasisOneI, Complex.inner, hm.2] at hdx hdy
    constructor
    · rw [hAx, hBy]
      linarith
    · rw [hBx, hAy]
      linarith
  have hsystem := weak_unit_projection_system_of_divergence ha hb
    hA.locallyIntegrableOn hB.locallyIntegrableOn
    (hmatrix.mono fun _ h ↦ h.1) hwa hwb hscalar
  exact ⟨a, b, ha, hb, hmatrix.mono (fun _ h ↦ h.1),
    hmatrix.mono (fun _ h ↦ h.2), hsystem.2.1, hsystem.2.2⟩

end CriticalPoint
