module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Newtonian representation of the gradient

For a real-valued `C²` function on the complex plane with compact support, the
Riesz representative of its actual Fréchet derivative is the integral of its
actual Laplacian against the planar Newtonian gradient kernel. Both the kernel
and the Bochner integrability of the literal integrand are explicit. There is no
assumed representation formula or elliptic estimate.

The proof regularizes `z / ‖z‖²` to `z / (c + ‖z‖²)`. Its derivative is symmetric
and its divergence is `2c / (c + ‖z‖²)²`. Three compact integration-by-parts
transfers, together with symmetry of the Hessian, replace the Laplacian of the
source by the divergence of this kernel times the derivative. Radial integration
and the real fundamental theorem of calculus compute the genuine mass `2π`.
The native peak-function theorem gives its approximate-identity limit, while
local integrability of `1 / ‖z‖` in dimension two gives the dominated limit to the
literal singular kernel (which is assigned value zero at its center).

This is the flat analytic primitive for the fixed-evaluation coefficient-freezing
route to the `L³`-source gradient estimate used in Proposition 3.6 of the source
paper, after its rough tensor resolvent equation. Linear anisotropic transfer,
variable coefficients, and the final tensor divergence estimate are not asserted
by this module. The argument is the classical differentiated planar Newtonian
potential formula, proved directly rather than imported as a hypothesis.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace Laplacian ContDiff

noncomputable section
namespace CriticalPoint

private def regularizedKernel (c : ℝ) (z : ℂ) : ℂ := (c + ‖z‖ ^ 2)⁻¹ • z

private def regularizedDerivative (c : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (c + ‖z‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℂ -
    (2 * (c + ‖z‖ ^ 2)⁻¹ ^ 2) • (innerSL ℝ z).smulRight z

private lemma regularized_hasFDerivAt (c : ℝ) (hc : 0 < c) (z : ℂ) :
    HasFDerivAt (regularizedKernel c) (regularizedDerivative c z) z := by
  have hn : c + ‖z‖ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hs : HasFDerivAt (fun w : ℂ ↦ c + ‖w‖ ^ 2) (2 • innerSL ℝ z) z := by
    simpa using (hasFDerivAt_id z).norm_sq.const_add c
  have hi := ((hasFDerivAt_inv hn).comp z hs).smul (hasFDerivAt_id z)
  convert hi using 1
  · rfl
  · ext v
    simp only [regularizedDerivative, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, add_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_smul,
      innerSL_apply_apply, id_eq]
    rw [inv_pow]
    module

private lemma regularized_derivative_symmetric (c : ℝ) (z v w : ℂ) :
    inner ℝ (regularizedDerivative c z v) w =
      inner ℝ (regularizedDerivative c z w) v := by
  simp only [regularizedDerivative, sub_apply,
    smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, inner_sub_left, real_inner_smul_left,
    innerSL_apply_apply]
  rw [real_inner_comm v w]
  ring

private lemma regularized_divergence (c : ℝ) (hc : 0 < c) (z : ℂ) :
    inner ℝ (regularizedDerivative c z 1) 1 +
      inner ℝ (regularizedDerivative c z Complex.I) Complex.I =
        2 * c / (c + ‖z‖ ^ 2) ^ 2 := by
  have hn : c + ‖z‖ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  simp only [regularizedDerivative, sub_apply,
    smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, inner_sub_left, real_inner_smul_left,
    innerSL_apply_apply]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [norm_one, Complex.norm_I, one_pow, mul_one]
  simp [real_inner_eq_re_inner, RCLike.inner_apply]
  field_simp
  nlinarith [show ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 from by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]


private def directional (f : ℂ → ℝ) (v : ℂ) : ℂ → ℝ := fun y ↦ fderiv ℝ f y v

private lemma directional_contDiff {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (v : ℂ) :
    ContDiff ℝ 1 (directional f v) :=
  (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiff_const

private lemma directional_compact {f : ℂ → ℝ} (hf : HasCompactSupport f) (v : ℂ) :
    HasCompactSupport (directional f v) :=
  (hf.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ ↦ L v) (by simp)

private lemma directional_fderiv {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (v w y : ℂ) :
    fderiv ℝ (directional f v) y w = fderiv ℝ (fderiv ℝ f) y w v := by
  change fderiv ℝ (fun y ↦ fderiv ℝ f y v) y w = _
  rw [fderiv_clm_apply ((hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable (by norm_num) y)
    (differentiableAt_const (c := v))]
  simp

private lemma directional_symmetric {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (v w y : ℂ) :
    directional (directional f v) w y = directional (directional f w) v y := by
  dsimp only [directional]
  rw [directional_fderiv hf v w y, directional_fderiv hf w v y]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq w v

private lemma scalar_compact_ibp {a b : ℂ → ℝ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (hbc : HasCompactSupport b) (v : ℂ) :
    (∫ y, a y * directional b v y) = -(∫ y, directional a v y * b y) := by
  have hbd : HasCompactSupport (directional b v) :=
    (hbc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ ↦ L v) (by simp)
  have hcbd : Continuous (directional b v) := (hb.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcad : Continuous (directional a v) := (ha.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hcad.mul hb.continuous).integrable_of_hasCompactSupport hbc.mul_left)
    ((ha.continuous.mul hcbd).integrable_of_hasCompactSupport hbd.mul_left)
    ((ha.continuous.mul hb.continuous).integrable_of_hasCompactSupport hbc.mul_left)
  · exact fun y _ ↦ ha.differentiable (by norm_num) y
  · exact fun y _ ↦ hb.differentiable (by norm_num) y


private lemma mul_integrable_of_compact {a b : ℂ → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hbc : HasCompactSupport b) : Integrable (fun y ↦ a y * b y) :=
  (ha.mul hb).integrable_of_hasCompactSupport hbc.mul_left

private lemma directional_continuous {a : ℂ → ℝ} (ha : ContDiff ℝ 1 a) (v : ℂ) :
    Continuous (directional a v) := (ha.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma laplacian_directional {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (y : ℂ) :
    Δ f y = directional (directional f 1) 1 y +
      directional (directional f Complex.I) Complex.I y := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ← directional_fderiv hf]
  rfl

/- The first transfer differentiates the kernel, the next uses symmetry of the
Hessian, and the third differentiates the kernel again in the original direction. -/
private lemma symmetric_kernel_ibp_component {f k a b : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hk : ContDiff ℝ 1 k) (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (v : ℂ)
    (h₁ : ∀ y, directional k 1 y = directional a v y)
    (hI : ∀ y, directional k Complex.I y = directional b v y) :
    (∫ y, k y * Δ f y) =
      -(∫ y, (directional a 1 y + directional b Complex.I y) * directional f v y) := by
  have hd (e : ℂ) := directional_contDiff hf e
  have hc (e : ℂ) := directional_compact hfc e
  have hsd (e w : ℂ) := directional_continuous (hd e) w
  have hsc (e w : ℂ) := directional_compact (hc e) w
  have hfirst := scalar_compact_ibp hk (hd 1) (hc 1) 1
  have hsecond := scalar_compact_ibp hk (hd Complex.I) (hc Complex.I) Complex.I
  have hm₁ := scalar_compact_ibp ha (hd 1) (hc 1) v
  have hmI := scalar_compact_ibp hb (hd Complex.I) (hc Complex.I) v
  have hl₁ := scalar_compact_ibp ha (hd v) (hc v) 1
  have hlI := scalar_compact_ibp hb (hd v) (hc v) Complex.I
  simp_rw [h₁] at hfirst
  simp_rw [hI] at hsecond
  simp_rw [directional_symmetric hf 1 v, directional_symmetric hf Complex.I v] at hm₁ hmI
  have hsplit : (∫ y, k y * Δ f y) =
      (∫ y, k y * directional (directional f 1) 1 y) +
      ∫ y, k y * directional (directional f Complex.I) Complex.I y := by
    simp_rw [laplacian_directional hf, mul_add]
    exact integral_add (mul_integrable_of_compact hk.continuous (hsd 1 1) (hsc 1 1))
      (mul_integrable_of_compact hk.continuous (hsd Complex.I Complex.I) (hsc Complex.I Complex.I))
  have hright : (∫ y, (directional a 1 y + directional b Complex.I y) * directional f v y) =
      (∫ y, directional a 1 y * directional f v y) +
      ∫ y, directional b Complex.I y * directional f v y := by
    simp_rw [add_mul]
    exact integral_add (mul_integrable_of_compact (directional_continuous ha 1) (hd v).continuous (hc v))
      (mul_integrable_of_compact (directional_continuous hb Complex.I) (hd v).continuous (hc v))
  rw [hsplit, hfirst, hsecond, hright]
  linarith


private lemma regularized_contDiff (c : ℝ) (hc : 0 < c) : ContDiff ℝ ∞ (regularizedKernel c) := by
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).inv (fun z ↦ ne_of_gt (by positivity)) |>.smul contDiff_id

private lemma regularized_reflected_derivative (c : ℝ) (hc : 0 < c) (x y v : ℂ) :
    fderiv ℝ (fun y : ℂ ↦ regularizedKernel c (x - y)) y v =
      -(regularizedDerivative c (x - y) v) := by
  have hh := (regularized_hasFDerivAt c hc (x - y)).comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  change fderiv ℝ (regularizedKernel c ∘ HSub.hSub x) y v = _
  rw [hh.fderiv]
  simp

private lemma regularized_component_derivative (c : ℝ) (hc : 0 < c) (x y v w : ℂ) :
    directional (fun y : ℂ ↦ inner ℝ (regularizedKernel c (x - y)) v) w y =
      -(inner ℝ (regularizedDerivative c (x - y) w) v) := by
  have hh := (regularized_hasFDerivAt c hc (x - y)).comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  have hi := hh.inner ℝ (hasFDerivAt_const v y)
  change fderiv ℝ (fun y : ℂ ↦ inner ℝ ((regularizedKernel c ∘ HSub.hSub x) y) v) y w = _
  rw [hi.fderiv]
  simp

/- Using `x - y` rather than `y - x` is essential for the positive sign here. -/
private lemma regularized_component_ibp {f : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (c : ℝ) (hc : 0 < c) (x v : ℂ) :
    (∫ y, inner ℝ (regularizedKernel c (x - y)) v * Δ f y) =
      ∫ y, (2 * c / (c + ‖x - y‖ ^ 2) ^ 2) * directional f v y := by
  have hF : ContDiff ℝ 1 (fun y : ℂ ↦ regularizedKernel c (x - y)) :=
    ((regularized_contDiff c hc).of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have hFv (w : ℂ) : ContDiff ℝ 1 (fun y : ℂ ↦ inner ℝ (regularizedKernel c (x - y)) w) :=
    hF.inner ℝ contDiff_const
  have he := symmetric_kernel_ibp_component hf hfc (hFv v) (hFv 1) (hFv Complex.I) v
    (fun y ↦ by simp only [regularized_component_derivative c hc]; rw [regularized_derivative_symmetric])
    (fun y ↦ by simp only [regularized_component_derivative c hc]; rw [regularized_derivative_symmetric])
  rw [he, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [regularized_component_derivative c hc, ← neg_add, neg_mul, neg_neg]
  rw [regularized_divergence c hc]


private lemma integrable_radial_mass : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2)⁻¹ ^ 2) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume)
    (r := 4) (by norm_num)
  convert h using 1
  funext z
  norm_num [Real.rpow_neg_natCast, inv_pow]

/- The mass is evaluated from the primitive `-1 / (2 * (1 + r²))`, not assumed. -/
private lemma radial_mass_integral : (∫ z : ℂ, (1 + ‖z‖ ^ 2)⁻¹ ^ 2) = Real.pi := by
  have hir : IntegrableOn (fun r : ℝ ↦ r * (1 + r ^ 2)⁻¹ ^ 2) (Ioi 0) := by
    have hi := (integrable_fun_norm_addHaar (volume : Measure ℂ)
      (f := fun r : ℝ ↦ (1 + r ^ 2)⁻¹ ^ 2)).mp integrable_radial_mass
    simpa using hi
  have hd (r : ℝ) : HasDerivAt (fun r : ℝ ↦ -(1 / 2 : ℝ) * (1 + r ^ 2)⁻¹)
      (r * (1 + r ^ 2)⁻¹ ^ 2) r := by
    have hn : (1 : ℝ) + r ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have h := (((hasDerivAt_id r).pow 2).const_add 1).inv hn
    convert h.const_mul (-(1 / 2 : ℝ)) using 1 <;> simp; ring
  have ht : Tendsto (fun r : ℝ ↦ -(1 / 2 : ℝ) * (1 + r ^ 2)⁻¹) atTop (𝓝 0) := by
    have hs : Tendsto (fun r : ℝ ↦ 1 + r ^ 2) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using (tendsto_inv_atTop_zero.comp hs).const_mul (-(1 / 2 : ℝ))
  have hr : (∫ r : ℝ in Ioi 0, r * (1 + r ^ 2)⁻¹ ^ 2) = 1 / 2 := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ hd r) hir ht
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) (fun r : ℝ ↦ (1 + r ^ 2)⁻¹ ^ 2)]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul,
    hr, Measure.real, Complex.volume_ball]
  norm_num [ENNReal.toReal_ofReal Real.pi_pos.le]
  ring


private def normalizedMass (z : ℂ) : ℝ := Real.pi⁻¹ * (1 + ‖z‖ ^ 2)⁻¹ ^ 2

private lemma normalizedMass_integral : (∫ z : ℂ, normalizedMass z) = 1 := by
  change (∫ z : ℂ, Real.pi⁻¹ * (1 + ‖z‖ ^ 2)⁻¹ ^ 2) = 1
  rw [integral_const_mul, radial_mass_integral]
  exact inv_mul_cancel₀ Real.pi_ne_zero

private lemma normalizedMass_decay : Tendsto (fun z : ℂ ↦ ‖z‖ ^ Module.finrank ℝ ℂ * normalizedMass z)
    (Bornology.cobounded ℂ) (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ ↦ (1 + ‖z‖ ^ 2)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop))
  have hsq : Tendsto (fun z : ℂ ↦ ((1 + ‖z‖ ^ 2)⁻¹ - (1 + ‖z‖ ^ 2)⁻¹ ^ 2) * Real.pi⁻¹)
      (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa using (ht.sub (ht.pow 2)).mul_const Real.pi⁻¹
  convert hsq using 1
  funext z
  dsimp only [normalizedMass]
  norm_num only [Complex.finrank_real_complex]
  field_simp
  ring

private lemma mass_peak_tendsto {g : ℂ → ℝ} (hg : Integrable g) (hgc : Continuous g) (x : ℂ) :
    Tendsto (fun d : ℝ ↦ ∫ y : ℂ, (d ^ 2 * normalizedMass (d • (x - y))) * g y)
      atTop (𝓝 (g x)) := by
  simpa only [Complex.finrank_real_complex, smul_eq_mul] using
    tendsto_integral_comp_smul_smul_of_integrable'
      (fun z ↦ by dsimp only [normalizedMass]; positivity)
      normalizedMass_integral normalizedMass_decay hg hgc.continuousAt


/-- The unnormalized planar Newtonian gradient kernel, with value zero at the origin. -/
def planarNewtonianGradientKernel (z : ℂ) : ℂ := (‖z‖ ^ 2)⁻¹ • z

private lemma norm_regularized_le (c : ℝ) (hc : 0 ≤ c) (z : ℂ) :
    ‖regularizedKernel c z‖ ≤ ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · simp [regularizedKernel, hz]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hd : 0 < c + ‖z‖ ^ 2 := by positivity
  simp only [regularizedKernel, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  rw [← div_eq_inv_mul, div_le_iff₀ hd]
  field_simp
  nlinarith [mul_nonneg hc hn.le]

/-- The planar gradient kernel has the locally integrable singularity `1 / ‖z‖`. -/
lemma norm_planarNewtonianGradientKernel_le (z : ℂ) : ‖planarNewtonianGradientKernel z‖ ≤ ‖z‖⁻¹ := by
  simpa [regularizedKernel, planarNewtonianGradientKernel] using norm_regularized_le 0 le_rfl z

private lemma integrable_singular_bound {g : ℂ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (x : ℂ) :
    Integrable (fun y : ℂ ↦ ‖x - y‖⁻¹ * ‖g y‖) := by
  have hs : LocallyIntegrable (fun z : ℂ ↦ ‖z‖⁻¹) (volume : Measure ℂ) := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by norm_num) (by norm_num)
    · filter_upwards [] with z
      simp [Real.rpow_neg_one]
    · fun_prop
  have hg' : Continuous (fun z : ℂ ↦ ‖g (x - z)‖) := (hg.comp (by fun_prop)).norm
  have hgc' : HasCompactSupport (fun z : ℂ ↦ ‖g (x - z)‖) :=
    (hgc.comp_homeomorph (Homeomorph.subLeft x)).norm
  have h := hs.integrable_smul_left_of_hasCompactSupport hg' hgc'
  have hh := (h.comp_add_left x).comp_neg
  simpa [sub_eq_add_neg, smul_eq_mul, mul_comm, add_assoc] using hh

private lemma integrable_newtonian_source {g : ℂ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (x : ℂ) :
    Integrable (fun y : ℂ ↦ g y • planarNewtonianGradientKernel (x - y)) := by
  apply (integrable_singular_bound hg hgc x).mono'
  · unfold planarNewtonianGradientKernel
    fun_prop
  · filter_upwards [] with y
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_planarNewtonianGradientKernel_le (x - y)) (norm_nonneg (g y))).trans_eq (mul_comm _ _)

private lemma regularized_source_tendsto {g : ℂ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (x : ℂ) :
    Tendsto (fun d : ℝ ↦ ∫ y : ℂ, g y • regularizedKernel (d⁻¹ ^ 2) (x - y))
      atTop (𝓝 (∫ y : ℂ, g y • planarNewtonianGradientKernel (x - y))) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun y : ℂ ↦ ‖x - y‖⁻¹ * ‖g y‖)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    exact (hg.smul (((regularized_contDiff (d⁻¹ ^ 2) (by positivity)).continuous).comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [] with d
    filter_upwards [] with y
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_regularized_le _ (sq_nonneg _) _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  · exact integrable_singular_bound hg hgc x
  · filter_upwards [] with y
    by_cases hy : x - y = 0
    · simp only [hy, regularizedKernel, planarNewtonianGradientKernel, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, smul_zero]
      exact tendsto_const_nhds
    · have hn : ‖x - y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hy)
      have ht : Tendsto (fun d : ℝ ↦ d⁻¹ ^ 2 + ‖x - y‖ ^ 2) atTop (𝓝 (‖x - y‖ ^ 2)) := by
        simpa using (tendsto_inv_atTop_zero.pow 2).add_const (‖x - y‖ ^ 2)
      exact tendsto_const_nhds.smul ((ht.inv₀ hn).smul tendsto_const_nhds)


private lemma laplacian_continuous_compact {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) : Continuous (Δ f) ∧ HasCompactSupport (Δ f) := by
  have he : Δ f = fun y ↦ directional (directional f 1) 1 y +
      directional (directional f Complex.I) Complex.I y := funext (laplacian_directional hf)
  rw [he]
  exact ⟨(directional_continuous (directional_contDiff hf 1) 1).add
    (directional_continuous (directional_contDiff hf Complex.I) Complex.I),
    (directional_compact (directional_compact hfc 1) 1).add
      (directional_compact (directional_compact hfc Complex.I) Complex.I)⟩

private lemma mass_rescale (d : ℝ) (hd : 0 < d) (z : ℂ) :
    2 * (d⁻¹ ^ 2) / (d⁻¹ ^ 2 + ‖z‖ ^ 2) ^ 2 =
      (2 * Real.pi) * (d ^ 2 * normalizedMass (d • z)) := by
  have hn : d ≠ 0 := ne_of_gt hd
  dsimp only [normalizedMass]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_pow]
  field_simp

/- The regularized integrals converge both to the Newtonian integral and, by
the genuine normalized peak kernel, to `2π` times the actual derivative. -/
private lemma newtonian_integral_component {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (x v : ℂ) :
    inner ℝ v (∫ y : ℂ, Δ f y • planarNewtonianGradientKernel (x - y)) =
      (2 * Real.pi) * directional f v x := by
  obtain ⟨hg, hgc⟩ := laplacian_continuous_compact hf hfc
  have hvec := regularized_source_tendsto hg hgc x
  have hleft : Tendsto (fun d : ℝ ↦ inner ℝ v
      (∫ y : ℂ, Δ f y • regularizedKernel (d⁻¹ ^ 2) (x - y))) atTop
      (𝓝 (inner ℝ v (∫ y : ℂ, Δ f y • planarNewtonianGradientKernel (x - y)))) :=
    (innerSL ℝ v).continuous.continuousAt.tendsto.comp hvec
  have hright := (mass_peak_tendsto
    ((directional_contDiff hf v).continuous.integrable_of_hasCompactSupport (directional_compact hfc v))
    (directional_contDiff hf v).continuous x).const_mul (2 * Real.pi)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  have hreg : Integrable (fun y : ℂ ↦ Δ f y • regularizedKernel (d⁻¹ ^ 2) (x - y)) :=
    (hg.smul (((regularized_contDiff (d⁻¹ ^ 2) (by positivity)).continuous).comp (by fun_prop))).integrable_of_hasCompactSupport hgc.smul_right
  rw [← integral_inner hreg v]
  simp_rw [real_inner_smul_right, real_inner_comm _ v]
  rw [show (∫ y : ℂ, Δ f y * inner ℝ (regularizedKernel (d⁻¹ ^ 2) (x - y)) v) =
      ∫ y : ℂ, inner ℝ (regularizedKernel (d⁻¹ ^ 2) (x - y)) v * Δ f y from by congr 1; funext y; ring]
  rw [regularized_component_ibp hf hfc (d⁻¹ ^ 2) (by positivity) x v]
  simp_rw [mass_rescale d hd]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  ring

private lemma gradient_eq_kernel_integral {f : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (x : ℂ) :
    (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ f x) =
      (2 * Real.pi)⁻¹ • ∫ y : ℂ, Δ f y • planarNewtonianGradientKernel (x - y) := by
  apply ext_inner_right ℝ
  intro v
  rw [InnerProductSpace.toDual_symm_apply, real_inner_smul_left,
    real_inner_comm v (∫ y : ℂ, Δ f y • planarNewtonianGradientKernel (x - y)),
    newtonian_integral_component hf hfc x v]
  dsimp only [directional]
  rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]

/-- The literal Newtonian-Laplacian gradient integrand is Bochner integrable. -/
theorem integrable_newtonian_laplacian_kernel {f : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (x : ℂ) :
    Integrable (fun y : ℂ ↦ ((‖x - y‖ ^ 2)⁻¹ * Δ f y) • (x - y)) := by
  obtain ⟨hg, hgc⟩ := laplacian_continuous_compact hf hfc
  simpa only [planarNewtonianGradientKernel, smul_smul, mul_comm] using
    integrable_newtonian_source hg hgc x

/-- The actual Riesz gradient of a compactly supported `C²` planar function is
its actual Laplacian integrated against the literal planar Newtonian gradient
kernel. No representation, regularity estimate, or kernel identity is a premise. -/
theorem gradient_eq_newtonian_laplacian_integral {f : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (x : ℂ) :
    (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ f x) =
      (2 * Real.pi)⁻¹ • ∫ y : ℂ, ((‖x - y‖ ^ 2)⁻¹ * Δ f y) • (x - y) := by
  simpa only [planarNewtonianGradientKernel, smul_smul, mul_comm] using
    gradient_eq_kernel_integral hf hfc x

end CriticalPoint
