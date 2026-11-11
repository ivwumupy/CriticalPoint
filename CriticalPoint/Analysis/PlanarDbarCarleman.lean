module

public import CriticalPoint.Analysis.ComplexDerivativeEnergy
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

/-!
# A genuine planar holomorphic-weight dbar estimate

For a compactly supported smooth map from the complex plane to a complex
Hilbert space, vanishing on a neighbourhood of a pole `a`, multiplying by the
integer holomorphic weight `((z-a)^m)⁻¹` gives an actual L2 estimate controlled by
its true dbar derivative. A positive constant is chosen before the pole, radius,
map and integer order, and the coefficient is that constant times the support
ball radius. No weighted estimate, cancellation or unique-continuation law is
supplied as a premise. The real normed-space structure and scalar tower are
retained by every native Frechet derivative; the actual two-component complex
system used for a real scalar Laplace equation is a direct instance.

The proof first uses the native dimension-two Gagliardo–Nirenberg–Sobolev
inequality and finite ball volume to bound the scalar L2 norm by the radius
times the derivative L2 norm. The genuine compact complex derivative energy
identity and the elementary two-direction operator norm bound then control that
derivative by four times the dbar L2 norm. A coarse area bound absorbs the ball
volume into a universal constant. The reciprocal integer weight is holomorphic
away from the pole. Actual neighbourhood vanishing makes the weighted map
smooth at the pole as well, with compact support, and its genuine dbar
commutes with the weight everywhere. Applying the unweighted estimate gives
the principal result. The smoothness, support and L2 companions expose precisely
this pole-removal bookkeeping to the subsequent cutoff-annulus argument.

This is the elementary planar first-order Carleman ingredient for weak unique
continuation in the original scalar equation `Delta u = b*u`, needed in the
Uhlenbeck genericity route cited by Gu–Yau, `critical-points.pdf`, Theorem 1.2.
The zero-germ propagation, connected-domain continuation, geometric isothermal
transfer, Green duality and final genericity are separate results.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Complex
open scoped ENNReal NNReal Topology ContDiff

namespace CriticalPoint

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

/-- The actual anti-holomorphic first-order derivative in the real directions
`1` and `I`, with the original real Frechet derivative. -/
noncomputable def planarDbar (f : ℂ → F) (z : ℂ) : F :=
  (2 : ℂ)⁻¹ • (fderiv ℝ f z 1 + Complex.I • fderiv ℝ f z Complex.I)

omit [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F] in
private theorem directional_opNorm_bound (L : ℂ →L[ℝ] F) :
    ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := by
  apply L.opNorm_le_bound (by positivity)
  intro z
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by simp
  calc
    ‖L z‖ = ‖z.re • L 1 + z.im • L Complex.I‖ := by
      conv_lhs => rw [hz, map_add, map_smul, map_smul]
    _ ≤ ‖z.re • L 1‖ + ‖z.im • L Complex.I‖ := norm_add_le _ _
    _ = |z.re| * ‖L 1‖ + |z.im| * ‖L Complex.I‖ := by rw [norm_smul, norm_smul]; simp only [Real.norm_eq_abs]
    _ ≤ ‖z‖ * ‖L 1‖ + ‖z‖ * ‖L Complex.I‖ := by gcongr; exacts [abs_re_le_norm z, abs_im_le_norm z]
    _ = (‖L 1‖ + ‖L Complex.I‖) * ‖z‖ := by ring

private theorem eLpNorm_two_eq_sqrt_integral {G : Type*} [NormedAddCommGroup G]
    {f : ℂ → G} (hf : MemLp f 2 volume) :
    eLpNorm f 2 volume = ENNReal.ofReal (Real.sqrt (∫ z, ‖f z‖ ^ 2)) := by
  simpa only [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div, Real.rpow_two] using
    hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)

private theorem closedBall_measure_sqrt_le (a : ℂ) (R : ℝ) :
    (volume (Metric.closedBall a R)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (2 * R) := by
  have hπ : (NNReal.pi : ℝ≥0∞) ≤ 4 := by exact_mod_cast Real.pi_le_four
  have he : ENNReal.ofReal (2 * R) ^ 2 = ENNReal.ofReal R ^ 2 * 4 := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
    ring
  have hb : volume (Metric.closedBall a R) ≤ ENNReal.ofReal (2 * R) ^ 2 := by
    rw [Complex.volume_closedBall, he]
    gcongr
  rw [← ENNReal.rpow_natCast _ 2] at hb
  apply (ENNReal.rpow_le_rpow_iff (show 0 < (2 : ℝ) by norm_num)).mp
  simpa only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one, Nat.cast_ofNat] using hb

omit [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F] in
private theorem memLp_directional {f : ℂ → F} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (v : ℂ) : MemLp (fun z ↦ fderiv ℝ f z v) 2 volume := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  apply (hdf.continuous.clm_apply continuous_const).memLp_of_hasCompactSupport
  exact (hfc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] F ↦ L v) (by simp)

theorem planarDbar_smul {c : ℂ → ℂ} {f : ℂ → F} {z : ℂ}
    (hc : DifferentiableAt ℝ c z) (hf : DifferentiableAt ℝ f z) :
    planarDbar (fun y ↦ c y • f y) z = planarDbar c z • f z + c z • planarDbar f z := by
  simp only [planarDbar, fderiv_fun_smul hc hf, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply]
  module

theorem contDiff_planar_pole_weight {a : ℂ} {f : ℂ → F}
    (hf : ContDiff ℝ ∞ f) (hz : f =ᶠ[𝓝 a] 0) (m : ℕ) :
    ContDiff ℝ ∞ (fun z ↦ ((z - a) ^ m)⁻¹ • f z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hza : z = a
  · subst z
    apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy, smul_zero]
  · apply (((contDiffAt_id.sub contDiffAt_const).pow m).inv
      (pow_ne_zero m (sub_ne_zero.mpr hza))).smul hf.contDiffAt

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem hasCompactSupport_planar_pole_weight {a : ℂ} {f : ℂ → F}
    (hfc : HasCompactSupport f) (m : ℕ) :
    HasCompactSupport (fun z ↦ ((z - a) ^ m)⁻¹ • f z) :=
  hfc.smul_left

theorem memLp_planar_pole_weight {a : ℂ} {f : ℂ → F}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hz : f =ᶠ[𝓝 a] 0) (m : ℕ) :
    MemLp (fun z ↦ ((z - a) ^ m)⁻¹ • f z) 2 volume :=
  (contDiff_planar_pole_weight hf hz m).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_planar_pole_weight hfc m)

theorem planarDbar_pole_weight {a : ℂ} {f : ℂ → F}
    (hf : ContDiff ℝ ∞ f) (hz : f =ᶠ[𝓝 a] 0) (m : ℕ) (z : ℂ) :
    planarDbar (fun y ↦ ((y - a) ^ m)⁻¹ • f y) z =
      ((z - a) ^ m)⁻¹ • planarDbar f z := by
  by_cases hza : z = a
  · subst z
    have hg : (fun y ↦ ((y - a) ^ m)⁻¹ • f y) =ᶠ[𝓝 a] 0 := by
      filter_upwards [hz] with y hy
      simp only [Pi.zero_apply] at hy
      simp only [hy, smul_zero, Pi.zero_apply]
    simp only [planarDbar, hz.fderiv_eq, hg.fderiv_eq, fderiv_zero, Pi.zero_apply,
      zero_apply, smul_zero, add_zero]
  · have hw : DifferentiableAt ℂ (fun y : ℂ ↦ ((y - a) ^ m)⁻¹) z :=
      ((differentiableAt_id.sub (differentiableAt_const a)).pow m).inv (pow_ne_zero m (sub_ne_zero.mpr hza))
    rw [planarDbar_smul (hw.restrictScalars ℝ) (hf.differentiable (by simp) z)]
    have hd : planarDbar (fun y : ℂ ↦ ((y - a) ^ m)⁻¹) z = 0 := by
      simp only [planarDbar, (differentiableAt_complex_iff_differentiableAt_real.mp hw).2,
        smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]
    rw [hd, zero_smul, zero_add]

theorem contDiff_planarDbar {f : ℂ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (planarDbar f) := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact ((hdf.clm_apply contDiff_const).add
    ((hdf.clm_apply contDiff_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹

omit [IsScalarTower ℝ ℂ F] in
theorem hasCompactSupport_planarDbar {f : ℂ → F} (hfc : HasCompactSupport f) :
    HasCompactSupport (planarDbar f) := by
  exact (hfc.fderiv ℝ).comp_left
    (g := fun L : ℂ →L[ℝ] F ↦ (2 : ℂ)⁻¹ • (L 1 + Complex.I • L Complex.I)) (by simp)

omit [IsScalarTower ℝ ℂ F] in
theorem eventuallyEq_zero_planarDbar {a : ℂ} {f : ℂ → F} (hz : f =ᶠ[𝓝 a] 0) :
    planarDbar f =ᶠ[𝓝 a] 0 := by
  filter_upwards [hz.fderiv (𝕜 := ℝ)] with z hz
  simp only [planarDbar, hz, fderiv_zero, Pi.zero_apply, zero_apply, smul_zero, add_zero]

private theorem eLpNorm_fderiv_le_dbar {f : ℂ → F}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    eLpNorm (fderiv ℝ f) 2 volume ≤ 4 * eLpNorm (planarDbar f) 2 volume := by
  have henergy := integral_dbar_energy (hf.of_le (by simp)) hfc
  have hx := memLp_directional hf hfc 1
  have hy := memLp_directional hf hfc Complex.I
  have hd := (contDiff_planarDbar hf).continuous.memLp_of_hasCompactSupport
    (p := (2 : ℝ≥0∞)) (μ := volume) (hasCompactSupport_planarDbar hfc)
  have hs (z : ℂ) : ‖fderiv ℝ f z 1 + Complex.I • fderiv ℝ f z Complex.I‖ ^ 2 =
      4 * ‖planarDbar f z‖ ^ 2 := by
    simp only [planarDbar, norm_smul, norm_inv, norm_ofNat]
    ring
  have he : 4 * (∫ z, ‖planarDbar f z‖ ^ 2) =
      (∫ z, ‖fderiv ℝ f z 1‖ ^ 2) + ∫ z, ‖fderiv ℝ f z Complex.I‖ ^ 2 := by
    rw [← integral_const_mul]
    simp_rw [← hs]
    rw [henergy, integral_add (hx.integrable_norm_pow (by norm_num)) (hy.integrable_norm_pow (by norm_num))]
  have hxb : eLpNorm (fun z ↦ fderiv ℝ f z 1) 2 volume ≤ 2 * eLpNorm (planarDbar f) 2 volume := by
    rw [eLpNorm_two_eq_sqrt_integral hx, eLpNorm_two_eq_sqrt_integral hd]
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt (4 * ∫ z, ‖planarDbar f z‖ ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.sqrt_le_sqrt
        have hn : 0 ≤ ∫ z : ℂ, ‖fderiv ℝ f z Complex.I‖ ^ 2 :=
          integral_nonneg (fun z ↦ sq_nonneg ‖fderiv ℝ f z Complex.I‖)
        linarith
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num,
        ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hyb : eLpNorm (fun z ↦ fderiv ℝ f z Complex.I) 2 volume ≤ 2 * eLpNorm (planarDbar f) 2 volume := by
    rw [eLpNorm_two_eq_sqrt_integral hy, eLpNorm_two_eq_sqrt_integral hd]
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt (4 * ∫ z, ‖planarDbar f z‖ ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.sqrt_le_sqrt
        have hn : 0 ≤ ∫ z : ℂ, ‖fderiv ℝ f z 1‖ ^ 2 :=
          integral_nonneg (fun z ↦ sq_nonneg ‖fderiv ℝ f z 1‖)
        linarith
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num,
        ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  calc
    _ ≤ eLpNorm (fun z ↦ ‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z Complex.I‖) 2 volume := by
      apply eLpNorm_mono_ae hdf.continuous.aestronglyMeasurable
      filter_upwards [] with z
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact directional_opNorm_bound _
    _ ≤ eLpNorm (fun z ↦ ‖fderiv ℝ f z 1‖) 2 volume +
        eLpNorm (fun z ↦ ‖fderiv ℝ f z Complex.I‖) 2 volume := eLpNorm_add_le (by norm_num)
    _ = eLpNorm (fun z ↦ fderiv ℝ f z 1) 2 volume +
        eLpNorm (fun z ↦ fderiv ℝ f z Complex.I) 2 volume := by
      rw [eLpNorm_norm _ hx.aestronglyMeasurable, eLpNorm_norm _ hy.aestronglyMeasurable]
    _ ≤ 2 * eLpNorm (planarDbar f) 2 volume + 2 * eLpNorm (planarDbar f) 2 volume := add_le_add hxb hyb
    _ = 4 * eLpNorm (planarDbar f) 2 volume := by ring

private theorem unweighted_dbar_poincare :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℂ) (R : ℝ), 0 < R → ∀ f : ℂ → F,
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Metric.closedBall a R →
      eLpNorm f 2 volume ≤ ENNReal.ofReal (C * R) * eLpNorm (planarDbar f) 2 volume := by
  let A := eLpNormLESNormFDerivOneConst (volume : Measure ℂ) 2
  let C : ℝ := 8 * A + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro a R hR f hf hfc hsupp
  have hu : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hsob := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure ℂ) hu hfc
    (p := (2 : ℝ≥0)) (by simpa using (NNReal.HolderConjugate.two_two))
  have hd : Function.support (fderiv ℝ f) ⊆ Metric.closedBall a R :=
    (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans hsupp)
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := volume.restrict (Metric.closedBall a R)) (f := fderiv ℝ f) (p := 1) (q := 2)
    (by norm_num) (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable.restrict
  rw [eLpNorm_restrict_eq_of_support_subset (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable hd,
    eLpNorm_restrict_eq_of_support_subset (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable hd,
    Measure.restrict_apply_univ] at hcmp
  norm_num at hsob hcmp
  have hde := eLpNorm_fderiv_le_dbar hf hfc
  have hcoeff : (A : ℝ≥0∞) * 4 * ENNReal.ofReal (2 * R) ≤ ENNReal.ofReal (C * R) := by
    have he : (A : ℝ≥0∞) * 4 * ENNReal.ofReal (2 * R) = ENNReal.ofReal ((8 * (A : ℝ)) * R) := by
      rw [show (A : ℝ≥0∞) = ENNReal.ofReal (A : ℝ) from ENNReal.ofReal_coe_nnreal.symm]
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C]
    nlinarith
  calc
    _ ≤ (A : ℝ≥0∞) * (eLpNorm (fderiv ℝ f) 2 volume *
        (volume (Metric.closedBall a R)) ^ (1 / 2 : ℝ)) := hsob.trans (by
          gcongr
          simpa only [Complex.volume_closedBall] using hcmp)
    _ ≤ (A : ℝ≥0∞) * ((4 * eLpNorm (planarDbar f) 2 volume) * ENNReal.ofReal (2 * R)) := by
      gcongr
      exact closedBall_measure_sqrt_le a R
    _ = ((A : ℝ≥0∞) * 4 * ENNReal.ofReal (2 * R)) * eLpNorm (planarDbar f) 2 volume := by ring
    _ ≤ _ := by gcongr

/-- A genuine uniform L2 holomorphic-weight estimate, with the constant chosen
before the support ball, original map and integer weight order. -/
theorem exists_uniform_planar_dbar_weight_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℂ) (R : ℝ), 0 < R → ∀ f : ℂ → F,
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Metric.closedBall a R →
      f =ᶠ[𝓝 a] 0 → ∀ m : ℕ,
        eLpNorm (fun z ↦ ((z - a) ^ m)⁻¹ • f z) 2 volume ≤ ENNReal.ofReal (C * R) *
          eLpNorm (fun z ↦ ((z - a) ^ m)⁻¹ • planarDbar f z) 2 volume := by
  obtain ⟨C, hC, hbound⟩ := unweighted_dbar_poincare (F := F)
  refine ⟨C, hC, ?_⟩
  intro a R hR f hf hfc hsupp hzero m
  have hg := hbound a R hR (fun z ↦ ((z - a) ^ m)⁻¹ • f z)
    (contDiff_planar_pole_weight hf hzero m) (hasCompactSupport_planar_pole_weight hfc m)
    ((tsupport_smul_subset_right _ _).trans hsupp)
  have he : planarDbar (fun z ↦ ((z - a) ^ m)⁻¹ • f z) =
      fun z ↦ ((z - a) ^ m)⁻¹ • planarDbar f z := funext (planarDbar_pole_weight hf hzero m)
  rw [he] at hg
  exact hg

end CriticalPoint
