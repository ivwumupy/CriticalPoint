module

public import CriticalPoint.Analysis.PlanarLogarithmicKernel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A compact planar point-jet parametrix

For any smooth real potential `V` on the genuine complex plane, any point `x`,
scalar `a`, vector `b`, and open neighborhood `O` of `x`, we construct real
functions `F,r` with compact topological supports in `O`. The function `F` is
integrable, `r` belongs to native `L²`, and both are smooth away from `x`.
For every smooth compactly supported test `f`, with genuine integrability,

`∫ F * (-Δ f - V*f) = a*f(x) + fderiv ℝ f x b + ∫ r*f`.

All derivatives, the Laplacian, and volume are Mathlib's actual Euclidean
operators and Lebesgue measure on `ℂ`. This is the flat input to the surface
point-jet construction through actual isothermal charts; it supplies the local
singular part before the surface's native reduced resolvent is applied.

Write `Gamma = planarLogarithmicKernel x`, `Psi = planarDipoleKernel x b`,
`q(y) = (V(x)/2) * inner b (y-x) * Gamma(y)`, and `S = a*Gamma + Psi + q`.
The logarithmic kernel's proved test identities and the existing Newtonian
gradient representation give `-Δ S = a*delta_x - D_b delta_x + V(x)*Psi`.
The correction `q` follows by testing Gamma with `inner b (y-x)*f(y)`.
Consequently the potential remainder is

`R = -a*V*Gamma + (V(x)-V)*Psi - V*q`.

The correction cancels the non-L² inverse-radius term: the mean-value bound
for smooth `V` makes `(V(x)-V)*Psi` bounded on each ball. Local L² of Gamma
controls the other terms. Choose a smooth compact cutoff `χ = 1` near `x`.
Then `F = χ*S`, and the remainder is `χ*R + S*Δχ - 2*sum_i D_i(S*D_i χ)`
for the orthonormal directions `1,I`. The last terms are smooth and supported
away from the pole. Native compact integration by parts proves the cutoff
identity, while support estimates place both functions inside `O`.

Source provenance: Gu--Yau, `critical-points.pdf`, p.2, invokes Uhlenbeck's
Theorem 8. Uhlenbeck, *Generic Properties of Eigenfunctions*, p.1063 and
Proposition 2.10, pp.1067–1069, use Green representations for value and
first derivatives; pp.1072–1076 discuss simultaneous jets and conformal
variations. The explicit L² correction is detailed in `tasks/genericity-route.md`.
No unproved Green identity is assumed here.
-/

open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace Laplacian ContDiff

@[expose] public noncomputable section
namespace CriticalPoint

private abbrev gamma := planarLogarithmicKernel

private abbrev psi := planarDipoleKernel

private def correction (V : ℂ → ℝ) (x b y : ℂ) : ℝ :=
  V x / 2 * inner ℝ b (y - x) * gamma x y

private def singularity (V : ℂ → ℝ) (x : ℂ) (a : ℝ) (b y : ℂ) : ℝ :=
  a * gamma x y + psi x b y + correction V x b y

private def potentialRemainder (V : ℂ → ℝ) (x : ℂ) (a : ℝ) (b y : ℂ) : ℝ :=
  -a * V y * gamma x y + (V x - V y) * psi x b y - V y * correction V x b y

private lemma dipole_test {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (x b : ℂ) :
    Integrable (fun y ↦ psi x b y * (-Δ f y)) ∧
      (∫ y, psi x b y * (-Δ f y)) = fderiv ℝ f x b := by
  let k : ℂ → ℂ := fun y ↦ ((‖x - y‖ ^ 2)⁻¹ * Δ f y) • (x - y)
  have hk : Integrable k := integrable_newtonian_laplacian_kernel hf hfc x
  have he (y : ℂ) : psi x b y * (-Δ f y) =
      (2 * Real.pi)⁻¹ * inner ℝ b (k y) := by
    dsimp only [psi, planarDipoleKernel, k]
    rw [real_inner_smul_right, norm_sub_rev x y,
      show x - y = -(y - x) by abel, inner_neg_right]
    ring
  have hi : Integrable (fun y ↦ inner ℝ b (k y)) :=
    (innerSL ℝ b).integrable_comp hk
  refine ⟨(hi.const_mul _).congr (Filter.Eventually.of_forall fun y ↦ (he y).symm), ?_⟩
  simp_rw [he]
  rw [integral_const_mul]
  have hint : (∫ y, inner ℝ b (k y)) = inner ℝ b (∫ y, k y) :=
    (innerSL ℝ b).integral_comp_comm hk
  rw [hint]
  have hg := gradient_eq_newtonian_laplacian_integral hf hfc x
  have hb := congrArg (fun v : ℂ ↦ inner ℝ v b) hg
  rw [InnerProductSpace.toDual_symm_apply, real_inner_smul_left, real_inner_comm] at hb
  exact hb.symm

private lemma potential_remainder_identity (V : ℂ → ℝ) (x : ℂ) (a : ℝ) (b y : ℂ) :
    V x * psi x b y - V y * singularity V x a b y =
      potentialRemainder V x a b y := by
  dsimp [singularity, potentialRemainder]
  ring

private lemma dipole_norm (x b y : ℂ) :
    ‖psi x b y‖ ≤ (2 * Real.pi)⁻¹ * ‖b‖ * ‖y - x‖⁻¹ := by
  by_cases h : y - x = 0
  · simp [psi, planarDipoleKernel, h]
  have hn : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hc : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  calc
    ‖psi x b y‖ = (2 * Real.pi)⁻¹ * (‖y - x‖ ^ 2)⁻¹ * |inner ℝ b (y - x)| := by
      simp only [psi, planarDipoleKernel, norm_mul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        abs_of_nonneg (sq_nonneg ‖y - x‖)]
    _ ≤ (2 * Real.pi)⁻¹ * (‖y - x‖ ^ 2)⁻¹ * (‖b‖ * ‖y - x‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm b (y - x)) (by positivity)
    _ = _ := by field_simp

private lemma cancelled_dipole_bound {V : ℂ → ℝ} {x y : ℂ} (b : ℂ) {L : ℝ}
    (hL : 0 ≤ L) (hV : ‖V x - V y‖ ≤ L * ‖y - x‖) :
    ‖(V x - V y) * psi x b y‖ ≤ L * (2 * Real.pi)⁻¹ * ‖b‖ := by
  by_cases h : y - x = 0
  · simp [psi, planarDipoleKernel, h]; positivity
  have hn : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr h
  calc
    ‖(V x - V y) * psi x b y‖ = ‖V x - V y‖ * ‖psi x b y‖ := norm_mul _ _
    _ ≤ (L * ‖y - x‖) * ((2 * Real.pi)⁻¹ * ‖b‖ * ‖y - x‖⁻¹) :=
      mul_le_mul hV (dipole_norm x b y) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

private lemma gamma_smoothOff (x : ℂ) : ContDiffOn ℝ ∞ (gamma x) ({x}ᶜ) := by
  apply contDiffOn_const.mul
  apply ContDiffOn.log
  · exact (contDiffOn_id.sub contDiffOn_const).norm ℝ (by simpa using fun y (hy : y ≠ x) ↦ sub_ne_zero.mpr hy)
  · simpa using fun y (hy : y ≠ x) ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)

private lemma psi_smoothOff (x b : ℂ) : ContDiffOn ℝ ∞ (psi x b) ({x}ᶜ) := by
  have hi : ContDiffOn ℝ ∞ (fun y : ℂ ↦ (‖y - x‖ ^ 2)⁻¹) ({x}ᶜ) :=
    (show ContDiffOn ℝ ∞ (fun y : ℂ ↦ y - x) ({x}ᶜ) from
      contDiffOn_id.sub contDiffOn_const).norm_sq (𝕜 := ℝ) |>.inv
      (by simpa using fun y (hy : y ≠ x) ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)))
  exact (contDiffOn_const.mul hi).mul
    (contDiffOn_const.inner ℝ (contDiffOn_id.sub contDiffOn_const))

private lemma singularity_smoothOff {V : ℂ → ℝ} (x : ℂ) (a : ℝ) (b : ℂ) :
    ContDiffOn ℝ ∞ (singularity V x a b) ({x}ᶜ) := by
  exact ((contDiffOn_const.mul (gamma_smoothOff x)).add (psi_smoothOff x b)).add
    ((contDiffOn_const.mul (contDiffOn_const.inner ℝ
      (contDiffOn_id.sub contDiffOn_const))).mul (gamma_smoothOff x))

private lemma cancelled_dipole_memLp {V : ℂ → ℝ} (hV : ContDiff ℝ 1 V)
    (x b : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    MemLp (fun y ↦ (V x - V y) * psi x b y) 2
      (volume.restrict (Metric.closedBall x R)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall x R)) :=
    ⟨by simpa using (isCompact_closedBall x R).measure_lt_top (μ := (volume : Measure ℂ))⟩
  obtain ⟨L, hL⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
    (hV.continuous_fderiv (by norm_num)).continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL x (Metric.mem_closedBall_self hR))
  have hm : Measurable (fun y ↦ (V x - V y) * psi x b y) := by
    unfold psi planarDipoleKernel
    exact (measurable_const.sub hV.continuous.measurable).mul
      ((measurable_const.mul ((continuous_id.sub continuous_const).norm.measurable.pow_const 2).inv).mul
        (continuous_const.inner (continuous_id.sub continuous_const)).measurable)
  apply MemLp.of_bound hm.aestronglyMeasurable (L * (2 * Real.pi)⁻¹ * ‖b‖)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
  apply cancelled_dipole_bound b hL0
  simpa only [norm_sub_rev y x] using
    (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hV.differentiable (by norm_num) z) hL hy (Metric.mem_closedBall_self hR)


private lemma directional_contDiff {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    ContDiff ℝ ∞ (fun y ↦ fderiv ℝ f y v) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma directional_compact {f : ℂ → ℝ} (hf : HasCompactSupport f) (v : ℂ) :
    HasCompactSupport (fun y ↦ fderiv ℝ f y v) :=
  (hf.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ ↦ L v) (by simp)


private lemma directional_fderiv {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (v w y : ℂ) :
    fderiv ℝ (fun z ↦ fderiv ℝ f z v) y w = fderiv ℝ (fderiv ℝ f) y w v := by
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y)
    (differentiableAt_const (c := v))]
  simp

private lemma laplacian_directional {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (y : ℂ) :
    Δ f y = fderiv ℝ (fun z ↦ fderiv ℝ f z 1) y 1 +
      fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) y Complex.I := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, directional_fderiv hf]

private lemma laplacian_continuous_compact {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : Continuous (Δ f) ∧ HasCompactSupport (Δ f) := by
  have he : Δ f = fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z 1) y 1 +
      fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) y Complex.I := funext (laplacian_directional hf)
  rw [he]
  exact ⟨(directional_contDiff (directional_contDiff hf 1) 1).continuous.add
    (directional_contDiff (directional_contDiff hf Complex.I) Complex.I).continuous,
    (directional_compact (directional_compact hfc 1) 1).add
      (directional_compact (directional_compact hfc Complex.I) Complex.I)⟩


private def linearTest (x b : ℂ) (f : ℂ → ℝ) (y : ℂ) : ℝ := inner ℝ b (y - x) * f y

private lemma linearTest_contDiff {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x b : ℂ) :
    ContDiff ℝ ∞ (linearTest x b f) :=
  (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).mul hf

private lemma linearTest_deriv {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x b y v : ℂ) :
    fderiv ℝ (linearTest x b f) y v =
      inner ℝ b v * f y + inner ℝ b (y - x) * fderiv ℝ f y v := by
  have hi := ((hasFDerivAt_const b y).inner ℝ
    ((hasFDerivAt_id y).sub (hasFDerivAt_const x y))).mul
      (hf.differentiable (by simp) y).hasFDerivAt
  change fderiv ℝ ((fun z : ℂ ↦ inner ℝ b (z - x)) * f) y v = _
  dsimp only [Pi.sub_apply, id_eq] at hi
  rw [hi.fderiv]
  simp
  ring

private lemma linearTest_second {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x b y v : ℂ) :
    fderiv ℝ (fun z ↦ fderiv ℝ (linearTest x b f) z v) y v =
      2 * inner ℝ b v * fderiv ℝ f y v +
        inner ℝ b (y - x) * fderiv ℝ (fun z ↦ fderiv ℝ f z v) y v := by
  simp_rw [linearTest_deriv hf]
  have hl : DifferentiableAt ℝ (fun z ↦ inner ℝ b v * f z) y :=
    (hf.differentiable (by simp) y).const_mul _
  have hr := (linearTest_contDiff (directional_contDiff hf v) x b).differentiable (by simp) y
  change fderiv ℝ (fun z ↦ inner ℝ b v * f z + linearTest x b (fun z ↦ fderiv ℝ f z v) z) y v = _
  rw [fderiv_fun_add hl hr, add_apply, fderiv_const_mul (hf.differentiable (by simp) y)]
  change _ + fderiv ℝ (linearTest x b (fun z ↦ fderiv ℝ f z v)) y v = _
  rw [linearTest_deriv (directional_contDiff hf v)]
  simp only [smul_apply, smul_eq_mul]
  ring

private lemma linearTest_laplacian {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x b y : ℂ) :
    Δ (linearTest x b f) y = inner ℝ b (y - x) * Δ f y + 2 * fderiv ℝ f y b := by
  rw [laplacian_directional (linearTest_contDiff hf x b)]
  simp_rw [linearTest_second hf]
  have he : inner ℝ b 1 • (1 : ℂ) + inner ℝ b Complex.I • Complex.I = b := by
    simp
  have hd := congrArg (fun z ↦ fderiv ℝ f y z) he
  simp only [map_add, map_smul, smul_eq_mul] at hd
  rw [laplacian_directional hf]
  linarith


private lemma gamma_locallyIntegrable (x : ℂ) : LocallyIntegrable (gamma x) volume := by
  intro y
  refine ⟨Metric.closedBall x (dist y x + 1), ?_, ?_⟩
  · exact Metric.closedBall_mem_nhds_of_mem (by simp [Metric.mem_ball])
  · have : IsFiniteMeasure (volume.restrict (Metric.closedBall x (dist y x + 1))) :=
      ⟨by simpa using (isCompact_closedBall x (dist y x + 1)).measure_lt_top (μ := volume)⟩
    exact ((planar_logarithmicKernel_testIdentities x).1 _).integrable (by norm_num)

private lemma gamma_mul_integrable {g : ℂ → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (x : ℂ) :
    Integrable (fun y ↦ gamma x y * g y) := by
  simpa [smul_eq_mul] using
    (gamma_locallyIntegrable x).integrable_smul_right_of_hasCompactSupport hg hc

private lemma correction_test {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (V : ℂ → ℝ) (x b : ℂ) :
    Integrable (fun y ↦ correction V x b y * (-Δ f y)) ∧
      (∫ y, correction V x b y * (-Δ f y)) =
        ∫ y, V x * psi x b y * f y := by
  obtain ⟨hl, hlc⟩ := laplacian_continuous_compact hf hfc
  have hli := gamma_mul_integrable (g := fun y ↦ inner ℝ b (y - x) * (-Δ f y))
    ((continuous_const.inner (continuous_id.sub continuous_const)).mul hl.neg)
    hlc.neg.mul_left x
  have hleft : Integrable (fun y ↦ correction V x b y * (-Δ f y)) := by
    convert hli.const_mul (V x / 2) using 1
    ext y
    dsimp [correction]
    ring
  refine ⟨hleft, ?_⟩
  have htest := (planar_logarithmicKernel_testIdentities x).2
    (linearTest x b f) (linearTest_contDiff hf x b) hfc.mul_left
  have hder := ((planar_logarithmicKernel_testIdentities x).2 f hf hfc).2.2 b
  have he : (∫ y, gamma x y * (inner ℝ b (y - x) * (-Δ f y))) -
      2 * (∫ y, gamma x y * fderiv ℝ f y b) = 0 := by
    rw [← integral_const_mul, ← integral_sub hli (hder.1.const_mul 2)]
    convert htest.2.1 using 1
    · congr 1
      ext y
      rw [linearTest_laplacian hf]
      dsimp only [gamma]
      ring
    · simp [linearTest]
  rw [hder.2.2] at he
  calc
    (∫ y, correction V x b y * (-Δ f y)) =
        (V x / 2) * ∫ y, gamma x y * (inner ℝ b (y - x) * (-Δ f y)) := by
      rw [← integral_const_mul]
      congr 1
      ext y
      dsimp [correction]
      ring
    _ = V x * ∫ y, psi x b y * f y := by rw [sub_eq_zero.mp he]; ring
    _ = _ := by rw [← integral_const_mul]; congr 1; ext y; ring

private lemma dipole_mul_integrable {g : ℂ → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (x b : ℂ) :
    Integrable (fun y ↦ psi x b y * g y) := by
  have hinv : LocallyIntegrable (fun z : ℂ ↦ ‖z‖⁻¹) (volume : Measure ℂ) := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by norm_num) (by norm_num)
    · filter_upwards [] with z
      simp [Real.rpow_neg_one]
    · fun_prop
  have htrans : LocallyIntegrable (fun y : ℂ ↦ ‖y - x‖⁻¹) volume := by
    rw [← map_add_right_eq_self volume (-x)] at hinv
    simpa [Function.comp_def, sub_eq_add_neg] using
      (locallyIntegrable_map_homeomorph (Homeomorph.addRight (-x))).mp hinv
  have hi : Integrable (fun y : ℂ ↦ ‖y - x‖⁻¹ * ‖g y‖) := by
    simpa [smul_eq_mul] using
      htrans.integrable_smul_right_of_hasCompactSupport hg.norm hc.norm
  apply (hi.const_mul ((2 * Real.pi)⁻¹ * ‖b‖)).mono'
  · unfold psi planarDipoleKernel
    fun_prop
  · filter_upwards [] with y
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (dipole_norm x b y) (norm_nonneg _)

private lemma singularity_mul_integrable {g : ℂ → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (V : ℂ → ℝ) (x : ℂ) (a : ℝ) (b : ℂ) :
    Integrable (fun y ↦ singularity V x a b y * g y) := by
  have hq := gamma_mul_integrable (g := fun y ↦ inner ℝ b (y - x) * g y)
    ((continuous_const.inner (continuous_id.sub continuous_const)).mul hg) hc.mul_left x
  convert (((gamma_mul_integrable hg hc x).const_mul a).add
    (dipole_mul_integrable hg hc x b)).add (hq.const_mul (V x / 2)) using 1
  ext y
  dsimp [singularity, correction]
  ring

private lemma compact_mul_memLp {K g : ℂ → ℝ} (x : ℂ)
    (hK : ∀ R : ℝ, MemLp K 2 (volume.restrict (Metric.closedBall x R)))
    (hg : Continuous g) (hc : HasCompactSupport g) :
    MemLp (fun y ↦ g y * K y) 2 volume := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall x
  have hi := (memLp_indicator_iff_restrict
    (μ := (volume : Measure ℂ)) measurableSet_closedBall.nullMeasurableSet).mpr (hK R)
  have h : MemLp (fun y ↦ g y * (Metric.closedBall x R).indicator K y) 2 volume :=
    (hg.memLp_top_of_hasCompactSupport hc volume).mul hi
  apply (memLp_congr_ae ?_).mp h
  filter_upwards [] with y
  by_cases hy : y ∈ Metric.closedBall x R
  · simp [hy]
  · have hz : g y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hR h))
    simp [hy, hz]

private lemma cutoff_remainder_memLp {V χ : ℂ → ℝ} (hV : ContDiff ℝ ∞ V)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (x : ℂ) (a : ℝ) (b : ℂ) :
    MemLp (fun y ↦ χ y * potentialRemainder V x a b y) 2 volume := by
  have hΓ := (planar_logarithmicKernel_testIdentities x).1
  have hg₁ := compact_mul_memLp x hΓ (hχ.mul hV.continuous) hc.mul_right
  have hcancel : ∀ R : ℝ, MemLp (fun y ↦ (V x - V y) * psi x b y) 2
      (volume.restrict (Metric.closedBall x R)) := by
    intro R
    by_cases hR : 0 ≤ R
    · exact cancelled_dipole_memLp (hV.of_le (by simp)) x b hR
    · simp [Metric.closedBall_eq_empty.mpr (lt_of_not_ge hR)]
  have hg₂ := compact_mul_memLp x hcancel hχ hc
  have hg₃ := compact_mul_memLp x hΓ (g := fun y ↦ χ y * V y * (V x / 2 * inner ℝ b (y - x)))
    (by fun_prop) hc.mul_right.mul_right
  convert ((hg₁.const_mul (-a)).add hg₂).sub hg₃ using 1
  ext y
  dsimp [potentialRemainder, correction, gamma]
  ring

private lemma remainder_smoothOff {V : ℂ → ℝ} (hV : ContDiff ℝ ∞ V)
    (x : ℂ) (a : ℝ) (b : ℂ) :
    ContDiffOn ℝ ∞ (potentialRemainder V x a b) ({x}ᶜ) := by
  exact (((contDiffOn_const.mul hV.contDiffOn).mul (gamma_smoothOff x)).add
    ((contDiffOn_const.sub hV.contDiffOn).mul (psi_smoothOff x b))).sub
      (hV.contDiffOn.mul ((contDiffOn_const.mul (contDiffOn_const.inner ℝ
        (contDiffOn_id.sub contDiffOn_const))).mul (gamma_smoothOff x)))

private lemma singularity_test {V f : ℂ → ℝ} (hV : ContDiff ℝ ∞ V)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : ℂ) (a : ℝ) (b : ℂ) :
    Integrable (fun y ↦ singularity V x a b y * (-Δ f y - V y * f y)) ∧
    Integrable (fun y ↦ potentialRemainder V x a b y * f y) ∧
    (∫ y, singularity V x a b y * (-Δ f y - V y * f y)) =
      a * f x + fderiv ℝ f x b + ∫ y, potentialRemainder V x a b y * f y := by
  have hΓ := (planar_logarithmicKernel_testIdentities x).2 f hf hc
  have hΨ := dipole_test (hf.of_le (by simp)) hc x b
  have hq := correction_test hf hc V x b
  have hag : Integrable (fun y ↦ a * (gamma x y * (-Δ f y))) := hΓ.1.const_mul a
  have hasum : Integrable (fun y ↦ a * (gamma x y * (-Δ f y)) + psi x b y * (-Δ f y)) :=
    hag.add hΨ.1
  have hlap : Integrable (fun y ↦ (a * (gamma x y * (-Δ f y)) + psi x b y * (-Δ f y)) +
      correction V x b y * (-Δ f y)) := hasum.add hq.1
  have hpot := singularity_mul_integrable (hV.continuous.mul hf.continuous) hc.mul_left V x a b
  have hd := (dipole_mul_integrable hf.continuous hc x b).const_mul (V x)
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply] at hlap hpot hd
  have hr : Integrable (fun y ↦ potentialRemainder V x a b y * f y) := by
    convert hd.sub hpot using 1
    ext y
    rw [← potential_remainder_identity]
    simp only [Pi.sub_apply]
    ring
  have hfull : Integrable (fun y ↦ singularity V x a b y * (-Δ f y - V y * f y)) := by
    convert hlap.sub hpot using 1
    ext y
    dsimp [singularity]
    ring
  refine ⟨hfull, hr, ?_⟩
  have he : (∫ y, singularity V x a b y * (-Δ f y - V y * f y)) =
      a * f x + fderiv ℝ f x b +
      (∫ y, V x * psi x b y * f y) -
      ∫ y, singularity V x a b y * (V y * f y) := by
    calc
      _ = (∫ y, (a * (gamma x y * (-Δ f y)) + psi x b y * (-Δ f y)) +
          correction V x b y * (-Δ f y)) -
          ∫ y, singularity V x a b y * (V y * f y) := by
        rw [← integral_sub hlap hpot]
        congr 1
        ext y
        dsimp [singularity]
        ring
      _ = _ := by
        rw [integral_add hasum hq.1,
          integral_add hag hΨ.1, integral_const_mul, hΓ.2.1, hΨ.2, hq.2]
  rw [he]
  have hre : (∫ y, potentialRemainder V x a b y * f y) =
      (∫ y, V x * psi x b y * f y) -
        ∫ y, singularity V x a b y * (V y * f y) := by
    rw [← integral_sub (by simpa only [mul_assoc] using hd) hpot]
    congr 1
    ext y
    rw [← potential_remainder_identity]
    ring
  rw [hre]
  ring

private lemma directional_mul {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (y v : ℂ) :
    fderiv ℝ (fun z ↦ f z * g z) y v =
      fderiv ℝ f y v * g y + f y * fderiv ℝ g y v := by
  rw [fderiv_fun_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma directional_second_mul {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (y v : ℂ) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ f w * g w) z v) y v =
      fderiv ℝ (fun z ↦ fderiv ℝ f z v) y v * g y +
        2 * fderiv ℝ f y v * fderiv ℝ g y v +
        f y * fderiv ℝ (fun z ↦ fderiv ℝ g z v) y v := by
  simp_rw [directional_mul hf hg]
  rw [fderiv_fun_add (((directional_contDiff hf v).mul hg).differentiable (by simp) y)
    ((hf.mul (directional_contDiff hg v)).differentiable (by simp) y), add_apply]
  rw [directional_mul (directional_contDiff hf v) hg,
    directional_mul hf (directional_contDiff hg v)]
  ring

private lemma laplacian_mul {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (y : ℂ) :
    Δ (fun z ↦ f z * g z) y = Δ f y * g y + f y * Δ g y +
      2 * (fderiv ℝ f y 1 * fderiv ℝ g y 1 +
        fderiv ℝ f y Complex.I * fderiv ℝ g y Complex.I) := by
  rw [laplacian_directional (hf.mul hg)]
  simp_rw [directional_second_mul hf hg]
  rw [laplacian_directional hf, laplacian_directional hg]
  ring

private lemma laplacian_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Δ f) := by
  have he : Δ f = fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z 1) y 1 +
      fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) y Complex.I := funext (laplacian_directional hf)
  rw [he]
  exact (directional_contDiff (directional_contDiff hf 1) 1).add
    (directional_contDiff (directional_contDiff hf Complex.I) Complex.I)

private lemma laplacian_tsupport {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    tsupport (Δ f) ⊆ tsupport f := by
  have he : Δ f = fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z 1) y 1 +
      fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) y Complex.I := funext (laplacian_directional hf)
  rw [he]
  exact (tsupport_add _ _).trans (union_subset
    ((tsupport_fderiv_apply_subset ℝ 1).trans (tsupport_fderiv_apply_subset ℝ 1))
    ((tsupport_fderiv_apply_subset ℝ Complex.I).trans (tsupport_fderiv_apply_subset ℝ Complex.I)))

private lemma smooth_singularity_mul {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (x : ℂ) (hg0 : g =ᶠ[𝓝 x] 0) (V : ℂ → ℝ) (a : ℝ) (b : ℂ) :
    ContDiff ℝ ∞ (fun y ↦ singularity V x a b y * g y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y = x
  · subst y
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hg0] with z hz
    simp only [Pi.zero_apply] at hz
    simp [hz]
  · exact ((singularity_smoothOff (V := V) x a b).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).mul hg.contDiffAt

private lemma directional_ibp {g f : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (v : ℂ) :
    (∫ y, g y * fderiv ℝ f y v) = -∫ y, fderiv ℝ g y v * f y := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((directional_contDiff hg v).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      hfc.mul_left)
    ((hg.continuous.mul (directional_contDiff hf v).continuous).integrable_of_hasCompactSupport
      hgc.mul_right)
    ((hg.continuous.mul hf.continuous).integrable_of_hasCompactSupport hgc.mul_right)
    (fun y _ ↦ hg.differentiable (by simp) y)
    (fun y _ ↦ hf.differentiable (by simp) y)

private def cutoffFlux (V : ℂ → ℝ) (x : ℂ) (a : ℝ) (b : ℂ) (χ : ℂ → ℝ)
    (v y : ℂ) : ℝ := singularity V x a b y * fderiv ℝ χ y v

private def cutoffError (V : ℂ → ℝ) (x : ℂ) (a : ℝ) (b : ℂ) (χ : ℂ → ℝ)
    (y : ℂ) : ℝ :=
  singularity V x a b y * Δ χ y -
    2 * (fderiv ℝ (cutoffFlux V x a b χ 1) y 1 +
      fderiv ℝ (cutoffFlux V x a b χ Complex.I) y Complex.I)

private lemma cutoffFlux_properties {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (V : ℂ → ℝ) (x : ℂ) (a : ℝ) (b v : ℂ) (hχ1 : χ =ᶠ[𝓝 x] 1) :
    ContDiff ℝ ∞ (cutoffFlux V x a b χ v) ∧
      tsupport (cutoffFlux V x a b χ v) ⊆ tsupport χ := by
  have hd0 : (fun y ↦ fderiv ℝ χ y v) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hχ1.fderiv (𝕜 := ℝ)] with y hy
    simp only [Pi.one_def] at hy
    simp [hy]
  exact ⟨smooth_singularity_mul (directional_contDiff hχ v) x hd0 V a b,
    tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ v)⟩

private lemma cutoffError_properties {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (V : ℂ → ℝ) (x : ℂ) (a : ℝ) (b : ℂ) (hχ1 : χ =ᶠ[𝓝 x] 1) :
    ContDiff ℝ ∞ (cutoffError V x a b χ) ∧
      tsupport (cutoffError V x a b χ) ⊆ tsupport χ := by
  have hl0 : Δ χ =ᶠ[𝓝 x] 0 := by
    simpa only [Pi.one_def, InnerProductSpace.laplacian_const] using
      InnerProductSpace.laplacian_congr_nhds hχ1
  have hA := smooth_singularity_mul (laplacian_smooth hχ) x hl0 V a b
  have hG (v : ℂ) := cutoffFlux_properties hχ V x a b v hχ1
  refine ⟨hA.sub (contDiff_const.mul
    ((directional_contDiff (hG 1).1 1).add
      (directional_contDiff (hG Complex.I).1 Complex.I))), ?_⟩
  exact (tsupport_sub _ _).trans (union_subset
    (tsupport_mul_subset_right.trans (laplacian_tsupport hχ))
    (tsupport_mul_subset_right.trans ((tsupport_add _ _).trans (union_subset
      ((tsupport_fderiv_apply_subset ℝ 1).trans (hG 1).2)
      ((tsupport_fderiv_apply_subset ℝ Complex.I).trans (hG Complex.I).2)))))

private lemma cutoff_test {V χ f : ℂ → ℝ} (hV : ContDiff ℝ ∞ V)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (x : ℂ) (a : ℝ) (b : ℂ) (hχ1 : χ =ᶠ[𝓝 x] 1) :
    (∫ y, (χ y * singularity V x a b y) * (-Δ f y - V y * f y)) =
      a * f x + fderiv ℝ f x b +
        ∫ y, (χ y * potentialRemainder V x a b y + cutoffError V x a b χ y) * f y := by
  let S := singularity V x a b
  let R := potentialRemainder V x a b
  let A : ℂ → ℝ := fun y ↦ S y * Δ χ y
  let G := cutoffFlux V x a b χ
  have hG (v : ℂ) : ContDiff ℝ ∞ (G v) := (cutoffFlux_properties hχ V x a b v hχ1).1
  have hGc (v : ℂ) : HasCompactSupport (G v) :=
    hχc.of_isClosed_subset (isClosed_tsupport _) (cutoffFlux_properties hχ V x a b v hχ1).2
  have hgi (v : ℂ) : Integrable (fun y ↦ G v y * fderiv ℝ f y v) :=
    ((hG v).continuous.mul (directional_contDiff hf v).continuous).integrable_of_hasCompactSupport
      (hGc v).mul_right
  have hdgi (v : ℂ) : Integrable (fun y ↦ fderiv ℝ (G v) y v * f y) :=
    ((directional_contDiff (hG v) v).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      hfc.mul_left
  have hAi : Integrable (fun y ↦ A y * f y) := by
    convert singularity_mul_integrable ((laplacian_smooth hχ).continuous.mul hf.continuous)
      hfc.mul_left V x a b using 1
    ext y
    dsimp [A, S]
    ring
  have hFi : Integrable (fun y ↦ (χ y * S y) * (-Δ f y - V y * f y)) := by
    convert singularity_mul_integrable
      (hχ.continuous.mul ((laplacian_smooth hf).continuous.neg.sub (hV.continuous.mul hf.continuous)))
      hχc.mul_right V x a b using 1
    ext y
    dsimp [S]
    ring
  have hRi : Integrable (fun y ↦ (χ y * R y) * f y) :=
    (cutoff_remainder_memLp hV hχ.continuous hχc x a b).integrable_mul
      (hf.continuous.memLp_of_hasCompactSupport (p := 2) hfc)
  have hlocal : (fun y ↦ χ y * f y) =ᶠ[𝓝 x] f := by
    filter_upwards [hχ1] with y hy
    simp only [Pi.one_apply] at hy
    simp [hy]
  have ht := (singularity_test hV (hχ.mul hf) hχc.mul_right x a b).2.2
  have hp : (∫ y, S y * (-Δ (fun z ↦ χ z * f z) y - V y * (χ y * f y))) =
      (∫ y, (χ y * S y) * (-Δ f y - V y * f y)) - (∫ y, A y * f y) -
        2 * ((∫ y, G 1 y * fderiv ℝ f y 1) +
          ∫ y, G Complex.I y * fderiv ℝ f y Complex.I) := by
    have hs : Integrable (fun y ↦ (χ y * S y) * (-Δ f y - V y * f y) - A y * f y) :=
      hFi.sub hAi
    have hg : Integrable (fun y ↦ 2 * (G 1 y * fderiv ℝ f y 1 +
        G Complex.I y * fderiv ℝ f y Complex.I)) := ((hgi 1).add (hgi Complex.I)).const_mul 2
    rw [← integral_sub hFi hAi, ← integral_add (hgi 1) (hgi Complex.I),
      ← integral_const_mul, ← integral_sub hs hg]
    congr 1
    ext y
    rw [laplacian_mul hχ hf]
    dsimp [A, G, cutoffFlux, S]
    ring
  have hj : (∫ y, S y * (-Δ (fun z ↦ χ z * f z) y - V y * (χ y * f y))) =
      a * f x + fderiv ℝ f x b + ∫ y, (χ y * R y) * f y := by
    rw [hlocal.eq_of_nhds, hlocal.fderiv_eq] at ht
    convert ht using 1
    congr 1
    congr 1
    ext y
    dsimp [R]
    ring
  rw [hj, directional_ibp (hG 1) (hGc 1) hf hfc 1,
    directional_ibp (hG Complex.I) (hGc Complex.I) hf hfc Complex.I] at hp
  have hr : (∫ y, (χ y * R y + cutoffError V x a b χ y) * f y) =
      (∫ y, (χ y * R y) * f y) + (∫ y, A y * f y) -
        2 * ((∫ y, fderiv ℝ (G 1) y 1 * f y) +
          ∫ y, fderiv ℝ (G Complex.I) y Complex.I * f y) := by
    have hs : Integrable (fun y ↦ (χ y * R y) * f y + A y * f y) := hRi.add hAi
    have hg : Integrable (fun y ↦ 2 * (fderiv ℝ (G 1) y 1 * f y +
        fderiv ℝ (G Complex.I) y Complex.I * f y)) := ((hdgi 1).add (hdgi Complex.I)).const_mul 2
    rw [← integral_add hRi hAi, ← integral_add (hdgi 1) (hdgi Complex.I),
      ← integral_const_mul, ← integral_sub hs hg]
    congr 1
    ext y
    dsimp [cutoffError, A, G, S]
    ring
  change (∫ y, (χ y * S y) * (-Δ f y - V y * f y)) =
    a * f x + fderiv ℝ f x b + ∫ y, (χ y * R y + cutoffError V x a b χ y) * f y
  rw [hr]
  linarith

/-- A compact planar parametrix for value and first derivative, with an L² error. -/
theorem exists_planar_pointJet_parametrix {V : ℂ → ℝ} (hV : ContDiff ℝ ∞ V)
    (x : ℂ) (a : ℝ) (b : ℂ) {O : Set ℂ} (hO : IsOpen O) (hx : x ∈ O) :
    ∃ F r : ℂ → ℝ,
      HasCompactSupport F ∧ tsupport F ⊆ O ∧
      HasCompactSupport r ∧ tsupport r ⊆ O ∧
      Integrable F ∧ MemLp r 2 volume ∧
      ContDiffOn ℝ ∞ F ({x}ᶜ) ∧ ContDiffOn ℝ ∞ r ({x}ᶜ) ∧
      ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        Integrable (fun y ↦ F y * (-Δ f y - V y * f y)) ∧
        Integrable (fun y ↦ r y * f y) ∧
        (∫ y, F y * (-Δ f y - V y * f y)) =
          a * f x + fderiv ℝ f x b + ∫ y, r y * f y := by
  obtain ⟨d, hd, hdo⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hx)
  let χ : ContDiffBump x :=
    { rIn := d / 2
      rOut := d
      rIn_pos := half_pos hd
      rIn_lt_rOut := half_lt_self hd }
  have hχ : ContDiff ℝ ∞ (χ : ℂ → ℝ) := χ.contDiff
  have hχc := χ.hasCompactSupport
  have hχO : tsupport (χ : ℂ → ℝ) ⊆ O := by
    rw [χ.tsupport_eq]
    exact hdo
  let F : ℂ → ℝ := fun y ↦ χ y * singularity V x a b y
  let r : ℂ → ℝ := fun y ↦ χ y * potentialRemainder V x a b y +
    cutoffError V x a b χ y
  obtain ⟨hE, hEs⟩ := cutoffError_properties hχ V x a b χ.eventuallyEq_one
  have hEc : HasCompactSupport (cutoffError V x a b χ) :=
    hχc.of_isClosed_subset (isClosed_tsupport _) hEs
  have hr2 : MemLp r 2 volume :=
    (cutoff_remainder_memLp hV hχ.continuous hχc x a b).add
      (hE.continuous.memLp_of_hasCompactSupport hEc)
  refine ⟨F, r, hχc.mul_right, tsupport_mul_subset_left.trans hχO,
    hχc.mul_right.add hEc, ?_, ?_, hr2,
    hχ.contDiffOn.mul (singularity_smoothOff x a b),
    (hχ.contDiffOn.mul (remainder_smoothOff hV x a b)).add hE.contDiffOn, ?_⟩
  · exact ((tsupport_add _ _).trans (union_subset tsupport_mul_subset_left hEs)).trans hχO
  · simpa only [F, mul_comm] using singularity_mul_integrable hχ.continuous hχc V x a b
  · intro f hf hfc
    refine ⟨?_, hr2.integrable_mul (hf.continuous.memLp_of_hasCompactSupport (p := 2) hfc),
      cutoff_test hV hχ hχc hf hfc x a b χ.eventuallyEq_one⟩
    convert singularity_mul_integrable
      (hχ.continuous.mul ((laplacian_smooth hf).continuous.neg.sub (hV.continuous.mul hf.continuous)))
      hχc.mul_right V x a b using 1
    ext y
    dsimp [F]
    ring

end CriticalPoint
