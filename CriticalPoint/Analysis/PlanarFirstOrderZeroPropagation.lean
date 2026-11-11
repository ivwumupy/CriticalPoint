module

public import CriticalPoint.Analysis.PlanarDbarCarleman
import CriticalPoint.Analysis.SmoothBallCutoff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Tactic

/-!
# Propagation of an actual planar first-order zero germ

For an actual complex-Hilbert-valued field f smooth on a planar ball, a genuine
pointwise bound ||dbar f|| <= B ||f|| propagates an original zero germ to the ball
of one quarter the radius, provided the universal smallness condition K R B <= 1/2
holds. A positive K is chosen before the center, radius, B and original field.
It is obtained internally from the proved holomorphic-weight dbar estimate; no
Carleman estimate, continuation law, derivative product rule, representative or
regularity assertion is supplied as a premise. Smoothness on the original open
ball suffices; f need not be globally smooth or globally measurable.

Choose a real smooth cutoff chi equal to one on the closed half-radius ball and
supported in the closed three-quarter-radius ball. The actual product chi*f is
globally smooth and compact: inside the original ball this follows from the true
product rule, while outside the cutoff support the product is locally zero.
Native Frechet differentiation gives dbar(chi*f) = chi*dbar(f) + e, where the
actual error e is smooth compact and zero on the open half-radius ball. Its fixed
unweighted L2 norm is finite; no quantitative cutoff derivative bound is needed.

Apply the genuine integer holomorphic-weight estimate to chi*f. The original
first-order inequality controls its chi*dbar(f) term by B times the weighted
chi*f norm. The proved pole-removal L2 companion makes that norm finite, so the
smallness condition permits actual norm absorption. On the inner quarter-radius
ball extracting the weight costs (R/4)^m; the error lives outside radius R/2,
where its weight costs at most (R/2)^(-m). Their ratio is exactly 2^(-m). The
native geometric-decay lemma forces the original inner L2 norm to zero, and
continuity plus positivity of planar volume on open sets gives pointwise zero.
All derivatives, volume, scalars and fields remain the original native objects.

This is the local zero-germ step of the elementary planar first-order weak unique
continuation argument for the two-component system associated with Delta u=b*u,
needed in the Uhlenbeck genericity route cited by Gu–Yau, `critical-points.pdf`,
Theorem 1.2. The original scalar-system reduction, connected-domain continuation,
geometric transfer and genericity assembly are separate results.
-/

open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology ContDiff

namespace CriticalPoint.PlanarFirstOrderZeroPropagation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

omit [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F] in
private theorem compact_smul_contDiff {U : TopologicalSpace.Opens ℂ} {f : ℂ → F}
    (hf : ContDiffOn ℝ ∞ f (U : Set ℂ)) (χ : TestFunction U ℝ ⊤) :
    ContDiff ℝ ∞ (fun z ↦ χ z • f z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ (U : Set ℂ)
  · exact χ.contDiff.contDiffAt.smul ((hf z hz).contDiffAt (U.isOpen.mem_nhds hz))
  · have hzs : z ∉ tsupport (χ : ℂ → ℝ) := fun hs ↦ hz (χ.tsupport_subset hs)
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (χ : ℂ → ℝ)).isOpen_compl.mem_nhds hzs] with w hw
    rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]

private theorem absorption_real {N E K B : ℝ} (hN : 0 ≤ N) (_hK : 0 ≤ K)
    (_hE : 0 ≤ E) (_hB : 0 ≤ B) (hsmall : K * B ≤ 1 / 2)
    (h : N ≤ K * (B * N + E)) : N ≤ 2 * K * E := by
  nlinarith [mul_le_mul_of_nonneg_right hsmall hN]

private theorem ennreal_absorption {N E : ℝ≥0∞} {K B : ℝ}
    (hN : N ≠ ⊤) (hE : E ≠ ⊤) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hsmall : K * B ≤ 1 / 2)
    (h : N ≤ ENNReal.ofReal K * (ENNReal.ofReal B * N + E)) :
    N ≤ ENNReal.ofReal (2 * K) * E := by
  have hfin : ENNReal.ofReal K * (ENNReal.ofReal B * N + E) ≠ ⊤ := by finiteness
  have hr := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK,
    ENNReal.toReal_add (by finiteness) hE, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hB] at hr
  have hbound := absorption_real ENNReal.toReal_nonneg hK ENNReal.toReal_nonneg hB hsmall hr
  rw [← ENNReal.ofReal_toReal hN]
  calc
    _ ≤ ENNReal.ofReal (2 * K * E.toReal) := ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal (2 * K) * E := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hE]

omit [InnerProductSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem local_zero_of_geometric_L2 {a : ℂ} {r : ℝ} {f : ℂ → F} {D : ℝ≥0}
    (hf : ContinuousOn f (ball a r))
    (hbound : ∀ m : ℕ, eLpNorm f 2 (volume.restrict (ball a r)) ≤
      (D : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ m) :
    ∀ z ∈ ball a r, f z = 0 := by
  have hz : eLpNorm f 2 (volume.restrict (ball a r)) = 0 :=
    ENNReal.eq_zero_of_le_mul_pow (by norm_num : (1 / 2 : ℝ≥0∞) < 1) hbound
  have hae : f =ᵐ[volume.restrict (ball a r)] 0 :=
    (eLpNorm_eq_zero_iff (by norm_num)).mp hz
  exact Measure.eqOn_open_of_ae_eq hae isOpen_ball hf continuousOn_const

private theorem pole_weight_measurable (a : ℂ) (m : ℕ) :
    Measurable (fun z : ℂ ↦ ((z - a) ^ m)⁻¹) :=
  ((measurable_id.sub_const a).pow_const m).inv

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem pole_weight_tail_norm {a : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → F} (hzero : ∀ z ∈ ball a r, f z = 0) (m : ℕ) (z : ℂ) :
    ‖((z - a) ^ m)⁻¹ • f z‖ ≤ (r ^ m)⁻¹ * ‖f z‖ := by
  by_cases hz : z ∈ ball a r
  · rw [hzero z hz, smul_zero, norm_zero, mul_zero]
  · have hdist : r ≤ ‖z - a‖ := by simpa only [mem_ball, dist_eq_norm, not_lt] using hz
    rw [norm_smul, norm_inv, norm_pow]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hr m) (pow_le_pow_left₀ hr.le hdist m))
      (norm_nonneg _)

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem pole_weight_tail_L2 {a : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → F} (hf : MemLp f 2 (volume : Measure ℂ))
    (hzero : ∀ z ∈ ball a r, f z = 0) (m : ℕ) :
    eLpNorm (fun z ↦ ((z - a) ^ m)⁻¹ • f z) 2 volume ≤
      ENNReal.ofReal ((r ^ m)⁻¹) * eLpNorm f 2 volume := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((pole_weight_measurable a m).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall (pole_weight_tail_norm hr hzero m))

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem pole_weight_inner_L2 {a : ℂ} {r : ℝ} (_hr : 0 ≤ r)
    {f : ℂ → F} (hf : MemLp f 2 (volume : Measure ℂ)) (hfa : f a = 0) (m : ℕ) :
    eLpNorm f 2 (volume.restrict (ball a r)) ≤
      ENNReal.ofReal (r ^ m) * eLpNorm (fun z ↦ ((z - a) ^ m)⁻¹ • f z) 2 volume := by
  have hpoint : ∀ z ∈ ball a r,
      ‖f z‖ ≤ r ^ m * ‖((z - a) ^ m)⁻¹ • f z‖ := by
    intro z hz
    by_cases hza : z = a
    · subst z
      rw [hfa, smul_zero, norm_zero, mul_zero]
    · have hweight : f z = (z - a) ^ m • (((z - a) ^ m)⁻¹ • f z) := by
        rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr hza)), one_smul]
      calc
        _ = ‖(z - a) ^ m‖ * ‖((z - a) ^ m)⁻¹ • f z‖ := by
          conv_lhs => rw [hweight]
          rw [norm_smul]
        _ ≤ r ^ m * ‖((z - a) ^ m)⁻¹ • f z‖ := by
          rw [norm_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt (by simpa only [mem_ball, dist_eq_norm] using hz)) m)
            (norm_nonneg _)
  apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (g := fun z ↦ ((z - a) ^ m)⁻¹ • f z) (c := r ^ m)
    (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_ 2).trans
  · exact mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self)
  · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    exact hpoint z hz

private noncomputable def cutoffError (χ : ℂ → ℝ) (f : ℂ → F) (z : ℂ) : F :=
  (2 : ℂ)⁻¹ • (fderiv ℝ χ z 1 • f z + Complex.I • (fderiv ℝ χ z Complex.I • f z))

private theorem cutoffError_smooth_compact {U : TopologicalSpace.Opens ℂ} {f : ℂ → F}
    (hf : ContDiffOn ℝ ∞ f (U : Set ℂ)) (χ : TestFunction U ℝ ⊤) :
    ContDiff ℝ ∞ (cutoffError (χ : ℂ → ℝ) f) ∧ HasCompactSupport (cutoffError (χ : ℂ → ℝ) f) := by
  let dχ (v : ℂ) : TestFunction U ℝ ⊤ := TestFunction.lineDerivCLM ℝ v χ
  have hdχ (v : ℂ) : (dχ v : ℂ → ℝ) = fun z ↦ fderiv ℝ (χ : ℂ → ℝ) z v := by
    funext z
    simp only [dχ, TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) χ (by simp)]
  have hs (v : ℂ) := compact_smul_contDiff hf (dχ v)
  have hc (v : ℂ) : HasCompactSupport (fun z ↦ dχ v z • f z) :=
    (dχ v).hasCompactSupport.smul_right (f' := f)
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ ∞ (fun z ↦ (2 : ℂ)⁻¹ •
      (fderiv ℝ (χ : ℂ → ℝ) z 1 • f z + Complex.I • (fderiv ℝ (χ : ℂ → ℝ) z Complex.I • f z)))
    simpa only [hdχ] using
      ((hs 1).add ((hs Complex.I).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  · change HasCompactSupport (fun z ↦ (2 : ℂ)⁻¹ •
      (fderiv ℝ (χ : ℂ → ℝ) z 1 • f z + Complex.I • (fderiv ℝ (χ : ℂ → ℝ) z Complex.I • f z)))
    have hi : HasCompactSupport (fun z ↦ Complex.I • (dχ Complex.I z • f z)) :=
      (hc Complex.I).smul_left (f := fun _ ↦ Complex.I)
    have hh := ((hc 1).add hi).smul_left (f := fun _ ↦ (2 : ℂ)⁻¹)
    simpa only [Pi.add_def, Pi.smul_def', hdχ] using hh

omit [IsScalarTower ℝ ℂ F] in
private theorem cutoffError_zero_inner {a : ℂ} {r : ℝ} {χ : ℂ → ℝ} {f : ℂ → F}
    (hχone : ∀ z ∈ ball a r, χ z = 1) : ∀ z ∈ ball a r, cutoffError χ f z = 0 := by
  intro z hz
  have he : χ =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) (fun w hw ↦ hχone w hw)
  have hd : fderiv ℝ χ z = 0 := by simpa using he.fderiv_eq (𝕜 := ℝ)
  simp only [cutoffError, hd, zero_apply, zero_smul, smul_zero, add_zero]

private theorem dbar_expression_smooth {U : TopologicalSpace.Opens ℂ} {f : ℂ → F}
    (hf : ContDiffOn ℝ ∞ f (U : Set ℂ)) :
    ContDiffOn ℝ ∞ (fun z ↦ (2 : ℂ)⁻¹ •
      (fderiv ℝ f z 1 + Complex.I • fderiv ℝ f z Complex.I)) (U : Set ℂ) := by
  have hdf := hf.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)
  exact ((hdf.clm_apply contDiffOn_const).add
    ((hdf.clm_apply contDiffOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹

private theorem dbar_expression_cutoff_product {U : TopologicalSpace.Opens ℂ} {f : ℂ → F}
    (hf : ContDiffOn ℝ ∞ f (U : Set ℂ)) (χ : TestFunction U ℝ ⊤) (z : ℂ) :
    (2 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ χ w • f w) z 1 +
      Complex.I • fderiv ℝ (fun w ↦ χ w • f w) z Complex.I) =
      χ z • ((2 : ℂ)⁻¹ • (fderiv ℝ f z 1 + Complex.I • fderiv ℝ f z Complex.I)) +
        cutoffError (χ : ℂ → ℝ) f z := by
  by_cases hz : z ∈ (U : Set ℂ)
  · have hfd := (((hf z hz).contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hχd := (χ.contDiff.differentiable (by simp) z).hasFDerivAt
    have hd := (hχd.smul hfd).fderiv
    simp only [Pi.smul_def'] at hd
    rw [hd]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, cutoffError]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_add, smul_smul]
    module
  · have hzs : z ∉ tsupport (χ : ℂ → ℝ) := fun hs ↦ hz (χ.tsupport_subset hs)
    have hχz : χ z = 0 := image_eq_zero_of_notMem_tsupport hzs
    have hdχ : fderiv ℝ (χ : ℂ → ℝ) z = 0 := fderiv_of_notMem_tsupport ℝ hzs
    have hzsprod : z ∉ tsupport (fun w ↦ χ w • f w) :=
      fun hs ↦ hzs (tsupport_smul_subset_left _ _ hs)
    have hdp : fderiv ℝ (fun w ↦ χ w • f w) z = 0 := fderiv_of_notMem_tsupport ℝ hzsprod
    simp only [hdp, hdχ, hχz, cutoffError, zero_apply,
      zero_smul, smul_zero, add_zero]

private theorem annulus_ratio (R : ℝ) (hR : 0 < R) (m : ℕ) :
    (R / 4) ^ m * ((R / 2) ^ m)⁻¹ = (1 / 2 : ℝ) ^ m := by
  rw [← div_eq_mul_inv, ← div_pow]
  congr 1
  field_simp [ne_of_gt hR]
  norm_num

/-- A universal small-ball constant propagates the original zero germ of a
smooth planar first-order system to its inner quarter-radius ball. -/
public theorem _root_.CriticalPoint.exists_planar_first_order_zero_propagation_radius_constant :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : ℂ) (R B : ℝ), 0 < R → 0 ≤ B →
      K * R * B ≤ 1 / 2 → ∀ f : ℂ → F,
      ContDiffOn ℝ ∞ f (ball a R) →
      (∀ z ∈ ball a R, ‖planarDbar f z‖ ≤ B * ‖f z‖) →
      f =ᶠ[𝓝 a] 0 → ∀ z ∈ ball a (R / 4), f z = 0 := by
  obtain ⟨K, hK, hweight⟩ := exists_uniform_planar_dbar_weight_estimate (F := F)
  refine ⟨K, hK, ?_⟩
  intro a R B hR hB hsmall f hf hfirst hzero
  simp only [planarDbar] at hfirst hweight
  obtain ⟨Kχ, _hKχ, hcutoff⟩ := exists_smooth_ball_cutoff (E := ℂ)
  obtain ⟨χ₀, hχs, hχc, hχsupp, hχone, _hχrange, _hχD⟩ :=
    hcutoff a (R / 2) (3 * R / 4) (by positivity) (by linarith)
  let U : TopologicalSpace.Opens ℂ := ⟨ball a R, isOpen_ball⟩
  have hχU : tsupport χ₀ ⊆ (U : Set ℂ) :=
    hχsupp.trans (closedBall_subset_ball (by linarith))
  let χ : TestFunction U ℝ ⊤ := ⟨χ₀, hχs, hχc, hχU⟩
  let g := fun z ↦ χ z • f z
  let e := cutoffError (χ : ℂ → ℝ) f
  let q := fun z ↦ χ z • ((2 : ℂ)⁻¹ • (fderiv ℝ f z 1 + Complex.I • fderiv ℝ f z Complex.I))
  have hg : ContDiff ℝ ∞ g := compact_smul_contDiff hf χ
  have hgc : HasCompactSupport g := χ.hasCompactSupport.smul_right (f' := f)
  have hgL2 : MemLp g 2 (volume : Measure ℂ) := hg.continuous.memLp_of_hasCompactSupport hgc
  have hgsupp : tsupport g ⊆ closedBall a R :=
    (tsupport_smul_subset_left _ _).trans (hχsupp.trans (closedBall_subset_closedBall (by linarith)))
  have hgz : g =ᶠ[𝓝 a] 0 := by
    filter_upwards [hzero] with z hz
    simp only [g, hz, Pi.zero_apply, smul_zero]
  have hga : g a = 0 := hgz.eq_of_nhds
  have he := cutoffError_smooth_compact hf χ
  have heL2 : MemLp e 2 (volume : Measure ℂ) := he.1.continuous.memLp_of_hasCompactSupport he.2
  have hezero : ∀ z ∈ ball a (R / 2), e z = 0 :=
    cutoffError_zero_inner (fun z hz ↦ hχone z (ball_subset_closedBall hz))
  have hq : ContDiff ℝ ∞ q := compact_smul_contDiff (dbar_expression_smooth hf) χ
  have hpoint (z : ℂ) : ‖q z‖ ≤ B * ‖g z‖ := by
    by_cases hz : z ∈ (U : Set ℂ)
    · simpa only [q, g, norm_smul, mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left (hfirst z hz) (norm_nonneg (χ z))
    · have hχz : χ z = 0 := χ.zero_on_compl hz
      simp only [q, g, hχz, zero_smul, norm_zero, mul_zero, le_refl]
  have hgeom (m : ℕ) : eLpNorm g 2 (volume.restrict (ball a (R / 4))) ≤
      ENNReal.ofReal (2 * K * R) * eLpNorm e 2 volume * (1 / 2 : ℝ≥0∞) ^ m := by
    let w := fun z : ℂ ↦ ((z - a) ^ m)⁻¹
    have hwm := pole_weight_measurable a m
    have hwm_g := memLp_planar_pole_weight hg hgc hgz m
    have hwm_e : MemLp (fun z ↦ w z • e z) 2 (volume : Measure ℂ) := by
      apply heL2.of_le_mul (hwm.aestronglyMeasurable.smul heL2.aestronglyMeasurable)
      exact Filter.Eventually.of_forall (pole_weight_tail_norm (by positivity : 0 < R / 2) hezero m)
    have hqbound : eLpNorm (fun z ↦ w z • q z) 2 (volume : Measure ℂ) ≤
        ENNReal.ofReal B * eLpNorm (fun z ↦ w z • g z) 2 volume := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (hwm.aestronglyMeasurable.smul hq.continuous.aestronglyMeasurable)
      filter_upwards [] with z
      change ‖w z • q z‖ ≤ B * ‖w z • g z‖
      simpa only [norm_smul, mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left (hpoint z) (norm_nonneg (w z))
    have hdb : (fun z ↦ w z • ((2 : ℂ)⁻¹ •
        (fderiv ℝ g z 1 + Complex.I • fderiv ℝ g z Complex.I))) =
        (fun z ↦ w z • q z) + (fun z ↦ w z • e z) := by
      funext z
      rw [show (2 : ℂ)⁻¹ • (fderiv ℝ g z 1 + Complex.I • fderiv ℝ g z Complex.I) =
          q z + e z from dbar_expression_cutoff_product hf χ z]
      exact smul_add _ _ _
    have hcar := hweight a R hR g hg hgc hgsupp hgz m
    rw [hdb] at hcar
    have hcar' : eLpNorm (fun z ↦ w z • g z) 2 (volume : Measure ℂ) ≤
        ENNReal.ofReal (K * R) * (ENNReal.ofReal B * eLpNorm (fun z ↦ w z • g z) 2 volume +
          eLpNorm (fun z ↦ w z • e z) 2 volume) := by
      apply hcar.trans
      gcongr
      exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add hqbound le_rfl)
    have habs := ennreal_absorption hwm_g.eLpNorm_ne_top hwm_e.eLpNorm_ne_top
      (by positivity : 0 ≤ K * R) hB hsmall hcar'
    calc
      _ ≤ ENNReal.ofReal ((R / 4) ^ m) * eLpNorm (fun z ↦ w z • g z) 2 volume :=
        pole_weight_inner_L2 (by positivity) hgL2 hga m
      _ ≤ ENNReal.ofReal ((R / 4) ^ m) *
          (ENNReal.ofReal (2 * (K * R)) * eLpNorm (fun z ↦ w z • e z) 2 volume) := by gcongr
      _ ≤ ENNReal.ofReal ((R / 4) ^ m) *
          (ENNReal.ofReal (2 * (K * R)) * (ENNReal.ofReal (((R / 2) ^ m)⁻¹) * eLpNorm e 2 volume)) := by
        gcongr
        exact pole_weight_tail_L2 (by positivity) heL2 hezero m
      _ = _ := by
        have hratio := annulus_ratio R hR m
        rw [show ENNReal.ofReal ((R / 4) ^ m) *
            (ENNReal.ofReal (2 * (K * R)) * (ENNReal.ofReal (((R / 2) ^ m)⁻¹) * eLpNorm e 2 volume)) =
            ENNReal.ofReal (2 * K * R) * eLpNorm e 2 volume *
              (ENNReal.ofReal ((R / 4) ^ m) * ENNReal.ofReal (((R / 2) ^ m)⁻¹)) by
          rw [show 2 * (K * R) = 2 * K * R by ring]
          ac_rfl]
        rw [← ENNReal.ofReal_mul (by positivity), hratio, ENNReal.ofReal_pow (by norm_num)]
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
  have hD : ENNReal.ofReal (2 * K * R) * eLpNorm e 2 volume ≠ ⊤ := by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top heL2.eLpNorm_ne_top
  have hzeroG : ∀ z ∈ ball a (R / 4), g z = 0 :=
    local_zero_of_geometric_L2 (D := (ENNReal.ofReal (2 * K * R) * eLpNorm e 2 volume).toNNReal)
      hg.continuous.continuousOn (by simpa only [ENNReal.coe_toNNReal hD] using hgeom)
  intro z hz
  have hχz : χ z = 1 := hχone z (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
  simpa only [g, hχz, one_smul] using hzeroG z hz

end CriticalPoint.PlanarFirstOrderZeroPropagation
