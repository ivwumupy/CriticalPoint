module

public import CriticalPoint.Analysis.CanonicalLinearTestStability
public import CriticalPoint.Geometry.WeightedAuxiliaryTensorEstimates
import CriticalPoint.Analysis.WeakLpProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Weighted stability of genuine canonical divergence tests

On a relatively compact patch in an actual canonical chart, the weak divergence
tests for a strongly local L3/2-convergent tensor sequence pass to the weighted
limit. The measurable scalars converge strongly in whole-plane L3, and their supplied
covector fields converge componentwise weakly in whole-plane L3/2
with a uniform norm bound. The operator coefficients converge strongly in local
L3, their limit is measurable and essentially bounded, and source errors vanish
in local L1. The conclusion includes local integrability of the limiting source
and all three integrability guards in `CanonicalWeakDivergenceTests`.

For the production profile `f(s) = 1/(1+s²)`, direct differentiation bounds f,
f′ and f″, giving global Lipschitz estimates for f and f′. For h = f′-f or f′,
expand the moving product as
`h(W_n)(C_n-C) + (h(W_n)-h(V))C`.
This gives strong L3 convergence of
`(f′-f)(W_n) C_n - (f′(W_n)/2) id` using only the essential bound on the limiting
C. Finite error norms supply eventual measurability of the moving coefficients.
The proved linear stability theorem then handles the strong/weak pairings and
all integrability requirements with the actual inverse metric, volume density
and Levi-Civita coefficients. The Euclidean dual map only converts the given
coordinate vector G into a covector; `canonicalMetricGradient` raises it with
the original smooth metric.

Source: Gu--Yau, `critical-points.pdf`, Proposition 4.4, p.14, the distributional
limit passage in the weighted auxiliary divergence identity (3.2). This analytic
step is independent of the original eigenfunction estimates and tensor jets.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

public section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal NNReal
noncomputable section
namespace CriticalPoint

local instance weightedTestEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance weightedTestEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

private theorem weight_smooth : ContDiff ℝ ∞ auxiliaryTensorWeight := by
  exact (contDiff_const.add (contDiff_id.pow 2)).inv (fun s ↦ by positivity)

private theorem weight_deriv (s : ℝ) :
    deriv auxiliaryTensorWeight s = -(2 * s) / (1 + s ^ 2) ^ 2 := by
  have h := ((hasDerivAt_id s).pow 2).const_add 1
  change deriv (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) s = _
  simpa [one_div, Pi.inv_def] using
    (h.inv (by positivity : (1 : ℝ) + s ^ 2 ≠ 0)).deriv

private theorem weight_bounds (s : ℝ) :
    0 < auxiliaryTensorWeight s ∧ auxiliaryTensorWeight s ≤ 1 ∧
    |deriv auxiliaryTensorWeight s| ≤ 1 := by
  have hp : 0 < 1 + s ^ 2 := by positivity
  have h1 : auxiliaryTensorWeight s ≤ 1 :=
    (inv_le_one₀ hp).mpr (by nlinarith [sq_nonneg s])
  refine ⟨inv_pos.mpr hp, h1, le_trans ?_ h1⟩
  rw [weight_deriv, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ)),
    abs_pow, abs_of_pos hp]
  change 2 * |s| / (1 + s ^ 2) ^ 2 ≤ (1 + s ^ 2)⁻¹
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  have heq : (1 + s ^ 2)⁻¹ * (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := by field_simp
  rw [heq]
  nlinarith [sq_nonneg (|s| - 1), sq_abs s]

private theorem weight_second_deriv (s : ℝ) :
    deriv (deriv auxiliaryTensorWeight) s =
      -2 / (1 + s ^ 2) ^ 2 + 8 * s ^ 2 / (1 + s ^ 2) ^ 3 := by
  have hd := (((hasDerivAt_id s).const_mul 2).neg).div
    ((((hasDerivAt_id s).pow 2).const_add 1).pow 2)
    (by positivity : (1 + s ^ 2) ^ 2 ≠ 0)
  rw [show deriv auxiliaryTensorWeight =
    (fun t : ℝ ↦ -(2 * t) / (1 + t ^ 2) ^ 2) from funext weight_deriv]
  have hd' := hd.deriv
  simp only [Pi.div_def, Pi.neg_def, Pi.pow_def, id_eq, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, mul_one] at hd'
  rw [hd']
  field_simp
  ring

private theorem weight_second_bound (s : ℝ) :
    |deriv (deriv auxiliaryTensorWeight) s| ≤ 10 := by
  have hp : 0 < 1 + s ^ 2 := by positivity
  have hp1 : 1 ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
  have hpow2 : 1 ≤ (1 + s ^ 2) ^ 2 := one_le_pow₀ hp1
  have hpow3 : s ^ 2 ≤ (1 + s ^ 2) ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hpow2 hp.le]
  rw [weight_second_deriv]
  calc
    |(-2 : ℝ) / (1 + s ^ 2) ^ 2 + 8 * s ^ 2 / (1 + s ^ 2) ^ 3|
        ≤ |(-2 : ℝ) / (1 + s ^ 2) ^ 2| + |8 * s ^ 2 / (1 + s ^ 2) ^ 3| := abs_add_le _ _
    _ = 2 / (1 + s ^ 2) ^ 2 + 8 * s ^ 2 / (1 + s ^ 2) ^ 3 := by
      rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (1 + s ^ 2) ^ 2),
        abs_of_nonneg (by positivity : 0 ≤ 8 * s ^ 2 / (1 + s ^ 2) ^ 3)]
      norm_num
    _ ≤ 2 + 8 := add_le_add
      ((div_le_iff₀ (pow_pos hp 2)).mpr (by nlinarith))
      ((div_le_iff₀ (pow_pos hp 3)).mpr (by nlinarith))
    _ = 10 := by norm_num

private theorem weight_lipschitz : LipschitzWith 1 auxiliaryTensorWeight := by
  apply lipschitzWith_of_nnnorm_deriv_le (weight_smooth.differentiable (by simp))
  intro s
  exact_mod_cast (weight_bounds s).2.2

private theorem weight_derivative_lipschitz : LipschitzWith 10 (deriv auxiliaryTensorWeight) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    ((contDiff_infty_iff_deriv.mp weight_smooth).2.differentiable (by simp))
  intro s
  exact_mod_cast weight_second_bound s

private theorem weight_difference_lipschitz :
    LipschitzWith 11 (fun s ↦ deriv auxiliaryTensorWeight s - auxiliaryTensorWeight s) := by
  convert weight_derivative_lipschitz.sub weight_lipschitz using 1
  norm_num

private theorem strong_bounded_lipschitz_smul
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (W : ℕ → α → ℝ) (V : α → ℝ)
    (hW : ∀ n, AEStronglyMeasurable (W n) μ) (hV : AEStronglyMeasurable V μ)
    (hWV : Tendsto (fun n ↦ eLpNorm (W n - V) q μ) atTop (𝓝 0))
    (Cseq : ℕ → α → F) (C : α → F) (hC : AEStronglyMeasurable C μ)
    {R : ℝ} (_hR : 0 ≤ R) (hCb : ∀ᵐ z ∂μ, ‖C z‖ ≤ R)
    (hseq : Tendsto (fun n ↦ eLpNorm (Cseq n - C) q μ) atTop (𝓝 0))
    (h : ℝ → ℝ) {K : ℝ≥0} (hLip : LipschitzWith K h)
    {H : ℝ} (hH : ∀ s, ‖h s‖ ≤ H) :
    Tendsto (fun n ↦ eLpNorm
      ((fun z ↦ h (W n z) • Cseq n z) - (fun z ↦ h (V z) • C z)) q μ)
      atTop (𝓝 0) := by
  have hCseq : ∀ᶠ n in atTop, AEStronglyMeasurable (Cseq n) μ := by
    filter_upwards [(tendsto_order.1 hseq).2 1 zero_lt_one] with n hn
    have hd : MemLp (Cseq n - C) q μ := hn.trans ENNReal.one_lt_top
    have heq : Cseq n = (Cseq n - C) + C := by abel
    rw [heq]
    exact hd.aestronglyMeasurable.add hC
  have hmajor : Tendsto (fun n ↦
      ENNReal.ofReal H * eLpNorm (Cseq n - C) q μ +
      ENNReal.ofReal (R * K) * eLpNorm (W n - V) q μ) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal H) hseq
        (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (R * K)) hWV
        (Or.inr ENNReal.ofReal_ne_top))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
    (Eventually.of_forall fun _ ↦ bot_le)
  filter_upwards [hCseq] with n hn
  have hsplit :
      (fun z ↦ h (W n z) • Cseq n z) - (fun z ↦ h (V z) • C z) =
      (fun z ↦ h (W n z) • (Cseq n z - C z)) +
      (fun z ↦ (h (W n z) - h (V z)) • C z) := by
    funext z
    simp only [Pi.sub_apply, Pi.add_apply, smul_sub, sub_smul]
    abel
  rw [hsplit]
  apply (eLpNorm_add_le hq).trans
  apply add_le_add
  · apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hLip.continuous.comp_aestronglyMeasurable (hW n)).smul (hn.sub hC))
    filter_upwards [] with z
    change ‖h (W n z) • (Cseq n z - C z)‖ ≤ H * ‖Cseq n z - C z‖
    simpa only [norm_smul] using
      mul_le_mul_of_nonneg_right (hH (W n z)) (norm_nonneg (Cseq n z - C z))
  · apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (((hLip.continuous.comp_aestronglyMeasurable (hW n)).sub
        (hLip.continuous.comp_aestronglyMeasurable hV)).smul hC)
    filter_upwards [hCb] with z hz
    calc
      ‖(h (W n z) - h (V z)) • C z‖
          = ‖h (W n z) - h (V z)‖ * ‖C z‖ := norm_smul _ _
      _ ≤ ((K : ℝ) * ‖W n z - V z‖) * R :=
        mul_le_mul (hLip.norm_sub_le _ _) hz (norm_nonneg _) (by positivity)
      _ = (R * K) * ‖(W n - V) z‖ := by simp only [Pi.sub_apply]; ring

private theorem strong_sub
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {Xseq Yseq : ℕ → α → F} {X Y : α → F}
    (hX : Tendsto (fun n ↦ eLpNorm (Xseq n - X) q μ) atTop (𝓝 0))
    (hY : Tendsto (fun n ↦ eLpNorm (Yseq n - Y) q μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((Xseq n - Yseq n) - (X-Y)) q μ) atTop (𝓝 0) := by
  have hmajor := hX.add hY
  rw [add_zero] at hmajor
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
    (fun _ ↦ bot_le)
  intro n
  dsimp only
  rw [show Xseq n - Yseq n - (X-Y) = (Xseq n - X) - (Yseq n - Y) by abel]
  exact eLpNorm_sub_le hq

private theorem weighted_coefficient_convergence
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (W : ℕ → α → ℝ) (V : α → ℝ)
    (hW : ∀ n, AEStronglyMeasurable (W n) μ) (hV : AEStronglyMeasurable V μ)
    (hWV : Tendsto (fun n ↦ eLpNorm (W n - V) 3 μ) atTop (𝓝 0))
    (Cseq : ℕ → α → Plane →L[ℝ] Plane) (C : α → Plane →L[ℝ] Plane)
    (hC : AEStronglyMeasurable C μ)
    (hCb : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ z ∂μ, ‖C z‖ ≤ R)
    (hseq : Tendsto (fun n ↦ eLpNorm (Cseq n - C) 3 μ) atTop (𝓝 0)) :
    let Pseq := fun n z ↦
      (deriv auxiliaryTensorWeight (W n z) - auxiliaryTensorWeight (W n z)) • Cseq n z -
      (deriv auxiliaryTensorWeight (W n z) / 2) • ContinuousLinearMap.id ℝ Plane
    let P := fun z ↦
      (deriv auxiliaryTensorWeight (V z) - auxiliaryTensorWeight (V z)) • C z -
      (deriv auxiliaryTensorWeight (V z) / 2) • ContinuousLinearMap.id ℝ Plane
    MemLp P ⊤ μ ∧ Tendsto (fun n ↦ eLpNorm (Pseq n - P) 3 μ) atTop (𝓝 0) := by
  intro Pseq P
  obtain ⟨R, hR, hb⟩ := hCb
  have hdiff (s : ℝ) : ‖deriv auxiliaryTensorWeight s - auxiliaryTensorWeight s‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    apply (abs_sub _ _).trans
    rw [abs_of_pos (weight_bounds s).1]
    linarith [(weight_bounds s).2.1, (weight_bounds s).2.2]
  have hhalf (s : ℝ) : ‖deriv auxiliaryTensorWeight s / 2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_div]
    norm_num
    linarith [(weight_bounds s).2.2]
  constructor
  · have hmeas : AEStronglyMeasurable P μ :=
      ((weight_difference_lipschitz.continuous.comp_aestronglyMeasurable hV).smul hC).sub
        (((weight_derivative_lipschitz.continuous.div_const 2).comp_aestronglyMeasurable hV).smul
          aestronglyMeasurable_const)
    apply memLp_top_of_bound hmeas (2*R+1)
    filter_upwards [hb] with z hz
    calc
      ‖P z‖ ≤
          ‖(deriv auxiliaryTensorWeight (V z) - auxiliaryTensorWeight (V z)) • C z‖ +
          ‖(deriv auxiliaryTensorWeight (V z) / 2) • ContinuousLinearMap.id ℝ Plane‖ :=
        norm_sub_le _ _
      _ = ‖deriv auxiliaryTensorWeight (V z) - auxiliaryTensorWeight (V z)‖ * ‖C z‖ +
          ‖deriv auxiliaryTensorWeight (V z) / 2‖ := by
        rw [norm_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one]
      _ ≤ 2 * R + 1 := add_le_add
        (mul_le_mul (hdiff _) hz (norm_nonneg _) (by norm_num)) (hhalf _)
  · have hfirst := strong_bounded_lipschitz_smul (by norm_num : (1 : ℝ≥0∞) ≤ 3)
      W V hW hV hWV Cseq C hC hR hb hseq _ weight_difference_lipschitz hdiff
    let J : Plane →L[ℝ] Plane := (1/2 : ℝ) • ContinuousLinearMap.id ℝ Plane
    have hJ : 0 ≤ ‖J‖ := norm_nonneg _
    have hJb : ∀ᵐ _z : α ∂μ, ‖J‖ ≤ ‖J‖ := Eventually.of_forall (fun _ ↦ le_rfl)
    have hJseq : Tendsto (fun _n : ℕ ↦ eLpNorm ((fun _z : α ↦ J) - (fun _z ↦ J)) 3 μ)
        atTop (𝓝 0) := by simpa only [sub_self, eLpNorm_zero] using tendsto_const_nhds
    have hsecond := strong_bounded_lipschitz_smul (by norm_num : (1 : ℝ≥0∞) ≤ 3)
      W V hW hV hWV (fun _ _ ↦ J) (fun _ ↦ J) aestronglyMeasurable_const
      hJ hJb hJseq _ weight_derivative_lipschitz
      (fun s ↦ by simpa only [Real.norm_eq_abs] using (weight_bounds s).2.2)
    have h := strong_sub (by norm_num : (1 : ℝ≥0∞) ≤ 3) hfirst hsecond
    simpa only [Pseq, P, Pi.sub_def, J, smul_smul, one_div, ← div_eq_mul_inv] using h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- Strong scalar, tensor and coefficient convergence, together with weak
convergence of the scalar differentials, preserve the genuine weighted canonical
divergence tests and all their integrability requirements. -/
theorem canonical_weak_divergence_tests_weighted_stable_of_weak_differentials (g : SmoothMetric M) :
  ∀ (p : M) (Ω : TopologicalSpace.Opens Plane),
    IsCompact (closure (Ω : Set Plane)) →
    closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
  ∀ (W : ℕ → Plane → ℝ) (V : Plane → ℝ),
    (∀ n, AEStronglyMeasurable (W n) volume) →
    MemLp V 3 volume →
    Tendsto (fun n ↦ eLpNorm (W n - V) 3 volume) atTop (𝓝 0) →
  ∀ (dseq : ℕ → Plane → Plane →L[ℝ] ℝ) (G : Plane → Plane), MemLp G (3/2) volume →
  ∀ B : ℝ, 0 ≤ B →
    (∀ n, eLpNorm (dseq n) (3/2) volume ≤ ENNReal.ofReal B) →
    (∀ (i : Fin 2) (φ : Plane → ℝ), MemLp φ 3 volume →
      Tendsto (fun n ↦ ∫ z, dseq n z (EuclideanSpace.single i 1) * φ z) atTop
        (𝓝 (∫ z, inner ℝ (G z) (EuclideanSpace.single i 1) * φ z))) →
  ∀ (Aseq Cseq : ℕ → Plane → Plane →L[ℝ] Plane) (A C : Plane → Plane →L[ℝ] Plane),
    MemLp A (3/2) (volume.restrict (Ω : Set Plane)) →
    AEStronglyMeasurable C (volume.restrict (Ω : Set Plane)) →
    (∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖C z‖ ≤ R) →
    Tendsto (fun n ↦ eLpNorm (Aseq n - A) (3/2) (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    Tendsto (fun n ↦ eLpNorm (Cseq n - C) 3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
  ∀ E : ℕ → Plane → Plane,
    (∀ n, MemLp (E n) 1 (volume.restrict (Ω : Set Plane))) →
    Tendsto (fun n ↦ eLpNorm (E n) 1 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    (∀ n, CanonicalWeakDivergenceTests g p Ω (Aseq n)
      (fun z ↦ (deriv auxiliaryTensorWeight (W n z) - auxiliaryTensorWeight (W n z)) •
        Cseq n z (canonicalMetricGradient g p z (dseq n z)) -
        (deriv auxiliaryTensorWeight (W n z) / 2) •
          canonicalMetricGradient g p z (dseq n z) + E n z)) →
  let Z := fun z ↦ canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z))
  let D := fun z ↦ (deriv auxiliaryTensorWeight (V z) - auxiliaryTensorWeight (V z)) •
    C z (Z z) - (deriv auxiliaryTensorWeight (V z) / 2) • Z z
  LocallyIntegrableOn D (Ω : Set Plane) volume ∧
    CanonicalWeakDivergenceTests g p Ω A D := by
  intro p Ω hK hΩ W V hW hV hWV dseq G hG B hB hbound hweak
    Aseq Cseq A C hA hC hCb hALim hCLim E hE hElim htests
  let μ := volume.restrict (Ω : Set Plane)
  have hlocal : Tendsto (fun n ↦ eLpNorm (W n - V) 3 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWV
      (fun _ ↦ bot_le) (fun n ↦ eLpNorm_mono_measure _ Measure.restrict_le_self)
  let Pseq := fun n z ↦
    (deriv auxiliaryTensorWeight (W n z) - auxiliaryTensorWeight (W n z)) • Cseq n z -
    (deriv auxiliaryTensorWeight (W n z) / 2) • ContinuousLinearMap.id ℝ Plane
  let P := fun z ↦
    (deriv auxiliaryTensorWeight (V z) - auxiliaryTensorWeight (V z)) • C z -
    (deriv auxiliaryTensorWeight (V z) / 2) • ContinuousLinearMap.id ℝ Plane
  have hP : MemLp P ⊤ μ ∧ Tendsto (fun n ↦ eLpNorm (Pseq n - P) 3 μ) atTop (𝓝 0) :=
    weighted_coefficient_convergence μ W V
      (fun n ↦ (hW n).restrict)
      hV.aestronglyMeasurable.restrict hlocal Cseq C hC hCb hCLim
  have hdual : MemLp (fun z ↦ InnerProductSpace.toDual ℝ Plane (G z)) (3/2) volume :=
    hG.continuousLinearMap_comp (InnerProductSpace.toDual ℝ Plane).toContinuousLinearMap
  have hweak' : ∀ (i : Fin 2) (φ : Plane → ℝ), MemLp φ 3 volume →
      Tendsto (fun n ↦ ∫ z, dseq n z (EuclideanSpace.single i 1) * φ z) atTop
        (𝓝 (∫ z, (InnerProductSpace.toDual ℝ Plane (G z))
          (EuclideanSpace.single i 1) * φ z)) := by
    simpa only [InnerProductSpace.toDual_apply_apply] using hweak
  have htest' (n : ℕ) : CanonicalWeakDivergenceTests g p Ω (Aseq n)
      (fun z ↦ Pseq n z (canonicalMetricGradient g p z (dseq n z)) + E n z) := by
    simpa only [Pseq, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply] using htests n
  have h := canonical_weak_divergence_tests_linear_stable g p Ω hK hΩ dseq
    (fun z ↦ InnerProductSpace.toDual ℝ Plane (G z)) hdual B hB hbound hweak'
    Aseq Pseq A P hA hP.1 hALim hP.2 E hE hElim htest'
  simpa only [P, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply] using h


/-- Strong scalar, tensor and coefficient convergence, together with weak
convergence of the scalar differentials, preserve the genuine weighted canonical
divergence tests and all their integrability requirements. -/
theorem canonical_weak_divergence_tests_weighted_stable (g : SmoothMetric M) :
  ∀ (p : M) (Ω : TopologicalSpace.Opens Plane),
    IsCompact (closure (Ω : Set Plane)) →
    closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
  ∀ (W : ℕ → Plane → ℝ) (V : Plane → ℝ),
    (∀ n, ContDiff ℝ ∞ (W n) ∧ HasCompactSupport (W n)) →
    MemLp V 3 volume →
    Tendsto (fun n ↦ eLpNorm (W n - V) 3 volume) atTop (𝓝 0) →
  ∀ G : Plane → Plane, MemLp G (3/2) volume →
  ∀ B : ℝ, 0 ≤ B →
    (∀ n, eLpNorm (fderiv ℝ (W n)) (3/2) volume ≤ ENNReal.ofReal B) →
    (∀ (i : Fin 2) (φ : Plane → ℝ), MemLp φ 3 volume →
      Tendsto (fun n ↦ ∫ z, fderiv ℝ (W n) z (EuclideanSpace.single i 1) * φ z) atTop
        (𝓝 (∫ z, inner ℝ (G z) (EuclideanSpace.single i 1) * φ z))) →
  ∀ (Aseq Cseq : ℕ → Plane → Plane →L[ℝ] Plane) (A C : Plane → Plane →L[ℝ] Plane),
    MemLp A (3/2) (volume.restrict (Ω : Set Plane)) →
    AEStronglyMeasurable C (volume.restrict (Ω : Set Plane)) →
    (∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖C z‖ ≤ R) →
    Tendsto (fun n ↦ eLpNorm (Aseq n - A) (3/2) (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    Tendsto (fun n ↦ eLpNorm (Cseq n - C) 3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
  ∀ E : ℕ → Plane → Plane,
    (∀ n, MemLp (E n) 1 (volume.restrict (Ω : Set Plane))) →
    Tendsto (fun n ↦ eLpNorm (E n) 1 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    (∀ n, CanonicalWeakDivergenceTests g p Ω (Aseq n)
      (fun z ↦ (deriv auxiliaryTensorWeight (W n z) - auxiliaryTensorWeight (W n z)) •
        Cseq n z (canonicalMetricGradient g p z (fderiv ℝ (W n) z)) -
        (deriv auxiliaryTensorWeight (W n z) / 2) •
          canonicalMetricGradient g p z (fderiv ℝ (W n) z) + E n z)) →
  let Z := fun z ↦ canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z))
  let D := fun z ↦ (deriv auxiliaryTensorWeight (V z) - auxiliaryTensorWeight (V z)) •
    C z (Z z) - (deriv auxiliaryTensorWeight (V z) / 2) • Z z
  LocallyIntegrableOn D (Ω : Set Plane) volume ∧
    CanonicalWeakDivergenceTests g p Ω A D := by
  intro p Ω hK hΩ W V hW hV hWV G hG B hB hbound hweak
    Aseq Cseq A C hA hC hCb hALim hCLim E hE hElim htests
  exact canonical_weak_divergence_tests_weighted_stable_of_weak_differentials g
    p Ω hK hΩ W V (fun n ↦ (hW n).1.continuous.aestronglyMeasurable)
    hV hWV (fun n ↦ fderiv ℝ (W n)) G hG B hB hbound hweak
    Aseq Cseq A C hA hC hCb hALim hCLim E hE hElim htests

end CriticalPoint
