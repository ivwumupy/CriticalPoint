module

public import CriticalPoint.Analysis.SurfaceWeakCompactness
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

/-!
# Weak differentiation through supplied smooth derivative limits

A strong L1 limit of smooth compactly supported planar functions has the supplied
almost-everywhere derivative limit as its weak derivative whenever the smooth
derivatives have a uniform L3/2 bound. Fatou preserves that exact bound. On each
compact test support, exponent comparison gives uniform integrability and Vitali
gives L1 convergence of the derivatives. Both terms of smooth integration by
parts therefore converge to the asserted native weak identity, including its
integrability guards. The compact supports need not share a common bound.

This supplies the chart differentiation step for regularized logarithmic energies
when the original energy may vanish at finitely many critical points. No scalar
smoothness or pointwise differentiability is assumed for the limit.
-/

public section
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology
noncomputable section
namespace CriticalPoint

private theorem smooth_approximation_integrable_limit
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : ℕ → α → ℝ) (u : α → ℝ) (hw : ∀ n, Integrable (w n) μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n - u) 1 μ) atTop (𝓝 0)) :
    Integrable u μ := by
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 1 zero_lt_one).exists
  have hsub : MemLp (w n - u) 1 μ := hn.trans (by norm_num : (1 : ℝ≥0∞) < ⊤)
  have heq : u = w n - (w n - u) := by abel
  rw [heq]
  exact (hw n).sub (memLp_one_iff_integrable.mp hsub)

private theorem smooth_approximation_pairing_limit
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : ℕ → α → ℝ) (u a : α → ℝ) (hw : ∀ n, Integrable (w n) μ)
    (ha : AEStronglyMeasurable a μ) {C : ℝ} (hC : ∀ x, ‖a x‖ ≤ C)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n - u) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, w n x * a x ∂μ) atTop (𝓝 (∫ x, u x * a x ∂μ)) := by
  have hmajor : Tendsto (fun n ↦ ENNReal.ofReal C * eLpNorm (w n - u) 1 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hlim
      (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_integral_of_L1' (fun x ↦ u x * a x)
    (Eventually.of_forall fun n ↦ (hw n).mul_bdd ha (Eventually.of_forall hC))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
  intro n
  have hu := smooth_approximation_integrable_limit w u hw hlim
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (((hw n).aestronglyMeasurable.sub hu.aestronglyMeasurable).mul ha)
    (g := w n - u) (c := C) (p := 1)
    (Eventually.of_forall fun x ↦ by
      change ‖(w n x - u x) * a x‖ ≤ C * ‖w n x - u x‖
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  change eLpNorm ((fun x ↦ w n x * a x) - (fun x ↦ u x * a x)) 1 μ ≤ _
  convert h using 1
  congr 1
  funext x
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

private theorem tendsto_L1_of_ae_tendsto_threeHalves_bound
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ]
    (F : ℕ → α → E) (D : α → E)
    (hF : ∀ n, AEStronglyMeasurable (F n) μ) (hD : AEStronglyMeasurable D μ)
    {C : ℝ≥0∞} (hC : C < (∞ : ℝ≥0∞))
    (hbound : ∀ n, eLpNorm (F n) (3 / 2) μ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (D x))) :
    Tendsto (fun n ↦ eLpNorm (F n - D) 1 μ) atTop (𝓝 0) := by
  have hD32 : MemLp D (3 / 2) μ :=
    (Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound) hF hD hlim).trans_lt hC
  have hD1 : MemLp D 1 μ := hD32.mono_exponent (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num)
  apply tendsto_Lp_finite_of_tendsto_ae le_rfl (by simp) hF hD1 ?_ hlim
  have hmajor : Tendsto (fun ε : ℝ≥0∞ ↦ C * ε ^ (1 / 3 : ℝ)) (𝓝 0) (𝓝 0) := by
    have hp : Tendsto (fun ε : ℝ≥0∞ ↦ ε ^ (1 / 3 : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa using (ENNReal.continuous_rpow_const (y := (1 / 3 : ℝ))).tendsto 0
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hp (Or.inr hC.ne)
  unfold UnifIntegrable
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
  intro ε
  simp only [iSup_le_iff]
  intro n s hs
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s)
    (show (1 : ℝ≥0∞) ≤ 3 / 2 by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num) (hF n).restrict
  norm_num only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_ofNat] at hcmp
  convert hcmp.trans (mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans (hbound n))
    (ENNReal.rpow_le_rpow hs (by norm_num : (0 : ℝ) ≤ 1 / 3))) using 1

private theorem smooth_approximation_weak_derivative {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    (∫ y : Plane, f y * fderiv ℝ (ψ : Plane → ℝ) y v) =
      -(∫ y : Plane, fderiv ℝ f y v * ψ y) := by
  have hd : Continuous (fun x ↦ fderiv ℝ f x v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ : ContDiff ℝ ∞ (ψ : Plane → ℝ) := ψ.contDiff
  have hdψ : Continuous (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    ((hd.mul hψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left)
    ((hf.continuous.mul hdψ).integrable_of_hasCompactSupport hc.mul_right)
    ((hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ ↦ hf.differentiable (by simp) x)
    (fun x _ ↦ hψ.differentiable (by simp) x)

/-- A supplied almost-everywhere derivative limit is the actual weak derivative
of the strong L1 scalar limit. The uniform L3/2 derivative bound is preserved. -/
theorem weak_derivative_of_ae_limit_smooth_derivatives
    (f : ℕ → Plane → ℝ) (u : Plane → ℝ) (D : Plane → Plane →L[ℝ] ℝ)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n))
    (hD : AEStronglyMeasurable D volume)
    {C : ℝ≥0∞} (hC : C < (∞ : ℝ≥0∞))
    (hbound : ∀ n, eLpNorm (fderiv ℝ (f n)) (3 / 2) volume ≤ C)
    (hlim : Tendsto (fun n ↦ eLpNorm (f n - u) 1 volume) atTop (𝓝 0))
    (hDlim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ fderiv ℝ (f n) x) atTop (𝓝 (D x))) :
    MemLp D (3 / 2) volume ∧ eLpNorm D (3 / 2) volume ≤ C ∧
      ∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
        Integrable (fun x ↦ u x * fderiv ℝ (ψ : Plane → ℝ) x a) volume ∧
        Integrable (fun x ↦ D x a * ψ x) volume ∧
        (∫ x, u x * fderiv ℝ (ψ : Plane → ℝ) x a) = -(∫ x, D x a * ψ x) := by
  have hfm (n : ℕ) : AEStronglyMeasurable (fderiv ℝ (f n)) volume :=
    ((hf n).continuous_fderiv (by simp)).aestronglyMeasurable
  have hDb := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound) hfm hD hDlim
  have hD32 : MemLp D (3 / 2) volume := hDb.trans_lt hC
  have hfi (n : ℕ) : Integrable (f n) volume :=
    (hf n).continuous.integrable_of_hasCompactSupport (hc n)
  have hui := smooth_approximation_integrable_limit f u hfi hlim
  refine ⟨hD32, hDb, ?_⟩
  intro a ψ
  have hdψ : Continuous (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x a) :=
    (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B, hB⟩ := (ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) a).exists_bound_of_continuous hdψ
  have hleft := smooth_approximation_pairing_limit f u _ hfi hdψ.aestronglyMeasurable hB hlim
  have hlefti := hui.mul_bdd hdψ.aestronglyMeasurable (Eventually.of_forall hB)
  let K := tsupport (ψ : Plane → ℝ)
  let μ := volume.restrict K
  have hK : IsCompact K := ψ.hasCompactSupport
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    using hK.measure_lt_top⟩
  have hDn : ∀ n, AEStronglyMeasurable (fderiv ℝ (f n)) μ := fun n ↦ (hfm n).restrict
  have hDr : AEStronglyMeasurable D μ := hD.restrict
  have hDr32 : MemLp D (3 / 2) μ := hD32.mono_measure Measure.restrict_le_self
  have hboundr (n : ℕ) : eLpNorm (fderiv ℝ (f n)) (3 / 2) μ ≤ C :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hbound n)
  have hlimr := tendsto_L1_of_ae_tendsto_threeHalves_bound _ D hDn hDr hC hboundr
    (ae_restrict_of_ae hDlim)
  have hDa : Integrable (fun x ↦ D x a) μ := by
    exact memLp_one_iff_integrable.mp ((hDr32.continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ ℝ a)).mono_exponent
        (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num))
  have hDai : Integrable (fun x ↦ D x a * ψ x) volume := by
    have hi : Integrable (fun x ↦ D x a * ψ x) μ := hDa.mul_of_top_left ψ.memLp_top
    exact (integrableOn_iff_integrable_of_support_subset
      ((subset_tsupport _).trans tsupport_mul_subset_right)).mp hi
  have heval : Tendsto (fun n ↦ eLpNorm ((fun x ↦ fderiv ℝ (f n) x a) -
      (fun x ↦ D x a)) 1 μ) atTop (𝓝 0) := by
    have hmajor : Tendsto (fun n ↦ ENNReal.ofReal ‖a‖ *
        eLpNorm (fderiv ℝ (f n) - D) 1 μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlimr (Or.inr ENNReal.ofReal_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
    intro n
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (((ContinuousLinearMap.apply ℝ ℝ a).continuous.comp_aestronglyMeasurable (hDn n)).sub
        ((ContinuousLinearMap.apply ℝ ℝ a).continuous.comp_aestronglyMeasurable hDr))
    filter_upwards with x
    simpa only [Pi.sub_apply, sub_apply, ContinuousLinearMap.apply_apply, mul_comm] using
      (fderiv ℝ (f n) x - D x).le_opNorm a
  have hfa (n : ℕ) : Integrable (fun x ↦ fderiv ℝ (f n) x a) μ :=
    ((((hf n).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hc n).fderiv_apply ℝ a)).restrict
  obtain ⟨P, hP⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hright := smooth_approximation_pairing_limit _ _ (ψ : Plane → ℝ) hfa
    ψ.continuous.aestronglyMeasurable hP heval
  have hright' : Tendsto (fun n ↦ -(∫ x, fderiv ℝ (f n) x a * ψ x)) atTop
      (𝓝 (-(∫ x, D x a * ψ x))) := by
    have hzero (H : Plane → Plane →L[ℝ] ℝ) :
        (∫ x, H x a * ψ x ∂μ) = ∫ x, H x a * ψ x := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])
    simpa only [hzero] using hright.neg
  exact ⟨hlefti, hDai, tendsto_nhds_unique hleft
    (hright'.congr' (Eventually.of_forall fun n ↦
      (smooth_approximation_weak_derivative (hf n) (hc n) a ψ).symm))⟩

end CriticalPoint
