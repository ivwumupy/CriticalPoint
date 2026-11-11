module

public import CriticalPoint.Geometry.MetricChartVolumeBochner
public import CriticalPoint.Geometry.RiemannianVolume
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded weak-star products in genuine surface charts

On a compact Hausdorff smooth Borel surface with its original smooth metric,
measurable uniformly bounded scalars converge weak-star against every L1 test
for the actual Riemannian volume. On a relatively compact open patch in a true
chart, uniformly bounded measurable operator fields converge strongly in L3
for coordinate volume. Their products converge against every coordinate L1
scalar test and every continuous linear functional on the operator space.
The operator norm is the usual continuous-linear-map norm.

For the fixed operator field, choose a measurable representative of the L1
test, extend it by zero, and lift it to the surface divided by the actual metric
density. Positivity of the density and nonnegative chart integration prove
surface L1 before Bochner chart integration transports the weak-star pairing.
The moving-operator error tends to zero in weighted L1: convergence in L3
implies convergence in measure, every subsequence has a further subsequence
converging almost everywhere, and the uniform bound supplies an integrable
multiple of the arbitrary L1 test for dominated convergence. The scalar bound
and the functional's operator norm then control the integral error.

The proof retains the specified relatively compact patch contract; density
cancellation actually needs only inclusion in the true chart target. There is
no smoothness or boundedness requirement on the coordinate test and no
assumption of almost-everywhere convergence of the original operator sequence.

Source: Gu--Yau, `critical-points.pdf`, Theorem 2.5, pp. 5--6, and the weak-star
product passage in Proposition 4.5, p. 15. This is the chart transport used by
the original complementary-projection assembly; divergence balances are separate.
-/

@[expose] public section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance chartWeakStarProductEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance chartWeakStarProductEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private theorem weakStar_chart_test (g : SmoothMetric M) (p : M)
    (Ω : Set Plane) (hΩm : MeasurableSet Ω) (hΩ : Ω ⊆ (extChartAt model p).target)
    (f : ℕ → M → ℝ) (c A : ℝ)
    (hf : ∀ n, Measurable (f n)) (hfb : ∀ n x, |f n x| ≤ A)
    (hw : ∀ ψ : M → ℝ, Integrable ψ (riemannianVolume g) →
      Tendsto (fun n ↦ ∫ x, ψ x * f n x ∂riemannianVolume g) atTop
        (𝓝 (c * ∫ x, ψ x ∂riemannianVolume g)))
    (q : Plane → ℝ) (hq : Integrable q (volume.restrict Ω)) :
    Tendsto (fun n ↦ ∫ z in Ω, q z * f n ((extChartAt model p).symm z)) atTop
      (𝓝 (c * ∫ z in Ω, q z)) := by
  classical
  let e := extChartAt model p
  let Q := Ω.indicator (hq.aestronglyMeasurable.mk q)
  have hQm : Measurable Q := hq.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator hΩm
  have hQi : Integrable Q volume :=
    IntegrableOn.integrable_indicator (hq.congr hq.aestronglyMeasurable.ae_eq_mk) hΩm
  let W : M → ℝ := e.source.indicator (fun x ↦ Q (e x) / metricDensity g p (e x))
  have hS : MeasurableSet e.source := (isOpen_extChartAt_source (I := model) p).measurableSet
  have hT : MeasurableSet e.target := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hWm : Measurable W := by
    apply measurable_of_restrict_of_restrict_compl hS
    · have he : Continuous (fun x : e.source ↦ e x) :=
        (continuousOn_extChartAt (I := model) p).domRestrict
      have hρ : Continuous (fun x : e.source ↦ metricDensity g p (e x)) :=
        (metricDensity_pos_and_contDiffOn g p).2.continuousOn.comp_continuous he
          (fun x ↦ e.map_source x.property)
      change Measurable (fun x : e.source ↦ W x)
      have heq : (fun x : e.source ↦ W x) =
          (fun x : e.source ↦ Q (e x) / metricDensity g p (e x)) := by
        funext x
        exact indicator_of_mem x.property _
      rw [heq]
      exact (hQm.comp he.measurable).div hρ.measurable
    · change Measurable (fun x : (e.sourceᶜ : Set M) ↦ W x)
      have hz : (fun x : (e.sourceᶜ : Set M) ↦ W x) = fun _ ↦ (0 : ℝ) := by
        funext x
        exact indicator_of_notMem x.property _
      rw [hz]
      exact measurable_const
  have hcancel (z : Plane) (hz : z ∈ e.target) :
      metricDensity g p z * W (e.symm z) = Q z := by
    dsimp only [W]
    rw [indicator_of_mem (e.map_target hz), e.right_inv hz]
    exact mul_div_cancel₀ _ ((metricDensity_pos_and_contDiffOn g p).1 z hz).ne'
  have hWchart : Integrable W (metricChartVolume g p) := by
    refine ⟨hWm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, lintegral_metricChartVolume g p _ hWm.norm.ennreal_ofReal]
    have heq : (∫⁻ z in e.target, ENNReal.ofReal ‖W (e.symm z)‖ *
        ENNReal.ofReal (metricDensity g p z)) = ∫⁻ z in e.target, ENNReal.ofReal ‖Q z‖ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hT] with z hz
      rw [mul_comm, ← ENNReal.ofReal_mul ((metricDensity_pos_and_contDiffOn g p).1 z hz).le]
      congr 1
      rw [← Real.norm_of_nonneg ((metricDensity_pos_and_contDiffOn g p).1 z hz).le,
        ← norm_mul, hcancel z hz]
    rw [heq]
    exact (hasFiniteIntegral_iff_norm Q).mp hQi.restrict.hasFiniteIntegral
  have hvol : (riemannianVolume g).restrict e.source = metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hWi : Integrable W (riemannianVolume g) := by
    have h := hWchart
    rw [← hvol] at h
    have hh := IntegrableOn.integrable_indicator h hS
    simpa only [W, indicator_indicator, inter_self] using hh
  have hbase : (∫ x, W x ∂riemannianVolume g) = ∫ z in Ω, q z := by
    calc
      _ = ∫ x, W x ∂metricChartVolume g p := by
        rw [← hvol, ← integral_indicator hS]
        simp only [W, indicator_indicator, inter_self]
      _ = ∫ z in e.target, Q z := (integral_metricChartVolume g p W hWm hWchart).2.trans
        (setIntegral_congr_fun hT hcancel)
      _ = ∫ z in Ω, hq.aestronglyMeasurable.mk q z := by
        change (∫ z in e.target, Ω.indicator (hq.aestronglyMeasurable.mk q) z) = _
        rw [integral_indicator hΩm, Measure.restrict_restrict_of_subset hΩ]
      _ = ∫ z in Ω, q z := integral_congr_ae hq.aestronglyMeasurable.ae_eq_mk.symm
  have hprod (n : ℕ) : (∫ x, W x * f n x ∂riemannianVolume g) =
      ∫ z in Ω, q z * f n (e.symm z) := by
    have hi : Integrable (fun x ↦ W x * f n x) (riemannianVolume g) :=
      hWi.mul_bdd (hf n).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using hfb n x)
    have hichart : Integrable (fun x ↦ W x * f n x) (metricChartVolume g p) := by
      rw [← hvol]
      exact hi.restrict
    calc
      _ = ∫ x, W x * f n x ∂metricChartVolume g p := by
        rw [← hvol, ← integral_indicator hS]
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ e.source
          · simp only [indicator_of_mem hx]
          · simp only [indicator_of_notMem hx, W, zero_mul]
      _ = ∫ z in e.target, Q z * f n (e.symm z) := by
        refine (integral_metricChartVolume g p (fun x ↦ W x * f n x)
          (hWm.mul (hf n)) hichart).2.trans ?_
        apply setIntegral_congr_fun hT
        intro z hz
        change metricDensity g p z * (W (e.symm z) * f n (e.symm z)) = _
        rw [← mul_assoc, hcancel z hz]
      _ = ∫ z in Ω, hq.aestronglyMeasurable.mk q z * f n (e.symm z) := by
        have heq : (fun z ↦ Q z * f n (e.symm z)) =
            Ω.indicator (fun z ↦ hq.aestronglyMeasurable.mk q z * f n (e.symm z)) := by
          funext z
          by_cases hz : z ∈ Ω
          · simp only [Q, indicator_of_mem hz]
          · simp only [Q, indicator_of_notMem hz, zero_mul]
        rw [heq, integral_indicator hΩm, Measure.restrict_restrict_of_subset hΩ]
      _ = ∫ z in Ω, q z * f n (e.symm z) := by
        apply integral_congr_ae
        filter_upwards [hq.aestronglyMeasurable.ae_eq_mk] with z hz
        rw [hz]
  simpa only [hbase, hprod] using hw W hWi

private theorem tendsto_weighted_operator_error (μ : Measure Plane)
    (Pseq : ℕ → Plane → Plane →L[ℝ] Plane) (P : Plane → Plane →L[ℝ] Plane) (B : ℝ)
    (hseq : ∀ n, AEStronglyMeasurable (Pseq n) μ) (hP : AEStronglyMeasurable P μ)
    (hseqb : ∀ n, ∀ᵐ z ∂μ, ‖Pseq n z‖ ≤ B) (hPb : ∀ᵐ z ∂μ, ‖P z‖ ≤ B)
    (hL3 : Tendsto (fun n ↦ eLpNorm (Pseq n - P) 3 μ) atTop (𝓝 0))
    (φ : Plane → ℝ) (hφ : Integrable φ μ) :
    Tendsto (fun n ↦ ∫ z, ‖Pseq n z - P z‖ * ‖φ z‖ ∂μ) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hm : TendstoInMeasure μ Pseq atTop P :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hL3
  obtain ⟨ms, _, hms⟩ := (hm.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hconv := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun n z ↦ ‖Pseq (ns (ms n)) z - P z‖ * ‖φ z‖)
    (f := fun _ ↦ (0 : ℝ)) (fun z ↦ (B + B) * ‖φ z‖)
    (fun n ↦ ((hseq _).sub hP).norm.mul hφ.aestronglyMeasurable.norm)
    (hφ.norm.const_mul (B + B))
    (fun n ↦ ?_) ?_
  · simpa only [integral_zero] using hconv
  · filter_upwards [hseqb (ns (ms n)), hPb] with z hz hPz
    rw [norm_mul, norm_norm, norm_norm]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hz hPz))
      (norm_nonneg _)
  · filter_upwards [hms] with z hz
    simpa only [Function.comp_apply, sub_self, norm_zero, zero_mul] using
      (hz.sub_const (P z)).norm.mul_const ‖φ z‖

/-- A bounded surface weak-star scalar limit pairs with bounded operator fields
converging in coordinate L3, against every coordinate L1 test. -/
theorem tendsto_integral_chart_bounded_product_of_weakStar_of_measurable
    (g : SmoothMetric M) (p : M) (Ω : TopologicalSpace.Opens Plane)
    (_hcompact : IsCompact (closure (Ω : Set Plane)))
    (hclosure : closure (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (f : ℕ → M → ℝ) (c A : ℝ) (_hA : 0 ≤ A)
    (hf : ∀ n, Measurable (f n)) (hfb : ∀ n x, |f n x| ≤ A)
    (hw : ∀ ψ : M → ℝ, Integrable ψ (riemannianVolume g) →
      Tendsto (fun n ↦ ∫ x, ψ x * f n x ∂riemannianVolume g) atTop
        (𝓝 (c * ∫ x, ψ x ∂riemannianVolume g)))
    (Pseq : ℕ → Plane → Plane →L[ℝ] Plane) (P : Plane → Plane →L[ℝ] Plane)
    (B : ℝ) (_hB : 0 ≤ B)
    (hseq : ∀ n, AEStronglyMeasurable (Pseq n) (volume.restrict (Ω : Set Plane)))
    (hP : AEStronglyMeasurable P (volume.restrict (Ω : Set Plane)))
    (hseqb : ∀ n, ∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖Pseq n z‖ ≤ B)
    (hPb : ∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖P z‖ ≤ B)
    (hL3 : Tendsto (fun n ↦ eLpNorm (Pseq n - P) 3 (volume.restrict (Ω : Set Plane)))
      atTop (𝓝 0))
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (φ : Plane → ℝ)
    (hφ : Integrable φ (volume.restrict (Ω : Set Plane))) :
    Tendsto (fun n ↦ ∫ z in (Ω : Set Plane),
      ell (f n ((extChartAt model p).symm z) • Pseq n z) * φ z) atTop
      (𝓝 (c * ∫ z in (Ω : Set Plane), ell (P z) * φ z)) := by
  let μ := volume.restrict (Ω : Set Plane)
  let e := extChartAt model p
  let F := fun n z ↦ f n (e.symm z)
  have hΩ : (Ω : Set Plane) ⊆ e.target := fun _ hz ↦ hclosure (subset_closure hz)
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_restrict_of_measurable_subtype Ω.isOpen.measurableSet
    exact (hf n).comp
      ((continuousOn_extChartAt_symm (I := model) p).mono hΩ).domRestrict.measurable
  have hFb (n : ℕ) : ∀ᵐ z ∂μ, ‖F n z‖ ≤ A :=
    Eventually.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hfb n (e.symm z)
  have htest (R : Plane → Plane →L[ℝ] Plane) (hRm : AEStronglyMeasurable R μ)
      (hRb : ∀ᵐ z ∂μ, ‖R z‖ ≤ B) : Integrable (fun z ↦ ell (R z) * φ z) μ := by
    apply hφ.bdd_mul (ell.continuous.comp_aestronglyMeasurable hRm)
    filter_upwards [hRb] with z hz
    exact (ell.le_opNorm (R z)).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  have hfixed := weakStar_chart_test g p Ω Ω.isOpen.measurableSet hΩ f c A hf hfb hw
    (fun z ↦ ell (P z) * φ z) (htest P hP hPb)
  have hweighted := tendsto_weighted_operator_error μ Pseq P B hseq hP hseqb hPb hL3 φ hφ
  have hdiffi (n : ℕ) : Integrable (fun z ↦ ‖Pseq n z - P z‖ * ‖φ z‖) μ := by
    apply hφ.norm.bdd_mul ((hseq n).sub hP).norm
    filter_upwards [hseqb n, hPb] with z hz hPz
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add hz hPz)
  have herrorBound (n : ℕ) :
      ‖∫ z, (ell (Pseq n z - P z) * φ z) * F n z ∂μ‖ ≤
        (A * ‖ell‖) * (∫ z, ‖Pseq n z - P z‖ * ‖φ z‖ ∂μ) := by
    calc
      _ ≤ ∫ z, (A * ‖ell‖) * (‖Pseq n z - P z‖ * ‖φ z‖) ∂μ := by
        apply norm_integral_le_of_norm_le ((hdiffi n).const_mul (A * ‖ell‖))
        filter_upwards [hFb n] with z hz
        rw [norm_mul, norm_mul]
        calc
          _ ≤ (‖ell‖ * ‖Pseq n z - P z‖) * ‖φ z‖ * A :=
            mul_le_mul (mul_le_mul_of_nonneg_right (ell.le_opNorm _) (norm_nonneg _))
              hz (norm_nonneg _) (by positivity)
          _ = _ := by ring
      _ = _ := integral_const_mul _ _
  have herror : Tendsto (fun n ↦ ∫ z, (ell (Pseq n z - P z) * φ z) * F n z ∂μ)
      atTop (𝓝 0) :=
    squeeze_zero_norm herrorBound (by simpa only [mul_zero] using hweighted.const_mul (A * ‖ell‖))
  have hsum := herror.add hfixed
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [] with n
  have hi := (htest (Pseq n) (hseq n) (hseqb n)).mul_bdd (hFm n) (hFb n)
  have hpi := (htest P hP hPb).mul_bdd (hFm n) (hFb n)
  have heq : (fun z ↦ (ell (Pseq n z - P z) * φ z) * F n z) =
      (fun z ↦ (ell (Pseq n z) * φ z) * F n z - (ell (P z) * φ z) * F n z) := by
    funext z
    rw [map_sub, sub_mul, sub_mul]
  change (∫ z, (ell (Pseq n z - P z) * φ z) * F n z ∂μ) +
      (∫ z, (ell (P z) * φ z) * F n z ∂μ) = _
  rw [heq, integral_sub hi hpi, sub_add_cancel]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    change (ell (Pseq n z) * φ z) * F n z = ell (F n z • Pseq n z) * φ z
    rw [map_smul, smul_eq_mul]
    ring

/-- Compatibility form for continuous scalar sequences. -/
theorem tendsto_integral_chart_bounded_product_of_weakStar
    (g : SmoothMetric M) (p : M) (Ω : TopologicalSpace.Opens Plane)
    (_hcompact : IsCompact (closure (Ω : Set Plane)))
    (hclosure : closure (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (f : ℕ → M → ℝ) (c A : ℝ) (_hA : 0 ≤ A)
    (hf : ∀ n, Continuous (f n)) (hfb : ∀ n x, |f n x| ≤ A)
    (hw : ∀ ψ : M → ℝ, Integrable ψ (riemannianVolume g) →
      Tendsto (fun n ↦ ∫ x, ψ x * f n x ∂riemannianVolume g) atTop
        (𝓝 (c * ∫ x, ψ x ∂riemannianVolume g)))
    (Pseq : ℕ → Plane → Plane →L[ℝ] Plane) (P : Plane → Plane →L[ℝ] Plane)
    (B : ℝ) (_hB : 0 ≤ B)
    (hseq : ∀ n, AEStronglyMeasurable (Pseq n) (volume.restrict (Ω : Set Plane)))
    (hP : AEStronglyMeasurable P (volume.restrict (Ω : Set Plane)))
    (hseqb : ∀ n, ∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖Pseq n z‖ ≤ B)
    (hPb : ∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖P z‖ ≤ B)
    (hL3 : Tendsto (fun n ↦ eLpNorm (Pseq n - P) 3 (volume.restrict (Ω : Set Plane)))
      atTop (𝓝 0))
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (φ : Plane → ℝ)
    (hφ : Integrable φ (volume.restrict (Ω : Set Plane))) :
    Tendsto (fun n ↦ ∫ z in (Ω : Set Plane),
      ell (f n ((extChartAt model p).symm z) • Pseq n z) * φ z) atTop
      (𝓝 (c * ∫ z in (Ω : Set Plane), ell (P z) * φ z)) := by
  exact tendsto_integral_chart_bounded_product_of_weakStar_of_measurable
    g p Ω _hcompact hclosure f c A _hA (fun n ↦ (hf n).measurable) hfb hw
    Pseq P B _hB hseq hP hseqb hPb hL3 ell φ hφ

end CriticalPoint
