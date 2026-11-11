module

public import CriticalPoint.Analysis.CanonicalWeakDivergence
import CriticalPoint.Analysis.WeakLpProduct
public import CriticalPoint.Geometry.KillingFromCoordinateProjection
import Mathlib.Tactic

/-!
# Linear stability of genuine canonical divergence tests

On a relatively compact patch in an actual canonical chart, strong local L3/2
convergence of endomorphisms and strong local L3 convergence of their source
coefficients preserve the canonical weak divergence equation. The covector
fields converge weakly in whole-plane L3/2 against every scalar L3 coordinate
test and have uniformly bounded L3/2 norms. The limiting source coefficient is
in local L-infinity, and the additional source errors vanish in local L1.

The inverse metric raises the original covectors; the test equation retains
the actual metric, Riemannian volume density and Levi-Civita connection.
Compact chart containment bounds these continuous coefficients. Each test
integrand is a bounded linear contraction. Expanding the raised source in the
two coordinate directions gives strong-L3 / weak-L3/2 scalar pairings, with
local tests extended by zero to the whole plane. The two tensor terms converge
strongly, and the L1 errors disappear. Finite error norms supply eventual Lp
membership of the finite-stage tensors and source coefficients; no extra
measurability premise is imposed. The limiting source is locally L3/2, and all
three integrability guards in `CanonicalWeakDivergenceTests` are proved.

Source: Gu--Yau, `critical-points.pdf`, Proposition 4.4, p.14, the distributional
limit passage in the identity for `div A_j`. This is the linear analytic step;
the weighted consumer supplies its nonlinear coefficient convergence separately.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

public section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
noncomputable section
namespace CriticalPoint

local instance linearTestEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance linearTestEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance linearTestCovNormed : NormedAddCommGroup (Plane →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance linearTestCovSpace : NormedSpace ℝ (Plane →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance linearTestRaiseNormed : NormedAddCommGroup ((Plane →L[ℝ] ℝ) →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance linearTestRaiseSpace : NormedSpace ℝ ((Plane →L[ℝ] ℝ) →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance linearTestEndDualNormed : NormedAddCommGroup ((Plane →L[ℝ] Plane) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance linearTestEndDualSpace : NormedSpace ℝ ((Plane →L[ℝ] Plane) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance linearTestConnectionNormed : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance linearTestConnectionSpace : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance linearTestThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance linearTestThreeHalves : Fact (1 ≤ (3 / 2 : ℝ≥0∞)) := ⟨by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num⟩
local instance linearTestConjugate : ENNReal.HolderConjugate (3 : ℝ≥0∞) (3/2) := by
  rw [ENNReal.holderConjugate_iff,
    ENNReal.inv_div (by norm_num) (by norm_num), ← one_div, ← ENNReal.add_div]
  norm_num [ENNReal.div_self]

private theorem eventual_memLp_of_strong
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {q : ℝ≥0∞} {Xseq : ℕ → α → F} {X : α → F}
    (hX : MemLp X q μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (Xseq n - X) q μ) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, MemLp (Xseq n) q μ := by
  filter_upwards [(tendsto_order.1 hlim).2 1 zero_lt_one] with n hn
  have hd : MemLp (Xseq n - X) q μ := hn.trans ENNReal.one_lt_top
  simpa only [sub_add_cancel] using hd.add hX

private theorem bounded_apply_memLp
    {α F G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure α} {q : ℝ≥0∞} {L : α → F →L[ℝ] G} {X : α → F}
    (hL : MemLp L ⊤ μ) (hX : MemLp X q μ) :
    MemLp (fun z ↦ L z (X z)) q μ :=
  (ContinuousLinearMap.apply ℝ G).flip.memLp_of_bilin q hL hX

private theorem bounded_apply_strong
    {α F G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure α} {q : ℝ≥0∞} {L : α → F →L[ℝ] G}
    {Xseq : ℕ → α → F} {X : α → F}
    (hL : MemLp L ⊤ μ) (hX : MemLp X q μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (Xseq n - X) q μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm
      ((fun z ↦ L z (Xseq n z)) - (fun z ↦ L z (X z))) q μ) atTop (𝓝 0) := by
  let T := (ContinuousLinearMap.apply ℝ G : F →L[ℝ] (F →L[ℝ] G) →L[ℝ] G).flip
  have hc : ‖T‖ₑ * eLpNorm L ⊤ μ ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) hL.ne
  have hmajor := ENNReal.Tendsto.const_mul (a := ‖T‖ₑ * eLpNorm L ⊤ μ) hlim (Or.inr hc)
  rw [mul_zero] at hmajor
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
    (Eventually.of_forall fun _ ↦ bot_le)
  filter_upwards [eventual_memLp_of_strong hX hlim] with n hn
  have heq : (fun z ↦ L z (Xseq n z)) - (fun z ↦ L z (X z)) =
      fun z ↦ L z ((Xseq n - X) z) := by ext z; simp
  rw [heq]
  exact eLpNorm_le_enorm_mul_eLpNorm_mul_eLpNorm T hL.aestronglyMeasurable
    (hn.sub hX).aestronglyMeasurable

private theorem strong_integral
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} [IsFiniteMeasure μ] {q : ℝ≥0∞} (hq : 1 ≤ q)
    {Xseq : ℕ → α → F} {X : α → F} (hX : MemLp X q μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (Xseq n - X) q μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, Xseq n z ∂μ) atTop (𝓝 (∫ z, X z ∂μ)) := by
  have hseq := eventual_memLp_of_strong hX hlim
  apply tendsto_integral_of_L1' X (hseq.mono fun _ hn ↦ hn.integrable hq)
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal := by
    by_cases hqt : q = ⊤
    · simp [hqt]
    have hr : 1 ≤ q.toReal := by exact_mod_cast (ENNReal.toReal_mono hqt hq)
    simp only [ENNReal.toReal_one, div_one, one_div]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hr)
  have hc : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hexp (measure_lt_top μ univ).ne).ne
  have ht := ENNReal.Tendsto.mul_const hlim (Or.inr hc)
  rw [zero_mul] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ bot_le)
  filter_upwards [hseq] with n hn
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq (hn.sub hX).aestronglyMeasurable

private theorem strong_weak_pairing
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {vseq wseq : ℕ → α → ℝ} {v w : α → ℝ}
    (hv : MemLp v 3 μ) (hw : MemLp w (3/2) μ)
    (hws : ∀ n, MemLp (wseq n) (3/2) μ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n, eLpNorm (wseq n) (3/2) μ ≤ ENNReal.ofReal B)
    (hweak : ∀ φ : α → ℝ, MemLp φ 3 μ →
      Tendsto (fun n ↦ ∫ z, wseq n z * φ z ∂μ) atTop (𝓝 (∫ z, w z * φ z ∂μ)))
    (hstrong : Tendsto (fun n ↦ eLpNorm (vseq n - v) 3 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, vseq n z * wseq n z ∂μ) atTop
      (𝓝 (∫ z, v z * w z ∂μ)) := by
  classical
  let vs : ℕ → α → ℝ := fun n ↦ if MemLp (vseq n) 3 μ then vseq n else v
  have hvs (n : ℕ) : MemLp (vs n) 3 μ := by
    dsimp [vs]; split_ifs with hn
    · exact hn
    · exact hv
  have heq : ∀ᶠ n in atTop, vs n = vseq n := by
    filter_upwards [eventual_memLp_of_strong hv hstrong] with n hn
    simp [vs, hn]
  have ht : Tendsto (fun n ↦ (hvs n).toLp (vs n)) atTop (𝓝 (hv.toLp v)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' vs hvs v hv).mpr
    exact hstrong.congr' (heq.mono fun _ hn ↦ by dsimp only; rw [hn])
  have hwk (φ : Lp ℝ 3 μ) :
      Tendsto (fun n ↦ ∫ z, φ z * (hws n).toLp (wseq n) z ∂μ) atTop
        (𝓝 (∫ z, φ z * hw.toLp w z ∂μ)) := by
    have hi (n : ℕ) : (∫ z, φ z * (hws n).toLp (wseq n) z ∂μ) =
        ∫ z, wseq n z * φ z ∂μ := integral_congr_ae <|
      (hws n).coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz, mul_comm]
    have hi' : (∫ z, φ z * hw.toLp w z ∂μ) = ∫ z, w z * φ z ∂μ :=
      integral_congr_ae <| hw.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz, mul_comm]
    simpa only [hi, hi'] using hweak φ (Lp.memLp φ)
  have hnorm (n : ℕ) : ‖(hws n).toLp (wseq n)‖ ≤ B := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_le_toReal (hws n).ne ENNReal.ofReal_ne_top).mpr (hb n) |>.trans_eq
      (ENNReal.toReal_ofReal hB)
  have h := tendsto_integral_mul_of_strongLp_weakLp ht hwk hnorm
  have hi (n : ℕ) :
      (∫ z, (hvs n).toLp (vs n) z * (hws n).toLp (wseq n) z ∂μ) =
        ∫ z, vs n z * wseq n z ∂μ := by
    apply integral_congr_ae
    filter_upwards [(hvs n).coeFn_toLp, (hws n).coeFn_toLp] with z hz hz'
    rw [hz, hz']
  have hi' : (∫ z, hv.toLp v z * hw.toLp w z ∂μ) = ∫ z, v z * w z ∂μ := by
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with z hz hz'
    rw [hz, hz']
  simp only [hi, hi'] at h
  exact h.congr' (heq.mono fun _ hn ↦ by dsimp only; rw [hn])

private theorem local_weak_pairing
    {Ω : Set Plane} (hΩ : MeasurableSet Ω)
    {wseq : ℕ → Plane → ℝ} {w : Plane → ℝ}
    (hweak : ∀ φ : Plane → ℝ, MemLp φ 3 volume →
      Tendsto (fun n ↦ ∫ z, wseq n z * φ z) atTop (𝓝 (∫ z, w z * φ z)))
    (φ : Plane → ℝ) (hφ : MemLp φ 3 (volume.restrict Ω)) :
    Tendsto (fun n ↦ ∫ z in Ω, wseq n z * φ z) atTop (𝓝 (∫ z in Ω, w z * φ z)) := by
  have h := hweak (Ω.indicator φ) ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hφ)
  have heq (f : Plane → ℝ) : (∫ z, f z * Ω.indicator φ z) = ∫ z in Ω, f z * φ z := by
    rw [← integral_indicator hΩ]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by by_cases hz : z ∈ Ω <;> simp [hz]
  simpa only [heq] using h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem linearTest_coefficients_continuous (g : SmoothMetric M) (p : M) :
    (∀ i j, ContinuousOn (fun z ↦ coordinateMetricInverse g p z i j)
      (extChartAt model p).target) ∧
    ContinuousOn (endomorphismConnectionCoordinate g p) (extChartAt model p).target := by
  let S := (extChartAt model p).target
  have hmetric (i j : Fin 2) : ContDiffOn ℝ ∞ (metricComponent g p i j) S :=
    metricComponent_contDiffOn g p i j
  have hD : ContinuousOn (fun z ↦ Matrix.det (fun i j : Fin 2 ↦ metricComponent g p i j z)) S := by
    have heq : (fun z ↦ Matrix.det (fun i j : Fin 2 ↦ metricComponent g p i j z)) =
        fun z ↦ metricComponent g p 0 0 z * metricComponent g p 1 1 z -
          metricComponent g p 0 1 z * metricComponent g p 1 0 z := by
      funext z
      exact Matrix.det_fin_two _
    rw [heq]
    exact ((hmetric 0 0).continuousOn.mul (hmetric 1 1).continuousOn).sub
      ((hmetric 0 1).continuousOn.mul (hmetric 1 0).continuousOn)
  have hDi := hD.inv₀ (fun z hz ↦ (metricComponent_posDef g p hz).det_pos.ne')
  have hinv (k l : Fin 2) : ContinuousOn (fun z ↦ coordinateMetricInverse g p z k l) S := by
    fin_cases k <;> fin_cases l
    · change ContinuousOn (fun z ↦ _ * metricComponent g p 1 1 z) S
      exact hDi.mul (hmetric 1 1).continuousOn
    · change ContinuousOn (fun z ↦ _ * -metricComponent g p 0 1 z) S
      exact hDi.mul (hmetric 0 1).continuousOn.neg
    · change ContinuousOn (fun z ↦ _ * -metricComponent g p 1 0 z) S
      exact hDi.mul (hmetric 1 0).continuousOn.neg
    · change ContinuousOn (fun z ↦ _ * metricComponent g p 0 0 z) S
      exact hDi.mul (hmetric 0 0).continuousOn
  refine ⟨hinv, ?_⟩
  have hpartial (i j k : Fin 2) : ContinuousOn
      (fun z ↦ coordinatePartial (metricComponent g p i j) z k) S :=
    ((hmetric i j).continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target p)
      (by simp)).clm_apply continuousOn_const
  have hΓ (k i j : Fin 2) : ContinuousOn (fun z ↦ coordinateChristoffel g p z k i j) S :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun l _ ↦
      (hinv k l).mul (((hpartial j l i).add (hpartial i l j)).sub (hpartial i j l)))
  apply continuousOn_finsetSum
  intro i _
  apply (ContinuousLinearMap.smulRightL ℝ Plane (Plane →L[ℝ] Plane)
    (EuclideanSpace.proj i)).continuous.comp_continuousOn
  apply continuousOn_finsetSum
  intro j _
  apply (ContinuousLinearMap.smulRightL ℝ Plane Plane
    (EuclideanSpace.proj j)).continuous.comp_continuousOn
  exact continuousOn_finsetSum _ fun k _ ↦ (hΓ k i j).smul continuousOn_const


private theorem compact_memLp_top {F : Type*} [NormedAddCommGroup F]
    (Ω : TopologicalSpace.Opens Plane) (hK : IsCompact (closure (Ω : Set Plane)))
    {f : Plane → F} (hf : ContinuousOn f (closure (Ω : Set Plane))) :
    MemLp f ⊤ (volume.restrict (Ω : Set Plane)) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  apply memLp_top_of_bound
    ((hf.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) B
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
  exact hB z (subset_closure hz)

private theorem covector_component_bound
    {d : Plane → Plane →L[ℝ] ℝ} {q : ℝ≥0∞} (hd : MemLp d q volume) (i : Fin 2) :
    eLpNorm (fun z ↦ d z (EuclideanSpace.single i 1)) q volume ≤ eLpNorm d q volume := by
  apply eLpNorm_mono_ae
    (hd.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))).aestronglyMeasurable
  apply ae_of_all
  intro z
  simpa only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, ContinuousLinearMap.apply_apply] using
    (d z).le_opNorm (EuclideanSpace.single i 1)


set_option maxHeartbeats 1000000 in
/-- Strong coefficient convergence and weak covector convergence preserve the
actual canonical divergence tests, including all integrability requirements. -/
theorem canonical_weak_divergence_tests_linear_stable (g : SmoothMetric M) :
  ∀ (p : M) (Ω : TopologicalSpace.Opens Plane),
    IsCompact (closure (Ω : Set Plane)) →
    closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
  ∀ (dseq : ℕ → Plane → Plane →L[ℝ] ℝ) (d : Plane → Plane →L[ℝ] ℝ),
    MemLp d (3/2) volume →
  ∀ B : ℝ, 0 ≤ B →
    (∀ n, eLpNorm (dseq n) (3/2) volume ≤ ENNReal.ofReal B) →
    (∀ (i : Fin 2) (φ : Plane → ℝ), MemLp φ 3 volume →
      Tendsto (fun n ↦ ∫ z, dseq n z (EuclideanSpace.single i 1) * φ z) atTop
        (𝓝 (∫ z, d z (EuclideanSpace.single i 1) * φ z))) →
  ∀ (Aseq Pseq : ℕ → Plane → Plane →L[ℝ] Plane) (A P : Plane → Plane →L[ℝ] Plane),
    MemLp A (3/2) (volume.restrict (Ω : Set Plane)) →
    MemLp P ⊤ (volume.restrict (Ω : Set Plane)) →
    Tendsto (fun n ↦ eLpNorm (Aseq n - A) (3/2) (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    Tendsto (fun n ↦ eLpNorm (Pseq n - P) 3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
  ∀ E : ℕ → Plane → Plane,
    (∀ n, MemLp (E n) 1 (volume.restrict (Ω : Set Plane))) →
    Tendsto (fun n ↦ eLpNorm (E n) 1 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    (∀ n, CanonicalWeakDivergenceTests g p Ω (Aseq n)
      (fun z ↦ Pseq n z (canonicalMetricGradient g p z (dseq n z)) + E n z)) →
  let D := fun z ↦ P z (canonicalMetricGradient g p z (d z))
  LocallyIntegrableOn D (Ω : Set Plane) volume ∧
    CanonicalWeakDivergenceTests g p Ω A D := by
  classical
  intro p Ω hK hΩ dseq d hd B hB hbound hweak Aseq Pseq A P hA hP hALim hPLim
    E hE hElim htests
  let μ := volume.restrict (Ω : Set Plane)
  have : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (Ω : Set Plane)) univ < ⊤
    simpa only [Measure.restrict_apply_univ] using
      (measure_mono subset_closure).trans_lt hK.measure_lt_top⟩
  let e := fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)
  let ev := fun i : Fin 2 ↦ ContinuousLinearMap.apply ℝ ℝ (e i)
  let R : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] Plane := fun z ↦
    ∑ i : Fin 2, (∑ j : Fin 2, coordinateMetricInverse g p z i j • ev j).smulRight (e i)
  obtain ⟨hinv, hΓ⟩ := linearTest_coefficients_continuous g p
  have hRcont : ContinuousOn R (closure (Ω : Set Plane)) := by
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousLinearMap.smulRightL ℝ (Plane →L[ℝ] ℝ) Plane |>.flip (e i) |>.continuous.comp_continuousOn
    exact continuousOn_finsetSum _ fun j _ ↦ ((hinv i j).mono hΩ).smul continuousOn_const
  have hR : MemLp R ⊤ μ := compact_memLp_top Ω hK hRcont
  have hReq (z : Plane) (v : Plane →L[ℝ] ℝ) : R z v = canonicalMetricGradient g p z v := by
    simp [R, ev, e, canonicalMetricGradient]
  have hdlocal : MemLp d (3/2) μ := hd.restrict _
  have hD : MemLp (fun z ↦ P z (canonicalMetricGradient g p z (d z))) (3/2) μ := by
    simpa only [hReq] using bounded_apply_memLp hP (bounded_apply_memLp hR hdlocal)
  refine ⟨IntegrableOn.locallyIntegrableOn (hD.integrable (Fact.out : 1 ≤ (3/2 : ℝ≥0∞))), ?_⟩
  intro l ψ
  let F : Plane → Plane →L[ℝ] ℝ := fun z ↦
    ∑ k : Fin 2, (metricDensity g p z * metricComponent g p l k z * ψ z) • EuclideanSpace.proj k
  let Q : Plane → (Plane →L[ℝ] Plane) →L[ℝ] ℝ := fun z ↦
    ∑ i : Fin 2, (metricDensity g p z * fderiv ℝ (ψ : Plane → ℝ) z (e i)) •
      (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Plane (e l))
  let T : Plane → (Plane →L[ℝ] Plane) →L[ℝ] ℝ := fun z ↦
    ∑ i : Fin 2, (metricDensity g p z * ψ z) •
      (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Plane
        (endomorphismConnectionCoordinate g p z (e i) (e l)))
  let L : Fin 2 → Plane → (Plane →L[ℝ] Plane) →L[ℝ] ℝ := fun j z ↦
    ∑ i : Fin 2, coordinateMetricInverse g p z i j •
      (F z).comp (ContinuousLinearMap.apply ℝ Plane (e i))
  have hρ := ((metricDensity_pos_and_contDiffOn g p).2.continuousOn).mono hΩ
  have hψ : ContinuousOn (ψ : Plane → ℝ) (closure (Ω : Set Plane)) := ψ.continuous.continuousOn
  have hFcont : ContinuousOn F (closure (Ω : Set Plane)) := by
    exact continuousOn_finsetSum _ fun k _ ↦
      ((hρ.mul ((metricComponent_contDiffOn g p l k).continuousOn.mono hΩ)).mul hψ).smul
        continuousOn_const
  have hQcont : ContinuousOn Q (closure (Ω : Set Plane)) := by
    exact continuousOn_finsetSum _ fun i _ ↦
      (hρ.mul ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).smul
        continuousOn_const
  have hTcont : ContinuousOn T (closure (Ω : Set Plane)) := by
    apply continuousOn_finsetSum
    intro i _
    apply (hρ.mul hψ).smul
    apply continuousOn_const.clm_comp
    exact (ContinuousLinearMap.apply ℝ Plane).continuous.comp_continuousOn
      (((hΓ.mono hΩ).clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hLcont (j : Fin 2) : ContinuousOn (L j) (closure (Ω : Set Plane)) := by
    exact continuousOn_finsetSum _ fun i _ ↦
      ((hinv i j).mono hΩ).smul (hFcont.clm_comp continuousOn_const)
  have hF : MemLp F ⊤ μ := compact_memLp_top Ω hK hFcont
  have hQ : MemLp Q ⊤ μ := compact_memLp_top Ω hK hQcont
  have hT : MemLp T ⊤ μ := compact_memLp_top Ω hK hTcont
  have hL (j : Fin 2) : MemLp (L j) ⊤ μ := compact_memLp_top Ω hK (hLcont j)
  have hFeq (z : Plane) (v : Plane) : F z v = metricDensity g p z *
      (∑ k : Fin 2, metricComponent g p l k z * v k) * ψ z := by
    simp only [F, Fin.sum_univ_two, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, EuclideanSpace.coe_proj]
    ring
  have hQeq (z : Plane) (C : Plane →L[ℝ] Plane) : Q z C = metricDensity g p z *
      ∑ i : Fin 2, (C (e l)) i * fderiv ℝ (ψ : Plane → ℝ) z (e i) := by
    simp only [Q, Fin.sum_univ_two, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      smul_eq_mul, EuclideanSpace.coe_proj]
    ring
  have hTeq (z : Plane) (C : Plane →L[ℝ] Plane) : T z C = metricDensity g p z *
      (∑ i : Fin 2, (C (endomorphismConnectionCoordinate g p z (e i) (e l))) i) * ψ z := by
    simp only [T, Fin.sum_univ_two, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      smul_eq_mul, EuclideanSpace.coe_proj]
    ring
  have hLeq (z : Plane) (C : Plane →L[ℝ] Plane) (v : Plane →L[ℝ] ℝ) :
      F z (C (canonicalMetricGradient g p z v)) = ∑ j : Fin 2, L j z C * v (e j) := by
    simp only [L, canonicalMetricGradient, Fin.sum_univ_two, map_add, map_smul,
      _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, e]
    ring
  have hiD := (bounded_apply_memLp hF hD).integrable (Fact.out : 1 ≤ (3/2 : ℝ≥0∞))
  have hiQ := (bounded_apply_memLp hQ hA).integrable (Fact.out : 1 ≤ (3/2 : ℝ≥0∞))
  have hiT := (bounded_apply_memLp hT hA).integrable (Fact.out : 1 ≤ (3/2 : ℝ≥0∞))
  refine ⟨by simpa only [hFeq, IntegrableOn, μ] using hiD,
    by simpa only [hQeq, e, IntegrableOn, μ] using hiQ,
    by simpa only [hTeq, e, IntegrableOn, μ] using hiT, ?_⟩
  have hQLim := strong_integral (Fact.out : 1 ≤ (3/2 : ℝ≥0∞))
    (bounded_apply_memLp hQ hA) (bounded_apply_strong hQ hA hALim)
  have hTLim := strong_integral (Fact.out : 1 ≤ (3/2 : ℝ≥0∞))
    (bounded_apply_memLp hT hA) (bounded_apply_strong hT hA hALim)
  have hELim : Tendsto (fun n ↦ ∫ z, F z (E n z) ∂μ) atTop (𝓝 0) := by
    have he : Tendsto (fun n ↦ eLpNorm (E n - (0 : Plane → Plane)) 1 μ) atTop (𝓝 0) := by
      simpa only [sub_zero] using hElim
    simpa only [Pi.zero_apply, map_zero, integral_zero] using
      strong_integral le_rfl (bounded_apply_memLp hF (MemLp.zero : MemLp (0 : Plane → Plane) 1 μ))
        (bounded_apply_strong hF MemLp.zero he)
  have hds (n : ℕ) : MemLp (dseq n) (3/2) volume := (hbound n).trans_lt ENNReal.ofReal_lt_top
  have hdcomp (j : Fin 2) : MemLp (fun z ↦ d z (e j)) (3/2) μ :=
    hdlocal.continuousLinearMap_comp (ev j)
  have hdscomp (n : ℕ) (j : Fin 2) : MemLp (fun z ↦ dseq n z (e j)) (3/2) μ :=
    ((hds n).continuousLinearMap_comp (ev j)).restrict _
  have hbcomp (n : ℕ) (j : Fin 2) :
      eLpNorm (fun z ↦ dseq n z (e j)) (3/2) μ ≤ ENNReal.ofReal B :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((covector_component_bound (hds n) j).trans (hbound n))
  have hP3 : MemLp P 3 μ := hP.mono_exponent le_top
  have hLP (j : Fin 2) : MemLp (fun z ↦ L j z (P z)) 3 μ := bounded_apply_memLp (hL j) hP3
  have hpair (j : Fin 2) : Tendsto
      (fun n ↦ ∫ z, L j z (Pseq n z) * dseq n z (e j) ∂μ) atTop
      (𝓝 (∫ z, L j z (P z) * d z (e j) ∂μ)) := by
    exact strong_weak_pairing (hLP j) (hdcomp j) (fun n ↦ hdscomp n j) hB
      (fun n ↦ hbcomp n j) (local_weak_pairing Ω.isOpen.measurableSet (hweak j))
      (bounded_apply_strong (hL j) hP3 hPLim)
  have hPevent := eventual_memLp_of_strong hP3 hPLim
  have hsource : Tendsto
      (fun n ↦ ∫ z, F z (Pseq n z (canonicalMetricGradient g p z (dseq n z))) ∂μ)
      atTop (𝓝 (∫ z, F z (P z (canonicalMetricGradient g p z (d z))) ∂μ)) := by
    have hform (C : Plane → Plane →L[ℝ] Plane) (v : Plane → Plane →L[ℝ] ℝ)
        (hi : ∀ j : Fin 2, Integrable (fun z ↦ L j z (C z) * v z (e j)) μ) :
        (∫ z, F z (C z (canonicalMetricGradient g p z (v z))) ∂μ) =
          (∫ z, L 0 z (C z) * v z (e 0) ∂μ) + ∫ z, L 1 z (C z) * v z (e 1) ∂μ := by
      simp_rw [hLeq, Fin.sum_univ_two]
      exact integral_add (hi 0) (hi 1)
    have h := (hpair 0).add (hpair 1)
    rw [← hform P d (fun j ↦ (hLP j).integrable_mul (hdcomp j))] at h
    apply h.congr'
    filter_upwards [hPevent] with n hn
    exact (hform (Pseq n) (dseq n)
      (fun j ↦ (bounded_apply_memLp (hL j) hn).integrable_mul (hdscomp n j))).symm

  have htotal := hsource.add hELim
  rw [add_zero] at htotal
  have hfull : Tendsto
      (fun n ↦ ∫ z, F z (Pseq n z (canonicalMetricGradient g p z (dseq n z)) + E n z) ∂μ)
      atTop (𝓝 (∫ z, F z (P z (canonicalMetricGradient g p z (d z))) ∂μ)) := by
    apply htotal.congr'
    filter_upwards [hPevent] with n hn
    have hgrad := bounded_apply_memLp hR ((hds n).restrict (Ω : Set Plane))
    have hprod : MemLp (fun z ↦ Pseq n z (R z (dseq n z))) 1 μ :=
      (ContinuousLinearMap.apply ℝ Plane).flip.memLp_of_bilin 1 hn hgrad
    have hleft := memLp_one_iff_integrable.mp (bounded_apply_memLp hF hprod)
    have hright := memLp_one_iff_integrable.mp (bounded_apply_memLp hF (hE n))
    simpa only [hReq, map_add] using (integral_add hleft hright).symm
  have heq : ∀ n,
      (∫ z, F z (Pseq n z (canonicalMetricGradient g p z (dseq n z)) + E n z) ∂μ) =
        -(∫ z, Q z (Aseq n z) ∂μ) - ∫ z, T z (Aseq n z) ∂μ := by
    intro n
    simpa only [hFeq, hQeq, hTeq, μ, e] using (htests n l ψ).2.2.2
  have hbalance := tendsto_nhds_unique hfull ((hQLim.neg.sub hTLim).congr (fun n ↦ (heq n).symm))
  simpa only [hFeq, hQeq, hTeq, μ, e] using hbalance

end CriticalPoint
