module

public import CriticalPoint.Geometry.WeightedAuxiliaryChartTests
public import CriticalPoint.Analysis.CanonicalWeightedTestStability
import CriticalPoint.Geometry.NormalizedLogEnergyEstimates
import CriticalPoint.Geometry.SurfaceCutoffLocalizationLp
import CriticalPoint.Analysis.L3TestWeakLimit
import CriticalPoint.Geometry.MetricChartUniformBounds
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Tactic

/-!
# Weak divergence tests for the original weighted auxiliary tensor limit

On the original compact connected Hausdorff smooth Borel surface, let a
normalized Morse eigenfunction sequence have regular zero, a common finite
critical-point bound, and eigenvalues at least one tending to infinity. Take
strong original-volume L3 convergence of log E and a genuine whole-plane L3/2
weak gradient G of its literal smooth-cutoff chart localization. Assume the original
raw weighted auxiliary tensors converge strongly in local L3/2 to A, and the
original raw gradient projections converge strongly in local L3 to measurable
C in the actual metric's projection fiber. On each relatively compact chart
patch where the cutoff is one, the limit source
`(f′(V)-f(V)) • C Z - (f′(V)/2) • Z` is locally integrable and satisfies all
three integrability guards and the genuine `CanonicalWeakDivergenceTests` for A.
Here f is `auxiliaryTensorWeight`, V is the literal cutoff localization, and Z
raises the covector `toDual G` using the original inverse metric.

The normalized log-energy estimates and finite-volume exponent comparison give
uniform L3/2 bounds for the original cutoff derivatives. Smooth integration by
parts and strong localized L1 convergence identify their limit against compact
tests; density of these tests in L3 gives weak convergence of the whole original
sequence. Compact bounds for the actual metric and the limiting projection's
self-adjointness and idempotence give a uniform coordinate operator bound for C.
The proved original auxiliary chart tests supply equation (3.2) and a coordinate
L1 error bounded by L/sqrt(lam), which vanishes along the original sequence.
Weighted test stability then passes these identities to the limit with the
actual Riemannian density and Levi-Civita coefficients. The metric instance is
preserved throughout. This is the test-identity step used by the subsequent
projection divergence assembly; no tensor weak jet or A/C algebraic relation
is needed here.

Source: Gu--Yau, `critical-points.pdf`, Proposition 4.4, p.14, the limit passage
in equation (3.2); Proposition 3.5, p.10 supplies the finite-stage error bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance weightedAuxiliaryLimitEndNormedAddCommGroup : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance weightedAuxiliaryLimitEndNormedSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

private theorem smooth_weak_derivative {f : Plane → ℝ}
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

private theorem tendsto_integral_mul_of_L1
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
  have hu : Integrable u μ := by
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 1 zero_lt_one).exists
    have hsub : MemLp (w n - u) 1 μ := hn.trans (by norm_num : (1 : ℝ≥0∞) < (∞ : ℝ≥0∞))
    have heq : u = w n - (w n - u) := by abel
    rw [heq]
    exact (hw n).sub (memLp_one_iff_integrable.mp hsub)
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


private theorem weak_derivatives_of_strong
    (w : ℕ → Plane → ℝ) (f : Plane → ℝ) (G : Plane → Plane)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hc : ∀ n, HasCompactSupport (w n))
    {B : ℝ≥0∞} (hB : B < (∞ : ℝ≥0∞))
    (hbound : ∀ n, eLpNorm (fderiv ℝ (w n)) (3 / 2) volume ≤ B)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n - f) 1 volume) atTop (𝓝 0))
    (hG : MemLp G (3 / 2) volume)
    (hgrad : ∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, f z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, inner ℝ (G z) a * ψ z)) (i : Fin 2) :
    (∀ n, MemLp (fun z ↦ fderiv ℝ (w n) z (EuclideanSpace.single i 1)) (3/2) volume) ∧
    (∀ n, eLpNorm (fun z ↦ fderiv ℝ (w n) z (EuclideanSpace.single i 1)) (3/2) volume ≤ B) ∧
    ∀ φ : Plane → ℝ, MemLp φ 3 volume →
      Tendsto (fun n ↦ ∫ z, fderiv ℝ (w n) z (EuclideanSpace.single i 1) * φ z) atTop
        (𝓝 (∫ z, inner ℝ (G z) (EuclideanSpace.single i 1) * φ z)) := by
  let a : Plane := EuclideanSpace.single i 1
  let d (n : ℕ) (z : Plane) : ℝ := fderiv ℝ (w n) z a
  have ha : ‖a‖ = 1 := by simp [a]
  have hd (n : ℕ) : MemLp (d n) (3/2) volume := by
    have hdn : MemLp (fderiv ℝ (w n)) (3/2) volume := (hbound n).trans_lt hB
    exact hdn.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ a)
  have hdBound (n : ℕ) : eLpNorm (d n) (3/2) volume ≤ B := by
    apply le_trans _ (hbound n)
    apply eLpNorm_mono_ae (hd n).aestronglyMeasurable
    exact Eventually.of_forall fun z ↦ by
      simpa only [d, ha, mul_one] using (fderiv ℝ (w n) z).le_opNorm a
  refine ⟨hd, hdBound, fun φ hφ ↦ ?_⟩
  apply tendsto_integral_mul_of_compact_test_limit hd (hG.inner_const a)
    (C := B.toReal) (fun n ↦ by simpa only [ENNReal.ofReal_toReal hB.ne] using hdBound n) _ hφ
  intro ψ
  have hcont : Continuous (fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z a) :=
    (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) a).exists_bound_of_continuous hcont
  have hh := (tendsto_integral_mul_of_L1 w f _
    (fun n ↦ (hw n).continuous.integrable_of_hasCompactSupport (hc n))
    hcont.aestronglyMeasurable hC hlim).neg
  simpa only [smooth_weak_derivative (hw _) (hc _) a ψ, hgrad a ψ, neg_neg] using hh

section Localization
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

omit [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem localization_sub (p : M) (f h : M → ℝ) :
    chartScalarLocalization p (f-h)=chartScalarLocalization p f-chartScalarLocalization p h := by
  funext z
  by_cases hz : z∈(extChartAt model p).target
  · have hloc (a : M → ℝ) : chartScalarLocalization p a z=a ((extChartAt model p).symm z) := by
      dsimp only [chartScalarLocalization]
      exact Subtype.val_injective.extend_apply _ _ ⟨z,hz⟩
    simp only [hloc,Pi.sub_apply]
  · have hloc (a : M → ℝ) : chartScalarLocalization p a z=0 := by
      dsimp only [chartScalarLocalization]
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨y,hy⟩
      exact hz (hy ▸ y.property)
    simp only [hloc,Pi.sub_apply,sub_self]

private theorem localized_strong_Lq (g : SmoothMetric M) (p : M) (χ : M → ℝ)
    (hχ : ContMDiff model 𝓘(ℝ,ℝ) ∞ χ) (hs : tsupport χ⊆(extChartAt model p).source)
    (w : ℕ → M → ℝ) (hw : ∀ n, Measurable (w n)) (f : M → ℝ) (hf : Measurable f)
    {q : ℝ≥0∞} (hq : 1≤q) (hqtop : q≠⊤)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n-f) q (riemannianVolume g)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (chartScalarLocalization p (fun x ↦ χ x*w n x)-
      chartScalarLocalization p (fun x ↦ χ x*f x)) q volume) atTop (𝓝 0) := by
  obtain ⟨C,hC,hscalar,_⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs q hq hqtop
  have hmajor : Tendsto (fun n ↦ ENNReal.ofReal C*eLpNorm (w n-f) q (riemannianVolume g)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
  intro n
  have heq : (fun x ↦ χ x*w n x)-(fun x ↦ χ x*f x)=fun x ↦ χ x*(w n x-f x) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  dsimp only
  rw [← localization_sub,heq]
  exact (hscalar (w n-f) ((hw n).sub hf)).2

private theorem strong_L1_of_L3
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (w : ℕ → α → ℝ) (f : α → ℝ)
    (hw : ∀ n, AEStronglyMeasurable (w n) μ) (hf : AEStronglyMeasurable f μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n-f) 3 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (w n-f) 1 μ) atTop (𝓝 0) := by
  let V : ℝ≥0∞ := μ Set.univ^(1-1/3 : ℝ)
  have hV : V≠(∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
  have hmajor : Tendsto (fun n ↦ eLpNorm (w n-f) 3 μ*V) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hlim (Or.inr hV)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
  intro n
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
    (show (1 : ℝ≥0∞)≤3 by norm_num) ((hw n).sub hf)
  simpa only [ENNReal.toReal_one,ENNReal.toReal_ofNat,div_one] using h

private theorem smaller_exponent_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (q p : ℝ≥0∞) (hqp : q≤p) (r : ℝ) (hr : 0≤r)
    (hrdef : 1/q.toReal-1/p.toReal=r)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    {A : ℝ≥0∞} (hA : A<(∞ : ℝ≥0∞)) (hbound : eLpNorm f p μ≤A) :
    eLpNorm f q μ≤ENNReal.ofReal (A*μ Set.univ^r).toReal := by
  have hfin : A*μ Set.univ^r≠(∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top hA.ne (ENNReal.rpow_ne_top_of_nonneg hr (measure_ne_top μ Set.univ))
  rw [ENNReal.ofReal_toReal hfin]
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp hf).trans
    (by rw [hrdef]; exact mul_le_mul_left hbound _)


end Localization


variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

private theorem original_gradient_limits (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
    (∀ n, 1 ≤ lam n ∧ IsEigenfunction (u n) (lam n) ∧
      IsMorse (u n) ∧ ZeroIsRegular (u n) ∧ (criticalSet (u n)).encard ≤ N ∧
      (∫ x, Real.log (energy (lam n) (u n x) (gradient (u n) x))
        ∂riemannianVolume g) = 0) →
    ∀ v : M → ℝ, Measurable v → MemLp v 3 (riemannianVolume g) →
    Tendsto (fun n ↦ eLpNorm
      ((fun x ↦ Real.log (energy (lam n) (u n x) (gradient (u n) x))) - v)
      3 (riemannianVolume g)) atTop (𝓝 0) →
    ∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ χ →
    tsupport χ ⊆ (extChartAt model p).source →
    let V := chartScalarLocalization p (fun x ↦ χ x * v x)
    let W := fun n ↦ chartScalarLocalization p (fun x ↦ χ x *
      Real.log (energy (lam n) (u n x) (gradient (u n) x)))
    ∀ G : Plane → Plane, MemLp G (3/2) volume →
    (∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, V z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, inner ℝ (G z) a * ψ z)) →
    MemLp V 3 volume ∧
    (∀ n, ContDiff ℝ ∞ (W n) ∧ HasCompactSupport (W n)) ∧
    Tendsto (fun n ↦ eLpNorm (W n - V) 3 volume) atTop (𝓝 0) ∧
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ n, eLpNorm (fderiv ℝ (W n)) (3/2) volume ≤ ENNReal.ofReal B) ∧
      ∀ i : Fin 2,
        (∀ n, MemLp (fun z ↦ fderiv ℝ (W n) z (EuclideanSpace.single i 1)) (3/2) volume) ∧
        (∀ n, eLpNorm (fun z ↦ fderiv ℝ (W n) z (EuclideanSpace.single i 1)) (3/2) volume ≤
          ENNReal.ofReal B) ∧
        ∀ φ : Plane → ℝ, MemLp φ 3 volume →
          Tendsto (fun n ↦ ∫ z, fderiv ℝ (W n) z (EuclideanSpace.single i 1) * φ z) atTop
            (𝓝 (∫ z, inner ℝ (G z) (EuclideanSpace.single i 1) * φ z)) := by
  let _weightedLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro N u lam hdata v hv hvLp hlim p χ hχ hs V W G hG hgrad
  let μ := riemannianVolume g
  let vSeq (n : ℕ) (x : M) : ℝ := Real.log (energy (lam n) (u n x) (gradient (u n) x))
  have hvSeq (n : ℕ) : ContMDiff model 𝓘(ℝ, ℝ) ∞ (vSeq n) :=
    log_energy_contMDiff (u n) (hdata n).2.1.1
      (zero_lt_one.trans_le (hdata n).1) (hdata n).2.2.2.1
  obtain ⟨A, hA, huniform⟩ := exists_uniform_normalized_logEnergy_bounds g N
  have hest (n : ℕ) := huniform (u n) (lam n) (hdata n).2.1
    (zero_lt_one.trans_le (hdata n).1) (hdata n).2.2.1 (hdata n).2.2.2.1
    (hdata n).2.2.2.2.1 (hdata n).2.2.2.2.2
  have hVB (n : ℕ) : eLpNorm (vSeq n) 12 μ ≤ ENNReal.ofReal A := by
    rw [← ofReal_lpNorm (hest n).2.2.1]
    exact ENNReal.ofReal_le_ofReal (hest n).2.2.2.2.2.2.1
  have hGB (n : ℕ) : eLpNorm (fun x ↦ ‖gradient (vSeq n) x‖) (12/7) μ ≤ ENNReal.ofReal A := by
    rw [← ofReal_lpNorm (hest n).2.1]
    exact ENNReal.ofReal_le_ofReal (hest n).2.2.2.2.2.1
  let F : ℝ := (ENNReal.ofReal A * μ Set.univ ^ (2/3-1/12 : ℝ)).toReal
  let D : ℝ := (ENNReal.ofReal A * μ Set.univ ^ (2/3-7/12 : ℝ)).toReal
  have hV32 (n : ℕ) : eLpNorm (vSeq n) (3/2) μ ≤ ENNReal.ofReal F :=
    smaller_exponent_bound μ (3/2) 12 (by
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num) _ (by norm_num) (by norm_num)
      (hvSeq n).continuous.aestronglyMeasurable ENNReal.ofReal_lt_top (hVB n)
  have hG32 (n : ℕ) : eLpNorm (fun x ↦ ‖gradient (vSeq n) x‖) (3/2) μ ≤ ENNReal.ofReal D :=
    smaller_exponent_bound μ (3/2) (12/7) (by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      norm_num) _ (by norm_num) (by norm_num)
      (hest n).2.1.aestronglyMeasurable ENNReal.ofReal_lt_top (hGB n)
  obtain ⟨L, _, _, hderiv⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs
    (3/2) (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num) (by finiteness)
  have hW (n : ℕ) : ContDiff ℝ ∞ (W n) ∧ HasCompactSupport (W n) := by
    have h := contDiff_hasCompactSupport_chartScalarLocalization p _ (hχ.mul (hvSeq n))
      (HasCompactSupport.of_compactSpace _) (tsupport_mul_subset_left.trans hs)
    exact ⟨h.1, h.2.1⟩
  let B : ℝ≥0∞ := ENNReal.ofReal L * (ENNReal.ofReal F + ENNReal.ofReal D)
  have hB : B < (∞ : ℝ≥0∞) := by dsimp [B]; finiteness
  have hderivB (n : ℕ) : eLpNorm (fderiv ℝ (W n)) (3/2) volume ≤ B :=
    (hderiv (vSeq n) (hvSeq n)).trans (mul_le_mul_right (add_le_add (hV32 n) (hG32 n)) _)
  obtain ⟨J, _, hscalar, _⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs
    3 (by norm_num) (by norm_num)
  have hV : MemLp V 3 volume := (hscalar v hv).2.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvLp)
  have hlim3 : Tendsto (fun n ↦ eLpNorm (W n - V) 3 volume) atTop (𝓝 0) :=
    localized_strong_Lq g p χ hχ hs vSeq (fun n ↦ (hvSeq n).continuous.measurable)
      v hv (by norm_num) (by norm_num) hlim
  have hlim1 : Tendsto (fun n ↦ eLpNorm (W n - V) 1 volume) atTop (𝓝 0) :=
    localized_strong_Lq g p χ hχ hs vSeq (fun n ↦ (hvSeq n).continuous.measurable)
      v hv (by norm_num) (by norm_num)
      (strong_L1_of_L3 μ vSeq v (fun n ↦ (hvSeq n).continuous.aestronglyMeasurable)
        hv.aestronglyMeasurable hlim)
  refine ⟨hV, hW, hlim3, B.toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
  · simpa only [ENNReal.ofReal_toReal hB.ne] using hderivB
  · intro i
    simpa only [ENNReal.ofReal_toReal hB.ne] using
      weak_derivatives_of_strong W V G (fun n ↦ (hW n).1) (fun n ↦ (hW n).2)
        hB hderivB hlim1 hG hgrad i

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
private theorem compact_projection_bound (g : SmoothMetric M) (p : M)
    (K : Set Plane) (hK : IsCompact K)
    (htarget : K ⊆ (extChartAt model p).target) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K, ∀ C ∈ chartProjectionFiber g p z, ‖C‖ ≤ R := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨c, d, hc, hcd, hmetric⟩ := exists_metricChart_uniformBounds g p K hK htarget
  refine ⟨Real.sqrt (d / c), Real.sqrt_nonneg _, ?_⟩
  intro z hz C hC
  let L := (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
    ((extChartAt model p).symm z)
  have hquad (a : Plane) : c * ‖a‖ ^ 2 ≤ ‖L a‖ ^ 2 ∧
      ‖L a‖ ^ 2 ≤ d * ‖a‖ ^ 2 := by
    have h := (hmetric z hz).2.2 a
    change c * ‖a‖ ^ 2 ≤ inner ℝ (L a) (L a) ∧
      inner ℝ (L a) (L a) ≤ d * ‖a‖ ^ 2 at h
    simpa only [real_inner_self_eq_norm_sq] using h
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro a
  have hidem : C (C a) = C a := congrArg (fun T : Plane →L[ℝ] Plane ↦ T a) hC.1
  have hself : inner ℝ (L (C a)) (L (C a)) = inner ℝ (L a) (L (C a)) := by
    have h := hC.2.2 a (C a)
    rwa [hidem] at h
  have hcontract : ‖L (C a)‖ ≤ ‖L a‖ := by
    have hbound := real_inner_le_norm (L a) (L (C a))
    rw [← hself, real_inner_self_eq_norm_sq] at hbound
    nlinarith [norm_nonneg (L (C a)), norm_nonneg (L a)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (div_nonneg (hc.le.trans hcd) hc.le)]
  have hsq : ‖L (C a)‖ ^ 2 ≤ ‖L a‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcontract 2
  have hh : c * ‖C a‖ ^ 2 ≤ d * ‖a‖ ^ 2 :=
    (hquad (C a)).1.trans (hsq.trans (hquad a).2)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).2
  simpa only [mul_comm] using hh

/-- The original normalized eigenfunction limits satisfy the weighted auxiliary
weak divergence identity, including local source integrability and every test
guard. Weak convergence of the original gradients and decay of the original
error are derived from the normalized estimates and finite-stage identity. -/
public theorem canonical_weak_divergence_tests_of_weighted_auxiliary_limit
    (g : SmoothMetric M) :
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
    Tendsto lam atTop atTop →
    (∀ n, 1 ≤ lam n ∧ IsEigenfunction (u n) (lam n) ∧
      IsMorse (u n) ∧ ZeroIsRegular (u n) ∧ (criticalSet (u n)).encard ≤ N ∧
      (∫ x, Real.log (energy (lam n) (u n x) (gradient (u n) x))
        ∂riemannianVolume g) = 0) →
  ∀ (v : M → ℝ), Measurable v → MemLp v 3 (riemannianVolume g) →
    Tendsto (fun n ↦ eLpNorm
      ((fun x ↦ Real.log (energy (lam n) (u n x) (gradient (u n) x))) - v)
      3 (riemannianVolume g)) atTop (𝓝 0) →
  ∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ χ →
    tsupport χ ⊆ (extChartAt model p).source →
  ∀ (Ω : TopologicalSpace.Opens Plane), IsCompact (closure (Ω : Set Plane)) →
    closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
    (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
  let V := chartScalarLocalization p (fun x ↦ χ x * v x)
  ∀ (G : Plane → Plane), MemLp G (3 / 2) volume →
    (∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, V z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, inner ℝ (G z) a * ψ z)) →
  ∀ (A C : Plane → Plane →L[ℝ] Plane),
    MemLp A (3 / 2) (volume.restrict (Ω : Set Plane)) →
    AEStronglyMeasurable C (volume.restrict (Ω : Set Plane)) →
    Tendsto (fun n ↦ eLpNorm
      (endomorphismCoordinate p (weightedAuxiliaryTensor (u n) (lam n)) - A)
      (3 / 2) (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    Tendsto (fun n ↦ eLpNorm
      (endomorphismCoordinate p (gradientProjection (u n)) - C)
      3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    (∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z) →
  let Z := fun z ↦ canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z))
  let D := fun z ↦ (deriv auxiliaryTensorWeight (V z) - auxiliaryTensorWeight (V z)) •
    C z (Z z) - (deriv auxiliaryTensorWeight (V z) / 2) • Z z
  LocallyIntegrableOn D (Ω : Set Plane) volume ∧
    CanonicalWeakDivergenceTests g p Ω A D := by
  let _weightedLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro N u lam hlam hdata v hv hvLp hlim p χ hχ hs Ω hΩc hΩt hχ1 V G hG hgrad
    A C hA hCm hAlim hClim hproj
  let W := fun n ↦ chartScalarLocalization p (fun x ↦ χ x *
    Real.log (energy (lam n) (u n x) (gradient (u n) x)))
  obtain ⟨hV, hW, hWlim, B, hB, hderivB, hweak⟩ :=
    original_gradient_limits g N u lam hdata v hv hvLp hlim p χ hχ hs G hG hgrad
  obtain ⟨R, hR, hbound⟩ := compact_projection_bound g p (closure (Ω : Set Plane)) hΩc hΩt
  have hCbound : ∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖C z‖ ≤ R := by
    filter_upwards [hproj, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
    exact hbound z (subset_closure hzΩ) (C z) hz
  let E := fun n z ↦
    (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
      ((extChartAt model p).symm z)
      (auxiliaryDivergenceError (u n) (lam n) ((extChartAt model p).symm z))
  obtain ⟨L, _, hfinite⟩ :=
    exists_uniform_weightedAuxiliary_chart_tests g N p χ hχ hs Ω hΩc hΩt hχ1
  have hstage (n : ℕ) := hfinite (u n) (lam n) (hdata n).1 (hdata n).2.1
    (hdata n).2.2.1 (hdata n).2.2.2.1 (hdata n).2.2.2.2.1
  have hmajor : Tendsto (fun n ↦ ENNReal.ofReal (L / Real.sqrt (lam n))) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlam)).const_mul L
    have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero, ENNReal.ofReal_zero] using he
  have herror : Tendsto (fun n ↦ eLpNorm (E n) 1 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
      (fun _ ↦ bot_le) (fun n ↦ (hstage n).2.1)
  exact canonical_weak_divergence_tests_weighted_stable g p Ω hΩc hΩt W V hW hV hWlim G hG B hB hderivB
    (fun i φ hφ ↦ (hweak i).2.2 φ hφ)
    (fun n ↦ endomorphismCoordinate p (weightedAuxiliaryTensor (u n) (lam n)))
    (fun n ↦ endomorphismCoordinate p (gradientProjection (u n))) A C hA hCm
    ⟨R, hR, hCbound⟩ hAlim hClim E (fun n ↦ (hstage n).1) herror
    (fun n ↦ (hstage n).2.2)


end CriticalPoint
