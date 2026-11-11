module

public import CriticalPoint.Analysis.PlanarShrinkingCutoff
import CriticalPoint.Geometry.ChartScalarExtension
public import CriticalPoint.Geometry.ChartExtensionGradientL2
import CriticalPoint.Geometry.Gradient
public import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# Surface cutoffs with bounded gradient L2 norm

For an actual smooth metric on a compact Hausdorff smooth Borel surface, each
point admits smooth cutoffs equal to one near that point, bounded between zero
and one, and eventually identically zero near every other point. Their actual
metric-gradient L2 norms have one finite bound independent of the sequence index.

Take a tail of the scale-invariant planar bump sequence whose supports lie in
one fixed compact chart ball. Extend by zero, and transfer the planar derivative
bound through the proved metric-gradient and volume comparison. The compact
inverse-chart image controls germs outside the chart source as well.

Source role: the shrinking-cutoff argument extending the Gu–Yau Section 3
divergence identities across finite singular sets for a fixed L2 field.
-/

public section

open Bundle MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private lemma extension_support (p : M) (K : Set Plane)
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt model p).target)
    (φ : Plane → ℝ) (hφ : tsupport φ ⊆ K) :
    tsupport (chartScalarExtension p φ) ⊆ (extChartAt model p).symm '' K := by
  let e := extChartAt model p
  have hKi : IsCompact (e.symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hKt)
  apply closure_minimal _ hKi.isClosed
  intro x hx
  have hs : x ∈ e.source := by
    by_contra hn
    exact hx (indicator_of_notMem hn _)
  have hv : φ (e x) ≠ 0 := by
    intro hz
    apply hx
    change e.source.indicator (φ ∘ e) x = 0
    simp only [indicator_of_mem hs, Function.comp_apply, hz]
  exact ⟨e x, hφ (subset_tsupport φ hv), e.left_inv hs⟩

omit [IsManifold model ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private lemma extension_eventually_one (p : M) (φ : Plane → ℝ)
    (hφ : φ =ᶠ[𝓝 (extChartAt model p p)] 1) :
    chartScalarExtension p φ =ᶠ[𝓝 p] 1 := by
  let e := extChartAt model p
  have he : ContinuousAt e p :=
    (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
  filter_upwards [he.eventually hφ,
    (isOpen_extChartAt_source (I := model) p).mem_nhds (mem_extChartAt_source p)] with x hx hs
  change e.source.indicator (φ ∘ e) x = 1
  change x ∈ e.source at hs
  rw [indicator_of_mem hs]
  exact hx

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private lemma extension_eventually_zero (p x : M) (hx : x ≠ p)
    (K : Set Plane) (hK : IsCompact K) (hKt : K ⊆ (extChartAt model p).target)
    (φ : ℕ → Plane → ℝ) (hsupp : ∀ n, tsupport (φ n) ⊆ K)
    (hzero : ∀ z, z ≠ extChartAt model p p → ∀ᶠ n in atTop, φ n =ᶠ[𝓝 z] 0) :
    ∀ᶠ n in atTop, chartScalarExtension p (φ n) =ᶠ[𝓝 x] 0 := by
  let e := extChartAt model p
  by_cases hs : x ∈ e.source
  · have hxp : e x ≠ e p := fun h ↦ hx (e.injOn hs (mem_extChartAt_source p) h)
    have he : ContinuousAt e x :=
      (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hs)
    filter_upwards [hzero (e x) hxp] with n hn
    filter_upwards [he.eventually hn, (isOpen_extChartAt_source (I := model) p).mem_nhds hs]
      with y hy hys
    change e.source.indicator (φ n ∘ e) y = 0
    change y ∈ e.source at hys
    rw [indicator_of_mem hys]
    exact hy
  · have hKi : IsCompact (e.symm '' K) :=
      hK.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hKt)
    have hxKi : x ∉ e.symm '' K := by
      rintro ⟨z, hz, rfl⟩
      exact hs (e.map_target (hKt hz))
    exact Eventually.of_forall fun n ↦ by
      filter_upwards [hKi.isClosed.isOpen_compl.mem_nhds hxKi] with y hy
      exact image_eq_zero_of_notMem_tsupport (fun h ↦ hy (extension_support p K hK hKt (φ n) (hsupp n) h))

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private lemma gradient_norm_continuous (g : SmoothMetric M) (f : M → ℝ)
    (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f) :
    let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    Continuous (fun x ↦ ‖gradient f x‖) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have h := gradient_contMDiff f hf
  have hs := (h.inner_bundle h).continuous.sqrt
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using hs

/-- Smooth cutoffs around a surface point have uniformly bounded metric-gradient
L2 norm and eventually vanish on a neighborhood of every other point. -/
theorem exists_chart_cutoff_l2_sequence (g : SmoothMetric M) (p : M) :
    let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (χ : ℕ → M → ℝ) (C : ℝ≥0∞), C ≠ ⊤ ∧
      (∀ n, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ n)) ∧
      (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ n, χ n =ᶠ[𝓝 p] 1) ∧
      (∀ n, MemLp (fun x ↦ ‖gradient (χ n) x‖) 2 (riemannianVolume g)) ∧
      (∀ n, eLpNorm (fun x ↦ ‖gradient (χ n) x‖) 2 (riemannianVolume g) ≤ C) ∧
      (∀ x, x ≠ p → ∀ᶠ n in atTop, χ n =ᶠ[𝓝 x] 0) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨δ, hδ, ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := model) p).mem_nhds (mem_extChartAt_target p))
  let K := closedBall (extChartAt model p p) δ
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨D, hD, hbound⟩ := exists_chartScalarExtension_gradient_l2_bound g p K hK ht
  obtain ⟨φ, C, hC, hφ, hφ01, hφ1, hsupp, hφLp, hφbound, hφzero⟩ :=
    exists_planar_shrinking_cutoffs (extChartAt model p p)
  have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hr.eventually (gt_mem_nhds hδ))
  let χ : ℕ → M → ℝ := fun n ↦ chartScalarExtension p (φ (n + k))
  have htail (n : ℕ) : tsupport (φ (n + k)) ⊆ K :=
    (hsupp (n + k)).trans (closedBall_subset_closedBall (le_of_lt (hk (n + k) (Nat.le_add_left k n))))
  have hχ (n : ℕ) : ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ n) :=
    (contMDiff_hasCompactSupport_chartScalarExtension p (φ (n + k)) (hφ (n + k))
      (hK.of_isClosed_subset (isClosed_tsupport _) (htail n)) ((htail n).trans ht)).1
  refine ⟨χ, D * ENNReal.ofReal C, ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top,
    hχ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x
    by_cases hx : x ∈ (extChartAt model p).source
    · simpa only [χ, chartScalarExtension, indicator_of_mem hx, Function.comp_apply] using
        hφ01 (n + k) (extChartAt model p x)
    · simp only [χ, chartScalarExtension, indicator_of_notMem hx, le_refl, zero_le_one, and_self]
  · intro n
    exact extension_eventually_one p _ (hφ1 (n + k))
  · intro n
    exact (gradient_norm_continuous g _ (hχ n)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro n
    exact (hbound _ (hφ (n + k)) (htail n)).trans (mul_le_mul_right (hφbound (n + k)) D)
  · intro x hx
    apply extension_eventually_zero p x hx K hK ht (fun n ↦ φ (n + k)) htail
    intro z hz
    exact (tendsto_add_atTop_nat k).eventually (hφzero z hz)

end CriticalPoint
