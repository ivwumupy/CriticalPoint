module

public import CriticalPoint.Analysis.ChartWeakGradientGlobalization
import CriticalPoint.Geometry.SurfaceCutoffLocalizationLp
import CriticalPoint.Geometry.ChartVectorTestExtension
import CriticalPoint.Geometry.DivergenceCoordinates
import CriticalPoint.Geometry.MetricChartVolumeBochner
public import CriticalPoint.Geometry.KillingFromCoordinateProjection
import CriticalPoint.Geometry.ChartEnergyPairing
import CriticalPoint.Geometry.EndomorphismTraceSmoothness
import CriticalPoint.Geometry.HessianSmoothness
import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-!
# All-exponent localization of the given scalar weak gradient

On a compact Hausdorff smooth Borel surface with its original smooth metric,
let v be measurable and in every finite Lq, q ≥ 1, and let G be a Borel tangent
field whose metric norm is in every Lp, 1 < p < 2. The guarded surface weak
identity for v and G gives one genuine whole-plane weak gradient of every
smooth chart-supported cutoff localization of v. The same derivative belongs
to every such Lp. On any open cutoff-one patch its differential raised by the
actual coordinate metric equals the coordinates of the given G almost
everywhere. The metric bundle is literally `⟨g.toRiemannianMetric⟩`, and the
weak identity uses its Levi-Civita connection and `riemannianVolume g`.

Lift the smooth cutoff coordinate basis fields to global tangent tests. Their
metric pairings with G are measurable Lp scalars supported in the chart, so the
measurable scalar localization bound gives a planar covector A in every Lp.
Add the Euclidean cutoff differential times a localization of v with a second
cutoff equal to one near the original support. This gives a single derivative
independent of the exponent. To prove its weak identity, lift each compact
plane test after division by the positive metric density. The actual
density-divergence formula and guarded Bochner chart transport give the
Euclidean product rule. The metric Gram identity raises the resulting
covector, and the cutoff derivative vanishes on every open cutoff-one patch.

Source: Gu–Yau, `critical-points.pdf`, Proposition 4.1, p. 12, and the coordinate
Sobolev identification used in Proposition 4.4, p. 14. This reverse chart
transfer identifies the scalar gradient used in the all-exponent projection
limit assembly; no eigenfunction or limiting tensor hypothesis is needed.
-/

public section
open Bundle MeasureTheory Filter Set Matrix
open scoped Manifold ContDiff ENNReal Topology
noncomputable section
namespace CriticalPoint.SurfaceScalarWeakLocalizationLp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] in
private theorem loc_on (p : M) (u : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p u z = u ((extChartAt model p).symm z) := by
  dsimp only [chartScalarLocalization]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] in
private theorem loc_off (p : M) (u : M → ℝ) {z : Plane}
    (hz : z ∉ (extChartAt model p).target) : chartScalarLocalization p u z = 0 := by
  dsimp only [chartScalarLocalization]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y, hy⟩
  exact hz (hy ▸ y.property)

omit [MeasurableSpace M] [BorelSpace M] in
private theorem exists_cutoff (p : M) (u : M → ℝ)
    (hu : tsupport u ⊆ (extChartAt model p).source) :
    ∃ η : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ η ∧
      tsupport η ⊆ (extChartAt model p).source ∧
      ∀ x ∈ tsupport u, η =ᶠ[𝓝 x] (fun _ ↦ 1) := by
  obtain ⟨η, hzero, hone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) model
      (isOpen_extChartAt_source (I := model) p).isClosed_compl
      (isClosed_tsupport u) (disjoint_compl_left_iff_subset.mpr hu)
  refine ⟨η, η.contMDiff, ?_, fun x hx ↦ hone.filter_mono (nhds_le_nhdsSet hx)⟩
  intro x hx
  by_contra hs
  have he : (η : M → ℝ) =ᶠ[𝓝 x] 0 := hzero.filter_mono (nhds_le_nhdsSet hs)
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx

private theorem loc_memLp (g : SmoothMetric M) (p : M) (u : M → ℝ)
    (hu : Measurable u) {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤)
    (hLp : MemLp u q (riemannianVolume g))
    (hs : tsupport u ⊆ (extChartAt model p).source) :
    MemLp (chartScalarLocalization p u) q volume := by
  obtain ⟨η, hη, hηs, hηone⟩ := exists_cutoff p u hs
  have he : (fun x ↦ η x * u x) = u := by
    funext x
    by_cases hx : x ∈ tsupport u
    · rw [(hηone x hx).eq_of_nhds, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  obtain ⟨C, _, hbound, _⟩ := exists_surface_cutoff_localization_lp_bounds g p η hη hηs q hq hqt
  obtain ⟨hm, hn⟩ := hbound u hu
  rw [he] at hm hn
  exact hn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLp.eLpNorm_lt_top)

section Metric
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem norm_continuous (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    Continuous (fun x ↦ ‖X x‖) := by
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    (hX.inner_bundle hX).continuous.sqrt

variable [IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _)]

omit [BorelSpace M] [CompactSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem pair_measurable (G X : ∀ x : M, TangentSpace model x)
    (hG : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (G x : TangentBundle model M)))
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    Measurable (fun x ↦ inner ℝ (G x) (X x)) := by
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  have hc : Continuous (fun w : TangentBundle model M ↦ inner ℝ w.2 (X w.1)) :=
    continuous_id.inner_bundle (hX.continuous.comp (FiberBundle.continuous_proj Plane
      (TangentSpace model : M → Type _) : Continuous (fun w : TangentBundle model M ↦ w.1)))
  exact hc.measurable.comp hG

omit [T2Space M] in
private theorem pair_memLp (G X : ∀ x : M, TangentSpace model x)
    (hG : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (G x : TangentBundle model M)))
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)))
    {q : ℝ≥0∞} {μ : Measure M} (hLp : MemLp (fun x ↦ ‖G x‖) q μ) :
    MemLp (fun x ↦ inner ℝ (G x) (X x)) q μ := by
  have hb := (norm_continuous X hX).memLp_top_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  exact (hLp.mul hb).of_le (pair_measurable G X hG hX).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      simpa only [Pi.mul_apply, norm_mul, norm_norm] using norm_inner_le_norm (𝕜 := ℝ) (G x) (X x))

local instance surfaceScalarLocalizationMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (TangentSpace model : M → Type _) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _)] in
private theorem div_continuous (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    Continuous (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap) := by
  have hd : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap) :=
    fun x ↦ contMDiffAt_trace_endomorphism _ (leviCivita_hom_contMDiffAt X (hX x))
  exact hd.continuous

end Metric

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem undensitize_smooth (g : SmoothMetric M) (p : M) (a : Plane → ℝ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hs : tsupport a ⊆ (extChartAt model p).target) :
    ContDiff ℝ ∞ (fun z ↦ a z / metricDensity g p z) ∧
      HasCompactSupport (fun z ↦ a z / metricDensity g p z) ∧
      tsupport (fun z ↦ a z / metricDensity g p z) ⊆ (extChartAt model p).target := by
  have hsupport : tsupport (fun z ↦ a z / metricDensity g p z) ⊆ tsupport a := by
    apply closure_mono
    intro z hz hzero
    exact hz (by simp only [hzero, zero_div])
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hc.mono' ((subset_tsupport _).trans hsupport), hsupport.trans hs⟩
  intro z
  by_cases hz : z ∈ tsupport a
  · exact (ha.contDiffAt).div
      ((metricDensity_pos_and_contDiffOn g p).2.contDiffAt
        ((isOpen_extChartAt_target (I := model) p).mem_nhds (hs hz)))
      ((metricDensity_pos_and_contDiffOn g p).1 z (hs hz)).ne'
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
    simp only [hw, zero_div, Pi.zero_apply]

private theorem integrable_mul_test {w : Plane → ℝ} {q : ℝ≥0∞}
    (hw : MemLp w q volume) (hq : 1 ≤ q)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    Integrable (fun z ↦ w z * ψ z) volume := by
  simpa only [smul_eq_mul, mul_comm] using
    ψ.integrable_smul ((hw.locallyIntegrable hq).locallyIntegrableOn _)

private theorem trace_fderiv_smul (a : Plane → ℝ) (ha : Differentiable ℝ a) (b z : Plane) :
    LinearMap.trace ℝ Plane (fderiv ℝ (fun w ↦ a w • b) z).toLinearMap =
      fderiv ℝ a z b := by
  rw [fderiv_smul_const (ha z)]
  exact LinearMap.trace_smulRight _ _

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem raise_pairing (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (G : TangentSpace model ((extChartAt model p).symm z)) (D : Plane)
    (hD : ∀ b, inner ℝ D b = g.inner ((extChartAt model p).symm z) G
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) b)) :
    canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane D) =
      (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z) G := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  have hd (j : Fin 2) : (InnerProductSpace.toDual ℝ Plane D) (EuclideanSpace.single j 1) =
      inner ℝ G (coordinateFrame p j x) := hD _
  have hraise : coordinateMetricInverse g p z *ᵥ
      (fun j ↦ (InnerProductSpace.toDual ℝ Plane D) (EuclideanSpace.single j 1)) =
      fun i ↦ (τ.continuousLinearMapAt ℝ x G) i := by
    simp_rw [hd]
    rw [← chartEnergy_metric_mulVec g p hz G, Matrix.mulVec_mulVec,
      coordinateMetricInverse_mul_metric g p hz, Matrix.one_mulVec]
    rfl
  rw [canonicalMetricGradient]
  have hrepr := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (τ.continuousLinearMapAt ℝ x G)
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, ← hraise,
    Matrix.mulVec, dotProduct] using hrepr

end CriticalPoint.SurfaceScalarWeakLocalizationLp

namespace CriticalPoint
open SurfaceScalarWeakLocalizationLp
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- Every smooth chart-supported localization of a scalar with the given global
weak metric gradient has one Euclidean weak gradient in all source Lp spaces.
On every open cutoff-one patch, raising its differential recovers the given
metric gradient's actual tangent coordinates. -/
theorem exists_surface_scalar_weak_gradient_localization_lp (g : SmoothMetric M) :
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (v : M → ℝ) (G : ∀ x : M, TangentSpace model x),
    Measurable v →
    @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (G x : TangentBundle model M)) →
    (∀ q : ℝ, 1 ≤ q → MemLp v (ENNReal.ofReal q) (riemannianVolume g)) →
    (∀ r : ℝ, 1 < r → r < 2 →
      MemLp (fun x ↦ ‖G x‖) (ENNReal.ofReal r) (riemannianVolume g)) →
    (∀ X : ∀ x : M, TangentSpace model x,
      ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
      Integrable (fun x ↦ v x * LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap)
        (riemannianVolume g) ∧
      Integrable (fun x ↦ inner ℝ (G x) (X x)) (riemannianVolume g) ∧
      (∫ x, v x * LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
        ∂riemannianVolume g) = -(∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g)) →
    ∀ (p : M) (χ : C^∞⟮model, M; ℝ⟯),
      tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source →
      let V := chartScalarLocalization p (fun x ↦ χ x * v x)
      ∃ D : Plane → Plane,
        (∀ r : ℝ, 1 < r → r < 2 → MemLp D (ENNReal.ofReal r) volume) ∧
        (∀ (b : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
          (∫ z, V z * fderiv ℝ (ψ : Plane → ℝ) z b) =
            -(∫ z, inner ℝ (D z) b * ψ z)) ∧
        ∀ Ω : TopologicalSpace.Opens Plane,
          IsCompact (closure (Ω : Set Plane)) →
          closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
          (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
          ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
            canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (D z)) =
              (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
                ((extChartAt model p).symm z) (G ((extChartAt model p).symm z)) := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have _continuous : IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _) :=
    inferInstanceAs (let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _))
  intro v G hvm hGm hvLp hGLp hweak p χ hχs
  dsimp only
  let e := extChartAt model p
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let κ := chartScalarLocalization p χ
  let V := chartScalarLocalization p (fun x ↦ χ x * v x)
  obtain ⟨hκ, hκc, hκs⟩ := contDiff_hasCompactSupport_chartScalarLocalization p χ
    χ.contMDiff (HasCompactSupport.of_compactSpace _) hχs
  have hbase {x : M} (hx : x ∈ e.source) : x ∈ τ.baseSet := by
    simpa only [e, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  let b (i : Fin 2) : Plane := EuclideanSpace.single i 1
  have hY (i : Fin 2) := exists_chart_vector_test_extension g p (fun z ↦ κ z • b i)
    (hκ.smul contDiff_const) hκc.smul_right
    ((tsupport_smul_subset_left (f := κ) (g := fun _ ↦ b i)).trans hκs)
  choose Y hYm _hYc hYs _hYzero hYcoord _hYderiv using hY
  let A : Plane → Plane := fun z ↦ ∑ i : Fin 2,
    chartScalarLocalization p (fun x ↦ inner ℝ (G x) (Y i x)) z • b i
  have hAlp (r : ℝ) (hr : 1 < r) (hr2 : r < 2) : MemLp A (ENNReal.ofReal r) volume := by
    apply memLp_finsetSum
    intro i _
    have hsi : tsupport (fun x ↦ inner ℝ (G x) (Y i x)) ⊆ e.source := by
      apply Subset.trans ?_ (hYs i)
      apply closure_mono
      intro x hx hn
      exact hx (by simp only [norm_eq_zero.mp hn, inner_zero_right])
    have hloc := loc_memLp g p _ (pair_measurable G (Y i) hGm (hYm i))
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le) ENNReal.ofReal_ne_top
      (pair_memLp G (Y i) hGm (hYm i) (hGLp r hr hr2)) hsi
    exact hloc.smul (memLp_top_const (b i))
  have hAon (z : Plane) (hz : z ∈ e.target) (a : Plane) :
      inner ℝ (A z) a = κ z * inner ℝ (G (e.symm z)) (τ.symmL ℝ (e.symm z) a) := by
    have hYi (i : Fin 2) : Y i (e.symm z) = κ z • τ.symmL ℝ (e.symm z) (b i) := by
      rw [← τ.symmL_continuousLinearMapAt (R := ℝ) (hbase (e.map_target hz)) (Y i (e.symm z)),
        hYcoord i z hz, map_smul]
    dsimp only [A]
    simp only [sum_inner, real_inner_smul_left, loc_on p _ hz]
    have hb : (∑ i : Fin 2, inner ℝ (b i) a • b i) = a := by
      simpa only [b, EuclideanSpace.inner_single_left, map_one, one_mul, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr a
    calc
      _ = κ z * inner ℝ (G (e.symm z))
          (τ.symmL ℝ (e.symm z) (∑ i : Fin 2, inner ℝ (b i) a • b i)) := by
        simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change inner ℝ (G (e.symm z)) (Y i (e.symm z)) * inner ℝ (b i) a = _
        rw [hYi, real_inner_smul_right]
        ring
      _ = _ := by rw [hb]
  have hAoff (z : Plane) (hz : z ∉ e.target) : A z = 0 := by
    simp only [A, loc_off p _ hz, zero_smul, Finset.sum_const_zero]
  obtain ⟨η, hη, hηs, hηone⟩ := exists_cutoff p (χ : M → ℝ) hχs
  let W := chartScalarLocalization p (fun x ↦ η x * v x)
  have hWlp (r : ℝ) (hr : 1 ≤ r) : MemLp W (ENNReal.ofReal r) volume := by
    obtain ⟨C, _, hb, _⟩ := exists_surface_cutoff_localization_lp_bounds g p η hη hηs
      (ENNReal.ofReal r) (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr) ENNReal.ofReal_ne_top
    exact (hb v hvm).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hvLp r hr).eLpNorm_lt_top)
  have hWderiv (z : Plane) (hz : z ∈ e.target) (a : Plane) :
      W z * fderiv ℝ κ z a = v (e.symm z) * fderiv ℝ κ z a := by
    by_cases hc : e.symm z ∈ tsupport (χ : M → ℝ)
    · rw [show W z = η (e.symm z) * v (e.symm z) from loc_on p _ hz, (hηone _ hc).eq_of_nhds, one_mul]
    · have hnot : z ∉ tsupport κ := by
        obtain ⟨_, _, hs⟩ := chartScalarLocalization_fixedSupport p (χ : M → ℝ)
          (HasCompactSupport.of_compactSpace _) hχs
        intro h
        have hh := hs (fun _ ↦ 1)
        simp only [mul_one] at hh
        have hi : z ∈ e '' tsupport (χ : M → ℝ) := hh h
        obtain ⟨x, hx, heq⟩ := hi
        exact hc (by simpa only [← heq, e.left_inv (hχs hx)] using hx)
      rw [fderiv_of_notMem_tsupport ℝ hnot, _root_.zero_apply, mul_zero, mul_zero]
  let R : Plane → Plane := fun z ↦ (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ κ z)
  have hRtop : MemLp R ⊤ volume := by
    apply Continuous.memLp_top_of_hasCompactSupport
    · exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
        (hκ.continuous_fderiv (by simp))
    · exact (hκc.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ Plane).symm) (by simp)
  let D : Plane → Plane := fun z ↦ A z + W z • R z
  have hDlp (r : ℝ) (hr : 1 < r) (hr2 : r < 2) : MemLp D (ENNReal.ofReal r) volume :=
    (hAlp r hr hr2).add ((hWlp r hr.le).smul hRtop)
  have hDinner (z a : Plane) : inner ℝ (D z) a = inner ℝ (A z) a + W z * fderiv ℝ κ z a := by
    simp only [D, inner_add_left, real_inner_smul_left, R, InnerProductSpace.toDual_symm_apply]
  refine ⟨D, hDlp, ?_, ?_⟩
  · intro a ψ
    let ξ : Plane → Plane := fun z ↦ (κ z * ψ z / metricDensity g p z) • a
    obtain ⟨hquot, hquotc, hquots⟩ := undensitize_smooth g p (fun z ↦ κ z * ψ z)
      (hκ.mul ψ.contDiff) hκc.mul_right
      ((tsupport_mul_subset_left (f := κ) (g := (ψ : Plane → ℝ))).trans hκs)
    obtain ⟨X, hX, _hXc, hXs, hXzero, hXcoord, _hXderiv⟩ :=
      exists_chart_vector_test_extension g p ξ (hquot.smul contDiff_const) hquotc.smul_right
        ((tsupport_smul_subset_left (f := fun z ↦ κ z * ψ z / metricDensity g p z)
          (g := fun _ ↦ a)).trans hquots)
    obtain ⟨hPi, hQi, hPQ⟩ := hweak X hX
    let P : M → ℝ := fun x ↦ v x * LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
    let Q : M → ℝ := fun x ↦ inner ℝ (G x) (X x)
    let L : Plane → ℝ := fun z ↦ V z * fderiv ℝ (ψ : Plane → ℝ) z a
    let F : Plane → ℝ := fun z ↦ W z * fderiv ℝ κ z a * ψ z
    let B : Plane → ℝ := fun z ↦ inner ℝ (A z) a * ψ z
    have hVlp : MemLp V 1 volume := by
      obtain ⟨C, _, hb, _⟩ := exists_surface_cutoff_localization_lp_bounds g p χ χ.contMDiff hχs
        1 le_rfl (by simp)
      apply (hb v hvm).2.trans_lt
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simpa using (hvLp 1 le_rfl).eLpNorm_lt_top)
    have hLi : Integrable L volume := by
      simpa only [TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) (k := ⊤) ψ le_top] using
        integrable_mul_test hVlp le_rfl
          (TestFunction.lineDerivCLM ℝ a ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤)
    have hFi : Integrable F volume := by
      have hdtop : MemLp (fun z ↦ fderiv ℝ κ z a) ⊤ volume :=
        ((hκ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
          (hκc.fderiv_apply ℝ a) volume
      have hw1 : MemLp W 1 volume := by simpa using hWlp 1 le_rfl
      exact integrable_mul_test (hw1.mul hdtop) le_rfl ψ
    have hBi : Integrable B volume := by
      have hi : MemLp (fun z ↦ inner ℝ (A z) a) (ENNReal.ofReal (3 / 2 : ℝ)) volume := by
        simpa only [innerSL_apply_apply, real_inner_comm] using
          (hAlp (3/2) (by norm_num) (by norm_num)).continuousLinearMap_comp (innerSL ℝ a)
      exact integrable_mul_test hi (by norm_num) ψ
    have hP (z : Plane) (hz : z ∈ e.target) :
        metricDensity g p z * P (e.symm z) = L z + F z := by
      have hfield : densitizedChartField g p X =ᶠ[𝓝 z] (fun w ↦ (κ w * ψ w) • a) := by
        filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
        have hval : densitizedChartField g p X w = metricDensity g p w •
            τ.continuousLinearMapAt ℝ (e.symm w) (X (e.symm w)) := by
          dsimp only [densitizedChartField]
          exact Subtype.val_injective.extend_apply _ _ ⟨w, hw⟩
        rw [hval, hXcoord w hw]
        change metricDensity g p w • ((κ w * ψ w / metricDensity g p w) • a) = _
        rw [smul_smul, mul_div_cancel₀ _ ((metricDensity_pos_and_contDiffOn g p).1 w hw).ne']
      have hd := metricDensity_mul_trace_covariantDerivative g p X hz
        (hX.mdifferentiable (by simp) (e.symm z))
      rw [hfield.fderiv_eq, trace_fderiv_smul _ ((hκ.mul ψ.contDiff).differentiable (by simp))] at hd
      have hdprod : fderiv ℝ (fun w ↦ κ w * ψ w) z a =
          κ z * fderiv ℝ (ψ : Plane → ℝ) z a + ψ z * fderiv ℝ κ z a := by
        rw [fderiv_fun_mul (hκ.differentiable (by simp) z) (ψ.contDiff.differentiable (by simp) z)]
        rfl
      rw [hdprod] at hd
      change metricDensity g p z * (v (e.symm z) * _) =
        V z * fderiv ℝ (ψ : Plane → ℝ) z a + W z * fderiv ℝ κ z a * ψ z
      rw [mul_left_comm, hd, hWderiv z hz]
      rw [show V z = χ (e.symm z) * v (e.symm z) from loc_on p _ hz,
        show κ z = χ (e.symm z) from loc_on p _ hz]
      ring
    have hQ (z : Plane) (hz : z ∈ e.target) :
        metricDensity g p z * Q (e.symm z) = B z := by
      have hx : X (e.symm z) = (κ z * ψ z / metricDensity g p z) •
          τ.symmL ℝ (e.symm z) a := by
        rw [← τ.symmL_continuousLinearMapAt (R := ℝ) (hbase (e.map_target hz)) (X (e.symm z)),
          hXcoord z hz]
        exact map_smul _ _ _
      dsimp only [Q, B]
      rw [hx, real_inner_smul_right, hAon z hz]
      have hρ := ((metricDensity_pos_and_contDiffOn g p).1 z hz).ne'
      field_simp
    have hPzero (x : M) (hx : x ∉ e.source) : P x = 0 := by
      have hxs : x ∉ tsupport (fun y : M ↦ ‖X y‖) := fun hs ↦ hx (hXs hs)
      have hnorm : (fun y : M ↦ ‖X y‖) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxs
      have hzero : ∀ᶠ y in 𝓝 x, X y = (0 : TangentSpace model y) := by
        filter_upwards [hnorm] with y hy
        exact norm_eq_zero.mp hy
      have hcov : CovariantDerivative.leviCivitaConnection model M X x =
          CovariantDerivative.leviCivitaConnection model M 0 x :=
        (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (hX.mdifferentiableAt (by simp)) (mdifferentiableAt_zeroSection ..) Filter.univ_mem hzero
      dsimp only [P]
      rw [hcov, (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.zero]
      simp
    have hQzero (x : M) (hx : x ∉ e.source) : Q x = 0 := by
      dsimp only [Q]
      rw [hXzero x hx, inner_zero_right]
    have hvol : (riemannianVolume g).restrict e.source = metricChartVolume g p :=
      (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
    have hPc : Integrable P (metricChartVolume g p) := by
      rw [← hvol]
      exact hPi.restrict
    have hQc : Integrable Q (metricChartVolume g p) := by
      rw [← hvol]
      exact hQi.restrict
    have hPm : Measurable P := hvm.mul (div_continuous X hX).measurable
    have hQm : Measurable Q := pair_measurable G X hGm hX
    have hT : MeasurableSet e.target := (isOpen_extChartAt_target (I := model) p).measurableSet
    have hLzero (z : Plane) (hz : z ∉ e.target) : L z + F z = 0 := by
      have hd : fderiv ℝ κ z = 0 := fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (hκs h))
      simp only [L, F, V, loc_off p _ hz, hd, _root_.zero_apply, mul_zero, zero_mul, add_zero]
    have hBzero (z : Plane) (hz : z ∉ e.target) : B z = 0 := by
      simp only [B, hAoff z hz, inner_zero_left, zero_mul]
    have hPint : (∫ x, P x ∂riemannianVolume g) = ∫ z, L z + F z := by
      calc
        _ = ∫ x, P x ∂metricChartVolume g p := by
          rw [← hvol]
          exact (setIntegral_eq_integral_of_forall_compl_eq_zero hPzero).symm
        _ = ∫ z in e.target, metricDensity g p z * P (e.symm z) :=
          (integral_metricChartVolume g p P hPm hPc).2
        _ = ∫ z in e.target, L z + F z := setIntegral_congr_fun hT hP
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hLzero
    have hQint : (∫ x, Q x ∂riemannianVolume g) = ∫ z, B z := by
      calc
        _ = ∫ x, Q x ∂metricChartVolume g p := by
          rw [← hvol]
          exact (setIntegral_eq_integral_of_forall_compl_eq_zero hQzero).symm
        _ = ∫ z in e.target, metricDensity g p z * Q (e.symm z) :=
          (integral_metricChartVolume g p Q hQm hQc).2
        _ = ∫ z in e.target, B z := setIntegral_congr_fun hT hQ
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hBzero
    change (∫ x, P x ∂riemannianVolume g) = -(∫ x, Q x ∂riemannianVolume g) at hPQ
    rw [hPint, hQint, integral_add hLi hFi] at hPQ
    have heq : (fun z ↦ inner ℝ (D z) a * ψ z) = fun z ↦ B z + F z := by
      funext z
      simp only [hDinner, add_mul, B, F]
    change (∫ z, L z) = -(∫ z, inner ℝ (D z) a * ψ z)
    rw [heq, integral_add hBi hFi]
    linarith
  · intro Ω _hΩc hΩs hχone
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    have hzt : z ∈ e.target := hΩs (subset_closure hz)
    apply raise_pairing g p hzt (G (e.symm z)) (D z)
    intro a
    have hκone : κ =ᶠ[𝓝 z] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [Ω.isOpen.mem_nhds hz] with w hw
      change chartScalarLocalization p χ w = 1
      rw [loc_on p _ (hΩs (subset_closure hw)), hχone w hw]
    rw [hDinner, hκone.fderiv_eq, fderiv_const_apply, _root_.zero_apply, mul_zero, add_zero,
      hAon z hzt, hκone.eq_of_nhds, one_mul]
    rfl

end CriticalPoint
