module

public import CriticalPoint.Geometry.Surface
public import CriticalPoint.Geometry.RiemannianVolume
public import CriticalPoint.Geometry.RiemannianDivergence
public import CriticalPoint.Geometry.ChartScalarLocalization
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import CriticalPoint.Geometry.SurfaceCutoffLocalizationLp
import CriticalPoint.Geometry.CompactChartCotangentLift
import CriticalPoint.Geometry.DivergenceCoordinates
import CriticalPoint.Geometry.EndomorphismTraceSmoothness
import CriticalPoint.Geometry.HessianSmoothness
import CriticalPoint.Geometry.MetricChartVolumeBochner
import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.Tactic

/-!
# Transport of a chart weak gradient to the surface

On a compact Hausdorff smooth Borel surface with its original smooth metric,
a measurable L3/2 scalar whose closed support lies in one true chart inherits
a global weak gradient from an L3/2 Euclidean weak gradient of its literal
zero-extended chart localization. The constructed tangent section is Borel,
its actual metric norm is in L3/2 for `riemannianVolume g`, and the weak identity
against every smooth tangent test includes both integrability guards. All
metric constructions use literally the bundle `⟨g.toRiemannianMetric⟩`.

The planar weak gradient vanishes almost everywhere off the scalar support.
Choose a Borel representative with that support, then apply
`exists_compact_chart_cotangent_lift` for its metric dual and L3/2 estimate.
Finite orthonormal expansion turns constant-direction weak tests into compact
smooth vector tests. A smooth cutoff equal to one near the scalar support
makes each densitized coordinate tangent test compact. The actual metric
chart volume formula and density-divergence identity transport its weak
identity, and Levi-Civita locality removes the cutoff. Compactness bounds the
smooth tests and their divergences, proving the two integrability guards.
The scalar localization estimate is valid for measurable inputs.

Source: the coordinate identification of Sobolev gradients used in Gu–Yau,
`critical-points.pdf`, Proposition 4.1, p. 12. This is the single-chart L3/2
transfer used by finite-partition globalization; the paper's all-exponent
weak compactness and strong convergence are separate assembly results.
-/

public section
open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff ENNReal Topology
noncomputable section
namespace CriticalPoint.ChartWeakGradientGlobalization

private theorem weak_gradient_zero_off_tsupport {u : Plane → ℝ} {H : Plane → Plane}
    (hH : MemLp H (3 / 2) volume)
    (hweak : ∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, u z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, inner ℝ (H z) a * ψ z)) :
    ∀ᵐ z ∂volume, z ∉ tsupport u → H z = 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hcoords (i : Fin 2) : ∀ᵐ z ∂volume, z ∉ tsupport u → inner ℝ (H z) (b i) = 0 := by
    have hHi : MemLp (fun z ↦ inner ℝ (H z) (b i)) (3 / 2) volume := by
      simpa only [innerSL_apply_apply, real_inner_comm] using
        hH.continuousLinearMap_comp (innerSL ℝ (b i))
    apply (isClosed_tsupport u).isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hHi.locallyIntegrable (by
        rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
        norm_num)).locallyIntegrableOn _)
    intro κ hκ hκc hκs
    let ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ :=
      ⟨κ, hκ, hκc, subset_univ _⟩
    have hleft : (∫ z, u z * fderiv ℝ (ψ : Plane → ℝ) z (b i)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [] with z
      change u z * fderiv ℝ (ψ : Plane → ℝ) z (b i) = 0
      by_cases hz : z ∈ tsupport u
      · have hκz : z ∉ tsupport κ := fun h ↦ hκs h hz
        change u z * fderiv ℝ κ z (b i) = 0
        rw [fderiv_of_notMem_tsupport ℝ hκz, zero_apply, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    have hz : (∫ z, inner ℝ (H z) (b i) * ψ z) = 0 :=
      neg_eq_zero.mp ((hweak (b i) ψ).symm.trans hleft)
    change (∫ z, inner ℝ (H z) (b i) * κ z) = 0 at hz
    simpa only [smul_eq_mul, mul_comm] using hz
  filter_upwards [ae_all_iff.mpr hcoords] with z hz
  intro hzu
  ext i
  change H z i = 0
  have hi := hz i hzu
  rw [real_inner_comm, EuclideanSpace.basisFun_inner] at hi
  exact hi

private theorem exists_borel_supported_weak_gradient {u : Plane → ℝ} {H : Plane → Plane}
    (hH : MemLp H (3 / 2) volume)
    (hweak : ∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, u z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, inner ℝ (H z) a * ψ z)) :
    ∃ H' : Plane → Plane, Measurable H' ∧ MemLp H' (3 / 2) volume ∧
      tsupport H' ⊆ tsupport u ∧
      ∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
        (∫ z, u z * fderiv ℝ (ψ : Plane → ℝ) z a) =
          -(∫ z, inner ℝ (H' z) a * ψ z) := by
  classical
  let H' := (tsupport u).indicator (hH.aestronglyMeasurable.mk H)
  have heq : H =ᵐ[volume] H' := by
    filter_upwards [hH.aestronglyMeasurable.ae_eq_mk,
      weak_gradient_zero_off_tsupport hH hweak] with z hz hzero
    by_cases hu : z ∈ tsupport u
    · simpa only [H', indicator_of_mem hu] using hz
    · simp only [H', indicator_of_notMem hu, hzero hu]
  refine ⟨H', hH.aestronglyMeasurable.measurable_mk.indicator (isClosed_tsupport u).measurableSet,
    hH.ae_eq heq, ?_, ?_⟩
  · apply closure_minimal _ (isClosed_tsupport u)
    intro z hz
    by_contra hu
    exact hz (indicator_of_notMem hu _)
  · intro a ψ
    rw [hweak a ψ]
    congr 1
    apply integral_congr_ae
    filter_upwards [heq] with z hz
    rw [hz]

private def component (a : Plane)
    (V : TestFunction (⊤ : TopologicalSpace.Opens Plane) Plane ⊤) :
    TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ :=
  TestFunction.postcompCLM (innerSL ℝ a) V

private theorem component_apply (a : Plane)
    (V : TestFunction (⊤ : TopologicalSpace.Opens Plane) Plane ⊤) (z : Plane) :
    component a V z = inner ℝ a (V z) := by
  simp only [component, TestFunction.postcompCLM_apply, Function.comp_apply, innerSL_apply_apply]

private theorem component_fderiv (a : Plane)
    (V : TestFunction (⊤ : TopologicalSpace.Opens Plane) Plane ⊤) (z v : Plane) :
    fderiv ℝ (component a V : Plane → ℝ) z v =
      inner ℝ a (fderiv ℝ (V : Plane → Plane) z v) := by
  have hV : DifferentiableAt ℝ (V : Plane → Plane) z :=
    V.contDiff.differentiable (by simp) z
  have h := (innerSL ℝ a).hasFDerivAt.comp z hV.hasFDerivAt
  have heq : (component a V : Plane → ℝ) = (innerSL ℝ a) ∘ (V : Plane → Plane) := rfl
  rw [heq, h.fderiv]
  rfl

private theorem integrable_mul_test {w : Plane → ℝ}
    (hw : MemLp w (3 / 2) volume)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    Integrable (fun z ↦ w z * ψ z) volume := by
  have hl : LocallyIntegrableOn w (⊤ : TopologicalSpace.Opens Plane) volume :=
    (hw.locallyIntegrable (by
        rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
        norm_num)).locallyIntegrableOn _
  simpa only [smul_eq_mul, mul_comm] using ψ.integrable_smul hl

private theorem planar_weak_gradient_vector_test {u : Plane → ℝ} {H : Plane → Plane}
    (hu : MemLp u (3 / 2) volume) (hH : MemLp H (3 / 2) volume)
    (hweak : ∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, u z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, inner ℝ (H z) a * ψ z))
    (V : TestFunction (⊤ : TopologicalSpace.Opens Plane) Plane ⊤) :
    Integrable (fun z ↦ u z *
      LinearMap.trace ℝ Plane (fderiv ℝ (V : Plane → Plane) z).toLinearMap) volume ∧
    Integrable (fun z ↦ inner ℝ (H z) (V z)) volume ∧
    (∫ z, u z * LinearMap.trace ℝ Plane (fderiv ℝ (V : Plane → Plane) z).toLinearMap) =
      -(∫ z, inner ℝ (H z) (V z)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have htrace (z : Plane) :
      LinearMap.trace ℝ Plane (fderiv ℝ (V : Plane → Plane) z).toLinearMap =
        ∑ i, fderiv ℝ (component (b i) V : Plane → ℝ) z (b i) := by
    simp only [component_fderiv]
    exact LinearMap.trace_eq_sum_inner _ b
  have hinner (z : Plane) :
      (∑ i, inner ℝ (H z) (b i) * component (b i) V z) = inner ℝ (H z) (V z) := by
    simp only [component_apply]
    exact b.sum_inner_mul_inner (H z) (V z)
  have hLi (i : Fin 2) :
      Integrable (fun z ↦ u z * fderiv ℝ (component (b i) V : Plane → ℝ) z (b i)) volume := by
    simpa only [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) (k := ⊤) (component (b i) V) le_top] using
        integrable_mul_test hu
          (TestFunction.lineDerivCLM ℝ (b i) (component (b i) V) :
            TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤)
  have hRi (i : Fin 2) :
      Integrable (fun z ↦ inner ℝ (H z) (b i) * component (b i) V z) volume := by
    apply integrable_mul_test
    simpa only [innerSL_apply_apply, real_inner_comm] using
      hH.continuousLinearMap_comp (innerSL ℝ (b i))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [htrace, Finset.mul_sum] using
      integrable_finsetSum Finset.univ (fun i _ ↦ hLi i)
  · simpa only [hinner] using integrable_finsetSum Finset.univ (fun i _ ↦ hRi i)
  · simp_rw [htrace, Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hLi i)]
    simp_rw [hweak]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ (fun i _ ↦ hRi i)]
    simp only [hinner]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] in
private theorem exists_chart_cutoff (p : M) (u : M → ℝ)
    (hu : tsupport u ⊆ (extChartAt model p).source) :
    ∃ χ : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ χ ∧
      tsupport χ ⊆ (extChartAt model p).source ∧
      ∀ x ∈ tsupport u, χ =ᶠ[𝓝 x] (fun _ ↦ 1) := by
  obtain ⟨χ, hzero, hone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) model
      (isOpen_extChartAt_source (I := model) p).isClosed_compl
      (isClosed_tsupport u) (disjoint_compl_left_iff_subset.mpr hu)
  refine ⟨χ, χ.contMDiff, ?_, fun x hx ↦ hone.filter_mono (nhds_le_nhdsSet hx)⟩
  intro x hx
  by_contra hs
  have he : (χ : M → ℝ) =ᶠ[𝓝 x] 0 := hzero.filter_mono (nhds_le_nhdsSet hs)
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx

private theorem one_le_three_halves : (1 : ℝ≥0∞) ≤ 3 / 2 := by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num

private theorem localized_memLp (g : SmoothMetric M) (p : M) (u : M → ℝ)
    (hu : Measurable u) (hLp : MemLp u (3 / 2) (riemannianVolume g))
    (hs : tsupport u ⊆ (extChartAt model p).source) :
    MemLp (chartScalarLocalization p u) (3 / 2) volume := by
  obtain ⟨χ, hχ, hχs, hχone⟩ := exists_chart_cutoff p u hs
  have he : (fun x ↦ χ x * u x) = u := by
    funext x
    by_cases hx : x ∈ tsupport u
    · rw [(hχone x hx).eq_of_nhds, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  obtain ⟨C, _, hbound, _⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hχs
    (3 / 2) one_le_three_halves (by finiteness)
  obtain ⟨_hm, hnorm⟩ := hbound u hu
  rw [he] at hnorm
  exact hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLp.eLpNorm_lt_top)

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] in
private theorem localization_on_target (p : M) (u : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p u z = u ((extChartAt model p).symm z) := by
  dsimp only [chartScalarLocalization]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] in
private theorem localization_off_target (p : M) (u : M → ℝ) {z : Plane}
    (hz : z ∉ (extChartAt model p).target) : chartScalarLocalization p u z = 0 := by
  dsimp only [chartScalarLocalization]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y, hy⟩
  exact hz (hy ▸ y.property)

section Riemannian
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem tangent_norm_continuous (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    Continuous (fun x ↦ ‖X x‖) := by
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    (hX.inner_bundle hX).continuous.sqrt

omit [BorelSpace M] [CompactSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem tangent_pairing_measurable
    [IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _)] (G X : ∀ x : M, TangentSpace model x)
    (hG : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (G x : TangentBundle model M)))
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    Measurable (fun x ↦ inner ℝ (G x) (X x)) := by
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  have hcont : Continuous (fun w : TangentBundle model M ↦ inner ℝ w.2 (X w.1)) :=
    continuous_id.inner_bundle (hX.continuous.comp (FiberBundle.continuous_proj Plane (TangentSpace model : M → Type _) :
      Continuous (fun w : TangentBundle model M ↦ w.1)))
  exact hcont.measurable.comp hG

local instance chartWeakGradientGlobalizationMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (TangentSpace model : M → Type _) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem divergence_continuous (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    Continuous (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap) := by
  have hd : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap) :=
    fun x ↦ contMDiffAt_trace_endomorphism _ (leviCivita_hom_contMDiffAt X (hX x))
  exact hd.continuous

end Riemannian

end CriticalPoint.ChartWeakGradientGlobalization

namespace CriticalPoint
open ChartWeakGradientGlobalization

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- A measurable scalar supported in one true chart with an L3/2 Euclidean
weak gradient has a Borel global metric L3/2 weak gradient, including both
integrability guards for testing the actual Levi-Civita divergence. -/
theorem exists_global_weak_gradient_of_chart_localization (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    ∀ (p : M) (u : M → ℝ), Measurable u →
      MemLp u (3 / 2) (riemannianVolume g) →
      tsupport u ⊆ (extChartAt model p).source →
      (∃ H : Plane → Plane, MemLp H (3 / 2) volume ∧
        ∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
          (∫ z, chartScalarLocalization p u z * fderiv ℝ (ψ : Plane → ℝ) z a) =
            -(∫ z, inner ℝ (H z) a * ψ z)) →
      ∃ G : ∀ x : M, TangentSpace model x,
        @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
          (fun x ↦ (G x : TangentBundle model M)) ∧
        MemLp (fun x ↦ ‖G x‖) (3 / 2) (riemannianVolume g) ∧
        ∀ X : ∀ x : M, TangentSpace model x,
          ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
          Integrable (fun x ↦ u x * LinearMap.trace ℝ (TangentSpace model x)
            (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap)
            (riemannianVolume g) ∧
          Integrable (fun x ↦ inner ℝ (G x) (X x)) (riemannianVolume g) ∧
          (∫ x, u x * LinearMap.trace ℝ (TangentSpace model x)
            (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
            ∂riemannianVolume g) = -(∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g) := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have _continuous : IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _) :=
    inferInstanceAs (let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _))
  intro p u hu huLp hus hweak
  let e := extChartAt model p
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let K : Set Plane := e '' tsupport u
  obtain ⟨hK, hKt, hLs⟩ := chartScalarLocalization_fixedSupport p u
    (HasCompactSupport.of_compactSpace u) hus
  have hLocs : tsupport (chartScalarLocalization p u) ⊆ K := by
    simpa only [mul_one] using hLs (fun _ ↦ 1)
  obtain ⟨H₀, hH₀, hw₀⟩ := hweak
  obtain ⟨H, hHm, hHLp, hHs, hweak⟩ := exists_borel_supported_weak_gradient hH₀ hw₀
  obtain ⟨G, hGm, hGLp, hGzero, hpair⟩ :=
    exists_compact_chart_cotangent_lift g p K hK hKt H hHm hHLp (hHs.trans hLocs)
  have hGsupport (x : M) (hx : x ∉ tsupport u) : G x = 0 := by
    by_cases hxs : x ∈ e.source
    · have heK : e x ∉ K := by
        rintro ⟨y, hy, heq⟩
        have hyx : y = x := by
          simpa only [e.left_inv (hus hy), e.left_inv hxs] using congrArg e.symm heq
        exact hx (hyx ▸ hy)
      have hHzero : H (e x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz ↦ heK (hLocs (hHs hz)))
      apply ext_inner_right ℝ
      intro v
      rw [hpair x hxs v, hHzero, inner_zero_left, inner_zero_left]
    · exact hGzero x hxs
  obtain ⟨χ, hχ, hχs, hχone⟩ := exists_chart_cutoff p u hus
  have huPlane : MemLp (chartScalarLocalization p u) (3 / 2) volume :=
    localized_memLp g p u hu huLp hus
  have hrestriction : (riemannianVolume g).restrict e.source = metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have htarget : MeasurableSet e.target := (isOpen_extChartAt_target (I := model) p).measurableSet
  refine ⟨G, hGm, hGLp, ?_⟩
  intro X hX
  let d : M → ℝ := fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
    (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
  have hd : Continuous d := divergence_continuous X hX
  have hLi : Integrable (fun x ↦ u x * d x) (riemannianVolume g) :=
    (huLp.mul (hd.memLp_top_of_hasCompactSupport (μ := riemannianVolume g) (HasCompactSupport.of_compactSpace d))).integrable
      one_le_three_halves
  have hRm : Measurable (fun x ↦ inner ℝ (G x) (X x)) := tangent_pairing_measurable G X hGm hX
  have hRi : Integrable (fun x ↦ inner ℝ (G x) (X x)) (riemannianVolume g) := by
    have hnorm : Integrable (fun x ↦ ‖G x‖ * ‖X x‖) (riemannianVolume g) :=
      (hGLp.mul ((tangent_norm_continuous X hX).memLp_top_of_hasCompactSupport (μ := riemannianVolume g)
        (HasCompactSupport.of_compactSpace _))).integrable one_le_three_halves
    exact hnorm.mono' hRm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ norm_inner_le_norm (G x) (X x))
  refine ⟨hLi, hRi, ?_⟩
  let Y : ∀ x : M, TangentSpace model x := fun x ↦ χ x • X x
  have hY : ContMDiff model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M)) :=
    hχ.smul_section hX
  have hYsupp : tsupport (fun x ↦ ‖Y x‖) ⊆ tsupport χ := by
    apply closure_mono
    intro x hx hzero
    exact hx (by simp only [Y, hzero, zero_smul, norm_zero])
  obtain ⟨hVsmooth, hVcompact, _hVtarget⟩ :=
    densitizedChartField_contDiff_hasCompactSupport g p Y hY
      (HasCompactSupport.of_compactSpace _) (hYsupp.trans hχs)
  let V : TestFunction (⊤ : TopologicalSpace.Opens Plane) Plane ⊤ :=
    ⟨densitizedChartField g p Y, hVsmooth, hVcompact, subset_univ _⟩
  have hYeq (x : M) (hx : x ∈ tsupport u) :
      CovariantDerivative.leviCivitaConnection model M Y x =
        CovariantDerivative.leviCivitaConnection model M X x := by
    apply (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hY.mdifferentiable (by simp) x) (hX.mdifferentiable (by simp) x) Filter.univ_mem
    filter_upwards [hχone x hx] with y hy
    simp only [Y, hy, one_smul]
  have hLpoint (x : M) :
      u x * LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M Y x).toLinearMap = u x * d x := by
    by_cases hx : x ∈ tsupport u
    · rw [hYeq x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have hRpoint (x : M) : inner ℝ (G x) (Y x) = inner ℝ (G x) (X x) := by
    by_cases hx : x ∈ tsupport u
    · simp only [Y, (hχone x hx).eq_of_nhds, one_smul]
    · rw [hGsupport x hx, inner_zero_left, inner_zero_left]
  have hVpoint (z : Plane) (hz : z ∈ e.target) : V z =
      metricDensity g p z • τ.continuousLinearMapAt ℝ (e.symm z) (Y (e.symm z)) := by
    change densitizedChartField g p Y z = _
    dsimp only [densitizedChartField]
    exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩
  have hLcoord (z : Plane) (hz : z ∈ e.target) :
      metricDensity g p z * (u (e.symm z) * d (e.symm z)) =
        chartScalarLocalization p u z *
          LinearMap.trace ℝ Plane (fderiv ℝ (V : Plane → Plane) z).toLinearMap := by
    rw [localization_on_target p u hz, ← hLpoint]
    have hdY := metricDensity_mul_trace_covariantDerivative g p Y hz
      (hY.mdifferentiable (by simp) (e.symm z))
    change metricDensity g p z * (u (e.symm z) * _) = u (e.symm z) * _
    rw [mul_left_comm, hdY]
    rfl
  have hRcoord (z : Plane) (hz : z ∈ e.target) :
      metricDensity g p z * inner ℝ (G (e.symm z)) (X (e.symm z)) =
        inner ℝ (H z) (V z) := by
    rw [← hRpoint, hpair (e.symm z) (e.map_target hz), e.right_inv hz, hVpoint z hz,
      inner_smul_right]
  have hLchart : Integrable (fun x ↦ u x * d x) (metricChartVolume g p) := by
    rw [← hrestriction]
    exact hLi.restrict
  have hRchart : Integrable (fun x ↦ inner ℝ (G x) (X x)) (metricChartVolume g p) := by
    rw [← hrestriction]
    exact hRi.restrict
  have hLtransport := (integral_metricChartVolume g p _ (hu.mul hd.measurable) hLchart).2
  have hRtransport := (integral_metricChartVolume g p _ hRm hRchart).2
  have hleft : (∫ x, u x * d x ∂riemannianVolume g) =
      ∫ z, chartScalarLocalization p u z *
        LinearMap.trace ℝ Plane (fderiv ℝ (V : Plane → Plane) z).toLinearMap := by
    calc
      _ = ∫ x in e.source, u x * d x ∂riemannianVolume g := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun hu ↦ hx (hus hu)), zero_mul]
      _ = ∫ x, u x * d x ∂metricChartVolume g p := by rw [hrestriction]
      _ = ∫ z in e.target, metricDensity g p z * (u (e.symm z) * d (e.symm z)) :=
        hLtransport
      _ = ∫ z in e.target, chartScalarLocalization p u z *
          LinearMap.trace ℝ Plane (fderiv ℝ (V : Plane → Plane) z).toLinearMap :=
        setIntegral_congr_fun htarget hLcoord
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        rw [localization_off_target p u hz, zero_mul]
  have hright : (∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g) =
      ∫ z, inner ℝ (H z) (V z) := by
    calc
      _ = ∫ x in e.source, inner ℝ (G x) (X x) ∂riemannianVolume g := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [hGzero x hx, inner_zero_left]
      _ = ∫ x, inner ℝ (G x) (X x) ∂metricChartVolume g p := by rw [hrestriction]
      _ = ∫ z in e.target, metricDensity g p z * inner ℝ (G (e.symm z)) (X (e.symm z)) :=
        hRtransport
      _ = ∫ z in e.target, inner ℝ (H z) (V z) := setIntegral_congr_fun htarget hRcoord
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hKt (hLocs (hHs h))))]
        exact inner_zero_left _
  rw [hleft, hright]
  exact (planar_weak_gradient_vector_test huPlane hHLp hweak V).2.2

end CriticalPoint
