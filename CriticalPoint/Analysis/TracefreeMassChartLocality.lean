module

public import CriticalPoint.Spectral.TracefreeMassCutoff
public import CriticalPoint.Analysis.TracefreeH1ChartLocalization
public import CriticalPoint.Geometry.ChartScalarLocalization
import CriticalPoint.Analysis.TracefreeFiniteAtlas
import CriticalPoint.Analysis.TracefreeChartRaw
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic

/-!
# Single-chart locality of the native tracefree mass completion

On the original compact Hausdorff smooth Borel surface, a genuine smooth scalar
cutoff supported in an actual chart gives a positive constant controlling the
squared native mass norm of its cutoff piece by the squared operator-valued
chart L2 norm. `tracefreeMassMul_norm_le_chart` chooses the constant before the
completed tensor. The construction retains the original smooth metric,
Hilbert–Schmidt mass pairing, Riemannian volume, and dense smooth mass map.

For smooth tensors, the actual cutoff mass norm square is the integral of the
original HS energy multiplied by the cutoff squared. The single-chart smooth
lower bound from `TracefreeFiniteAtlas` uses the genuine compact chart metric
and volume comparisons to control that integral. Closedness of the inequality
and density of the original smooth range extend it to the native completion.

The companion identities implement same-chart cutoff compatibility. The
zero-extended coordinate scalar is smooth with compact support, hence in
L-infinity. Its bounded multiplication on the original chart L2 space commutes
with native mass cutoffs by the literal smooth-coordinate formula and density.
If `η * χ = η` pointwise (in particular, if χ is one on the support of η), the
η chart representative is this multiplier applied to the χ representative.
Together with the norm estimate, these identities give locality for cutoff
pieces without assuming a global measurable tensor realization or dividing
by a cutoff near its zeros.

Source role: chart locality for smooth reconstruction of the native weak dual
solution in Gu–Yau, `critical-points.pdf`, Theorem 3.6, pp. 10–12, equation (3.4).
This module supplies the localization identities; the elliptic regularity and
construction of local smooth representatives are separate obligations.
-/

public section

open Bundle MeasureTheory Set ContinuousLinearMap
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint

local instance chartLocalityEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance chartLocalityEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private lemma cutoff_mass_norm_sq (g : SmoothMetric M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) :
    ‖tracefreeSmoothToCompletion g .mass (tracefreeSmoothMul g χ U)‖ ^ 2 =
      ∫ x, χ x ^ 2 * tracefreeMassIntegrand g U U x ∂riemannianVolume g := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [← real_inner_self_eq_norm_sq, tracefreeSmoothToCompletion_inner]
  unfold tracefreePair
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [tracefreeIntegrand, tracefreeMassIntegrand, tracefreeSmoothMul_apply,
    smul_apply, real_inner_smul_left, inner_smul_right, ← Finset.mul_sum]
  ring

/-- The actual chart L2 norm controls the native mass of its cutoff piece,
uniformly over the original completed tracefree tensors. -/
theorem tracefreeMassMul_norm_le_chart (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : TracefreeCompletion g .mass,
      ‖tracefreeMassMul g χ a‖ ^ 2 ≤ C * ‖tracefreeMassChart g p χ hs a‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_tracefreeMassChart_smooth_lower g p χ hs
  refine ⟨C, hC, fun a ↦ ?_⟩
  refine (tracefreeSmoothToCompletion_denseRange g .mass).induction_on a ?_ ?_
  · exact isClosed_le ((tracefreeMassMul g χ).continuous.norm.pow 2)
      (continuous_const.mul ((tracefreeMassChart g p χ hs).continuous.norm.pow 2))
  · intro U
    rw [tracefreeMassMul_smooth, cutoff_mass_norm_sq]
    exact hbound U

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] in
private lemma chart_scalar_on_target (p : M) (η : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p η z = η ((extChartAt model p).symm z) := by
  unfold chartScalarLocalization
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private lemma chart_scalar_memLp_top (p : M) (η : C^∞⟮model, M; ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ (extChartAt model p).source) :
    MemLp (chartScalarLocalization p η) ⊤ (volume : Measure Plane) := by
  obtain ⟨hc, hcompact, _⟩ := contDiff_hasCompactSupport_chartScalarLocalization p η
    η.contMDiff (HasCompactSupport.of_compactSpace _) hη
  exact hc.continuous.memLp_of_hasCompactSupport hcompact

private def chart_scalar_mul (p : M) (η : C^∞⟮model, M; ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ (extChartAt model p).source) :
    Lp (Plane →L[ℝ] Plane) 2 (volume : Measure Plane) →L[ℝ]
      Lp (Plane →L[ℝ] Plane) 2 (volume : Measure Plane) :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (Plane →L[ℝ] Plane) →L[ℝ]
    (Plane →L[ℝ] Plane)).holderL volume ⊤ 2 2
      ((chart_scalar_memLp_top p η hη).toLp _)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private lemma chart_scalar_mul_coe (p : M) (η : C^∞⟮model, M; ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ (extChartAt model p).source)
    (f : Lp (Plane →L[ℝ] Plane) 2 (volume : Measure Plane)) :
    chart_scalar_mul p η hη f =ᵐ[volume] fun z ↦ chartScalarLocalization p η z • f z := by
  have hc := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (Plane →L[ℝ] Plane) →L[ℝ]
    (Plane →L[ℝ] Plane)).coeFn_holder
      ((chart_scalar_memLp_top p η hη).toLp _) f (r := 2)
  filter_upwards [hc, (chart_scalar_memLp_top p η hη).coeFn_toLp] with z hz hηz
  exact hz.trans (by rw [hηz]; rfl)

/-- A native mass cutoff acts in chart coordinates by the genuine
zero-extended scalar multiplier. -/
theorem tracefreeMassChart_massMul (g : SmoothMetric M) (p : M)
    (χ η : C^∞⟮model, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (hη : tsupport (η : M → ℝ) ⊆ (extChartAt model p).source)
    (a : TracefreeCompletion g .mass) :
    tracefreeMassChart g p χ hχ (tracefreeMassMul g η a) =ᵐ[volume]
      fun z ↦ chartScalarLocalization p η z • tracefreeMassChart g p χ hχ a z := by
  have he : tracefreeMassChart g p χ hχ (tracefreeMassMul g η a) =
      chart_scalar_mul p η hη (tracefreeMassChart g p χ hχ a) := by
    refine (tracefreeSmoothToCompletion_denseRange g .mass).induction_on a ?_ ?_
    · exact isClosed_eq
        ((tracefreeMassChart g p χ hχ).continuous.comp (tracefreeMassMul g η).continuous)
        ((chart_scalar_mul p η hη).continuous.comp (tracefreeMassChart g p χ hχ).continuous)
    intro U
    rw [tracefreeMassMul_smooth]
    apply Lp.ext
    filter_upwards [tracefreeMassChart_smooth g p χ hχ (tracefreeSmoothMul g η U),
      chart_scalar_mul_coe p η hη (tracefreeMassChart g p χ hχ
        (tracefreeSmoothToCompletion g .mass U)), tracefreeMassChart_smooth g p χ hχ U]
      with z hηz hmz hχz
    rw [hηz, hmz, hχz]
    by_cases hz : z ∈ (extChartAt model p).target
    · rw [tracefreeMassChartRaw_on_target g p χ (tracefreeSmoothMul g η U) hz,
        tracefreeMassChartRaw_on_target g p χ U hz, chart_scalar_on_target p η hz]
      have hcoord : endomorphismCoordinate p (tracefreeSmoothMul g η U).1 z =
          η ((extChartAt model p).symm z) • endomorphismCoordinate p U.1 z := by
        ext v
        simp only [endomorphismCoordinate_apply, tracefreeSmoothMul_apply, smul_apply, map_smul]
      rw [hcoord, smul_comm]
    · rw [tracefreeMassChartRaw_off_target g p χ (tracefreeSmoothMul g η U) hz,
        tracefreeMassChartRaw_off_target g p χ U hz, smul_zero]
  rw [he]
  exact chart_scalar_mul_coe p η hη _

/-- If `η * χ = η` pointwise, the η localization is obtained by multiplying
the χ localization by the zero-extended coordinate scalar η. -/
theorem tracefreeMassChart_cutoff_compat (g : SmoothMetric M) (p : M)
    (χ η : C^∞⟮model, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (hη : tsupport (η : M → ℝ) ⊆ (extChartAt model p).source)
    (hηχ : ∀ x, η x * χ x = η x) (a : TracefreeCompletion g .mass) :
    tracefreeMassChart g p η hη a =ᵐ[volume]
      fun z ↦ chartScalarLocalization p η z • tracefreeMassChart g p χ hχ a z := by
  have he : tracefreeMassChart g p η hη a =
      chart_scalar_mul p η hη (tracefreeMassChart g p χ hχ a) := by
    refine (tracefreeSmoothToCompletion_denseRange g .mass).induction_on a ?_ ?_
    · exact isClosed_eq (tracefreeMassChart g p η hη).continuous
        ((chart_scalar_mul p η hη).continuous.comp (tracefreeMassChart g p χ hχ).continuous)
    intro U
    apply Lp.ext
    filter_upwards [tracefreeMassChart_smooth g p η hη U,
      chart_scalar_mul_coe p η hη (tracefreeMassChart g p χ hχ
        (tracefreeSmoothToCompletion g .mass U)), tracefreeMassChart_smooth g p χ hχ U]
      with z hηz hmz hχz
    rw [hηz, hmz, hχz]
    by_cases hz : z ∈ (extChartAt model p).target
    · rw [tracefreeMassChartRaw_on_target g p η U hz,
        tracefreeMassChartRaw_on_target g p χ U hz, chart_scalar_on_target p η hz,
        smul_smul, hηχ]
    · rw [tracefreeMassChartRaw_off_target g p η U hz,
        tracefreeMassChartRaw_off_target g p χ U hz, smul_zero]
  rw [he]
  exact chart_scalar_mul_coe p η hη _

/-- Taking the χ chart after a native η cutoff gives exactly the η chart
whenever χ absorbs η. In particular this applies when χ is one on η's support. -/
theorem tracefreeMassChart_massMul_of_absorb (g : SmoothMetric M) (p : M)
    (χ η : C^∞⟮model, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (hη : tsupport (η : M → ℝ) ⊆ (extChartAt model p).source)
    (hηχ : ∀ x, η x * χ x = η x) (a : TracefreeCompletion g .mass) :
    tracefreeMassChart g p χ hχ (tracefreeMassMul g η a) =
      tracefreeMassChart g p η hη a := by
  apply Lp.ext
  exact (tracefreeMassChart_massMul g p χ η hχ hη a).trans
    (tracefreeMassChart_cutoff_compat g p χ η hχ hη hηχ a).symm

end CriticalPoint
