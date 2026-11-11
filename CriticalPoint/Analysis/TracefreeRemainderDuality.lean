module

public import CriticalPoint.Analysis.TracefreeH1ChartLocalization
public import CriticalPoint.Spectral.TracefreeFieldData
import CriticalPoint.Geometry.TracefreeChartDualTest
import CriticalPoint.Analysis.L3TestDualBound
import CriticalPoint.Analysis.TracefreePairingRegularity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localized L3/2 remainder from genuine smooth dual solutions

On the original compact Hausdorff smooth Borel surface with its fixed smooth
metric, assume each genuine smooth symmetric tracefree forcing has a genuine
smooth mass-dual solution whose divergence is bounded pointwise by one constant
times the forcing's Hilbert--Schmidt L3 norm. For smooth A, actual chart-measurable
L2 tangent data G, and an actual tangent remainder r with integrable metric norm
and div A = G + r almost everywhere, the native variational solution B satisfies
the cutoff-chart L3/2 estimate by a constant times the integral of the norm of r.
The constant is chosen before A, G, r and B. B remains in the original H1
completion; no extra regularity or global tensor realization is required.

Represent each scalar coordinate test by the proved genuine smooth tracefree
chart forcing. Continuity extends its literal mass pairing to the native mass
completion, and density extends the smooth dual equation to native H1 tests.
Symmetry of the actual divergence-plus-mass form and the equation for B identify
the resulting pairing with the integral of <r, div S>. The assumed divergence
bound gives the scalar compact-test estimate. The canonical chart map is L2
and vanishes almost everywhere outside the compact cutoff image, so it is L3/2.
Apply the proved scalar L3 test duality and reconstruct in a finite coordinate
basis to bound the actual chart operator norm. All metric norms, Levi-Civita
divergences, Riemannian volumes and completion maps are the production ones.

Source: Gu--Yau, `critical-points.pdf`, Theorem 3.6, equations (3.3)--(3.4)
on p. 11 and the final duality argument on p. 12. This is the conditional
p = 3/2 chart estimate. Constructing the smooth dual family and proving its
uniform divergence bound belong to the source assembly; the full source
theorem quantifies over every 1 < p < 2.
-/

public section
open Bundle ContinuousLinearMap MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance tracefreeRemainderEndNormedAddCommGroup :
    NormedAddCommGroup (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance tracefreeRemainderEndNormedSpace :
    NormedSpace ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private def remainderTest (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    Lp (Plane →L[ℝ] Plane) 2 (volume : Measure Plane) →L[ℝ] ℝ :=
  (innerSL ℝ ((ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
    (p := 2) (μ := volume)).toLp ψ)).comp (ell.compLpL 2 volume)

private lemma remainderTest_apply (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤)
    (f : Lp (Plane →L[ℝ] Plane) 2 (volume : Measure Plane)) :
    remainderTest ell ψ f = ∫ x, ψ x * ell (f x) := by
  change inner ℝ _ (ell.compLpL 2 volume f) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
    (p := 2) (μ := volume)).coeFn_toLp, ell.coeFn_compLpL f] with x hψ hf
  simp only [hψ, hf, Real.inner_apply]

private lemma chart_test_completion (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) (T : TracefreeSmooth g)
    (hT : ∀ U : TracefreeSmooth g,
      (∫ x, tracefreeMassIntegrand g T U x ∂riemannianVolume g) =
        ∫ z, ψ z * ell (tracefreeMassChartRaw g p χ U z))
    (z : TracefreeCompletion g .mass) :
    inner ℝ (tracefreeSmoothToCompletion g .mass T) z =
      ∫ x, ψ x * ell (tracefreeMassChart g p χ hs z x) := by
  rw [← remainderTest_apply]
  refine (tracefreeSmoothToCompletion_denseRange g .mass).induction_on z ?_ ?_
  · exact isClosed_eq (innerSL ℝ _).continuous
      ((remainderTest ell ψ).continuous.comp (tracefreeMassChart g p χ hs).continuous)
  intro U
  rw [tracefreeSmoothToCompletion_inner, remainderTest_apply]
  change (∫ x, tracefreeMassIntegrand g T U x ∂riemannianVolume g) = _
  rw [hT U]
  apply integral_congr_ae
  filter_upwards [tracefreeMassChart_smooth g p χ hs U] with x hx
  rw [hx]

private lemma dual_equation_completion (g : SmoothMetric M) (T S : TracefreeSmooth g)
    (hS : ∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
        (tracefreeSmoothToCompletion g .h1 V) =
        ∫ x, tracefreeMassIntegrand g T V x ∂riemannianVolume g)
    (V : TracefreeH1 g) :
    tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S) V =
      inner ℝ (tracefreeSmoothToCompletion g .mass T) (tracefreeH1Mass g V) := by
  refine (tracefreeSmoothToCompletion_denseRange g .h1).induction_on V ?_ ?_
  · exact isClosed_eq (tracefreeH1DivergenceForm g _).continuous
      ((innerSL ℝ _).continuous.comp (tracefreeH1Mass g).continuous)
  intro U
  rw [hS U, tracefreeH1ToComponent_smooth, tracefreeSmoothToCompletion_inner]
  rfl

private lemma divergence_pair_integrable (g : SmoothMetric M)
    (A : TracefreeSmooth g) (G : ∀ x : M, TangentSpace model x)
    (hG : SectionChartMeasurable (F := Plane) G)
    (hLG : MemLp (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g))
    (S : TracefreeSmooth g) :
    Integrable (tracefreeFieldDivergencePair g G S) (riemannianVolume g) := by
  have hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A.1 := by
    intro p
    let e := trivializationAt (Plane →L[ℝ] Plane)
      (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
    exact (e.continuousOn.comp_continuous
      (A.1.contMDiff.continuous.comp continuous_subtype_val)
      (fun x ↦ e.mem_source.mpr x.2)).snd.measurable
  have hLA : MemLp (tracefreeFieldMassNorm g A.1) 2 (riemannianVolume g) := by
    convert tracefreeIntegrand_sqrt_memLp g .mass A using 1
    funext x
    simp only [tracefreeFieldMassNorm, tracefreeIntegrand, tracefreeMassIntegrand,
      real_inner_self_eq_norm_sq]
  obtain ⟨_, _, hdata⟩ := exists_unique_tracefreeFieldSolution g
  exact ((hdata A.1 G hA hG hLA hLG).1 S).2.1

private lemma remainder_pairing (g : SmoothMetric M)
    (A T S : TracefreeSmooth g) (G r : ∀ x : M, TangentSpace model x)
    (hG : SectionChartMeasurable (F := Plane) G)
    (hLG : MemLp (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g))
    (hdiv : let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      ∀ᵐ x ∂riemannianVolume g, endomorphismDivergence A.1 x = G x + r x)
    (B : TracefreeH1 g)
    (hB : ∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g B (tracefreeSmoothToCompletion g .h1 V) =
        (∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g) +
        (∫ x, tracefreeMassIntegrand g A V x ∂riemannianVolume g))
    (hS : ∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
        (tracefreeSmoothToCompletion g .h1 V) =
        ∫ x, tracefreeMassIntegrand g T V x ∂riemannianVolume g) :
    inner ℝ (tracefreeSmoothToCompletion g .mass T)
      (tracefreeSmoothToCompletion g .mass A - tracefreeH1Mass g B) =
      ∫ x, tracefreeFieldDivergencePair g r S x ∂riemannianVolume g := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hsymm (U V : TracefreeH1 g) :
      tracefreeH1DivergenceForm g U V = tracefreeH1DivergenceForm g V U := by
    simp only [tracefreeH1DivergenceForm_apply, real_inner_comm]
  rw [inner_sub_right, ← tracefreeH1ToComponent_smooth g .mass A,
    ← dual_equation_completion g T S hS, ← dual_equation_completion g T S hS,
    hsymm _ (tracefreeSmoothToCompletion g .h1 A), hsymm _ B,
    tracefreeH1DivergenceForm_smooth, hB S]
  have hDA : Integrable (tracefreeDivergenceIntegrand g A S) (riemannianVolume g) :=
    tracefreeIntegrand_integrable g .divergence A S
  rw [add_sub_add_right_eq_sub, ← integral_sub hDA
    (divergence_pair_integrable g A G hG hLG S)]
  apply integral_congr_ae
  filter_upwards [hdiv] with x hx
  simp only [tracefreeDivergenceIntegrand, tracefreeFieldDivergencePair, hx, inner_add_left,
    add_sub_cancel_left]

private lemma chart_memLp_threeHalves (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (z : TracefreeCompletion g .mass) :
    MemLp (tracefreeMassChart g p χ hs z) (3/2) (volume : Measure Plane) := by
  classical
  let K := (extChartAt model p) '' tsupport (χ : M → ℝ)
  have hK : IsCompact K := (HasCompactSupport.of_compactSpace χ).image_of_continuousOn
    ((continuousOn_extChartAt (I := model) p).mono hs)
  let f := tracefreeMassChart g p χ hs z
  have heq : K.indicator (f : Plane → (Plane →L[ℝ] Plane)) =ᵐ[volume] f := by
    filter_upwards [tracefreeMassChart_ae_eq_zero_off g p χ hs z] with x hx
    by_cases h : x ∈ K
    · simp only [indicator_of_mem h]
    · rw [indicator_of_notMem h, hx h]
  have hi := (Lp.memLp f).indicator hK.measurableSet.nullMeasurableSet
  have hp : MemLp (K.indicator (f : Plane → (Plane →L[ℝ] Plane))) (3/2) volume :=
    hi.mono_exponent_of_measure_support_ne_top
      (fun x hx ↦ indicator_of_notMem hx _) hK.measure_lt_top.ne (by
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
        norm_num)
  exact hp.ae_eq heq

/-- Genuine smooth mass-dual solutions with a uniform L3 divergence bound control
the canonical cutoff-chart L3/2 norm of the original variational remainder. -/
theorem tracefreeMassChart_remainder_bound_of_smooth_duals
    (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∃ D : ℝ, 0 < D ∧ ∀ T : TracefreeSmooth g, ∃ S : TracefreeSmooth g,
      (∀ V : TracefreeSmooth g,
        tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
          (tracefreeSmoothToCompletion g .h1 V) =
          ∫ x, tracefreeMassIntegrand g T V x ∂riemannianVolume g) ∧
      (∀ x, ‖endomorphismDivergence S.1 x‖ ≤
        D * (eLpNorm (fun y ↦ Real.sqrt (tracefreeMassIntegrand g T T y))
          3 (riemannianVolume g)).toReal)) →
    ∃ C : ℝ, 0 < C ∧ ∀ (A : TracefreeSmooth g) (G r : ∀ x : M, TangentSpace model x),
      SectionChartMeasurable (F := Plane) G →
      MemLp (fun x ↦ ‖G x‖) 2 (riemannianVolume g) →
      Integrable (fun x ↦ ‖r x‖) (riemannianVolume g) →
      (∀ᵐ x ∂riemannianVolume g, endomorphismDivergence A.1 x = G x + r x) →
      ∀ B : TracefreeH1 g,
        (∀ V : TracefreeSmooth g,
          tracefreeH1DivergenceForm g B (tracefreeSmoothToCompletion g .h1 V) =
            (∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g) +
            (∫ x, tracefreeMassIntegrand g A V x ∂riemannianVolume g)) →
        eLpNorm (tracefreeMassChart g p χ hs
          (tracefreeSmoothToCompletion g .mass A - tracefreeH1Mass g B)) (3/2) volume ≤
          ENNReal.ofReal (C * ∫ x, ‖r x‖ ∂riemannianVolume g) := by
  classical
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  rintro ⟨D, hD, hdual⟩
  let b := Module.finBasis ℝ (Plane →L[ℝ] Plane)
  let ell : Fin (Module.finrank ℝ (Plane →L[ℝ] Plane)) → (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
    fun i ↦ (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  let V : Fin (Module.finrank ℝ (Plane →L[ℝ] Plane)) → ℝ →L[ℝ] (Plane →L[ℝ] Plane) :=
    fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (b i)
  choose c hc htest using fun i ↦ exists_tracefreeSmooth_chart_test g p χ hs (ell i)
  let C := (∑ i, ‖V i‖ * (D * c i)) + 1
  have hsum : 0 ≤ ∑ i, ‖V i‖ * (D * c i) :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (norm_nonneg _) (mul_nonneg hD.le (hc i).le))
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro A G r hG hLG hr hdiv B hB
  let z := tracefreeSmoothToCompletion g .mass A - tracefreeH1Mass g B
  let f := tracefreeMassChart g p χ hs z
  let R := ∫ x, ‖r x‖ ∂riemannianVolume g
  have hR : 0 ≤ R := integral_nonneg (fun x ↦ norm_nonneg (r x))
  have hf : MemLp (f : Plane → (Plane →L[ℝ] Plane)) (3/2) volume :=
    chart_memLp_threeHalves g p χ hs z
  have hscalar (i) : eLpNorm ((ell i) ∘ f) (3/2) volume ≤
      ENNReal.ofReal ((D * c i) * R) := by
    apply eLpNorm_threeHalves_le_of_compact_test_bound ((ell i).comp_memLp' hf)
      (mul_nonneg (mul_nonneg hD.le (hc i).le) hR)
    intro ψ
    obtain ⟨T, hT, hTnorm⟩ := htest i ψ
    obtain ⟨S, hS, hSnorm⟩ := hdual T
    have hψ : MemLp (ψ : Plane → ℝ) 3 volume :=
      ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
    have hT3 : (eLpNorm (fun x ↦ Real.sqrt (tracefreeMassIntegrand g T T x))
          3 (riemannianVolume g)).toReal ≤ c i * (eLpNorm (ψ : Plane → ℝ) 3 volume).toReal := by
      have ht := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hψ.eLpNorm_ne_top) hTnorm
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc i).le] using ht
    have hSbound (x : M) : ‖endomorphismDivergence S.1 x‖ ≤
        (D * c i) * (eLpNorm (ψ : Plane → ℝ) 3 volume).toReal := by
      exact (hSnorm x).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hT3 hD.le)
    have hpair : (∫ x, ell i (f x) * ψ x) =
        ∫ x, tracefreeFieldDivergencePair g r S x ∂riemannianVolume g := by
      have hp := (chart_test_completion g p χ hs (ell i) ψ T hT z).symm.trans
        (remainder_pairing g A T S G r hG hLG hdiv B hB hS)
      calc
        _ = ∫ x, ψ x * ell i (tracefreeMassChart g p χ hs z x) :=
          integral_congr_ae (ae_of_all _ (fun x ↦ mul_comm _ _))
        _ = _ := hp
    rw [show (∫ x, ((ell i) ∘ f) x * ψ x) = ∫ x, ell i (f x) * ψ x from rfl, hpair]
    have hbound := norm_integral_le_of_norm_le
      (hr.mul_const ((D * c i) * (eLpNorm (ψ : Plane → ℝ) 3 volume).toReal))
      (ae_of_all (riemannianVolume g) (fun x ↦
        (norm_inner_le_norm (𝕜 := ℝ) (r x) (endomorphismDivergence S.1 x)).trans
          (mul_le_mul_of_nonneg_left (hSbound x) (norm_nonneg (r x)))))
    rw [integral_mul_const] at hbound
    change |∫ x, tracefreeFieldDivergencePair g r S x ∂riemannianVolume g| ≤
      R * ((D * c i) * (eLpNorm (ψ : Plane → ℝ) 3 volume).toReal) at hbound
    calc
      _ ≤ R * ((D * c i) * (eLpNorm (ψ : Plane → ℝ) 3 volume).toReal) := hbound
      _ = _ := by ring
  have heq : (f : Plane → (Plane →L[ℝ] Plane)) = ∑ i, (V i) ∘ ((ell i) ∘ f) := by
    funext x
    simpa only [Finset.sum_apply, Function.comp_apply, V, ell, comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.toSpanSingleton_apply, Module.Basis.equivFunL_apply] using
      (b.sum_repr (f x)).symm
  change eLpNorm (f : Plane → (Plane →L[ℝ] Plane)) (3/2) volume ≤ ENNReal.ofReal (C * R)
  rw [heq]
  apply (eLpNorm_sum_le (p := (3/2 : ℝ≥0∞)) (μ := volume) (by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num)).trans
  calc
    _ ≤ ∑ i, ENNReal.ofReal ‖V i‖ * ENNReal.ofReal ((D * c i) * R) := by
      apply Finset.sum_le_sum
      intro i _
      exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((V i).comp_memLp' ((ell i).comp_memLp' hf)).aestronglyMeasurable
        (ae_of_all _ (fun x ↦ (V i).le_opNorm (ell i (f x)))) (3/2)).trans
        (mul_le_mul' le_rfl (hscalar i))
    _ = ENNReal.ofReal ((∑ i, ‖V i‖ * (D * c i)) * R) := by
      simp only [← ENNReal.ofReal_mul (norm_nonneg _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
        mul_nonneg (norm_nonneg (V i)) (mul_nonneg (mul_nonneg hD.le (hc i).le) hR))]
      simp only [← mul_assoc, Finset.sum_mul]
    _ ≤ ENNReal.ofReal (C * R) := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hR)

end CriticalPoint
