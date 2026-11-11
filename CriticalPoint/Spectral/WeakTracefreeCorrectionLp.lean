module

public import CriticalPoint.Analysis.TracefreeFieldDifference
import CriticalPoint.Spectral.TracefreeMassRealization
import CriticalPoint.Analysis.TracefreeLpDualBound
import CriticalPoint.Geometry.TracefreeDualGradientLpEstimate
public import CriticalPoint.Geometry.WeakTracefreeDivergence
import CriticalPoint.Geometry.TracefreeCoercivity
import CriticalPoint.Spectral.TracefreeSmoothDualSolution
import Mathlib.Tactic

/-!
# A single tracefree correction for weak divergence data

An actual chart-measurable symmetric tracefree endomorphism field A in L2,
with genuine distributional divergence G + r, admits one native H1 correction
B and an actual mass representative T. Its H1 norm is controlled by the
original L2 norms of A and G, and A - T obeys the intrinsic Lp estimate for
every real 1 < p < 2 with an L1 bound on r.

The L2 field-data solver and mass realization construct B and T. The smooth
dual variational equation is paired with A through the genuine weak-divergence
identity, proved by smooth L2 density. Thus A is never used as an H1 test.
The all-q divergence estimate for the smooth dual solution and intrinsic
smooth-test duality give the remainder bound. All metric instances are
literally ⟨g.toRiemannianMetric⟩ and all norms and integrals are intrinsic.
-/

public section
open Bundle ContinuousLinearMap MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance weakCorrectionEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance weakCorrectionEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

open TracefreeCorrectionLpReview
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private lemma dual_equation_completion (g : SmoothMetric M) (φ S : TracefreeSmooth g)
    (hS : ∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
        (tracefreeSmoothToCompletion g .h1 V) =
        ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g)
    (V : TracefreeH1 g) :
    tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S) V =
      inner ℝ (tracefreeSmoothToCompletion g .mass φ) (tracefreeH1Mass g V) := by
  refine (tracefreeSmoothToCompletion_denseRange g .h1).induction_on V ?_ ?_
  · exact isClosed_eq (tracefreeH1DivergenceForm g _).continuous
      ((innerSL ℝ _).continuous.comp (tracefreeH1Mass g).continuous)
  intro U
  rw [hS U, tracefreeH1ToComponent_smooth, tracefreeSmoothToCompletion_inner]
  rfl

private lemma remainder_pairing (g : SmoothMetric M)
    (A T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (φ S : TracefreeSmooth g) (G r : ∀ x : M, TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hLA : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g))
    (hG : SectionChartMeasurable (F := Plane) G)
    (hLG : MemLp (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g))
    (B : TracefreeH1 g)
    (hT : MassRepresentative g (tracefreeH1Mass g B) T)
    (hB : ∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g B (tracefreeSmoothToCompletion g .h1 V) =
        (∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g) +
        (∫ x, tracefreeFieldMassPair g A V x ∂riemannianVolume g))
    (hS : ∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
        (tracefreeSmoothToCompletion g .h1 V) =
        ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g)
    (hDr : Integrable (tracefreeFieldDivergencePair g (fun x ↦ G x + r x) S)
      (riemannianVolume g))
    (hdual : (∫ x, tracefreeFieldMassPair g A φ x ∂riemannianVolume g) =
      (∫ x, tracefreeFieldMassPair g A S x ∂riemannianVolume g) +
      (∫ x, tracefreeFieldDivergencePair g (fun x ↦ G x + r x) S x
        ∂riemannianVolume g)) :
    (∫ x, tracefreeFieldMassPair g (fun x ↦ A x - T x) φ x ∂riemannianVolume g) =
      ∫ x, tracefreeFieldDivergencePair g r S x ∂riemannianVolume g := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨_, _, hsolve⟩ := exists_unique_tracefreeFieldSolution g
  have hdata := hsolve A G hA hG hLA hLG
  have heq : tracefreeFieldMassPair g (fun x ↦ A x - T x) φ =
      fun x ↦ tracefreeFieldMassPair g A φ x - tracefreeFieldMassPair g T φ x := by
    funext x
    simp only [tracefreeFieldMassPair, sub_apply, inner_sub_left, Finset.sum_sub_distrib]
  have hsymm (U V : TracefreeH1 g) :
      tracefreeH1DivergenceForm g U V = tracefreeH1DivergenceForm g V U := by
    simp only [tracefreeH1DivergenceForm_apply, real_inner_comm]
  have hR : tracefreeFieldDivergencePair g r S =
      fun x ↦ tracefreeFieldDivergencePair g (fun y ↦ G y + r y) S x -
        tracefreeFieldDivergencePair g G S x := by
    funext x
    simp only [tracefreeFieldDivergencePair, inner_add_left, add_sub_cancel_left]
  rw [heq, integral_sub (hdata.1 φ).1 (hT.2.2.2.2.1 φ).1,
    (hT.2.2.2.2.1 φ).2, real_inner_comm _ _,
    ← dual_equation_completion g φ S hS B, hsymm _ B, hB S, hdual,
    hR, integral_sub hDr (hdata.1 S).2.1]
  ring

private lemma mass_remainder_pairing_bound (g : SmoothMetric M) (q D : ℝ)
    (hbound : let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      ∀ S φ : TracefreeSmooth g,
        (∀ V : TracefreeSmooth g,
          tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
            (tracefreeSmoothToCompletion g .h1 V) =
            ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g) →
        ∀ x, ‖endomorphismDivergence S.1 x‖ ≤
          D * (eLpNorm (tracefreeFieldMassNorm g φ.1)
            (ENNReal.ofReal q) (riemannianVolume g)).toReal)
    (A T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (φ : TracefreeSmooth g) (G r : ∀ x : M, TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hLA : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g))
    (hG : SectionChartMeasurable (F := Plane) G)
    (hLG : MemLp (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g))
    (hr : Integrable (tracefreeFieldTangentNorm g r) (riemannianVolume g))
    (B : TracefreeH1 g)
    (hT : MassRepresentative g (tracefreeH1Mass g B) T)
    (hB : ∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g B (tracefreeSmoothToCompletion g .h1 V) =
        (∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g) +
        (∫ x, tracefreeFieldMassPair g A V x ∂riemannianVolume g))
    (hpair : ∀ S : TracefreeSmooth g,
      (∀ V : TracefreeSmooth g,
        tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
          (tracefreeSmoothToCompletion g .h1 V) =
          ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g) →
      Integrable (tracefreeFieldDivergencePair g (fun x ↦ G x + r x) S)
        (riemannianVolume g) ∧
      (∫ x, tracefreeFieldMassPair g A φ x ∂riemannianVolume g) =
        (∫ x, tracefreeFieldMassPair g A S x ∂riemannianVolume g) +
        (∫ x, tracefreeFieldDivergencePair g (fun x ↦ G x + r x) S x
          ∂riemannianVolume g)) :
    |∫ x, tracefreeFieldMassPair g (fun x ↦ A x - T x) φ x ∂riemannianVolume g| ≤
      (D * ∫ x, tracefreeFieldTangentNorm g r x ∂riemannianVolume g) *
        (eLpNorm (tracefreeFieldMassNorm g φ.1)
          (ENNReal.ofReal q) (riemannianVolume g)).toReal := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨S, hS⟩ := exists_smooth_tracefree_massDual g φ
  rw [remainder_pairing g A T φ S G r hA hLA hG hLG B hT hB hS
    (hpair S hS).1 (hpair S hS).2]
  have hnorm := hbound S φ hS
  have h := norm_integral_le_of_norm_le
    (hr.mul_const (D * (eLpNorm (tracefreeFieldMassNorm g φ.1)
      (ENNReal.ofReal q) (riemannianVolume g)).toReal))
    (ae_of_all (riemannianVolume g) (fun x ↦
      (norm_inner_le_norm (𝕜 := ℝ) (r x) (endomorphismDivergence S.1 x)).trans
        (mul_le_mul_of_nonneg_left (hnorm x) (norm_nonneg (r x)))))
  rw [integral_mul_const] at h
  change |∫ x, tracefreeFieldDivergencePair g r S x ∂riemannianVolume g| ≤
    (∫ x, tracefreeFieldTangentNorm g r x ∂riemannianVolume g) *
      (D * (eLpNorm (tracefreeFieldMassNorm g φ.1)
        (ENNReal.ofReal q) (riemannianVolume g)).toReal) at h
  exact h.trans_eq (by ring)

private lemma conjugate_gt_two (p : ℝ) (hp : 1 < p) (hp2 : p < 2) :
    2 < p / (p - 1) := by
  apply (lt_div_iff₀ (sub_pos.mpr hp)).mpr
  linarith

/-- One native H1 correction works at every exponent 1 < p < 2 for genuine
weak-divergence data. Neither A nor its divergence is assumed smooth. -/
theorem exists_weak_tracefree_correction_lp (g : SmoothMetric M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ CH : ℝ, 0 < CH ∧ ∃ Cp : ℝ → ℝ,
      (∀ p : ℝ, 1 < p → p < 2 → 0 < Cp p) ∧
      ∀ (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
        (G r : ∀ x : M, TangentSpace model x),
        SectionChartMeasurable (F := Plane →L[ℝ] Plane) A →
        MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g) →
        IsTracefreeAE g A →
        SectionChartMeasurable (F := Plane) G →
        MemLp (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g) →
        Integrable (tracefreeFieldTangentNorm g r) (riemannianVolume g) →
        HasWeakEndomorphismDivergence g A (fun x ↦ G x + r x) →
        ∃ B : TracefreeH1 g,
          ∃ T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
            MassRepresentative g (tracefreeH1Mass g B) T ∧
            (∀ V : TracefreeSmooth g,
              tracefreeH1DivergenceForm g B (tracefreeSmoothToCompletion g .h1 V) =
                (∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g) +
                (∫ x, tracefreeFieldMassPair g A V x ∂riemannianVolume g)) ∧
            ‖B‖ ≤ CH * ((eLpNorm (tracefreeFieldMassNorm g A) 2
              (riemannianVolume g)).toReal +
              (eLpNorm (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g)).toReal) ∧
            ∀ p : ℝ, 1 < p → p < 2 →
              eLpNorm (tracefreeFieldMassNorm g (fun x ↦ A x - T x))
                (ENNReal.ofReal p) (riemannianVolume g) ≤
                ENNReal.ofReal (Cp p * ∫ x, tracefreeFieldTangentNorm g r x
                  ∂riemannianVolume g) := by
  classical
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨CH, hCH, hsolve⟩ := exists_unique_tracefreeFieldSolution g
  choose D hD hbound using (fun p : {p : ℝ // 1 < p ∧ p < 2} ↦
    exists_tracefree_dual_divergence_lp_bound g (p.1 / (p.1 - 1))
      (conjugate_gt_two p.1 p.2.1 p.2.2))
  let Cp : ℝ → ℝ := fun p ↦ if h : 1 < p ∧ p < 2 then D ⟨p, h⟩ else 1
  refine ⟨CH, hCH, Cp, ?_, ?_⟩
  · intro p hp hp2
    simpa only [Cp, hp, hp2, and_self, dite_true] using hD ⟨p, hp, hp2⟩
  intro A G r hA hLA hTA hG hLG hr hdiv
  have hpair (φ S : TracefreeSmooth g)
      (hS : ∀ V : TracefreeSmooth g,
        tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
          (tracefreeSmoothToCompletion g .h1 V) =
          ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g) :
      Integrable (tracefreeFieldDivergencePair g (fun x ↦ G x + r x) S)
        (riemannianVolume g) ∧
      (∫ x, tracefreeFieldMassPair g A φ x ∂riemannianVolume g) =
        (∫ x, tracefreeFieldMassPair g A S x ∂riemannianVolume g) +
        (∫ x, tracefreeFieldDivergencePair g (fun x ↦ G x + r x) S x
          ∂riemannianVolume g) := by
    have hSX : ContMDiff model model.tangent ∞
        (fun x ↦ (endomorphismDivergence S.1 x : TangentBundle model M)) :=
      fun x ↦ endomorphismDivergence_contMDiffAt S.1 (S.1.contMDiff x)
    exact ⟨(hdiv (endomorphismDivergence S.1) hSX).2.1,
      tracefree_massDual_pairing_of_weak_divergence g A (fun x ↦ G x + r x)
        hA hLA hTA hdiv φ S hS⟩
  have hdata := hsolve A G hA hG hLA hLG
  obtain ⟨B, hB, _⟩ := hdata.2.2.2.2.2.1
  obtain ⟨T, hT⟩ := exists_tracefree_mass_representative g (tracefreeH1Mass g B)
  refine ⟨B, T, hT, hB, ?_, ?_⟩
  · simpa only [Lp.norm_toLp] using (hdata.2.2.2.2.2.2 B hB).1
  intro p hp hp2
  have hC : 0 ≤ Cp p * ∫ x, tracefreeFieldTangentNorm g r x ∂riemannianVolume g :=
    mul_nonneg (by simpa only [Cp, hp, hp2, and_self, dite_true] using (hD ⟨p, hp, hp2⟩).le)
      (integral_nonneg (fun x ↦ norm_nonneg (r x)))
  have hR := tracefreeFieldDifference_data g A T hA hT.1 hLA hT.2.1 hTA hT.2.2.1
  apply eLpNorm_tracefree_le_of_smooth_test_bound g p hp hp2
    (fun x ↦ A x - T x) hR.1 hR.2.1 hR.2.2 _ hC
  intro φ
  simpa only [Cp, hp, hp2, and_self, dite_true] using
    mass_remainder_pairing_bound g (p / (p - 1)) (D ⟨p, hp, hp2⟩)
      (hbound ⟨p, hp, hp2⟩) A T φ G r hA hLA hG hLG hr B hT hB (hpair φ)

end CriticalPoint
