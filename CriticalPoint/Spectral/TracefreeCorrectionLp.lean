module

public import CriticalPoint.Spectral.TracefreeMassRealization
public import CriticalPoint.Analysis.TracefreeLpDualBound
public import CriticalPoint.Geometry.TracefreeDualGradientLpEstimate
import CriticalPoint.Spectral.TracefreeSmoothDualSolution
import CriticalPoint.Analysis.TracefreePairingRegularity
import Mathlib.Tactic

/-!
# One intrinsic tracefree correction for every source exponent

On the original compact Hausdorff smooth Borel surface, fix a smooth metric and
an actual smooth symmetric tracefree tensor A with div A = G + r almost
everywhere. Chart-measurable L2 tangent data G and an integrable metric norm of
r give one native H1 tensor B with a metric-only H1 bound in the intrinsic L2
norms of A and G. One actual chart-measurable representative of B satisfies
||A - B||p ≤ C(p,g) ||r||1 for every real 1 < p < 2. Both constants precede the
data, and the tensor and its representative precede the exponent.

The actual-data Lax--Milgram theorem constructs B and its H1 bound. Native mass
realization supplies its exact intrinsic L2 norm, literal smooth pairings, and
coherence in every canonical cutoff chart. These charts are the ones carrying
the completed H1 tensor's genuine weak derivatives. Subtraction preserves
chart measurability and almost-everywhere symmetry and trace zero. A quadratic
Hilbert--Schmidt norm identity proves L2 membership of A - B without assuming
measurability of the arbitrarily chosen orthonormal basis.

For each smooth tracefree test φ, the proved smooth mass-dual solution S extends
by density to every native H1 test. Symmetry of the divergence-plus-mass form
and the equations for B and S identify <φ, A - B> with the integral of
<r, div S>. The proved all-q divergence estimate at q = p/(p-1) > 2 bounds this
by C(p,g) ||r||1 ||φ||q. Intrinsic smooth-test duality then gives the stated
Lp estimate for the actual representative. All analytic premises are supplied
by the imported results; the final theorem assumes only the original data.

The metric instance is literally `⟨g.toRiemannianMetric⟩`, and all operators,
Hilbert--Schmidt norms, completions and Riemannian volumes are the original
production constructions. Source: Gu--Yau, `critical-points.pdf`, Theorem 3.6,
pp. 10--12, equations (3.3)--(3.4) and the final duality argument.
-/

public section
open Bundle ContinuousLinearMap MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance correctionLpEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance correctionLpEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

open TracefreeCorrectionLpReview

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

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

/-- The genuine smooth-dual pairing controls the remainder at any forcing exponent.
The all-q divergence theorem supplies `hbound` in the final assembly. -/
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
    (A φ : TracefreeSmooth g) (G r : ∀ x : M, TangentSpace model x)
    (hG : SectionChartMeasurable (F := Plane) G)
    (hLG : MemLp (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g))
    (hr : Integrable (tracefreeFieldTangentNorm g r) (riemannianVolume g))
    (hdiv : let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      ∀ᵐ x ∂riemannianVolume g, endomorphismDivergence A.1 x = G x + r x)
    (B : TracefreeH1 g)
    (hB : ∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g B (tracefreeSmoothToCompletion g .h1 V) =
        (∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g) +
        (∫ x, tracefreeMassIntegrand g A V x ∂riemannianVolume g)) :
    |inner ℝ (tracefreeSmoothToCompletion g .mass φ)
      (tracefreeSmoothToCompletion g .mass A - tracefreeH1Mass g B)| ≤
      (D * ∫ x, tracefreeFieldTangentNorm g r x ∂riemannianVolume g) *
        (eLpNorm (tracefreeFieldMassNorm g φ.1)
          (ENNReal.ofReal q) (riemannianVolume g)).toReal := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨S, hS⟩ := exists_smooth_tracefree_massDual g φ
  rw [remainder_pairing g A φ S G r hG hLG hdiv B hB hS]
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

private lemma remainder_chart_measurable (g : SmoothMetric M) (A : TracefreeSmooth g)
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hT : SectionChartMeasurable (F := Plane →L[ℝ] Plane) T) :
    SectionChartMeasurable (F := Plane →L[ℝ] Plane) (fun x ↦ A.1 x - T x) := by
  intro p
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
  convert ((tracefreeMassRepresentative_smooth g A).1 p).sub (hT p) using 1
  funext x
  exact (e.linear ℝ x.2).map_sub (A.1 x.1) (T x.1)

private lemma remainder_tracefree (g : SmoothMetric M) (A : TracefreeSmooth g)
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hT : IsTracefreeAE g T) : IsTracefreeAE g (fun x ↦ A.1 x - T x) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  filter_upwards [hT] with x hx
  constructor
  · intro v w
    change inner ℝ (A.1 x v - T x v) w = inner ℝ v (A.1 x w - T x w)
    rw [inner_sub_left, inner_sub_right, A.selfAdjoint g x, hx.1]
  · change LinearMap.trace ℝ (TangentSpace model x)
      ((A.1 x).toLinearMap - (T x).toLinearMap) = 0
    rw [map_sub, A.trace_zero g x, hx.2, sub_self]

private lemma remainder_memLp (g : SmoothMetric M) (A : TracefreeSmooth g)
    (z : TracefreeCompletion g .mass)
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hT : MassRepresentative g z T) :
    MemLp (tracefreeFieldMassNorm g (fun x ↦ A.1 x - T x)) 2
      (riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let hs (U : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ U x (tracefreeBasis g x i))
  have hnorm (U : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
      ‖hs U x‖ = tracefreeFieldMassNorm g U x := by
    rw [← Real.sqrt_sq (norm_nonneg (hs U x)), PiLp.norm_sq_eq_of_L2]
    rfl
  have hA := (tracefreeMassRepresentative_smooth g A).2.1
  have hpair := (hT.2.2.2.2.1 A).1.aestronglyMeasurable
  have heq : tracefreeFieldMassNorm g (fun x ↦ A.1 x - T x) =
      fun x ↦ Real.sqrt (tracefreeFieldMassNorm g T x ^ 2 -
        2 * tracefreeFieldMassPair g T A x + tracefreeFieldMassNorm g A.1 x ^ 2) := by
    funext x
    rw [← hnorm, ← hnorm, ← hnorm]
    change ‖hs A.1 x - hs T x‖ =
      Real.sqrt (‖hs T x‖ ^ 2 - 2 * inner ℝ (hs T x) (hs A.1 x) + ‖hs A.1 x‖ ^ 2)
    rw [← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
  have hm : AEStronglyMeasurable
      (tracefreeFieldMassNorm g (fun x ↦ A.1 x - T x)) (riemannianVolume g) := by
    rw [heq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (((hT.2.1.aestronglyMeasurable.pow 2).sub
        (hpair.const_mul 2)).add (hA.aestronglyMeasurable.pow 2))
  apply (hA.add hT.2.1).mono' hm
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (show 0 ≤ tracefreeFieldMassNorm g
    (fun x ↦ A.1 x - T x) x from Real.sqrt_nonneg _)]
  change tracefreeFieldMassNorm g (fun x ↦ A.1 x - T x) x ≤
    tracefreeFieldMassNorm g A.1 x + tracefreeFieldMassNorm g T x
  simp only [← hnorm]
  exact norm_sub_le (hs A.1 x) (hs T x)

private lemma field_remainder_pairing (g : SmoothMetric M) (A φ : TracefreeSmooth g)
    (z : TracefreeCompletion g .mass)
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hT : MassRepresentative g z T) :
    (∫ x, tracefreeFieldMassPair g (fun x ↦ A.1 x - T x) φ x ∂riemannianVolume g) =
      inner ℝ (tracefreeSmoothToCompletion g .mass φ)
        (tracefreeSmoothToCompletion g .mass A - z) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have heq : tracefreeFieldMassPair g (fun x ↦ A.1 x - T x) φ =
      tracefreeFieldMassPair g A.1 φ - tracefreeFieldMassPair g T φ := by
    funext x
    simp only [tracefreeFieldMassPair, sub_apply, inner_sub_left,
      Finset.sum_sub_distrib, Pi.sub_apply]
  rw [heq]
  simp only [Pi.sub_apply]
  rw [integral_sub ((tracefreeMassRepresentative_smooth g A).2.2.2.2.1 φ).1
    (hT.2.2.2.2.1 φ).1,
    ((tracefreeMassRepresentative_smooth g A).2.2.2.2.1 φ).2,
    (hT.2.2.2.2.1 φ).2, inner_sub_right]
  exact congrArg₂ (fun a b : ℝ ↦ a - b) (real_inner_comm _ _) (real_inner_comm _ _)

private lemma conjugate_gt_two (p : ℝ) (hp : 1 < p) (hp2 : p < 2) :
    2 < p / (p - 1) := by
  apply (lt_div_iff₀ (sub_pos.mpr hp)).mpr
  linarith

/-- Theorem 3.6: one actual symmetric tracefree H1 correction, with an H1 bound
in the original L2 data and an intrinsic remainder bound for every 1 < p < 2.
Constants depend only on the metric and, for the remainder, on the exponent. -/
theorem exists_tracefree_correction_lp (g : SmoothMetric M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ CH : ℝ, 0 < CH ∧ ∃ Cp : ℝ → ℝ,
      (∀ p : ℝ, 1 < p → p < 2 → 0 < Cp p) ∧
      ∀ (A : TracefreeSmooth g) (G r : ∀ x : M, TangentSpace model x),
        SectionChartMeasurable (F := Plane) G →
        MemLp (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g) →
        Integrable (tracefreeFieldTangentNorm g r) (riemannianVolume g) →
        (∀ᵐ x ∂riemannianVolume g, endomorphismDivergence A.1 x = G x + r x) →
        ∃ B : TracefreeH1 g,
          ∃ T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
            MassRepresentative g (tracefreeH1Mass g B) T ∧
            (∀ V : TracefreeSmooth g,
              tracefreeH1DivergenceForm g B (tracefreeSmoothToCompletion g .h1 V) =
                (∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g) +
                (∫ x, tracefreeMassIntegrand g A V x ∂riemannianVolume g)) ∧
            ‖B‖ ≤ CH * ((eLpNorm (tracefreeFieldMassNorm g A.1) 2
              (riemannianVolume g)).toReal +
              (eLpNorm (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g)).toReal) ∧
            ∀ p : ℝ, 1 < p → p < 2 →
              eLpNorm (tracefreeFieldMassNorm g (fun x ↦ A.1 x - T x))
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
  intro A G r hG hLG hr hdiv
  have hA := tracefreeMassRepresentative_smooth g A
  have hdata := hsolve A.1 G hA.1 hG hA.2.1 hLG
  obtain ⟨B, hB, _⟩ := hdata.2.2.2.2.2.1
  obtain ⟨T, hT⟩ := exists_tracefree_mass_representative g (tracefreeH1Mass g B)
  refine ⟨B, T, hT, hB, ?_, ?_⟩
  · simpa only [Lp.norm_toLp] using (hdata.2.2.2.2.2.2 B hB).1
  intro p hp hp2
  have hC : 0 ≤ Cp p * ∫ x, tracefreeFieldTangentNorm g r x ∂riemannianVolume g :=
    mul_nonneg (by simpa only [Cp, hp, hp2, and_self, dite_true] using (hD ⟨p, hp, hp2⟩).le)
      (integral_nonneg (fun x ↦ norm_nonneg (r x)))
  apply eLpNorm_tracefree_le_of_smooth_test_bound g p hp hp2
    (fun x ↦ A.1 x - T x) (remainder_chart_measurable g A T hT.1)
    (remainder_memLp g A _ T hT) (remainder_tracefree g A T hT.2.2.1) _ hC
  intro φ
  rw [field_remainder_pairing g A φ _ T hT]
  simpa only [Cp, hp, hp2, and_self, dite_true] using
    mass_remainder_pairing_bound g (p / (p - 1)) (D ⟨p, hp, hp2⟩)
      (hbound ⟨p, hp, hp2⟩) A φ G r hG hLG hr hdiv B hB

end CriticalPoint
