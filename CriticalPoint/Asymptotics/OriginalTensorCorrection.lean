module

public import CriticalPoint.Spectral.WeightedAuxiliaryVariationalSolution
public import CriticalPoint.Analysis.TracefreeH1ChartLocalization
import CriticalPoint.Analysis.TracefreeRemainderDuality
import CriticalPoint.Geometry.TracefreeDualGradientEstimate
import CriticalPoint.Spectral.TracefreeSmoothDualSolution
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Correction of the original weighted auxiliary tensor

For a fixed smooth metric on the original compact Hausdorff smooth Borel
surface and a critical-point count N, every original Morse eigenfunction with
regular zero, eigenvalue at least one and at most N critical points has one
uniformly bounded native tracefree H1 correction B. It satisfies the actual
weighted auxiliary variational equation and every true cutoff-chart L3/2
mass error is bounded by C/sqrt(lam). Both the H1 bound and the family of
chart constants are chosen before the eigenfunction and eigenvalue; B is
chosen once for all charts.

The original variational solver supplies B and its H1 bound. Smooth mass-dual
existence and the uniform divergence estimate discharge the entire dual-family
premise of the localized remainder theorem. Proposition 3.5 supplies the
literal decomposition div A = G + r, the L2 guard for G and the integrable
remainder bound. The only additional data verification is chart measurability
of G, obtained from its smoothness off the finite critical set. Applying the
remainder theorem gives the announced decay for the same B. All fields,
completion maps, metric instances, Levi-Civita divergences and Riemannian
volumes are the original production definitions.

Source: Gu–Yau, `critical-points.pdf`, (3.1), Proposition 3.5 and Theorem 3.6,
pp. 10–12. This is the p = 3/2 cutoff-chart consequence needed by the
Proposition 4.3 projection-limit assembly. The full all-exponent intrinsic
tensor estimate is a separate result.
-/

public section

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance originalCorrectionEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance originalCorrectionEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

omit [CompactSpace M] in
private lemma original_main_chartMeasurable (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsEigenfunction u lam → 0 < lam → ZeroIsRegular u → (criticalSet u).Finite →
      SectionChartMeasurable (F := Plane) (auxiliaryDivergenceMain u lam) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hu hlam hreg hcrit
  have hw : ContDiff ℝ ∞ auxiliaryTensorWeight :=
    (contDiff_const.add (contDiff_id.pow 2)).inv (fun s ↦ by positivity)
  let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  have hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v := fun x ↦
    ((Real.contDiffAt_log).mpr (energy_pos_on_surface hlam hreg x).ne').contMDiffAt.comp x
      (energy_contMDiff u hu.1 lam x)
  have hG (x : M) (hx : x ∉ criticalSet u) :
      ContMDiffAt model model.tangent ∞
        (fun y ↦ (auxiliaryDivergenceMain u lam y : TangentBundle model M)) x := by
    have hV := gradient_contMDiff v hv x
    have hf := hw.contDiffAt.contMDiffAt.comp x (hv x)
    have hdf := (contDiff_infty_iff_deriv.mp hw).2.contDiffAt.contMDiffAt.comp x (hv x)
    have hQ := gradientProjection_contMDiffAt u hu.1 hx
    exact (hdf.sub hf).smul_section (hQ.clm_bundle_apply hV) |>.sub_section
      ((hdf.div_const 2).smul_section hV)
  intro p
  let e := trivializationAt Plane (TangentSpace model : M → Type _) p
  let bad : Set e.baseSet := {x | (x : M) ∈ criticalSet u}
  have hbad : bad.Countable := hcrit.countable.preimage Subtype.val_injective
  apply ContinuousOn.measurable_of_countable_compl (s := badᶜ) _ (by simpa only [compl_compl])
  intro x hx
  have hc := (e.contMDiffAt_section_iff (IB := model) (n := ∞) x.property).mp (hG x hx)
  exact (hc.continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt

/-- One uniformly bounded original variational correction controls every cutoff
mass error at rate `1 / sqrt(lam)`, with all constants chosen before u and lam. -/
theorem exists_original_weightedAuxiliary_correction (g : SmoothMetric M) (N : ℕ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ H : ℝ, 0 < H ∧
      ∃ C : (p : M) → (χ : C^∞⟮model, M; ℝ⟯) →
          tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source → ℝ,
        (∀ p χ hs, 0 < C p χ hs) ∧
        ∀ (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) (hlam : 1 ≤ lam),
          IsMorse u → ∀ hreg : ZeroIsRegular u, (criticalSet u).encard ≤ N →
          ∃ B : TracefreeH1 g, ‖B‖ ≤ H ∧
            (∀ V : TracefreeSmooth g,
              Integrable (tracefreeFieldMassPair g (weightedAuxiliaryTensor u lam) V)
                (riemannianVolume g) ∧
              Integrable (tracefreeFieldDivergencePair g (auxiliaryDivergenceMain u lam) V)
                (riemannianVolume g) ∧
              tracefreeH1DivergenceForm g B (tracefreeSmoothToCompletion g .h1 V) =
                (∫ x, tracefreeFieldDivergencePair g (auxiliaryDivergenceMain u lam) V x
                  ∂riemannianVolume g) +
                (∫ x, tracefreeFieldMassPair g (weightedAuxiliaryTensor u lam) V x
                  ∂riemannianVolume g)) ∧
            ∀ (p : M) (χ : C^∞⟮model, M; ℝ⟯)
              (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source),
              eLpNorm (tracefreeMassChart g p χ hs
                (tracefreeSmoothToCompletion g .mass
                  (weightedAuxiliaryTracefree g u lam hu
                    (lt_of_lt_of_le zero_lt_one hlam) hreg) - tracefreeH1Mass g B))
                (3 / 2) volume ≤ ENNReal.ofReal (C p χ hs / Real.sqrt lam) := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨D, hD, hdivDual⟩ := exists_tracefree_dual_divergence_bound g
  have hdual (T : TracefreeSmooth g) := exists_smooth_tracefree_massDual g T
  have hchart (p : M) (χ : C^∞⟮model, M; ℝ⟯)
      (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :=
    tracefreeMassChart_remainder_bound_of_smooth_duals g p χ hs
      ⟨D, hD, fun T ↦ by
        obtain ⟨S, hS⟩ := hdual T
        exact ⟨S, hS, hdivDual S T hS⟩⟩
  choose C hC hrem using hchart
  obtain ⟨P, hP, hprop⟩ := exists_uniform_weightedAuxiliaryTensor_bounds g N
  obtain ⟨H, hH, hsolve⟩ := exists_uniform_weightedAuxiliary_variational_solution g N
  refine ⟨H, hH, (fun p χ hs ↦ C p χ hs * P),
    (fun p χ hs ↦ mul_pos (hC p χ hs) hP), ?_⟩
  intro u lam hu hlam hm hreg hN
  obtain ⟨B, hB, hBV⟩ := hsolve u lam hu hlam hm hreg hN
  refine ⟨B, hB, hBV, ?_⟩
  have hG := original_main_chartMeasurable g u lam hu
    (lt_of_lt_of_le zero_lt_one hlam) hreg (finite_of_encard_le_coe hN)
  obtain ⟨hdiv, _, hG2, hr, _, _, hrbound⟩ :=
    hprop u lam hu hlam hm hreg hN (tracefreeBasis g)
  have hA : (fun x ↦ (weightedAuxiliaryTracefree g u lam hu
      (lt_of_lt_of_le zero_lt_one hlam) hreg).1 x) = weightedAuxiliaryTensor u lam :=
    funext (weightedAuxiliaryTracefree_apply g u lam hu
      (lt_of_lt_of_le zero_lt_one hlam) hreg)
  have hmass (V : TracefreeSmooth g) : tracefreeMassIntegrand g
      (weightedAuxiliaryTracefree g u lam hu (lt_of_lt_of_le zero_lt_one hlam) hreg) V =
      tracefreeFieldMassPair g (weightedAuxiliaryTensor u lam) V := by
    funext x
    simp only [tracefreeMassIntegrand, tracefreeFieldMassPair,
      weightedAuxiliaryTracefree_apply]
  intro p χ hs
  refine (hrem p χ hs
    (weightedAuxiliaryTracefree g u lam hu (lt_of_lt_of_le zero_lt_one hlam) hreg)
    (auxiliaryDivergenceMain u lam) (auxiliaryDivergenceError u lam) hG hG2 hr
    (ae_of_all _ (fun x ↦ (congrArg (fun F ↦ endomorphismDivergence F x) hA).trans
      (hdiv x))) B
    (fun V ↦ by rw [hmass V]; exact (hBV V).2.2)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    C p χ hs * (∫ x, ‖auxiliaryDivergenceError u lam x‖ ∂riemannianVolume g) ≤
        C p χ hs * (P / Real.sqrt lam) :=
      mul_le_mul_of_nonneg_left hrbound (hC p χ hs).le
    _ = (C p χ hs * P) / Real.sqrt lam := (mul_div_assoc _ _ _).symm

end CriticalPoint
