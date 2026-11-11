module

public import CriticalPoint.Asymptotics.OriginalProjectionLimit
public import CriticalPoint.Asymptotics.ProjectionLimitDivergence
public import CriticalPoint.Asymptotics.ProjectionLimitAlignment
import CriticalPoint.Analysis.TracefreeFiniteAtlas
import CriticalPoint.Geometry.ChartScalarExtension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Both weak balances of the original projection limit

A bounded-critical-point sequence for the original smooth metric on a compact
connected Hausdorff smooth Borel surface produces a nonempty relatively compact
canonical chart patch and scalar/projection limits with genuine L1 weak jets.
The projection belongs to the actual metric projection fiber, fixes the metric
gradient of the scalar limit, and has canonical Levi-Civita divergence equal to
the negative projected metric gradient. The scalar weak gradient also retains
the local strict-integer-sublevel O(m) energy estimate needed for local rigidity.

Choose a smooth chart cutoff with a nonempty plateau. The original projection
limit theorem supplies one common normalized sequence, scalar limit and native
tensor mass limit. Apply the given-limit divergence theorem to these data, then
apply the alignment theorem using that same constructed divergence and weak jet.
Restrict the whole-plane compact-test identities to the plateau; finite chart
volume gives the L1 guards, and nonnegativity restricts the truncated energy to
each smaller ball. No limit, weak derivative or balance is assumed as input.

Source: Gu--Yau, `critical-points.pdf`, Propositions 4.4--4.5, pp. 14--15, using
the limits and energy estimate of Propositions 4.1--4.3. This is the local
fixed-exponent assembly for rigidity; the full exponent ranges are separate.
-/

public section

open Bundle Filter Set MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance originalBalancesEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance originalBalancesEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance originalBalancesJetNormed : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance originalBalancesJetSpace : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

private theorem restrict_weak_tests {Ω : TopologicalSpace.Opens Plane}
    {f : Plane → ℝ} {D : Plane → Plane → ℝ}
    (hweak : ∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, f z * fderiv ℝ (ψ : Plane → ℝ) z a) = -(∫ z, D z a * ψ z)) :
    ∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), f z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), D z a * ψ z) := by
  intro a ψ
  let Ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩
  have hleft : (∫ z in (Ω : Set Plane), f z * fderiv ℝ (ψ : Plane → ℝ) z a) =
      ∫ z, f z * fderiv ℝ (ψ : Plane → ℝ) z a := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (ψ.tsupport_subset h))]
    simp
  have hright : (∫ z in (Ω : Set Plane), D z a * ψ z) = ∫ z, D z a * ψ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp only [ψ.zero_on_compl hz, Pi.zero_apply, mul_zero]
  rw [hleft, hright]
  exact hweak a Ψ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [T2Space M]

private theorem exists_cutoff_plateau (p : M) :
    ∃ (χ : C^∞⟮model, M; ℝ⟯) (Ω : TopologicalSpace.Opens Plane),
      tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source ∧
      (Ω : Set Plane).Nonempty ∧ IsCompact (closure (Ω : Set Plane)) ∧
      closure (Ω : Set Plane) ⊆ (extChartAt model p).target ∧
      ∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1 := by
  let e := extChartAt model p
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := model) p).mem_nhds (mem_extChartAt_target p))
  let η : ContDiffBump (e p) := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  have hηs : tsupport (η : Plane → ℝ) ⊆ e.target := by
    rw [η.tsupport_eq]
    exact (closedBall_subset_closedBall (by dsimp [η]; linarith)).trans hball
  obtain ⟨hχ, _, hs⟩ := contMDiff_hasCompactSupport_chartScalarExtension p η
    η.contDiff η.hasCompactSupport hηs
  let χ : C^∞⟮model, M; ℝ⟯ := ⟨chartScalarExtension p η, hχ⟩
  let Ω : TopologicalSpace.Opens Plane := ⟨ball (e p) (R / 2), isOpen_ball⟩
  have hclosed : closure (Ω : Set Plane) = closedBall (e p) (R / 2) :=
    closure_ball _ (ne_of_gt (half_pos hR))
  have htarget : closure (Ω : Set Plane) ⊆ e.target := by
    rw [hclosed]
    exact (closedBall_subset_closedBall (by linarith)).trans hball
  refine ⟨χ, Ω, hs, nonempty_ball.mpr (half_pos hR), ?_, htarget, ?_⟩
  · rw [hclosed]
    exact isCompact_closedBall _ _
  · intro z hz
    have hzt : z ∈ e.target := htarget (subset_closure hz)
    change e.source.indicator (η ∘ e) (e.symm z) = 1
    rw [indicator_of_mem (e.map_target hzt)]
    simp only [Function.comp_apply, e.right_inv hzt]
    exact η.one_of_mem_closedBall (ball_subset_closedBall hz)

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]

/-- The original bounded-critical sequence supplies both actual weak projection
balances and the local truncated-energy input for the weak rigidity theorem. -/
theorem exists_original_weak_projection_balances (g : SmoothMetric M)
    (hseq : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      HasBoundedCriticalSequence (M := M)) :
    ∃ (p : M) (Ω : TopologicalSpace.Opens Plane),
      (Ω : Set Plane).Nonempty ∧ IsCompact (closure (Ω : Set Plane)) ∧
      closure (Ω : Set Plane) ⊆ (extChartAt model p).target ∧
      ∃ (v : Plane → ℝ) (G : Plane → Plane)
        (C : Plane → Plane →L[ℝ] Plane) (H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane),
        IntegrableOn v (Ω : Set Plane) volume ∧
        IntegrableOn G (Ω : Set Plane) volume ∧
        IntegrableOn C (Ω : Set Plane) volume ∧
        IntegrableOn H (Ω : Set Plane) volume ∧
        (∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
          (∫ z in (Ω : Set Plane), v z * fderiv ℝ (ψ : Plane → ℝ) z a) =
            -(∫ z in (Ω : Set Plane), inner ℝ (G z) a * ψ z)) ∧
        (∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane)
            (ψ : TestFunction Ω ℝ ⊤),
          (∫ z in (Ω : Set Plane), ell (C z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
            -(∫ z in (Ω : Set Plane), ell (H z a) * ψ z)) ∧
        (∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z) ∧
        (∀ᵐ z ∂volume.restrict (Ω : Set Plane),
          C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z))) =
            canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z))) ∧
        (∀ᵐ z ∂volume.restrict (Ω : Set Plane),
          canonicalEndomorphismDivergence g p z (C z) (H z) =
            -(C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z))))) ∧
        ∀ (c : Plane) (r : ℝ), 0 < r → closedBall c r ⊆ (Ω : Set Plane) →
          ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ, 0 < m →
            IntegrableOn (fun z ↦ ‖G z‖ ^ 2) (ball c r ∩ {z | |v z| < (m : ℝ)}) volume ∧
            (∫ z in ball c r ∩ {z | |v z| < (m : ℝ)}, ‖G z‖ ^ 2) ≤ D * (m : ℝ) := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  obtain ⟨N, u, lam, v, a, hlam, hdata, hvm, hv12, _hv1, hv3, hscalar, htensor⟩ :=
    exists_original_projection_limit g hseq
  have hnormalized (n : ℕ) : 1 ≤ lam n ∧ IsEigenfunction (u n) (lam n) ∧
      IsMorse (u n) ∧ ZeroIsRegular (u n) ∧ (criticalSet (u n)).encard ≤ N ∧
      (∫ x, Real.log (energy (lam n) (u n x) (gradient (u n) x))
        ∂riemannianVolume g) = 0 :=
    ⟨(hdata n).1, (hdata n).2.1, (hdata n).2.2.1, (hdata n).2.2.2.1,
      (hdata n).2.2.2.2.1, (hdata n).2.2.2.2.2.2⟩
  let p : M := Classical.choice inferInstance
  obtain ⟨χ, Ω, hs, hne, hcompact, htarget, hχone⟩ := exists_cutoff_plateau p
  let V := chartScalarLocalization p (fun x ↦ χ x * v x)
  let A : Plane → Plane →L[ℝ] Plane := tracefreeMassChart g p χ hs a
  let C : Plane → Plane →L[ℝ] Plane := fun z ↦
    (1 + V z ^ 2) • A z + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane
  obtain ⟨hV, G, hG, hweakV, D, hD, henergy⟩ := hscalar p χ χ.contMDiff hs
  obtain ⟨K, hK, hweakA, hC, hAlim, hClim, hfiber⟩ :=
    htensor p χ hs Ω hcompact htarget hχone
  obtain ⟨H, hH, hweakC, _hformula, hdiv⟩ :=
    exists_projection_limit_weak_derivative_and_divergence g N u lam hlam hnormalized
      v hvm hv12 hv3 p χ χ.contMDiff hs Ω hcompact htarget hχone G hG hweakV A C K
      ((Lp.memLp (tracefreeMassChart g p χ hs a)).restrict _) (hK.restrict _)
      hC.aestronglyMeasurable (fun ell ↦ restrict_weak_tests (hweakA ell)) hAlim hClim
      (Filter.Eventually.of_forall (fun _ ↦ rfl)) hfiber
  have halign := projection_limit_gradient_alignment g N u lam hlam hnormalized
    v hvm (hv12.mono_exponent (by norm_num)) hv3 p χ χ.contMDiff hs
    Ω hcompact htarget hχone G hG hweakV C H hC.aestronglyMeasurable hH hweakC
    hClim hfiber hdiv
  have hfinite : volume (Ω : Set Plane) < ⊤ :=
    (measure_mono subset_closure).trans_lt hcompact.measure_lt_top
  let : IsFiniteMeasure (volume.restrict (Ω : Set Plane)) :=
    isFiniteMeasure_restrict.mpr hfinite.ne
  have h13 : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num
  refine ⟨p, Ω, hne, hcompact, htarget, V, G, C, H,
    (hV.restrict _).integrable h13, (hG.restrict _).integrable h13,
    hC.integrable (by norm_num), hH.integrable h13, restrict_weak_tests hweakV,
    hweakC, hfiber, halign, hdiv, ?_⟩
  intro c r _hr _hball
  refine ⟨D, hD, fun m hm ↦ ?_⟩
  obtain ⟨hi, hb⟩ := henergy m hm
  refine ⟨hi.mono_set inter_subset_right, le_trans ?_ hb⟩
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _))
    (Filter.Eventually.of_forall (fun _ hz ↦ hz.2))

end CriticalPoint
