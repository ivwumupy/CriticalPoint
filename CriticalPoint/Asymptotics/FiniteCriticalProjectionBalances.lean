module

public import CriticalPoint.Asymptotics.FiniteCriticalProjectionLimit
public import CriticalPoint.Asymptotics.FiniteCriticalLogEnergyLimit
public import CriticalPoint.Geometry.SingularLorentzianBound
public import CriticalPoint.Geometry.SingularLogChartWeakGradient
public import CriticalPoint.Geometry.FiniteCriticalNormalizedBounds
public import CriticalPoint.Asymptotics.FiniteCriticalProjectionDivergence
public import CriticalPoint.Asymptotics.FiniteCriticalProjectionAlignment
public import CriticalPoint.Asymptotics.GlobalProjectionLimitRealization
import CriticalPoint.Analysis.TracefreeFiniteAtlas
import CriticalPoint.Geometry.ChartScalarExtension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Both weak balances from finite-critical normalized eigenfunctions

A normalized positive-eigenvalue sequence with finite critical sets and a
uniform regularized Lorentzian energy bound produces the same scalar and
projection limits, both weak balances and the local truncated-energy estimate.
No Morse or zero-level regularity assumption is used. The proof retains one
common scalar limit while choosing a further native tensor subsequence.
-/

public section

open Bundle Filter Set MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance finiteCriticalBalancesEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance finiteCriticalBalancesEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance finiteCriticalBalancesJetNormed : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance finiteCriticalBalancesJetSpace : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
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
      extChartAt model p p ∈ Ω ∧ IsCompact (closure (Ω : Set Plane)) ∧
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
  refine ⟨χ, Ω, hs, mem_ball_self (half_pos hR), ?_, htarget, ?_⟩
  · rw [hclosed]
    exact isCompact_closedBall _ _
  · intro z hz
    have hzt : z ∈ e.target := htarget (subset_closure hz)
    change e.source.indicator (η ∘ e) (e.symm z) = 1
    rw [indicator_of_mem (e.map_target hzt)]
    simp only [Function.comp_apply, e.right_inv hzt]
    exact η.one_of_mem_closedBall (ball_subset_closedBall hz)

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]

/-- Weak scalar and endomorphism derivatives, the two projection balances and
the strict-sublevel energy estimate in one coordinate patch. -/
@[expose] def HasChartProjectionBalances (g : SmoothMetric M) (p : M)
    (Ω : TopologicalSpace.Opens Plane) (V : Plane → ℝ) (C : Plane → Plane →L[ℝ] Plane) : Prop :=
  ∃ (G : Plane → Plane) (H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane),
    IntegrableOn V (Ω : Set Plane) volume ∧
    IntegrableOn G (Ω : Set Plane) volume ∧
    IntegrableOn C (Ω : Set Plane) volume ∧
    IntegrableOn H (Ω : Set Plane) volume ∧
    (∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), V z * fderiv ℝ (ψ : Plane → ℝ) z a) =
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
        IntegrableOn (fun z ↦ ‖G z‖ ^ 2) (ball c r ∩ {z | |V z| < (m : ℝ)}) volume ∧
        (∫ z in ball c r ∩ {z | |V z| < (m : ℝ)}, ‖G z‖ ^ 2) ≤ D * (m : ℝ)

/-- The same scalar and intrinsic projection solve the limiting system near
every point. The subsequence and both global fields are chosen before the
chart center, and the local representatives agree with their coordinates. -/
theorem exists_global_finite_critical_weak_projection_balances
    (g : SmoothMetric M) (C₀ : ℝ) (hC₀ : 0 < C₀) :
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
    Tendsto lam atTop atTop →
    (∀ n, IsEigenfunction (u n) (lam n)) → (∀ n, 1 ≤ lam n) →
    (∀ n, (criticalSet (u n)).Finite) →
    (∀ n, (∫ x, Real.log (energy (lam n) (u n x) (gradient (u n) x))
      ∂riemannianVolume g) = 0) →
    (∀ n eps, 0 < eps → ∀ R, 0 < R →
      (∫ x, regularizedLogEnergyGradient (u n) (lam n) eps x ^ 2 /
        (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g)
          (u n) (lam n) eps x ^ 2) ∂riemannianVolume g) ≤ C₀ * Real.pi / R) →
    ∃ (v : M → ℝ) (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x),
      Measurable v ∧ SectionChartMeasurable (F := Plane →L[ℝ] Plane) Q ∧
      (∀ᵐ x ∂riemannianVolume g, (Q x).adjoint = Q x ∧ (Q x).comp (Q x) = Q x ∧
        LinearMap.trace ℝ (TangentSpace model x) (Q x).toLinearMap = 1) ∧
      ∀ p : M, ∃ Ω : TopologicalSpace.Opens Plane,
        extChartAt model p p ∈ Ω ∧ IsCompact (closure (Ω : Set Plane)) ∧
        closure (Ω : Set Plane) ⊆ (extChartAt model p).target ∧
        ∃ (V : Plane → ℝ) (C : Plane → Plane →L[ℝ] Plane),
          EqOn V (v ∘ (extChartAt model p).symm) Ω ∧
          C =ᵐ[volume.restrict (Ω : Set Plane)] endomorphismCoordinate p Q ∧
          HasChartProjectionBalances g p Ω V C := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  intro u lam ht hu hlam hcrit hmean hLor
  have hpos (n : ℕ) : 0 < lam n := zero_lt_one.trans_le (hlam n)
  obtain ⟨Kglobal, hKglobal, hbounds⟩ :=
    exists_uniform_finite_critical_normalized_bounds g C₀ hC₀
  have hpacket (n : ℕ) := hbounds (u n) (lam n) (hu n) (hpos n) (hcrit n)
    (hmean n) (hLor n)
  have hactual (n : ℕ) :
      Integrable (fun x ↦ weightedLogEnergyGradient (u n) (lam n) x ^ 2 /
        (1 + Real.log (energy (lam n) (u n x) (gradient (u n) x)) ^ 2))
        (riemannianVolume g) ∧
      (∫ x, weightedLogEnergyGradient (u n) (lam n) x ^ 2 /
        (1 + Real.log (energy (lam n) (u n x) (gradient (u n) x)) ^ 2)
        ∂riemannianVolume g) ≤ C₀ * Real.pi := by
    simpa only [one_pow, div_one] using
      integral_weightedLogEnergyGradient_lorentzian_le_of_regularized_bounds
        g C₀ hC₀ (u n) (lam n) (hu n) (hpos n) (hcrit n) (hLor n) (hmean n) 1 zero_lt_one
  obtain ⟨φ, v, hφ, hvm, hv12, _hv1, hv3, hscalar⟩ :=
    exists_finite_critical_logEnergy_limit_of_regularized_bounds
      g C₀ hC₀ u lam hu hpos hcrit hmean hLor
  obtain ⟨σ, hσ, a, htensor⟩ :=
    exists_finite_critical_projection_limit_of_lorentzian_bound
      g (C₀ * Real.pi) (by positivity) (fun n ↦ u (φ n)) (fun n ↦ lam (φ n))
      (ht.comp hφ.tendsto_atTop) (fun n ↦ hu (φ n)) (fun n ↦ hlam (φ n))
      (fun n ↦ hcrit (φ n)) (fun n ↦ (hactual (φ n)).1)
      (fun n ↦ (hactual (φ n)).2) v hvm hv3
  let U : ℕ → M → ℝ := fun n ↦ u (φ (σ n))
  let Λ : ℕ → ℝ := fun n ↦ lam (φ (σ n))
  have hΛ : Tendsto Λ atTop atTop := (ht.comp hφ.tendsto_atTop).comp hσ.tendsto_atTop
  have hU (n : ℕ) : IsEigenfunction (U n) (Λ n) := hu (φ (σ n))
  have hΛpos (n : ℕ) : 0 < Λ n := hpos (φ (σ n))
  have hUcrit (n : ℕ) : (criticalSet (U n)).Finite := hcrit (φ (σ n))
  have hvstrong : Tendsto (fun n ↦ eLpNorm ((fun x ↦ Real.log
      (energy (Λ n) (U n x) (gradient (U n) x))) - v) 3 (riemannianVolume g))
      atTop (𝓝 0) := hv3.comp hσ.tendsto_atTop
  obtain ⟨_, Q, _, _, hQm, hQproj, _, hcoherent⟩ :=
    exists_global_projection_limit_of_chart_limits g U v a hvm
      (fun n ↦ ⟨(hU n).1, hUcrit n⟩) (by
        intro p χ hs Ω hc ht hone
        obtain ⟨_, _, _, _, _, hlim, hfiber⟩ := htensor p χ hs Ω hc ht hone
        exact ⟨hlim, hfiber⟩)
  refine ⟨v, Q, hvm, hQm, hQproj, ?_⟩
  intro p
  obtain ⟨χ, Ω, hs, hne, hcompact, htarget, hχone⟩ := exists_cutoff_plateau p
  let V := chartScalarLocalization p (fun x ↦ χ x * v x)
  let A : Plane → Plane →L[ℝ] Plane := tracefreeMassChart g p χ hs a
  let C : Plane → Plane →L[ℝ] Plane := fun z ↦
    (1 + V z ^ 2) • A z + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane
  obtain ⟨hV, G, hG, hweakV, D, hD, henergy⟩ := hscalar p χ χ.contMDiff hs
  obtain ⟨K, hK, hweakA, hC, hAlim, hClim, hfiber⟩ :=
    htensor p χ hs Ω hcompact htarget hχone
  obtain ⟨Bscalar, hBscalar, hchart⟩ :=
    exists_uniform_finite_critical_logEnergy_chart_weak_derivative g C₀ hC₀
      p χ χ.contMDiff hs
  have hchartU (n : ℕ) := hchart (U n) (Λ n) (hU n) (hΛpos n) (hUcrit n)
    (hLor (φ (σ n))) (hmean (φ (σ n)))
  obtain ⟨H, hH, hweakC, _hformula, hdiv⟩ :=
    exists_finite_critical_projection_limit_weak_derivative_and_divergence
      g (C₀ * Real.pi) (by positivity) U Λ hΛ
      (fun n ↦ ⟨hlam (φ (σ n)), hU n, hUcrit n⟩)
      (fun n ↦ hactual (φ (σ n))) v hvm hv12 hvstrong
      p χ χ.contMDiff hs Ω hcompact htarget hχone
      Bscalar hBscalar.le (fun n ↦ (hchartU n).2.1)
      (fun n ↦ (hchartU n).2.2.2.1)
      (fun n a ψ ↦ ((hchartU n).2.2.2.2 a ψ).2.2)
      G hG hweakV A C K
      ((Lp.memLp (tracefreeMassChart g p χ hs a)).restrict _) (hK.restrict _)
      hC.aestronglyMeasurable (fun ell ↦ restrict_weak_tests (hweakA ell)) hAlim hClim
      (Filter.Eventually.of_forall (fun _ ↦ rfl)) hfiber
  have halign := finite_critical_projection_limit_gradient_alignment
    g U Λ hΛ hU hΛpos hUcrit
    (fun n ↦ (hpacket (φ (σ n))).1)
    (fun n ↦ (hpacket (φ (σ n))).2.1)
    Kglobal hKglobal (fun n ↦ (hpacket (φ (σ n))).2.2.1)
    (fun n ↦ (hpacket (φ (σ n))).2.2.2.1)
    Kglobal (fun n ↦ (hpacket (φ (σ n))).2.2.2.2)
    v hvm (hv12.mono_exponent (by norm_num)) hvstrong p χ χ.contMDiff hs
    Ω hcompact htarget hχone G hG hweakV C H hC.aestronglyMeasurable hH hweakC
    hClim hfiber hdiv
  have hfinite : volume (Ω : Set Plane) < ⊤ :=
    (measure_mono subset_closure).trans_lt hcompact.measure_lt_top
  let : IsFiniteMeasure (volume.restrict (Ω : Set Plane)) :=
    isFiniteMeasure_restrict.mpr hfinite.ne
  have h13 : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num
  refine ⟨Ω, hne, hcompact, htarget, V, C, ?_,
    Filter.EventuallyEq.symm (hcoherent p χ hs Ω hcompact htarget hχone), G, H,
    (hV.restrict _).integrable h13, (hG.restrict _).integrable h13,
    hC.integrable (by norm_num), hH.integrable h13, restrict_weak_tests hweakV,
    hweakC, hfiber, halign, hdiv, ?_⟩
  · intro z hz
    change chartScalarLocalization p (fun x ↦ χ x * v x) z = v ((extChartAt model p).symm z)
    have hz' := htarget (subset_closure hz)
    calc _ = χ ((extChartAt model p).symm z) * v ((extChartAt model p).symm z) := by
              dsimp only [chartScalarLocalization]
              exact Subtype.val_injective.extend_apply _ _ ⟨z, hz'⟩
         _ = _ := by rw [hχone z hz, one_mul]
  · intro c r _hr _hball
    refine ⟨D, hD, fun m hm ↦ ?_⟩
    obtain ⟨hi, hb⟩ := henergy m hm
    refine ⟨hi.mono_set inter_subset_right, le_trans ?_ hb⟩
    exact setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _))
      (Filter.Eventually.of_forall (fun _ hz ↦ hz.2))

/-- Finite critical sets and normalized regularized energy control supply both
actual projection balances and the local energy input for weak rigidity. -/
theorem exists_finite_critical_weak_projection_balances_of_regularized_bounds
    (g : SmoothMetric M) (C₀ : ℝ) (hC₀ : 0 < C₀) :
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
    Tendsto lam atTop atTop →
    (∀ n, IsEigenfunction (u n) (lam n)) → (∀ n, 1 ≤ lam n) →
    (∀ n, (criticalSet (u n)).Finite) →
    (∀ n, (∫ x, Real.log (energy (lam n) (u n x) (gradient (u n) x))
      ∂riemannianVolume g) = 0) →
    (∀ n eps, 0 < eps → ∀ R, 0 < R →
      (∫ x, regularizedLogEnergyGradient (u n) (lam n) eps x ^ 2 /
        (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g)
          (u n) (lam n) eps x ^ 2) ∂riemannianVolume g) ≤ C₀ * Real.pi / R) →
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
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro u lam ht hu hlam hc hm hLor
  obtain ⟨_, _, _, _, _, hcharts⟩ := exists_global_finite_critical_weak_projection_balances
    g C₀ hC₀ u lam ht hu hlam hc hm hLor
  let p : M := Classical.choice inferInstance
  obtain ⟨Ω, hp, hcomp, htarget, V, C, _, _, G, H, hbal⟩ := hcharts p
  exact ⟨p, Ω, ⟨_, hp⟩, hcomp, htarget, V, G, C, H, hbal⟩

end CriticalPoint
