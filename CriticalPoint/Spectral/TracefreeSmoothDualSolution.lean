module

public import CriticalPoint.Spectral.TracefreeH1
import CriticalPoint.Analysis.TracefreeDualChartEquation
import CriticalPoint.Analysis.TracefreeSmoothGluing
import CriticalPoint.Analysis.LocalEllipticSystemRegularity
import CriticalPoint.Analysis.SmoothWeakJetGluing
import CriticalPoint.Spectral.TracefreeVariationalSolver
import Mathlib.Tactic

/-!
# Smooth native tracefree mass-dual solutions

For every smooth metric on the original compact Hausdorff smooth Borel surface
and every original smooth symmetric tracefree forcing, there is an original
smooth symmetric tracefree tensor solving the divergence-plus-mass variational
equation against every original smooth tracefree test. No regularity or local
PDE realization is assumed for the unknown.

The native completed-data variational solver first supplies an H1 solution with
zero divergence datum and the forcing's actual completed mass. The proved chart
transfer gives its genuine scalar-principal weak system in the actual smooth
metric-orthonormal tracefree frame. Smooth coefficients and forcing give weak L2
jets of every order on a smaller chart ball, hence smooth representatives of the
two original scalar components. Their sum in the original frame is a smooth,
metric-self-adjoint, trace-zero tangent endomorphism whose canonical coordinates
agree almost everywhere with the native mass chart. The proved local-to-global
mass reconstruction, including H1 mass injectivity, gives a smooth tensor equal
to the original H1 solution. Its native variational identity is therefore retained.

All completions, tangent bundles, metric instances, Levi-Civita operators and
Riemannian volume pairings are the production constructions. This module proves
the qualitative smooth dual existence needed by the tensor correction; the
quantitative divergence estimate is a separate theorem.

Source: Gu--Yau, `critical-points.pdf`, Theorem 3.6, p. 11, equation (3.4) and the
polarized rough-Laplacian formulation immediately following it.
-/

@[expose] public section

open Bundle ContinuousLinearMap MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

local instance smoothDualEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance smoothDualEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- Every original smooth tracefree forcing has an original smooth tracefree
solution of the native mass-dual variational equation. -/
theorem exists_smooth_tracefree_massDual (g : SmoothMetric M) (φ : TracefreeSmooth g) :
    ∃ S : TracefreeSmooth g, ∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
        (tracefreeSmoothToCompletion g .h1 V) =
        ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g := by
  classical
  obtain ⟨_, _, hsolve⟩ := exists_unique_tracefreeVariationalSolution g
  obtain ⟨S, hS, _⟩ := (hsolve (tracefreeSmoothToCompletion g .mass φ) 0).1
  have hdual (V : TracefreeSmooth g) :
      tracefreeH1DivergenceForm g S (tracefreeSmoothToCompletion g .h1 V) =
        ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g := by
    rw [hS, inner_zero_left, zero_add, tracefreeH1ToComponent_smooth,
      tracefreeSmoothToCompletion_inner]
    rfl
  suffices hsm : ∃ U : TracefreeSmooth g, tracefreeSmoothToCompletion g .h1 U = S by
    obtain ⟨U, hU⟩ := hsm
    exact ⟨U, fun V ↦ by rw [hU]; exact hdual V⟩
  apply exists_tracefreeSmooth_of_local_mass_representatives g S
  intro p
  obtain ⟨χ, r, hr, hs, hball, hplateau, ⟨c, _, hc, _, hell⟩, hsystem⟩ :=
    tracefree_massDual_local_weak_system g p
  let U : TopologicalSpace.Opens Plane := ⟨ball (extChartAt model p p) (2 * r), isOpen_ball⟩
  let Ω : TopologicalSpace.Opens Plane := ⟨ball (extChartAt model p p) r, isOpen_ball⟩
  have hΩU : (Ω : Set Plane) ⊆ U := ball_subset_ball (by linarith)
  have hUt : (U : Set Plane) ⊆ (extChartAt model p).target :=
    ball_subset_closedBall.trans hball
  let C := tracefreeMassChart g p χ hs (tracefreeH1Mass g S)
  let u := fun i ↦ tracefreeChartComponent g p i C
  obtain ⟨hu, hG, hgrad, hpde, hrep, _⟩ := hsystem S φ hdual
  obtain ⟨hA, hB, hZ, hF⟩ := tracefreeChart_coefficients_contDiffOn g p
  have hjets : ∀ n : ℕ, ∃ D : ℝ, ∀ i, HasL2WeakJet Ω n (u i) D :=
    local_elliptic_system_all_weak_jets hr (by linarith : r < 2 * r) hc
      hu hG hgrad hpde (hA.mono hUt) (fun i ↦ (hF φ i).mono hUt)
      (fun i j k ↦ (hB i j k).mono hUt) (fun i j ↦ (hZ i j).mono hUt)
      (fun z hz v ↦ (hell z (ball_subset_closedBall hz) v).1)
  have hsm (i : Fin 2) : ∃ f : Plane → ℝ,
      ContDiffOn ℝ ∞ f (Ω : Set Plane) ∧ f =ᵐ[volume.restrict Ω] u i := by
    apply exists_smoothOn_ae_eq_of_all_order_weak_jets
    intro n
    obtain ⟨D, hD⟩ := hjets n
    exact ⟨D, hD i⟩
  choose f hf heq using hsm
  refine ⟨χ, hs, Ω, isOpen_ball, mem_ball_self hr, hΩU.trans hUt,
    fun z hz ↦ (hplateau z (hΩU hz)).self_of_nhds, ?_⟩
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let F : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x :=
    fun x ↦ ∑ i, f i (extChartAt model p x) • tracefreeChartFrame g p i x
  have hchart : ContMDiffOn model 𝓘(ℝ, Plane) ∞ (extChartAt model p)
      (extChartAt model p).source := by
    simpa only [extChartAt_source] using
      (contMDiffOn_extChartAt (I := model) (n := ∞) (x := p))
  refine ⟨F, ?_, ?_, ?_⟩
  · apply ContMDiffOn.sum_section
    intro i _
    apply ContMDiffOn.smul_section
    · exact (contMDiffOn_iff_contDiffOn.mpr (hf i)).comp
        (hchart.mono inter_subset_left)
        (fun x hx ↦ hx.2)
    · exact (tracefreeChartFrame_contMDiffOn g p i).mono inter_subset_left
  · intro x hx
    have hframe := (Classical.choose_spec (exists_tracefree_local_orthonormal_frame g p)).2 x hx.1
    have hsym (i : Fin 2) (v w : TangentSpace model x) :
        inner ℝ (tracefreeChartFrame g p i x v) w =
          inner ℝ v (tracefreeChartFrame g p i x w) := hframe.1 i v w
    have htr (i : Fin 2) :
        LinearMap.trace ℝ (TangentSpace model x) (tracefreeChartFrame g p i x).toLinearMap = 0 :=
      hframe.2.1 i
    constructor
    · intro v w
      simp only [F, sum_apply, smul_apply, inner_sum, sum_inner,
        real_inner_smul_left, real_inner_smul_right, hsym]
    · simp only [F, toLinearMap_sum, toLinearMap_smul, map_sum, map_smul, htr,
        smul_zero, Finset.sum_const_zero]
  · have hrep' := ae_restrict_of_ae_restrict_of_subset hΩU hrep
    filter_upwards [hrep', ae_all_iff.mpr heq, ae_restrict_mem isOpen_ball.measurableSet]
      with z hz hfz hzΩ
    rw [hz]
    ext v
    simp only [endomorphismCoordinate_apply, F, sum_apply, smul_apply, map_sum, map_smul,
      (extChartAt model p).right_inv (hUt (hΩU hzΩ)), hfz,
      tracefreeChartFrameMatrix, endomorphismCoordinate_apply]
    rfl

end CriticalPoint
