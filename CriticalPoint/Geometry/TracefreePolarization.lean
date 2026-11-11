module

public import CriticalPoint.Analysis.TracefreePairingRegularity
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polarized tracefree surface coercive identity

For two actual smooth symmetric tracefree tangent endomorphisms on a compact
Hausdorff smooth Borel surface, the principal theorem proves
`2 ∫ ⟨div U, div V⟩ = ∫ ⟨DU, DV⟩ + 2 ∫ K ⟨U, V⟩`. The pairings are the
existing Hilbert–Schmidt integrands, with the original smooth metric, its
Levi-Civita connection, Gaussian curvature and Riemannian volume.

Apply the proved diagonal coercive identity to `U + V`, `U`, and `V`.
The native smooth-to-completion maps preserve the literal integrated pairings;
their proved linearity polarizes the derivative and divergence terms. Polarize
the mass term pointwise, using continuity of the genuine curvature and mass
pairing on the compact surface to justify splitting its integral. Subtracting
the diagonal identities then gives the cross identity.

Source: Gu–Yau, `critical-points.pdf`, Theorem 3.6, p. 11, the polarization
immediately after (3.4). This is the geometric input for identifying the native
mass-dual variational equation with the actual tensor elliptic equation.
-/

@[expose] public section

open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

private lemma pairing_add_self (g : SmoothMetric M) (p : TracefreePairingPart)
    (U V : TracefreeSmooth g) :
    tracefreePair g p (U + V) (U + V) =
      tracefreePair g p U U + 2 * tracefreePair g p U V + tracefreePair g p V V := by
  simp only [← tracefreeSmoothToCompletion_inner, map_add, inner_add_left, inner_add_right]
  rw [real_inner_comm (tracefreeSmoothToCompletion g p V) (tracefreeSmoothToCompletion g p U)]
  ring

private lemma curvature_pairing_integrable (g : SmoothMetric M) (U V : TracefreeSmooth g) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    Integrable (fun x ↦ gaussianCurvature x * tracefreeMassIntegrand g U V x)
      (riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact (gaussianCurvature_contMDiff.continuous.mul
    (tracefreeIntegrand_continuous g .mass U V)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma curvature_pairing_add_self (g : SmoothMetric M) (U V : TracefreeSmooth g) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∫ x, gaussianCurvature x * tracefreeMassIntegrand g (U + V) (U + V) x
      ∂riemannianVolume g) =
      (∫ x, gaussianCurvature x * tracefreeMassIntegrand g U U x ∂riemannianVolume g) +
      2 * (∫ x, gaussianCurvature x * tracefreeMassIntegrand g U V x ∂riemannianVolume g) +
      (∫ x, gaussianCurvature x * tracefreeMassIntegrand g V V x ∂riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hm (x : M) : tracefreeMassIntegrand g (U + V) (U + V) x =
      tracefreeMassIntegrand g U U x + 2 * tracefreeMassIntegrand g U V x +
        tracefreeMassIntegrand g V V x := by
    simp only [tracefreeMassIntegrand, Submodule.coe_add, ContMDiffSection.coe_add,
      Pi.add_apply, add_apply, inner_add_left, inner_add_right,
      Finset.sum_add_distrib]
    rw [show (∑ i, inner ℝ (V.1 x (tracefreeBasis g x i)) (U.1 x (tracefreeBasis g x i))) =
      ∑ i, inner ℝ (U.1 x (tracefreeBasis g x i)) (V.1 x (tracefreeBasis g x i)) from
      Finset.sum_congr rfl (fun i _ ↦ real_inner_comm _ _)]
    ring
  calc
    _ = ∫ x, ((gaussianCurvature x * tracefreeMassIntegrand g U U x +
        2 * (gaussianCurvature x * tracefreeMassIntegrand g U V x)) +
        gaussianCurvature x * tracefreeMassIntegrand g V V x) ∂riemannianVolume g := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [hm]
        ring
    _ = _ := by
      have h₁ := integral_add ((curvature_pairing_integrable g U U).add
        ((curvature_pairing_integrable g U V).const_mul 2))
        (curvature_pairing_integrable g V V)
      have h₂ := integral_add (curvature_pairing_integrable g U U)
        ((curvature_pairing_integrable g U V).const_mul 2)
      simp only [Pi.add_apply] at h₁ h₂
      rw [h₁, h₂, integral_const_mul]

/-- The polarized Levi-Civita tracefree identity for two actual smooth tensors. -/
theorem integral_tracefree_divergence_pairing (g : SmoothMetric M) (U V : TracefreeSmooth g) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    2 * (∫ x, tracefreeDivergenceIntegrand g U V x ∂riemannianVolume g) =
      (∫ x, tracefreeDerivativeIntegrand g U V x ∂riemannianVolume g) +
      2 * (∫ x, gaussianCurvature x * tracefreeMassIntegrand g U V x ∂riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have diagonal (W : TracefreeSmooth g) :
      2 * tracefreePair g .divergence W W = tracefreePair g .derivative W W +
        2 * (∫ x, gaussianCurvature x * tracefreeMassIntegrand g W W x ∂riemannianVolume g) := by
    have h := integral_tracefree_endomorphism_coercive_identity g W.1 (tracefreeBasis g)
      W.1.contMDiff (W.selfAdjoint g) (W.trace_zero g)
    simpa only [tracefreePair, tracefreeIntegrand, tracefreeDivergenceIntegrand,
      tracefreeDerivativeIntegrand, tracefreeMassIntegrand, real_inner_self_eq_norm_sq] using h
  have hsum := diagonal (U + V)
  rw [pairing_add_self, pairing_add_self, curvature_pairing_add_self] at hsum
  change 2 * tracefreePair g .divergence U V = tracefreePair g .derivative U V + _
  linarith [diagonal U, diagonal V]

end CriticalPoint
