module

public import CriticalPoint.Analysis.FiniteCoverL1Poincare
public import CriticalPoint.Analysis.ChartL1Poincare
public import CriticalPoint.Geometry.RiemannianVolumePositive
import CriticalPoint.Geometry.Gradient

/-!
# Global mean-zero L1 Poincare on the actual connected surface

For a compact connected Hausdorff smooth real surface without boundary and
one explicit smooth metric, a uniform positive constant bounds the L1
deviation of every smooth scalar from its actual Riemannian-volume mean by
the L1 norm of its genuine metric-dual gradient. The zero-integral version is
an immediate corollary. The same original metric bundle, norm and volume are
retained throughout; no global inequality or alternate measure is supplied.
Connectedness includes nonemptiness.

The proved chart-local inequality chooses a true open chart neighborhood and
constant at each point, independently of the function, using the rectangle
Poincare inequality and actual chart metric/volume transport. Compactness
provides a finite subcover. The proved connected-cover transfer bounds local
anchor differences along nonempty open overlaps, whose actual Riemannian
volume is positive, and then changes a global anchor to the actual mean.
Smoothness and compactness give genuine integrability of both the scalar and
the gradient norm before the global integral estimate is applied.

Source: the standard Poincare ingredient of Gu–Yau's Sobolev–Poincare estimate,
`critical-points.pdf`, Eq. (2.10). The higher-exponent homogeneous Sobolev
estimate and the final critical-point theorems are separate consumers.
-/

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- A uniform global L1 Poincare constant for the actual volume mean and the
actual gradient of every smooth real function on the connected surface. -/
theorem integral_abs_sub_mean_le_gradient (g : SmoothMetric M) :
    letI _surfacePoincareMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ u →
      (∫ x, |u x - (∫ y, u y ∂riemannianVolume g) / (riemannianVolume g).real univ|
        ∂riemannianVolume g) ≤ C * ∫ x, ‖gradient u x‖ ∂riemannianVolume g := by
  let _surfacePoincareMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  classical
  choose U A hU hp _hsource hA hlocal using (fun p : M ↦ exists_chart_local_l1_poincare g p)
  have hcover : univ ⊆ ⋃ p, U p := fun p _ ↦ mem_iUnion.mpr ⟨p, hp p⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  obtain ⟨p, hps, _hp⟩ := mem_iUnion₂.mp (hs (mem_univ (Classical.choice inferInstance : M)))
  let : Nonempty ↥s := ⟨⟨p, hps⟩⟩
  have hscover : ⋃ p : ↥s, U p = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨p, hps, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact mem_iUnion.mpr ⟨⟨p, hps⟩, hx⟩
  obtain ⟨C, hC, hCbound⟩ := exists_finiteCover_l1_poincare_constant (riemannianVolume g)
    (fun p : ↥s ↦ U p) (fun p ↦ hU p) (fun p ↦ ⟨p, hp p⟩) hscover
    (fun p ↦ A p) (fun p ↦ (hA p).le)
  refine ⟨C, hC, ?_⟩
  intro u hu
  have hui : Integrable u (riemannianVolume g) :=
    hu.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
  have hG : Continuous (fun x ↦ ‖gradient u x‖) := by
    have h := gradient_contMDiff u hu
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
      (h.inner_bundle h).continuous.sqrt
  have hGi : Integrable (fun x ↦ ‖gradient u x‖) (riemannianVolume g) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE : 0 ≤ ∫ x, ‖gradient u x‖ ∂riemannianVolume g := by
    simpa using integral_mono (integrable_const (0 : ℝ)) hGi (fun x ↦ norm_nonneg _)
  choose c hc using (fun p : ↥s ↦ hlocal p u hu)
  exact hCbound u hui _ hE c hc

/-- A uniform L1 Poincare bound for smooth functions with zero actual
Riemannian-volume integral. -/
theorem integral_abs_le_gradient_of_integral_eq_zero (g : SmoothMetric M) :
    letI _surfacePoincareMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ u →
      (∫ x, u x ∂riemannianVolume g) = 0 →
        (∫ x, |u x| ∂riemannianVolume g) ≤ C * ∫ x, ‖gradient u x‖ ∂riemannianVolume g := by
  let _surfacePoincareMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨C, hC, hbound⟩ := integral_abs_sub_mean_le_gradient g
  refine ⟨C, hC, ?_⟩
  intro u hu hmean
  simpa only [hmean, zero_div, sub_zero] using hbound u hu

end CriticalPoint
