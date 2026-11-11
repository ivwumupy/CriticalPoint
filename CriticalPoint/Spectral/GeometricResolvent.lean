module

public import CriticalPoint.Spectral.H1Inclusion
public import CriticalPoint.Geometry.LaplacianSmoothness
public import Mathlib.Analysis.InnerProductSpace.Positive
import CriticalPoint.Spectral.SmoothL2Density
import CriticalPoint.Geometry.GreenIdentity

/-!
# The actual metric H1 Riesz resolvent

For a smooth metric `g` on a compact Hausdorff smooth Borel surface, let `J` be
`h1ToL2 g`, the proved injective contraction from the actual Dirichlet-norm H1
completion to the actual metric L2 space. Its Hilbert adjoint `J†` solves the H1
Riesz problem for an L2 source. The operator `geometricResolvent g = J ∘ J†` is
an injective symmetric positive contraction on that same L2 space.

The principal characterization `geometricResolvent_eq_smooth_iff` identifies
this operator with `(1 - Δ_g)⁻¹` on every smooth candidate: its value at `f` is
the L2 class of a smooth `u` exactly when `f` is the L2 class of `u - Δ_g u`.
`geometricResolvent_eq_h1_iff` gives the equivalent H1 variational formulation
against all native smooth tests. `h1_green_pairing` identifies the H1 pairing
against a smooth test with the actual L2 Green pairing. `geometricResolvent_green`
gives the smooth-test Green identity for every L2 source, with the div-grad sign
of Δ.

The adjoint identity and density of smooth representatives in H1 prove the
variational characterization. The actual metric Green identity identifies
smooth H1 pairings with L2 pairings against `v - Δ_g v`; continuity extends
this to arbitrary H1 elements. Smooth L2 density then identifies a source
uniquely. All metrics, measures, Hilbert structures and inclusion maps are the
original production ones. No compactness or elliptic regularity is assumed;
those are independent steps in the later spectral realization.

Source role: the standard shifted Laplacian resolvent underlying the spectral
genericity input used by Gu–Yau, `critical-points.pdf`, Theorem 1.2.
-/

@[expose] public section

open Bundle MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- The actual smooth shifted Laplacian, with the div-grad sign convention. -/
def smoothOneSubLaplacian (g : SmoothMetric M) (u : C^∞⟮model, M; ℝ⟯) :
    C^∞⟮model, M; ℝ⟯ :=
  letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  ⟨fun x ↦ u x - laplacian u x, u.contMDiff.sub (laplacian_contMDiff u u.contMDiff)⟩

/-- The shifted smooth operator uses exactly the original metric Laplacian. -/
theorem smoothOneSubLaplacian_apply (g : SmoothMetric M)
    (u : C^∞⟮model, M; ℝ⟯) (x : M) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    smoothOneSubLaplacian g u x = u x - laplacian u x := rfl

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The H1 Riesz solution of an actual L2 source is the adjoint of the inclusion. -/
def h1RieszSolution (g : SmoothMetric M) :
    Lp ℝ 2 (riemannianVolume g) →L[ℝ] H1 g :=
  (h1ToL2 g).adjoint

/-- The bounded geometric resolvent on the actual metric L2 space. -/
def geometricResolvent (g : SmoothMetric M) :
    Lp ℝ 2 (riemannianVolume g) →L[ℝ] Lp ℝ 2 (riemannianVolume g) :=
  (h1ToL2 g).comp (h1RieszSolution g)

/-- The actual H1 Riesz solution represents the L2 source functional. -/
theorem h1RieszSolution_inner (g : SmoothMetric M)
    (f : Lp ℝ 2 (riemannianVolume g)) (z : H1 g) :
    inner ℝ (h1RieszSolution g f) z = inner ℝ f (h1ToL2 g z) :=
  ContinuousLinearMap.adjoint_inner_left (h1ToL2 g) z f

/-- The Riesz solution map from L2 to the actual H1 completion is a contraction. -/
theorem h1RieszSolution_norm_le (g : SmoothMetric M) : ‖h1RieszSolution g‖ ≤ 1 := by
  change ‖(h1ToL2 g).adjoint‖ ≤ 1
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact h1ToL2_norm_le g

/-- The actual metric L2 resolvent has operator norm at most one. -/
theorem geometricResolvent_norm_le (g : SmoothMetric M) : ‖geometricResolvent g‖ ≤ 1 := by
  calc
    _ ≤ ‖h1ToL2 g‖ * ‖h1RieszSolution g‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul (h1ToL2_norm_le g) (h1RieszSolution_norm_le g)
      (norm_nonneg (h1RieszSolution g)) zero_le_one
    _ = 1 := one_mul 1

/-- The geometric resolvent is positive in the native Hilbert operator sense. -/
theorem geometricResolvent_isPositive (g : SmoothMetric M) :
    (geometricResolvent g).IsPositive :=
  (h1ToL2 g).isPositive_self_comp_adjoint

/-- The same real L2 operator is symmetric, as required by the spectral API. -/
theorem geometricResolvent_isSymmetric (g : SmoothMetric M) :
    (geometricResolvent g).toLinearMap.IsSymmetric :=
  (geometricResolvent_isPositive g).isSelfAdjoint.isSymmetric

/-- The resolvent quadratic form is exactly the squared norm of the H1 solution. -/
theorem geometricResolvent_inner_self (g : SmoothMetric M)
    (f : Lp ℝ 2 (riemannianVolume g)) :
    inner ℝ (geometricResolvent g f) f = ‖h1RieszSolution g f‖ ^ 2 := by
  change inner ℝ (h1ToL2 g (h1RieszSolution g f)) f = _
  rw [← ContinuousLinearMap.adjoint_inner_right]
  exact real_inner_self_eq_norm_sq _

/-- Native smooth functions have dense range through the actual H1/L2 inclusion. -/
theorem smoothToL2_denseRange (g : SmoothMetric M) :
    DenseRange (fun u : C^∞⟮model, M; ℝ⟯ ↦ h1ToL2 g (smoothToH1 g u)) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨u, hu, hd⟩ := exists_smooth_L2_approx g f hε
  refine ⟨u, ?_⟩
  rw [h1ToL2_coe, dist_comm]
  exact hd

/-- Smooth L2 density makes the actual H1 Riesz solution map injective. -/
theorem h1RieszSolution_injective (g : SmoothMetric M) :
    Function.Injective (h1RieszSolution g) := by
  intro f h hfh
  apply (smoothToL2_denseRange g).eq_of_inner_left ℝ
  intro v
  rw [← h1RieszSolution_inner, ← h1RieszSolution_inner, hfh]

/-- The geometric resolvent has zero kernel on the actual L2 space. -/
theorem geometricResolvent_injective (g : SmoothMetric M) :
    Function.Injective (geometricResolvent g) :=
  (h1ToL2_injective g).comp (h1RieszSolution_injective g)

/-- Smooth tests characterize the H1 Riesz solution with no regularity premise. -/
theorem h1RieszSolution_eq_iff (g : SmoothMetric M)
    (f : Lp ℝ 2 (riemannianVolume g)) (z : H1 g) :
    h1RieszSolution g f = z ↔ ∀ v : C^∞⟮model, M; ℝ⟯,
      inner ℝ z (smoothToH1 g v) =
        inner ℝ f (h1ToL2 g (smoothToH1 g v)) := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, h1RieszSolution_inner]
  · apply (smoothToH1_denseRange g).eq_of_inner_left ℝ
    intro v
    rw [h1RieszSolution_inner, h v]

/-- The actual L2 resolvent equals an H1 image exactly when its smooth variational
pairings represent the given source. -/
theorem geometricResolvent_eq_h1_iff (g : SmoothMetric M)
    (f : Lp ℝ 2 (riemannianVolume g)) (z : H1 g) :
    geometricResolvent g f = h1ToL2 g z ↔ ∀ v : C^∞⟮model, M; ℝ⟯,
      inner ℝ z (smoothToH1 g v) =
        inner ℝ f (h1ToL2 g (smoothToH1 g v)) := by
  rw [← h1RieszSolution_eq_iff]
  exact (h1ToL2_injective g).eq_iff

private theorem smooth_green_pairing_resolvent (g : SmoothMetric M)
    (u v : C^∞⟮model, M; ℝ⟯) :
    inner ℝ (smoothToH1 g u) (smoothToH1 g v) =
      inner ℝ (h1ToL2 g (smoothToH1 g u))
        (h1ToL2 g (smoothToH1 g (smoothOneSubLaplacian g v))) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨hgrad, hlap, hgreen⟩ :=
    integral_gradient_pairing_eq_neg_laplacian g u v u.contMDiff v.contMDiff
  have hmass : Integrable (fun x ↦ u x * v x) (riemannianVolume g) :=
    (u.contMDiff.mul v.contMDiff).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hL2 : inner ℝ (h1ToL2 g (smoothToH1 g u))
      (h1ToL2 g (smoothToH1 g (smoothOneSubLaplacian g v))) =
        ∫ x, u x * (v x - laplacian v x) ∂riemannianVolume g := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h1ToL2_coeFn g u,
      h1ToL2_coeFn g (smoothOneSubLaplacian g v)] with x hu hv
    simp only [hu, hv, Real.inner_apply]
    rfl
  rw [hL2, smoothToH1_inner]
  change (∫ x, u x * v x + inner ℝ (gradient u x) (gradient v x)
    ∂riemannianVolume g) = _
  rw [integral_add hmass hgrad, hgreen]
  calc
    _ = ∫ x, u x * v x - u x * laplacian v x ∂riemannianVolume g :=
      (integral_sub hmass hlap).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦
        (mul_sub (u x) (v x) (laplacian v x)).symm

/-- Green's formula extends the actual smooth Dirichlet pairing to every H1
completion element, against a native smooth test. -/
theorem h1_green_pairing (g : SmoothMetric M) (z : H1 g)
    (v : C^∞⟮model, M; ℝ⟯) :
    inner ℝ z (smoothToH1 g v) =
      inner ℝ (h1ToL2 g z)
        (h1ToL2 g (smoothToH1 g (smoothOneSubLaplacian g v))) := by
  refine (smoothToH1_denseRange g).induction_on z ?_
    (fun u ↦ smooth_green_pairing_resolvent g u v)
  exact isClosed_eq (continuous_id.inner continuous_const)
    ((h1ToL2 g).continuous.inner continuous_const)

/-- Every L2 source satisfies the actual smooth-test Green equation for `1 - Δ_g`. -/
theorem geometricResolvent_green (g : SmoothMetric M)
    (f : Lp ℝ 2 (riemannianVolume g)) (v : C^∞⟮model, M; ℝ⟯) :
    inner ℝ (geometricResolvent g f)
        (h1ToL2 g (smoothToH1 g (smoothOneSubLaplacian g v))) =
      inner ℝ f (h1ToL2 g (smoothToH1 g v)) := by
  change inner ℝ (h1ToL2 g (h1RieszSolution g f))
      (h1ToL2 g (smoothToH1 g (smoothOneSubLaplacian g v))) = _
  rw [← h1_green_pairing, h1RieszSolution_inner]

private theorem smooth_green_pairing_left_resolvent (g : SmoothMetric M)
    (u v : C^∞⟮model, M; ℝ⟯) :
    inner ℝ (smoothToH1 g u) (smoothToH1 g v) =
      inner ℝ (h1ToL2 g (smoothToH1 g (smoothOneSubLaplacian g u)))
        (h1ToL2 g (smoothToH1 g v)) := by
  calc
    _ = inner ℝ (smoothToH1 g v) (smoothToH1 g u) := real_inner_comm _ _
    _ = _ := smooth_green_pairing_resolvent g v u
    _ = _ := real_inner_comm _ _

/-- The genuine metric resolvent is the inverse of `1 - Δ_g` on smooth candidates.
The candidate uses the canonical H1 and L2 images; no smoothness of an arbitrary
resolvent value is assumed. -/
theorem geometricResolvent_eq_smooth_iff (g : SmoothMetric M)
    (f : Lp ℝ 2 (riemannianVolume g)) (u : C^∞⟮model, M; ℝ⟯) :
    geometricResolvent g f = h1ToL2 g (smoothToH1 g u) ↔
      f = h1ToL2 g (smoothToH1 g (smoothOneSubLaplacian g u)) := by
  rw [geometricResolvent_eq_h1_iff]
  constructor
  · intro h
    apply (smoothToL2_denseRange g).eq_of_inner_left ℝ
    intro v
    rw [← h v, smooth_green_pairing_left_resolvent]
  · intro h v
    rw [h, smooth_green_pairing_left_resolvent]

/-- Resolving the actual smooth source `u - Δ_g u` returns the L2 class of `u`. -/
theorem geometricResolvent_apply_smoothOneSubLaplacian (g : SmoothMetric M)
    (u : C^∞⟮model, M; ℝ⟯) :
    geometricResolvent g (h1ToL2 g (smoothToH1 g (smoothOneSubLaplacian g u))) =
      h1ToL2 g (smoothToH1 g u) :=
  (geometricResolvent_eq_smooth_iff g _ u).mpr rfl

end CriticalPoint
