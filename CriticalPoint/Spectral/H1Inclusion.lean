module

public import CriticalPoint.Spectral.H1Completion
import CriticalPoint.Geometry.GreenIdentity
import CriticalPoint.Geometry.LaplacianSmoothness

/-!
# Injectivity of the actual H1-to-L2 inclusion

For the given smooth metric on a compact Hausdorff smooth Borel surface, the
canonical map from the actual Dirichlet-norm completion to the actual L2 space
is injective. No connectedness, nonemptiness, or analytic closability assumption
is required, and the original H1 and L2 structures are unchanged.

For a smooth test function `v`, Green's identity rewrites the H1 inner product
against `v` as the L2 inner product against the smooth function `v - Δ_g v`.
First prove this on smooth representatives using genuine integrability, then
extend in the first argument by continuity and density in the native completion.
Equal L2 images therefore have equal H1 pairings against every smooth test
function; density separates them. In particular, this proves the zero-kernel
property rather than assuming closability. Compactness and resolvents are not
asserted here.

Source role: the standard Sobolev inclusion underlying the geometric spectral
realization used by Gu–Yau, `critical-points.pdf`, Theorem 1.2; the integration by
parts is the actual metric Green identity with the div-grad Laplacian convention.
-/

@[expose] public section

open Bundle MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private def greenTest (g : SmoothMetric M) (v : C^∞⟮model, M; ℝ⟯) : C^∞⟮model, M; ℝ⟯ :=
  letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  ⟨fun x ↦ v x - laplacian v x, v.contMDiff.sub (laplacian_contMDiff v v.contMDiff)⟩

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private theorem smooth_green_pairing (g : SmoothMetric M) (u v : C^∞⟮model, M; ℝ⟯) :
    inner ℝ (smoothToH1 g u) (smoothToH1 g v) =
      inner ℝ (h1ToL2 g (smoothToH1 g u))
        (h1ToL2 g (smoothToH1 g (greenTest g v))) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨hgrad, hlap, hgreen⟩ :=
    integral_gradient_pairing_eq_neg_laplacian g u v u.contMDiff v.contMDiff
  have hmass : Integrable (fun x ↦ u x * v x) (riemannianVolume g) :=
    (u.contMDiff.mul v.contMDiff).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hL2 : inner ℝ (h1ToL2 g (smoothToH1 g u))
      (h1ToL2 g (smoothToH1 g (greenTest g v))) =
        ∫ x, u x * (v x - laplacian v x) ∂riemannianVolume g := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h1ToL2_coeFn g u, h1ToL2_coeFn g (greenTest g v)] with x hu hv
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
      exact Filter.Eventually.of_forall fun x ↦ (mul_sub (u x) (v x) (laplacian v x)).symm

private theorem h1_green_pairing (g : SmoothMetric M) (z : H1 g)
    (v : C^∞⟮model, M; ℝ⟯) :
    inner ℝ z (smoothToH1 g v) =
      inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g (greenTest g v))) := by
  refine (smoothToH1_denseRange g).induction_on z ?_ (fun u ↦ smooth_green_pairing g u v)
  exact isClosed_eq (continuous_id.inner continuous_const)
    ((h1ToL2 g).continuous.inner continuous_const)

/-- The canonical map from the actual H1 completion to the metric L2 space is injective. -/
theorem h1ToL2_injective (g : SmoothMetric M) : Function.Injective (h1ToL2 g) := by
  intro z w h
  apply (smoothToH1_denseRange g).eq_of_inner_left ℝ
  intro v
  rw [h1_green_pairing, h1_green_pairing, h]

end CriticalPoint
