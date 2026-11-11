module

public import CriticalPoint.Spectral.DirichletForm
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The actual H1 completion and its map to L2

This module completes the mass-plus-Dirichlet norm on native smooth real maps,
using a type synonym to distinguish this norm from other smooth-function
structures. The original metric, volume, and real module operations are retained.
The actual L2 mass is bounded by the Dirichlet norm, so native completion extends
the smooth-to-L2 map to a continuous linear contraction. It does not assert that
the completed map is injective or compact and does not construct a resolvent.

Source role: Sobolev/Hilbert groundwork for the geometric spectral genericity
input used by Gu–Yau, `critical-points.pdf`, Theorem 1.2.
-/

@[expose] public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- Native smooth maps, distinguished by their actual metric Dirichlet norm. -/
def DirichletSmooth (_g : SmoothMetric M) : Type _ := C^∞⟮model, M; ℝ⟯

instance (g : SmoothMetric M) : AddCommGroup (DirichletSmooth g) :=
  inferInstanceAs (AddCommGroup C^∞⟮model, M; ℝ⟯)

instance (g : SmoothMetric M) : Module ℝ (DirichletSmooth g) :=
  inferInstanceAs (Module ℝ C^∞⟮model, M; ℝ⟯)

/-- The wrapper changes only the norm, not the underlying smooth function or module. -/
def dirichletSmoothEquiv (g : SmoothMetric M) :
    DirichletSmooth g ≃ₗ[ℝ] C^∞⟮model, M; ℝ⟯ := LinearEquiv.refl ℝ _

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

instance (g : SmoothMetric M) : InnerProductSpace.Core ℝ (DirichletSmooth g) :=
  dirichletInnerProductCore g

instance (g : SmoothMetric M) : NormedAddCommGroup (DirichletSmooth g) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance (g : SmoothMetric M) : InnerProductSpace ℝ (DirichletSmooth g) :=
  InnerProductSpace.ofCore
    (inferInstance : InnerProductSpace.Core ℝ (DirichletSmooth g)).toCore

/-- The wrapper's inner product is exactly the original mass-plus-gradient form. -/
theorem dirichletSmooth_inner (g : SmoothMetric M) (u v : DirichletSmooth g) :
    inner ℝ u v = dirichletForm g (dirichletSmoothEquiv g u) (dirichletSmoothEquiv g v) := rfl

/-- Squared norm on smooth representatives is the actual Dirichlet energy. -/
theorem dirichletSmooth_norm_sq (g : SmoothMetric M) (u : DirichletSmooth g) :
    ‖u‖ ^ 2 = dirichletForm g (dirichletSmoothEquiv g u) (dirichletSmoothEquiv g u) :=
  (real_inner_self_eq_norm_sq u).symm

/-- Every native smooth scalar is square-integrable for the actual finite volume. -/
theorem smooth_memLp_two (g : SmoothMetric M) (u : C^∞⟮model, M; ℝ⟯) :
    MemLp u 2 (riemannianVolume g) :=
  u.contMDiff.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The real-linear map taking an actual smooth function to its L2 class. -/
def dirichletSmoothToL2Linear (g : SmoothMetric M) :
    DirichletSmooth g →ₗ[ℝ] Lp ℝ 2 (riemannianVolume g) where
  toFun u := (smooth_memLp_two g (dirichletSmoothEquiv g u)).toLp (dirichletSmoothEquiv g u)
  map_add' u v := by
    exact MemLp.toLp_add (smooth_memLp_two g (dirichletSmoothEquiv g u))
      (smooth_memLp_two g (dirichletSmoothEquiv g v))
  map_smul' r u := by
    exact MemLp.toLp_const_smul r (smooth_memLp_two g (dirichletSmoothEquiv g u))

private theorem dirichletSmoothToL2Linear_coeFn (g : SmoothMetric M) (u : DirichletSmooth g) :
    (dirichletSmoothToL2Linear g u : M → ℝ) =ᵐ[riemannianVolume g] (dirichletSmoothEquiv g u) :=
  (smooth_memLp_two g (dirichletSmoothEquiv g u)).coeFn_toLp

private theorem dirichletSmoothToL2Linear_norm_sq (g : SmoothMetric M) (u : DirichletSmooth g) :
    ‖dirichletSmoothToL2Linear g u‖ ^ 2 = ∫ x, (dirichletSmoothEquiv g u x) ^ 2 ∂riemannianVolume g := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [dirichletSmoothToL2Linear_coeFn g u] with x hx
  simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem dirichletSmoothToL2Linear_norm_le (g : SmoothMetric M) (u : DirichletSmooth g) :
    ‖dirichletSmoothToL2Linear g u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [dirichletSmoothToL2Linear_norm_sq, dirichletSmooth_norm_sq]
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply integral_mono (smooth_memLp_two g (dirichletSmoothEquiv g u)).integrable_sq
    (dirichletForm_integrable g _ _)
  intro x
  simp only [pow_two]
  exact le_add_of_nonneg_right real_inner_self_nonneg

/-- The canonical contraction on the genuine smooth Dirichlet space. -/
def dirichletSmoothToL2 (g : SmoothMetric M) :
    DirichletSmooth g →L[ℝ] Lp ℝ 2 (riemannianVolume g) :=
  (dirichletSmoothToL2Linear g).mkContinuous 1 (fun u ↦ by
    simpa only [one_mul] using dirichletSmoothToL2Linear_norm_le g u)

/-- The actual H1 Hilbert completion of the Dirichlet norm. -/
abbrev H1 (g : SmoothMetric M) := UniformSpace.Completion (DirichletSmooth g)

/-- Native smooth maps have a canonical real-linear image in the H1 completion. -/
def smoothToH1 (g : SmoothMetric M) : C^∞⟮model, M; ℝ⟯ →ₗ[ℝ] H1 g :=
  (UniformSpace.Completion.toComplL : DirichletSmooth g →L[ℝ] H1 g).toLinearMap.comp
    (dirichletSmoothEquiv g).symm.toLinearMap

/-- The native completed inner product restricts to the actual Dirichlet form. -/
theorem smoothToH1_inner (g : SmoothMetric M) (u v : C^∞⟮model, M; ℝ⟯) :
    inner ℝ (smoothToH1 g u) (smoothToH1 g v) = dirichletForm g u v :=
  UniformSpace.Completion.inner_coe _ _

/-- The actual mass-plus-gradient energy is preserved by the completion inclusion. -/
theorem smoothToH1_norm_sq (g : SmoothMetric M) (u : C^∞⟮model, M; ℝ⟯) :
    ‖smoothToH1 g u‖ ^ 2 = dirichletForm g u u := by
  rw [← real_inner_self_eq_norm_sq, smoothToH1_inner]

/-- Smooth representatives are dense in this native completion. -/
theorem smoothToH1_denseRange (g : SmoothMetric M) : DenseRange (smoothToH1 g) := by
  exact UniformSpace.Completion.denseRange_coe.comp
    (dirichletSmoothEquiv g).symm.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

/-- The canonical real-linear contraction from the actual H1 completion to L2. -/
def h1ToL2 (g : SmoothMetric M) : H1 g →L[ℝ] Lp ℝ 2 (riemannianVolume g) :=
  (dirichletSmoothToL2 g).fromCompletion

/-- Completion extension agrees exactly with the genuine smooth L2 representative. -/
theorem h1ToL2_coe (g : SmoothMetric M) (u : C^∞⟮model, M; ℝ⟯) :
    h1ToL2 g (smoothToH1 g u) =
      (smooth_memLp_two g u).toLp u :=
  ContinuousLinearMap.fromCompletion_apply_coe (dirichletSmoothToL2 g) _

/-- On a smooth input, the actual L2 representative is almost everywhere that input. -/
theorem h1ToL2_coeFn (g : SmoothMetric M) (u : C^∞⟮model, M; ℝ⟯) :
    (h1ToL2 g (smoothToH1 g u) : M → ℝ) =ᵐ[riemannianVolume g] u := by
  rw [h1ToL2_coe]
  exact (smooth_memLp_two g u).coeFn_toLp

/-- The extension is a contraction on every completed element. -/
theorem h1ToL2_apply_norm_le (g : SmoothMetric M) (u : H1 g) :
    ‖h1ToL2 g u‖ ≤ ‖u‖ := by
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le ((h1ToL2 g).continuous.norm) continuous_norm
  | ih u =>
      simpa only [h1ToL2, ContinuousLinearMap.fromCompletion_apply_coe,
        UniformSpace.Completion.norm_coe, dirichletSmoothToL2,
        LinearMap.mkContinuous_apply] using dirichletSmoothToL2Linear_norm_le g u

/-- The actual H1-to-L2 map has operator norm at most one. -/
theorem h1ToL2_norm_le (g : SmoothMetric M) : ‖h1ToL2 g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using h1ToL2_apply_norm_le g u

end CriticalPoint
