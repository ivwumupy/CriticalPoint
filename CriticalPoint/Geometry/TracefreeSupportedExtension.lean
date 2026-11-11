module

public import CriticalPoint.Spectral.TracefreeH1

/-!
# Supported extension of local smooth tracefree tensors

For the original smooth surface and metric `g`, a native tangent endomorphism
field smooth, metric-self-adjoint and trace-zero on an open set `V` becomes a
global `TracefreeSmooth g` field after multiplication by a native smooth real
cutoff whose closed support lies in `V`. The principal theorem gives the exact
pointwise product. Thus the extension vanishes outside the cutoff support and
agrees with the local field wherever the cutoff equals one. Compact support of
the cutoff also gives compact support of the extension.

The open set need not be a chart source, and the cutoff can have either sign.
No global regularity of the original field, compactness of the surface, measure
structure, or analytic estimate is required. The self-adjointness condition uses
exactly the Riemannian bundle instance associated to `g` in `TracefreeSmooth`.

Mathlib's `ContMDiffOn.smul_section_of_tsupport` proves smoothness in the actual
tangent Hom bundle. On the cutoff support, scalar linearity preserves symmetry
and zero trace; off support the product is zero. This is the supported-extension
step for gluing local smooth representatives of the native H1 tensor solution
in the elliptic regularity argument of Gu–Yau, `critical-points.pdf`, Theorem 3.6,
pp. 10–11. The global reconstruction and elliptic regularity are separate results.
-/

public section

open Bundle ContinuousLinearMap Set
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- A smooth cutoff supported in an open patch extends a locally smooth,
metric-self-adjoint, trace-zero native tangent endomorphism field by its exact
pointwise product with the cutoff. -/
theorem exists_tracefreeSmooth_supported_extension (g : SmoothMetric M)
    (V : Set M) (hV : IsOpen V) (χ : C^∞⟮model, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ V)
    (F : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hF : ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (F x)) V)
    (hSTF : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
      ∀ x ∈ V,
        (∀ v w, inner ℝ (F x v) w = inner ℝ v (F x w)) ∧
        LinearMap.trace ℝ (TangentSpace model x) (F x).toLinearMap = 0) :
    ∃ U : TracefreeSmooth g, ∀ x, U.1 x = χ x • F x := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hsm : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (χ x • F x)) :=
    χ.contMDiff.contMDiffOn.smul_section_of_tsupport hV hχ hF
  refine ⟨⟨⟨fun x ↦ χ x • F x, hsm⟩, ?_, ?_⟩, fun _ ↦ rfl⟩
  · intro x v w
    change inner ℝ ((χ x • F x) v) w = inner ℝ v ((χ x • F x) w)
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · simp only [smul_apply, real_inner_smul_left, real_inner_smul_right,
        (hSTF x (hχ hx)).1]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_apply,
        inner_zero_left, inner_zero_right]
  · intro x
    change LinearMap.trace ℝ (TangentSpace model x) (χ x • F x).toLinearMap = 0
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · simp only [ContinuousLinearMap.toLinearMap_smul, map_smul,
        (hSTF x (hχ hx)).2, smul_zero]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul,
        ContinuousLinearMap.toLinearMap_zero, map_zero]

end CriticalPoint
