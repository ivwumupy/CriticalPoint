module

public import CriticalPoint.Geometry.EndomorphismDerivative
public import CriticalPoint.Geometry.ConnectionSmoothness
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Local Hom smoothness of the actual endomorphism derivative

If a tangent endomorphism field `Q` and a direction field `Y` are C∞ only at
`x`, the actual induced derivative `y ↦ endomorphismDerivative Q y (Y y)` is a
C∞ tangent Hom section at `x`. The metric, tangent norms, bundle structures and
Levi-Civita connection remain exactly the caller's.

Test Hom coordinates on constant model vectors transported by the actual
smooth inverse trivialization. For any such test section `Z`, the defining
product rule identifies the derivative action with `∇_Y(Q Z) - Q(∇_Y Z)` on a
genuine neighborhood. Both terms are C∞ at `x` by local Levi-Civita smoothness
and smooth bundle evaluation. Only eventual C¹ regularity of `Q,Z` is needed
to justify that equality; C∞ at a point is never promoted to eventual C∞.
Finite-dimensional operator testing and the native Hom-coordinate criterion
then reconstruct the genuine Hom section's regularity.

Source role: the local induced-connection regularity needed for iterating
endomorphism derivatives and the finite-type Killing calculus underlying the
Beig–Chruściel–Schoen input to Gu–Yau, `critical-points.pdf`, Theorem 1.2.
This proves neither Hom curvature commutation nor invariant preservation or
genericity. No normal frame, abstract replacement connection, or unproved
smoothness of an induced Hom connection is assumed.
-/

@[expose] public section

open Bundle ContinuousLinearMap Filter Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma derivativeSmooth_clm_of_apply {A : M → Plane →L[ℝ] Plane} {x : M}
    (h : ∀ v : Plane, ContMDiffAt model model ∞ (fun y ↦ A y v) x) :
    ContMDiffAt model 𝓘(ℝ, Plane →L[ℝ] Plane) ∞ A x := by
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_clm_apply.mpr (fun v ↦ (h v).continuousAt), ?_⟩
  apply contDiffWithinAt_clm_apply.mpr
  intro v
  exact (contMDiffAt_iff.mp (h v)).2

variable [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance endomorphismDerivativeSmoothnessMetricC1 :
    IsContMDiffRiemannianBundle model 1 Plane (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma derivativeSmooth_hom_of_apply
    (A : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (h : ∀ Z : ∀ y : M, TangentSpace model y,
      ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x →
      ContMDiffAt model model.tangent ∞ (fun y ↦ (A y (Z y) : TangentBundle model M)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (A y)) x := by
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply derivativeSmooth_clm_of_apply
  intro v
  let e := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hv : ContMDiffAt model (model.prod 𝓘(ℝ, Plane)) ∞
      (fun y : M ↦ TotalSpace.mk' Plane (E := fun _ : M ↦ Plane) y v) x := by
    rw [contMDiffAt_section]
    exact contMDiffAt_const
  have hZ := (e.contMDiffAt_symmL (n := ∞) hx).clm_bundle_apply hv
  have hAZ := h (fun y ↦ e.symmL ℝ y v) hZ
  have hc := (e.contMDiffAt_section_iff hx).mp hAZ
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  change e.continuousLinearMapAt ℝ y (A y (e.symmL ℝ y v)) =
    (e ⟨y, A y (e.symmL ℝ y v)⟩).2
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy _

/-- The actual induced derivative in a locally smooth direction is a locally
smooth tangent Hom section, assuming smoothness only at the evaluation point. -/
theorem endomorphismDerivative_hom_contMDiffAt
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (Y : ∀ y : M, TangentSpace model y) {x : M}
    (hQ : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        (endomorphismDerivative Q y (Y y))) x := by
  apply derivativeSmooth_hom_of_apply
  intro Z hZ
  have hleft := leviCivita_contMDiffAt Y (fun y ↦ Q y (Z y)) hY
    (hQ.clm_bundle_apply hZ)
  have hright := hQ.clm_bundle_apply (leviCivita_contMDiffAt Y Z hY hZ)
  apply (hleft.sub_section hright).congr_of_eventuallyEq
  have hQ₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) 1
      (fun z ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun w : M ↦ TangentSpace model w →L[ℝ] TangentSpace model w) z (Q z)) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hQ.of_le (by simp))
  have hZ₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt model model.tangent 1
      (fun z ↦ (Z z : TangentBundle model M)) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hZ.of_le (by simp))
  filter_upwards [hQ₁, hZ₁] with y hQy hZy
  exact congrArg (fun v : TangentSpace model y ↦ (v : TangentBundle model M))
    (endomorphismDerivative_apply Q (hQy.mdifferentiableAt one_ne_zero)
      Z (hZy.mdifferentiableAt one_ne_zero) (Y y))

end CriticalPoint
