module

public import CriticalPoint.Geometry.ConnectionSmoothness
public import CriticalPoint.Geometry.Gradient
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smoothness of the Hessian endomorphism

For a smooth scalar function, `hessian_contMDiff` proves that the actual
Levi-Civita Hessian from `Geometry.Surface` is a smooth section of Hom(TM,TM).
The Riemannian instance, gradient, connection and Hessian are unchanged; no
regularity assumption on the connection is added. The direct precursor
`leviCivita_hom_contMDiffAt` gives the same local Hom regularity for the
covariant derivative of any field smooth at the point.

A finite-dimensional family of linear operators is smooth exactly when its
evaluations are smooth. Apply this in tangent-bundle coordinates. Constant
model vectors give smooth local vector fields via the smooth inverse bundle
trivialization. Applying the actual covariant derivative to these fields is
smooth by `leviCivita_contMDiffAt`, so all evaluations of its Hom coordinates
are smooth. Specializing this local argument to the smooth gradient gives the
Hessian theorem. Local test fields need only be smooth at the chosen point,
not globally or outside their trivialization domain.

This supplies the endomorphism regularity used in Gu–Yau,
`critical-points.pdf`, §2.1. The proof uses Mathlib's finite-dimensional
operator-testing lemmas and smooth bundle-trivialization API, together with
the previously established smooth gradient and Levi-Civita differentiation.
-/

@[expose] public section

open Bundle ContinuousLinearMap Filter Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma contMDiffAt_endomorphism_of_apply {A : M → Plane →L[ℝ] Plane} {x : M}
    (h : ∀ v : Plane, ContMDiffAt model model ∞ (fun y ↦ A y v) x) :
    ContMDiffAt model 𝓘(ℝ, Plane →L[ℝ] Plane) ∞ A x := by
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_clm_apply.mpr (fun v ↦ (h v).continuousAt), ?_⟩
  apply contDiffWithinAt_clm_apply.mpr
  intro v
  exact (contMDiffAt_iff.mp (h v)).2

variable [IsManifold model ∞ M]

private lemma endomorphism_contMDiffAt_of_apply
    (A : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (h : ∀ Z : ∀ y : M, TangentSpace model y,
      ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x →
      ContMDiffAt model model.tangent ∞ (fun y ↦ (A y (Z y) : TangentBundle model M)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (A y)) x := by
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_endomorphism_of_apply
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

variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance hessianSmoothMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- The covariant derivative of a smooth field is locally a smooth tangent Hom section. -/
lemma leviCivita_hom_contMDiffAt
    (Y : ∀ y : M, TangentSpace model y) {x : M}
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        (CovariantDerivative.leviCivitaConnection model M Y y)) x := by
  apply endomorphism_contMDiffAt_of_apply
  intro X hX
  exact leviCivita_contMDiffAt X Y hX hY

/-- A smooth real function has a smooth actual Hessian as a tangent Hom section. -/
theorem hessian_contMDiff (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun y : M ↦ TangentSpace model y →L[ℝ] TangentSpace model y) x (hessian u x)) := by
  intro x
  exact leviCivita_hom_contMDiffAt (gradient u) (gradient_contMDiff u hu x)

end CriticalPoint
