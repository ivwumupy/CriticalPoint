module

public import CriticalPoint.Geometry.FlatCoverTorus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Choice of coordinates along the lifted parallel field in Proposition 5.6. -/

public section
open Bundle
open scoped Manifold ContDiff
namespace CriticalPoint

/-- A fixed nonzero direction annihilating the conformal factor can be used as the
vertical coordinate in the torus presentation. -/
theorem torus_of_oriented_euclidean_cover_direction {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] [IsManifold model ∞ M] [CompactSpace M] (hM : SurfaceOrientable M)
    (g : SmoothMetric M) (p : Plane → M) (hcov : IsCoveringMap p)
    (hp : IsLocalDiffeomorph model model ∞ p) (hs : Function.Surjective p)
    (v : M → ℝ) (hv : ContDiff ℝ ∞ (v ∘ p)) (e : Plane) (he : e ≠ 0)
    (hdir : ∀ z, fderiv ℝ (v ∘ p) z e = 0)
    (hg : ∀ z a b : Plane,
      let D := mfderiv model model p z
      let ι := (NormedSpace.fromTangentSpace z).symm
      g.inner (p z) (D (ι a)) (D (ι b)) = Real.exp (-2 * v (p z)) * inner ℝ a b) :
    IsTorusSurface M ∧ HasTorusMetricPresentation g := by
  let y : Plane := EuclideanSpace.single 1 1
  let u : Plane := ‖e‖⁻¹ • e
  have hnorm : ‖y‖ = ‖u‖ := by simp [y, u, norm_smul, norm_ne_zero_iff.mpr he]
  let A := (ℝ ∙ (y - u))ᗮ.reflection
  have hA : A y = u := Submodule.reflection_sub hnorm
  have hAD (z : Plane) : HasFDerivAt (A : Plane → Plane)
      A.toContinuousLinearEquiv.toContinuousLinearMap z :=
    A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hlocal : IsLocalDiffeomorph model model ∞ (p ∘ A) := fun z ↦
    (A.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z).comp model M (hp (A z))
  apply torus_of_oriented_euclidean_cover hM g (p ∘ A)
    (hcov.comp_homeomorph A.toHomeomorph) hlocal (hs.comp A.surjective) v
    (hv.comp A.toContinuousLinearEquiv.contDiff)
  · intro z
    change fderiv ℝ ((v ∘ p) ∘ A) z y = 0
    rw [fderiv_comp z (hv.differentiable (by simp) _) (hAD z).differentiableAt,
      (hAD z).fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (v ∘ p) (A z) (A y) = 0
    simp [hA, u, hdir]
  · intro z a b
    rw [mfderiv_comp z ((hp.contMDiff _).mdifferentiableAt (by simp))
      (hAD z).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, (hAD z).fderiv]
    simpa using (hg (A z) (A a) (A b))

end CriticalPoint
