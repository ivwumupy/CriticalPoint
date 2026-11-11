module

public import CriticalPoint.Geometry.FlatCoverPeriods
public import CriticalPoint.Geometry.FlatCoverMetric
public import CriticalPoint.Geometry.OrientedCover
public import CriticalPoint.Geometry.TorusConformalFactor
public import CriticalPoint.Geometry.LatticeTorusDiffeomorph

/-! The classification of the nonsingular oriented Euclidean cover in §5.5. -/

public section
open Bundle
open scoped Manifold ContDiff
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- The fibers of the Euclidean conformal cover are exactly the cosets of its
translation periods. This applies also to the noncompact regular locus. -/
theorem fiber_eq_iff_sub_mem_of_oriented_euclidean_cover (hM : SurfaceOrientable M)
    (g : SmoothMetric M) (p : Plane → M) (hcov : IsCoveringMap p)
    (hp : IsLocalDiffeomorph model model ∞ p) (v : M → ℝ)
    (hg : ∀ z a b : Plane,
      let D := mfderiv model model p z
      let ι := (NormedSpace.fromTangentSpace z).symm
      g.inner (p z) (D (ι a)) (D (ι b)) = Real.exp (-2 * v (p z)) * inner ℝ a b) :
    ∀ z w, p z = p w ↔ z - w ∈ coverPeriods p := by
  apply fiber_eq_iff_sub_mem_coverPeriods hcov
  intro h hh
  have hdeck (z : Plane) : p (h z) = p z := congrFun hh z
  exact ⟨isometry_deck_of_conformal_cover g p hp v hg h hdeck,
    det_fderiv_pos_of_oriented_deck hM hp
      ((contDiff_deck_of_localDiffeomorph hp h.continuous hdeck).differentiable (by simp))
      hdeck 0⟩

/-- The lattice covering in a metric presentation determines the smooth
diffeomorphism type of the surface. -/
theorem HasTorusMetricPresentation.isTorusSurface {g : SmoothMetric M}
    (hg : HasTorusMetricPresentation g) : IsTorusSurface M := by
  obtain ⟨Γ, _, _, _, _, _, _, _, hs, hp, hf, _⟩ := hg
  exact isTorusSurface_of_translation_lattice Γ hp hs hf

/-- An oriented compact surface covered by its Euclidean conformal metric,
with vertical parallel direction annihilating the conformal logarithm, has
the torus diffeomorphism and metric presentation of Theorem 1.3. -/
theorem torus_of_oriented_euclidean_cover [CompactSpace M] (hM : SurfaceOrientable M)
    (g : SmoothMetric M) (p : Plane → M) (hcov : IsCoveringMap p)
    (hp : IsLocalDiffeomorph model model ∞ p) (hs : Function.Surjective p)
    (v : M → ℝ) (hv : ContDiff ℝ ∞ (v ∘ p))
    (hvert : ∀ z, fderiv ℝ (v ∘ p) z (EuclideanSpace.single 1 1) = 0)
    (hg : ∀ z a b : Plane,
      let D := mfderiv model model p z
      let ι := (NormedSpace.fromTangentSpace z).symm
      g.inner (p z) (D (ι a)) (D (ι b)) = Real.exp (-2 * v (p z)) * inner ℝ a b) :
    IsTorusSurface M ∧ HasTorusMetricPresentation g := by
  have hf := fiber_eq_iff_sub_mem_of_oriented_euclidean_cover hM g p hcov hp v hg
  have ht := torusMetricPresentation_of_translation_cover g p hp hs (coverPeriods p)
    hf v hv hvert hg
  exact ⟨ht.isTorusSurface, ht⟩

end CriticalPoint
