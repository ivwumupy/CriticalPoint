module

public import CriticalPoint.Asymptotics.FiniteCriticalFlatLocus
public import CriticalPoint.Geometry.FinitePuncturedSurface
public import CriticalPoint.Geometry.NormalizedCoverKernel
public import CriticalPoint.Geometry.SingularTranslationSphere
import CriticalPoint.Asymptotics.CriticalCountGrowth

/-! Classification by the exceptional set of the limiting projection, §5.5. -/

public section
open Bundle Set
open scoped Manifold ContDiff
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
  [CompactSpace M] [ConnectedSpace M] [T2Space M]

/-- A bounded-critical sequence gives either spherical topology or the full
lattice and one-variable conformal metric of Proposition 5.6. -/
theorem sphere_or_torus_of_finite_critical_sequence (hM : SurfaceOrientable M)
    (g : SmoothMetric M) (hs : HasFiniteCriticalSequence g) :
    IsSphereSurface M ∨ (IsTorusSurface M ∧ HasTorusMetricPresentation g) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨D, f, P, hD, hf, htr, hchart, hloc, hend⟩ :=
    exists_flat_locus_of_finite_critical_sequence g hs
  by_cases h : D = ∅
  · subst D
    simp only [compl_empty, mem_univ, forall_true_left, subset_univ, true_and,
      contMDiffOn_univ] at hf htr hchart hloc
    right
    apply torus_of_flat_charts_and_normalized_killing hM g f hf P _ htr hloc
    intro x
    obtain ⟨c, hc, hflat⟩ := hchart x
    exact ⟨c, hflat, hc⟩
  · left
    let U : TopologicalSpace.Opens M := ⟨Dᶜ, hD.isClosed.isOpen_compl⟩
    let : ConnectedSpace U := connectedSpace_compl_finite_on_surface hD
    obtain ⟨r, hr, hcover⟩ := exists_flat_radius_of_logarithmic_ends g f D hchart hend
    obtain ⟨q, hq, _, hp, hperiod, hmetric⟩ := exists_regular_metric_cover hM g f U hr hcover
    apply isSphereSurface_of_punctured_translation_cover g U (by simpa [U] using hD)
      (by simpa [U] using h) q hq hp _ hperiod _ (fun _ ↦ Real.exp_pos _) hmetric

/-- Theorem 1.3 follows by applying Theorem 1.2 to the spherical alternative. -/
theorem torus_of_finite_critical_sequence_of_sphere_growth (hM : SurfaceOrientable M)
    (g : SmoothMetric M) (hs : HasFiniteCriticalSequence g)
    (hsphere : IsSphereSurface M → CriticalCountsDiverge g) :
    IsTorusSurface M ∧ HasTorusMetricPresentation g := by
  rcases sphere_or_torus_of_finite_critical_sequence hM g hs with h | ht
  · exact ((criticalCountsDiverge_iff_no_finite_sequence g).mp (hsphere h) hs).elim
  · exact ht

end CriticalPoint
