module

public import CriticalPoint.Asymptotics.CriticalCountGrowth
import CriticalPoint.Asymptotics.GlobalKilling
import CriticalPoint.Asymptotics.RigidityWithoutRegularity
import CriticalPoint.Asymptotics.GenericGrowth
import CriticalPoint.Asymptotics.FiniteCriticalClassification
import CriticalPoint.Asymptotics.WavelengthHankelContradiction
import CriticalPoint.Asymptotics.WavelengthLogMeanGrowth

/-! The three main theorems of Gu–Yau and their generic corollary. -/

open Bundle
open scoped Manifold ContDiff
namespace CriticalPoint.MainTheorems

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
  [CompactSpace M] [ConnectedSpace M] [T2Space M]

/-- Gu–Yau, Theorem 1.1. -/
public theorem global_killing_of_bounded_critical_sequence
    (hM : SurfaceOrientable M) (g : SmoothMetric M) (hs : HasFiniteCriticalSequence g) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    HasGlobalKillingField (M := M) :=
  global_killing_of_finite_critical_sequence hM g hs

set_option linter.unusedSectionVars false in
/-- Gu–Yau, Theorem 1.2. The normalized limit would have both the inherited
critical-point bound and the Fourier–Bessel oscillations of §7. -/
public theorem theorem_1_2 (hM : IsSphereSurface M) (g : SmoothMetric M) :
    CriticalCountsDiverge g := by
  apply (criticalCountsDiverge_iff_no_finite_sequence g).2
  intro hs
  obtain ⟨s, φ, U, hφ, hU, he, hn, hu, hj⟩ :=
    exists_sphere_complex_helmholtz_limit g hM hs
  let J := Complex.orthonormalBasisOneI.repr.symm
  have hmean := s.complex_wavelength_log_mean_growth hφ.tendsto_atTop J hU he hn hu hj
  obtain ⟨hg, a, ha, hcircle⟩ := s.complex_energy_growth_and_circles hφ.tendsto_atTop J hU
    hu hj he (finite_helmholtz_energy_zeros U hU he hn) hmean
  exact s.false_of_helmholtz_growth hφ.tendsto_atTop hU he hn hu hj hg ha hcircle

/-- Gu–Yau, Theorem 1.3. The spherical alternative is excluded by Theorem 1.2. -/
public theorem theorem_1_3 (hM : SurfaceOrientable M)
    (g : SmoothMetric M) (hs : HasFiniteCriticalSequence g) :
    IsTorusSurface M ∧ HasTorusMetricPresentation g :=
  torus_of_finite_critical_sequence_of_sphere_growth hM g hs (fun h ↦ theorem_1_2 h g)

public theorem local_killing_of_bounded_critical_sequence
    (g : SmoothMetric M) (hs : HasFiniteCriticalSequence g) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    HasLocalKillingField (M := M) :=
  metric_has_rigidity_of_finite_critical_sequence g hs

/-- The unnumbered generic corollary following Theorem 1.3. -/
public theorem generic_critical_count_growth : GenericGrowthStatement M := generic_growth

end CriticalPoint.MainTheorems
