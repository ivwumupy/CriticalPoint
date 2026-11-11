module

public import CriticalPoint.Analysis.SurfaceEllipticRegularity
public import CriticalPoint.Spectral.GeometricResolvent
public import CriticalPoint.Geometry.RiemannianVolumePositive

/-!
# Actual resolvent eigenvectors are smooth metric Laplace eigenfunctions

Every nonzero vector of the original metric L2 space satisfying the actual
`geometricResolvent` eigen-equation with a positive eigenvalue μ is the L2 class
of a genuine smooth nonzero eigenfunction of the original metric Laplacian,
with eigenvalue μ⁻¹ - 1 for minus the div-grad Laplacian. The endpoint μ = 1 is
allowed and corresponds to Laplace eigenvalue zero. The companion equivalence
identifies membership in the original positive resolvent eigenspace exactly
with this smooth realization. No smooth representative or regularity premise,
connectedness, nonemptiness or positivity of μ⁻¹ - 1 is assumed.

For a true resolvent eigenvector f, the original H1 element μ⁻¹ J† f has L2
image f. The actual adjoint Riesz identity gives precisely the native H1 weak
eigen-equation. The proved original-metric elliptic regularity supplies its
smooth representative. The genuine shifted resolvent characterization then
identifies the smooth shifted Laplacian with μ⁻¹ times that representative.
Full support of the original metric volume makes the native smooth-to-L2 map
injective, converting the L2 identity into the pointwise original Laplace
equation. Conversely, the pointwise smooth equation and the actual shifted
inverse identity recover the literal original resolvent eigen-equation.

This is the smooth geometric spectral realization used by the Uhlenbeck
spectral-genericity input underlying Gu–Yau, `critical-points.pdf`, Theorem 1.2.
The operator, H1 completion, inclusion, metric and volume are the existing
native geometric constructions; no replacement spectral data is introduced.
-/

public section

open Bundle MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private theorem smooth_metricL2_injective (g : SmoothMetric M) :
    Function.Injective (fun u : C^∞⟮model, M; ℝ⟯ ↦ h1ToL2 g (smoothToH1 g u)) := by
  intro u v h
  change h1ToL2 g (smoothToH1 g u) = h1ToL2 g (smoothToH1 g v) at h
  have hu := h1ToL2_coeFn g u
  have hv := h1ToL2_coeFn g v
  rw [h] at hu
  apply Subtype.ext
  exact (riemannianVolume g).eq_of_ae_eq (hu.symm.trans hv)
    u.contMDiff.continuous v.contMDiff.continuous

theorem exists_smooth_geometricResolvent_eigenfunction
    (g : SmoothMetric M) (μ : ℝ) (hμ : 0 < μ)
    (f : Lp ℝ 2 (riemannianVolume g)) (hf : f ≠ 0)
    (heigen : geometricResolvent g f = μ • f) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ u : C^∞⟮model, M; ℝ⟯,
      h1ToL2 g (smoothToH1 g u) = f ∧ IsEigenfunction (u : M → ℝ) (μ⁻¹ - 1) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let z : H1 g := μ⁻¹ • h1RieszSolution g f
  have hμne : μ ≠ 0 := ne_of_gt hμ
  have hJz : h1ToL2 g z = f := by
    change h1ToL2 g (μ⁻¹ • h1RieszSolution g f) = f
    rw [map_smul]
    change μ⁻¹ • geometricResolvent g f = f
    rw [heigen, smul_smul, inv_mul_cancel₀ hμne, one_smul]
  have hweak : ∀ v : C^∞⟮model, M; ℝ⟯,
      inner ℝ z (smoothToH1 g v) =
        (1 + (μ⁻¹ - 1)) * inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g v)) := by
    intro v
    change inner ℝ (μ⁻¹ • h1RieszSolution g f) (smoothToH1 g v) = _
    rw [real_inner_smul_left, h1RieszSolution_inner, hJz]
    ring
  obtain ⟨u, hu⟩ := exists_smooth_representative_of_h1_weak_eigen g z (μ⁻¹ - 1) hweak
  have hJu : h1ToL2 g (smoothToH1 g u) = f := by rw [hu, hJz]
  have hR : geometricResolvent g (μ⁻¹ • f) = h1ToL2 g (smoothToH1 g u) := by
    rw [map_smul, heigen, smul_smul, inv_mul_cancel₀ hμne, one_smul, hJu]
  have hsource := (geometricResolvent_eq_smooth_iff g (μ⁻¹ • f) u).mp hR
  have hshift : smoothOneSubLaplacian g u = μ⁻¹ • u := by
    apply smooth_metricL2_injective g
    change h1ToL2 g (smoothToH1 g (smoothOneSubLaplacian g u)) =
      h1ToL2 g (smoothToH1 g (μ⁻¹ • u))
    rw [← hsource, map_smul, map_smul, hJu]
  have hunonzero : (u : M → ℝ) ≠ 0 := by
    intro hu0
    have hu0' : u = 0 := Subtype.ext hu0
    apply hf
    rw [← hJu, hu0', map_zero, map_zero]
  refine ⟨u, hJu, u.contMDiff, hunonzero, ?_⟩
  intro x
  have hx := congrArg (fun v : C^∞⟮model, M; ℝ⟯ ↦ v x) hshift
  change u x - laplacian u x = μ⁻¹ * u x at hx
  linarith

/-- A nonzero original metric L2 vector belongs to a positive resolvent
eigenspace exactly when it is the L2 class of a smooth metric eigenfunction. -/
theorem geometricResolvent_eigenvector_iff_smooth_eigenfunction
    (g : SmoothMetric M) (μ : ℝ) (hμ : 0 < μ)
    (f : Lp ℝ 2 (riemannianVolume g)) (hf : f ≠ 0) :
    geometricResolvent g f = μ • f ↔
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ u : C^∞⟮model, M; ℝ⟯,
      h1ToL2 g (smoothToH1 g u) = f ∧ IsEigenfunction (u : M → ℝ) (μ⁻¹ - 1) := by
  constructor
  · exact exists_smooth_geometricResolvent_eigenfunction g μ hμ f hf
  · let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    rintro ⟨u, hu, heigen⟩
    have hμne : μ ≠ 0 := ne_of_gt hμ
    have hshift : smoothOneSubLaplacian g u = μ⁻¹ • u := by
      apply Subtype.ext
      funext x
      change u x - laplacian u x = μ⁻¹ * u x
      have hx := heigen.2.2 x
      linarith
    have hR := geometricResolvent_apply_smoothOneSubLaplacian g u
    rw [hshift, map_smul, map_smul, map_smul, hu] at hR
    calc
      geometricResolvent g f = μ • (μ⁻¹ • geometricResolvent g f) := by
        rw [smul_smul, mul_inv_cancel₀ hμne, one_smul]
      _ = μ • f := congrArg (fun v ↦ μ • v) hR

end CriticalPoint
