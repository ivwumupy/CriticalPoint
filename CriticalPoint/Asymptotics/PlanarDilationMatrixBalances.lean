module

public import CriticalPoint.Asymptotics.PlanarDilationProjectionDivergence
public import CriticalPoint.Asymptotics.PlanarDilationActualAlignment

/-! The limiting projection equations (4.3) and (4.6) for the spherical dilations. -/

public section
open Real MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff Topology Manifold
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The common projection and gradient limits satisfy both the compactly weighted
divergence balance and the transverse alignment in Proposition 6.8. -/
theorem planar_dilation_matrix_balances {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z) (hn : U ≠ 0)
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    (hj : ∀ K : Set Plane, IsCompact K → ∀ i ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ i (s.rescaled (φ j))) (iteratedFDeriv ℝ i (U ∘ J)) atTop K)
    (R : ℕ → ℝ) (hR : ∀ j, 0 < R j) (hTop : Tendsto R atTop atTop) (n : ℕ)
    (k : ℕ → ℕ) (w : ℂ → ℝ) (G : ℂ → ℂ) (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n))
    (hk : StrictMono k) (hweak : PlanarDilationWeakLimit U R n k w G A) :
    let Q (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := 1 - (π/2) •
      (show Matrix (Fin 2) (Fin 2) ℝ from fun i j ↦ A i j z)
    (∀ᵐ z ∂dilationDiskMeasure n, (Q z).IsSymm ∧ (Q z).trace = 1 ∧ Q z * Q z = Q z) →
    (∀ i j (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ → Tendsto (fun l ↦ eLpNorm
      (fun z ↦ planarGradientProjectionEntry (helmholtzDilation U (R (k l))) i j z - Q z i j)
        p (dilationDiskMeasure n)) atTop (𝓝 0)) →
    HasPlanarWeightedProjectionBalance (dilationDiskOpen n) Q w G ∧
      ∀ᵐ z ∂dilationDiskMeasure n, ∀ i, ∑ j, Q z i j * inner ℝ (G z) (planarCoordinateAxis j) =
        inner ℝ (G z) (planarCoordinateAxis i) := by
  intro Q hproj hstrong
  have h₃ i j := hstrong i j 3 (by norm_num) (by norm_num)
  obtain ⟨hb,hd⟩ := s.planar_dilation_projection_divergence hφ J hU he hn hu hj R hR hTop n k w G A
    hk hweak hproj h₃
  exact ⟨hb,s.planar_dilation_actual_alignment hφ J hU he hn hu hj R hR n k w G A hweak hproj h₃ hd⟩

end CriticalPoint.SphereWavelengthSequence
