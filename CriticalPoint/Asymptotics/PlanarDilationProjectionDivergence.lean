module

public import CriticalPoint.Analysis.PlanarDilationAuxiliaryBalances
public import CriticalPoint.Asymptotics.PlanarDilationActualGradient
public import CriticalPoint.Asymptotics.PlanarDilationWeakExtraction

/-! The limiting auxiliary divergence equation (4.3) on the disks of §6.2. -/

public section
open Real MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff Topology Manifold
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- Both the compactly weighted balance and the unweighted row divergence of
the same matrix limit follow from the finite-stage auxiliary tensor tests. -/
theorem planar_dilation_projection_divergence {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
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
    (∀ i j, Tendsto (fun l ↦ eLpNorm
      (fun z ↦ planarGradientProjectionEntry (helmholtzDilation U (R (k l))) i j z - Q z i j)
        3 (dilationDiskMeasure n)) atTop (𝓝 0)) →
    HasPlanarWeightedProjectionBalance (dilationDiskOpen n) Q w G ∧
      ∀ i (ψ : TestFunction (dilationDiskOpen n) ℝ ⊤), (∑ j, ∫ z,
        Q z i j * fderiv ℝ (ψ : ℂ → ℝ) z (planarCoordinateAxis j) ∂dilationDiskMeasure n) =
          ∫ z, ψ z * ∑ j, Q z i j * inner ℝ (G z) (planarCoordinateAxis j) ∂dilationDiskMeasure n := by
  intro Q hproj hstrong
  let a := R ∘ k
  let u := fun l ↦ helmholtzDilation U (a l)
  have hc l : ContDiff ℝ ∞ (u l) := contDiff_const.mul (hU.comp (contDiff_id.const_smul (a l)))
  have hp : ∀ᵐ z ∂volume, 0 < helmholtzEnergy U z := (ae_fderiv_ne_zero_of_helmholtz U hU he hn).mono
    fun z hz ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  have hs x := (hu {x} isCompact_singleton).tendsto_at (mem_singleton x)
  have hD (x : Plane) := fderiv_limits_of_iteratedFDeriv x
    (fun i hi ↦ (hj {x} isCompact_singleton i hi).tendsto_at (mem_singleton x))
  have ha := s.planar_dilation_actual_gradient_limit hφ J hU hs
    (fun x ↦ (hD x).1) (fun x ↦ (hD x).2) hp a (fun l ↦ hR _) n w G
    (hweak.scalar ((n : ℝ)+1) (by positivity)).2 hweak.gradient.2
  exact planarDilation_auxiliary_balances n u a w Q G hc
    hweak.scalar_three.1.aestronglyMeasurable ha.1
    (fun i j ↦ aestronglyMeasurable_const.sub ((Lp.memLp (A i j)).aestronglyMeasurable.const_mul _))
    hproj (fun i j ↦ tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (3 : ℝ≥0∞) ≠ 0) (hstrong i j))
    hweak.gradient.1 ha.2.1 ha.2.2
    (s.planar_dilation_cutoff_tests hφ J hU hs (fun x ↦ (hD x).1) (fun x ↦ (hD x).2)
      he hn a (fun l ↦ hR _) (hTop.comp hk.tendsto_atTop) n)

end CriticalPoint.SphereWavelengthSequence
