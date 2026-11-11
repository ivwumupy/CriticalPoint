module

public import CriticalPoint.Asymptotics.PlanarDilationWeakExtraction
public import CriticalPoint.Asymptotics.PlanarDilationProjection
public import CriticalPoint.Asymptotics.PlanarDilationSmallSpeed
public import CriticalPoint.Analysis.PlanarDilationStrongProjection
import Mathlib.Tactic

/-! Common weak and strong limits for the dilations in Proposition 6.8. -/

public section
open Real MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff Topology Manifold
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The weighted complementary tensors, genuine gradient projections, logarithms
and weak gradients converge on a common subsequence of increasing dilation radii.
The limiting projection is symmetric and has rank one almost everywhere. -/
theorem planar_dilation_extraction {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z) (hn : U ≠ 0)
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    (hj : ∀ K : Set Plane, IsCompact K → ∀ i ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ i (s.rescaled (φ j))) (iteratedFDeriv ℝ i (U ∘ J)) atTop K)
    (R : ℕ → ℝ) (hR : ∀ j, 0 < R j) (hTop : Tendsto R atTop atTop) (n : ℕ) :
    ∃ (k : ℕ → ℕ) (w : ℂ → ℝ) (G : ℂ → ℂ) (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n)),
      StrictMono k ∧ PlanarDilationWeakLimit U R n k w G A ∧
        let Q (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := 1 - (π/2) •
          (show Matrix (Fin 2) (Fin 2) ℝ from fun i j ↦ A i j z)
        (∀ᵐ z ∂dilationDiskMeasure n, (Q z).IsSymm ∧ (Q z).trace = 1 ∧ Q z * Q z = Q z) ∧
          ∀ i j (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ → Tendsto (fun l ↦ eLpNorm
            (fun z ↦ planarGradientProjectionEntry (helmholtzDilation U (R (k l))) i j z - Q z i j)
              p (dilationDiskMeasure n)) atTop (𝓝 0) := by
  obtain ⟨k,w,G,A,hk,h⟩ := s.planar_dilation_weak_extraction hφ J hU he hn hu hj R hR hTop n
  let V := U ∘ J
  have heq : V ∘ J.symm = U := by ext z; simp [V]
  have hD (x : Plane) := fderiv_limits_of_iteratedFDeriv x
    (fun i hi ↦ (hj {x} isCompact_singleton i hi).tendsto_at (mem_singleton x))
  let a := R ∘ k
  have ha (l : ℕ) : 0 < a l := hR _
  have hat : Tendsto a atTop atTop := hTop.comp hk.tendsto_atTop
  have hproj := s.helmholtzDilation_projection_ae hφ (hU.comp J.toContinuousLinearEquiv.contDiff)
    (fun x ↦ (hu {x} isCompact_singleton).tendsto_at (mem_singleton x))
    (fun x ↦ (hD x).1) (fun x ↦ (hD x).2) J.symm (heq.symm ▸ he) (heq.symm ▸ hn)
    a ha hat n A (heq.symm ▸ h.tensor)
  refine ⟨k,w,G,A,hk,h,hproj,?_⟩
  apply planarDilation_strong_projection n (fun l ↦ helmholtzDilation U (a l)) a
    (fun l ↦ contDiff_const.mul (hU.comp (contDiff_id.const_smul (a l))))
    (fun l ↦ ae_restrict_of_ae (ae_fderiv_ne_zero_helmholtzDilation U hU he hn (ha l)))
    A h.tensor hproj
  exact s.planar_dilation_small_speed hφ J hU he hn hu hj a ha hat n

end CriticalPoint.SphereWavelengthSequence
