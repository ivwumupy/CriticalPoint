module

public import CriticalPoint.Analysis.PlanarDilationProjectionSystem
public import CriticalPoint.Asymptotics.PlanarDilationExtraction
public import CriticalPoint.Asymptotics.PlanarDilationMatrixBalances
import CriticalPoint.Analysis.PlanarGradientProjection
import Mathlib.Tactic

/-! The weak projection equations and truncated energy bound for the
logarithmic dilation limit in Proposition 6.8. -/

public section
open Real Metric Filter MeasureTheory Set
open scoped ENNReal Manifold ContDiff Topology

namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- On a common subsequence of dilations the scalar limit has the weak
projection equations on the three-disk and the linear truncated Dirichlet bound.
The unit and double disk means both converge along this subsequence. -/
theorem planar_dilation_balances
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (J : Plane ≃ₗᵢ[ℝ] ℂ)
    {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U) (he : ∀ z, -Laplacian.laplacian U z = U z)
    (hn : U ≠ 0)
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    (hj : ∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k (U ∘ J)) atTop K) :
    let v := fun z ↦ log (helmholtzEnergy U z)
    ∀ R : ℕ → ℝ, (∀ j, 1 ≤ R j) → Tendsto R atTop atTop →
      ∃ (k : ℕ → ℕ) (w a b : ℂ → ℝ) (G : ℂ → ℂ), StrictMono k ∧
        (∀ r ∈ Ioc (0 : ℝ) 2, IntegrableOn w (ball 0 r) ∧ Tendsto (fun i ↦ eLpNorm
          ((fun z : ℂ ↦ v (R (k i) • z) - diskMean v (R (k i))) - w) 1
          (volume.restrict (ball 0 r))) atTop (𝓝 0)) ∧
        WeakLogEndSystem ⟨ball 0 3, isOpen_ball⟩ w a b G 0 ∧
        ∃ C : ℝ, ∀ m : ℕ, 0 < m →
          IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball 0 3 ∩ {x | |w x| < (m : ℝ)}) ∧
          (∫ x in ball 0 3 ∩ {x | |w x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ) := by
  intro v R hR hTop
  have hp (j : ℕ) : 0 < R j := zero_lt_one.trans_le (hR j)
  obtain ⟨k,w,G,A,hk,hweak,hproj,hstrong⟩ :=
    s.planar_dilation_extraction hφ J hU he hn hu hj R hp hTop 3
  let Q (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
    1 - (π/2) • (show Matrix (Fin 2) (Fin 2) ℝ from fun i j ↦ A i j z)
  have hD : ((3 : ℕ) + 1 : ℝ) = 4 := by norm_num
  have hwork := s.planar_dilation_matrix_balances hφ J hU he hn hu hj R hp hTop 3 k w G A
    hk hweak hproj hstrong
  have hQ (i j : Fin 2) : IntegrableOn (fun z ↦ Q z i j) (ball 0 4) := by
    let μ := dilationDiskMeasure 3
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
    have hm : AEStronglyMeasurable (fun z ↦ Q z i j) μ :=
      aestronglyMeasurable_const.sub ((Lp.memLp (A i j)).aestronglyMeasurable.const_mul _)
    have hb : ∀ᵐ z ∂μ, |Q z i j| ≤ 1 := hproj.mono (fun z hz ↦
      projection_frobenius_entry_bounds (Q z) hz.1 hz.2.1 hz.2.2 i j)
    simpa only [IntegrableOn,μ,dilationDiskMeasure,hD] using (MemLp.of_bound (p := 1) hm _ hb).integrable le_rfl
  let : IsFiniteMeasure (dilationDiskMeasure 3) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hG₁ : IntegrableOn G (ball 0 4) := by
    have h₁ : (1 : ℝ≥0∞) ≤ 3/2 := by
      rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
      norm_num
    simpa only [IntegrableOn,dilationDiskMeasure,hD] using hweak.gradient.1.integrable h₁
  obtain ⟨C,hbudget⟩ := hweak.truncated
  have hi := weakLogEndSystem_of_dilation_projection_balance
    (w := w) (G := G) (Q := Q) (hweak.scalar 4 (by norm_num)).1
    hG₁
    (hweak.gradw 4) hQ
    (by simpa only [dilationDiskMeasure,hD] using hproj)
    (by simpa only [dilationDiskMeasure,hD] using hwork.2)
    (by simpa only [dilationDiskOpen,hD] using hwork.1)
    (fun m hm ↦ (hbudget 4 m (by exact_mod_cast hm)).1)
  exact ⟨k,w,_,_,G,hk,fun r hr ↦ hweak.scalar r hr.1,hi,
    C,fun m hm ↦ hbudget 3 m (by exact_mod_cast hm)⟩

end CriticalPoint.SphereWavelengthSequence
