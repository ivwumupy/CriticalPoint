module

public import CriticalPoint.Analysis.PlanarDilationGradientLimit
public import CriticalPoint.Asymptotics.PlanarDilationWeakDerivative
public import CriticalPoint.Asymptotics.PlanarDilationComplexGradient
public import CriticalPoint.Asymptotics.PlanarDilationComplexTruncation
import Mathlib.Tactic

/-! The weak gradient and truncated bound for the actual scalar limit in Proposition 6.8. -/

public section
open Real MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff Topology Manifold
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- Along one further subsequence the centered logarithms have their genuine
weak gradient on every disk, with all component pairings and the linear
truncated Dirichlet bound of (6.5). -/
theorem planar_dilation_gradient_limit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (J : ℂ ≃ₗᵢ[ℝ] Plane)
    (hp : ∀ᵐ z ∂volume, 0 < helmholtzEnergy (U ∘ J) z)
    (R : ℕ → ℝ) (hR : ∀ j, 0 < R j) (w : ℂ → ℝ) :
    let v := fun z ↦ log (helmholtzEnergy (U ∘ J) z)
    let f := fun j (z : ℂ) ↦ v (R j • z) - diskMean v (R j)
    let H := fun j z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (f j) z)
    (∀ n : ℕ, Integrable w (dilationDiskMeasure n) ∧ Tendsto
        (fun j ↦ eLpNorm (f j - w) 1 (dilationDiskMeasure n)) atTop (𝓝 0)) →
    ∃ (k : ℕ → ℕ) (G : ℂ → ℂ), StrictMono k ∧
      (∀ r : ℝ, HasLogEndWeakGradient ⟨ball 0 r,isOpen_ball⟩ w G) ∧
      (∀ n : ℕ, MemLp G (3/2) (dilationDiskMeasure n) ∧
        ∀ (v : ℂ) (ψ : ℂ → ℝ), MemLp ψ 3 (dilationDiskMeasure n) →
          Tendsto (fun j ↦ ∫ z, inner ℝ (H (k j) z) v * ψ z ∂dilationDiskMeasure n) atTop
            (𝓝 (∫ z, inner ℝ (G z) v * ψ z ∂dilationDiskMeasure n))) ∧
      ∃ C : ℝ, ∀ r t : ℝ, 0 < t →
        IntegrableOn (fun z ↦ ‖G z‖^2) (ball 0 r ∩ {z | |w z| < t}) ∧
          (∫ z in ball 0 r ∩ {z | |w z| < t}, ‖G z‖^2) ≤ C*t := by
  intro v f H hw
  have hUJ := hU.comp J.toContinuousLinearEquiv.contDiff
  have hE : Measurable (helmholtzEnergy (U ∘ J)) :=
    (hUJ.continuous.measurable.pow_const 2).add
      ((hUJ.continuous_fderiv (by simp)).norm.measurable.pow_const 2)
  have hm (j : ℕ) : Measurable (f j) :=
    ((hE.log.comp (continuous_const_smul (R j)).measurable).sub measurable_const)
  have hD (n j : ℕ) := s.planar_dilation_weak_derivative hφ hU hu hd hdd J hp (hR j)
    (by positivity : 0 < (n : ℝ) + 1) (diskMean v (R j))
  have hB (n : ℕ) : ∃ B : ℝ, ∀ j,
      eLpNorm (H j) (3/2) (dilationDiskMeasure n) ≤ ENNReal.ofReal B := by
    obtain ⟨B,_,hb⟩ := s.complex_dilation_gradient_bounds hφ hU hu hd hdd J
      ((n : ℝ)+1) (by positivity)
    refine ⟨B,fun j ↦ ?_⟩
    have hg := (hD n j).2.1.aestronglyMeasurable
    have heq : eLpNorm (H j) (3/2) (dilationDiskMeasure n) =
        eLpNorm (fderiv ℝ (f j)) (3/2) (dilationDiskMeasure n) :=
      eLpNorm_congr_norm_ae ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_aestronglyMeasurable hg)
        hg (.of_forall fun z ↦ LinearIsometryEquiv.norm_map _ _)
    rw [heq]
    exact (hb _ (hR j)).2.2 (diskMean v (R j))
  obtain ⟨C,hC,hEn⟩ := s.planar_dilation_complex_truncated_energy hφ hU hu hd hdd J
  obtain ⟨k,G,hk,hg,hwk,htr⟩ := exists_planar_dilation_gradient_limit f H w hm
    (fun n j ↦ (hD n j).1) (fun n ↦ (hw n).1) (fun n ↦ (hw n).2) hB
    (fun n j ↦ (hD n j).2.2) hC.le (fun j t ht ↦ hEn _ (hR j) _ t ht)
  exact ⟨k,G,hk,hg,hwk,C,htr⟩

end CriticalPoint.SphereWavelengthSequence
