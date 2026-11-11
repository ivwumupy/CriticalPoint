module

public import CriticalPoint.Asymptotics.PlanarDilationGradientLimit
public import CriticalPoint.Asymptotics.PlanarDilationScalarMoments
public import CriticalPoint.Analysis.HelmholtzCriticalNodalSet
public import CriticalPoint.Analysis.PlanarDilationTensorLimit
import Mathlib.Tactic

/-! Simultaneous weak and strong limits of the normalized dilations in Proposition 6.8. -/

@[expose] public noncomputable section
open Real Set MeasureTheory Filter Metric
open scoped ENNReal ContDiff Topology Manifold
namespace CriticalPoint

/-- The pullback of the logarithmic energy with its mean removed on the unit disk. -/
def centeredDilationLogEnergy (U : ℂ → ℝ) (R : ℝ) (z : ℂ) : ℝ :=
  log (helmholtzEnergy U (R • z)) - diskMean (fun y ↦ log (helmholtzEnergy U y)) R

/-- The scalar, gradient and weighted projection converge along this same
subsequence, so their distributional pairings can be compared on the disk. -/
structure PlanarDilationWeakLimit (U : ℂ → ℝ) (R : ℕ → ℝ) (n : ℕ) (k : ℕ → ℕ)
    (w : ℂ → ℝ) (G : ℂ → ℂ) (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n)) : Prop where
  scalar : ∀ r > 0, IntegrableOn w (ball 0 r) ∧ Tendsto
    (fun j ↦ eLpNorm (centeredDilationLogEnergy U (R (k j)) - w) 1
      (volume.restrict (ball 0 r))) atTop (𝓝 0)
  scalar_three : MemLp w 3 (dilationDiskMeasure n) ∧
    (∀ j, MemLp (centeredDilationLogEnergy U (R (k j))) 3 (dilationDiskMeasure n)) ∧
    Tendsto (fun j ↦ eLpNorm (centeredDilationLogEnergy U (R (k j)) - w) 3
      (dilationDiskMeasure n)) atTop (𝓝 0)
  gradw : ∀ r : ℝ, HasLogEndWeakGradient ⟨ball 0 r, isOpen_ball⟩ w G
  gradient : MemLp G (3/2) (dilationDiskMeasure n) ∧
    ∀ (v : ℂ) (ψ : ℂ → ℝ), MemLp ψ 3 (dilationDiskMeasure n) →
      Tendsto (fun j ↦ ∫ z, inner ℝ ((InnerProductSpace.toDual ℝ ℂ).symm
        (fderiv ℝ (centeredDilationLogEnergy U (R (k j))) z)) v * ψ z ∂dilationDiskMeasure n)
        atTop (𝓝 (∫ z, inner ℝ (G z) v * ψ z ∂dilationDiskMeasure n))
  truncated : ∃ C : ℝ, ∀ r t : ℝ, 0 < t →
    IntegrableOn (fun z ↦ ‖G z‖ ^ 2) (ball 0 r ∩ {z | |w z| < t}) ∧
      (∫ z in ball 0 r ∩ {z | |w z| < t}, ‖G z‖ ^ 2) ≤ C*t
  tensor : ∀ i j (ψ : Lp ℝ 2 (dilationDiskMeasure n)),
    Tendsto (fun l ↦ ∫ z, planarWeightedComplementEntry
      (helmholtzDilation U (R (k l))) (R (k l)) i j z * ψ z ∂dilationDiskMeasure n)
      atTop (𝓝 (∫ z, A i j z * ψ z ∂dilationDiskMeasure n))

namespace SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The three extractions of Proposition 6.8 use nested subsequences. Strong
local convergence and the weak scalar-gradient identity survive each extraction. -/
theorem planar_dilation_weak_extraction
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (J : Plane ≃ₗᵢ[ℝ] ℂ)
    {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U) (he : ∀ z, -Laplacian.laplacian U z = U z)
    (hn : U ≠ 0)
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    (hj : ∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k (U ∘ J)) atTop K)
    (R : ℕ → ℝ) (hR : ∀ j, 0 < R j) (hTop : Tendsto R atTop atTop) (n : ℕ) :
    ∃ (k : ℕ → ℕ) (w : ℂ → ℝ) (G : ℂ → ℂ) (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n)),
      StrictMono k ∧ PlanarDilationWeakLimit U R n k w G A := by
  let : IsFiniteMeasure (dilationDiskMeasure n) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hfin := finite_helmholtz_energy_zeros U hU he hn
  obtain ⟨p, w, hp, hw⟩ := s.complex_dilation_scalar_compactness hφ J hU hu hj hfin R hR hTop
  have heq : (U ∘ J) ∘ J.symm = U := by ext z; simp
  have hD (x : Plane) := fderiv_limits_of_iteratedFDeriv x
    (fun k hk ↦ (hj {x} isCompact_singleton k hk).tendsto_at (mem_singleton x))
  have hpos : ∀ᵐ z ∂volume, 0 < helmholtzEnergy U z := by
    simpa only [one_smul] using (ae_pos_helmholtzEnergy_dilated hfin (R := 1) one_pos)
  have hg := s.planar_dilation_gradient_limit (U := U ∘ J) hφ
    (hU.comp J.toContinuousLinearEquiv.contDiff)
    (fun x ↦ (hu {x} isCompact_singleton).tendsto_at (mem_singleton x))
    (fun x ↦ (hD x).1) (fun x ↦ (hD x).2) J.symm (heq.symm ▸ hpos)
    (R ∘ p) (fun i ↦ hR _) w
  rw [heq] at hg
  obtain ⟨q, G, hq, hgW, hGw, htr⟩ := hg (fun i ↦
    ⟨(hw ((i : ℝ)+1) (by positivity)).1, (hw ((i : ℝ)+1) (by positivity)).2.2.1⟩)
  let r := R ∘ p ∘ q
  obtain ⟨t, A, ht, hAT⟩ := planarWeightedComplementEntry_weak_subsequence
    (fun i ↦ helmholtzDilation U (r i)) r (fun i ↦ contDiff_const.mul
      (hU.comp (contDiff_id.const_smul (r i))))
  let k := p ∘ q ∘ t
  have hqt := hq.comp ht
  have hn' : 0 < (n : ℝ)+1 := by positivity
  obtain ⟨_, _, hSix⟩ := s.complex_dilation_scalar_six hφ J hU hu hj hfin ((n : ℝ)+1) hn'
  refine ⟨k, w, G, A n, hp.comp hqt, ?_⟩
  refine ⟨fun d hd ↦ ⟨(hw d hd).1, ((hw d hd).2.2.1).comp hqt.tendsto_atTop⟩, ?_,
    hgW, ⟨(hGw n).1, fun v ψ hψ ↦ ((hGw n).2 v ψ hψ).comp ht.tendsto_atTop⟩, htr, hAT n⟩
  exact ⟨((hw _ hn').2.1).mono_exponent (by norm_num),
    fun j ↦ ((hSix _ (hR (k j))).1).mono_exponent (by norm_num),
    ((hw _ hn').2.2.2).comp hqt.tendsto_atTop⟩

end SphereWavelengthSequence
end CriticalPoint
