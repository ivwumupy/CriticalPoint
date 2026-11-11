module

public import CriticalPoint.Asymptotics.WavelengthBesselCoefficients
public import CriticalPoint.Asymptotics.WavelengthSublevel
public import CriticalPoint.Asymptotics.WavelengthEnergyDecay
public import CriticalPoint.Analysis.HelmholtzCoefficientTail
import CriticalPoint.Analysis.HelmholtzHankelRecovery
import Mathlib.Tactic

/-! The Section 7 contradiction for the normalized sphere limit. -/

public section
open Complex Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology
namespace CriticalPoint.SphereWavelengthSequence

/-- The subpolynomial growth of Proposition 7.2, the good circles of Lemma 7.1
and the radial recovery identity (7.5) contradict the original peak bound. -/
theorem false_of_helmholtz_growth
    {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U) (hΔ : ∀ z, -Laplacian.laplacian U z = U z) (hn : U ≠ 0)
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ)
      (U ∘ Complex.orthonormalBasisOneI.repr.symm) atTop K)
    (hj : ∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j)))
      (iteratedFDeriv ℝ k (U ∘ Complex.orthonormalBasisOneI.repr.symm)) atTop K)
    (hg : ∀ δ : ℝ, 0 < δ → ∃ B > (0 : ℝ), ∀ z, helmholtzEnergy U z ≤ B*(1+‖z‖)^δ)
    {a : ℝ} (ha : 0 ≤ a)
    (hcircle : ∀ R ≥ 1, ∃ r ∈ Ioo R (2*R), ∀ z : ℂ, ‖z‖ = r →
      helmholtzEnergy U z ≤ a * (∫ w in ball 0 (2*R), helmholtzEnergy U w) / R^2) :
    False := by
  let J := Complex.orthonormalBasisOneI.repr.symm
  let E := helmholtzEnergy U
  have hE : ContDiff ℝ ∞ E := contDiff_helmholtzEnergy hU
  obtain ⟨c, hne, hc, hs, hexp, hr⟩ := s.exists_limit_bessel_coefficients hφ J hU hΔ hn hu hj
  obtain ⟨B, hB, hb⟩ := hg 1 zero_lt_one
  obtain ⟨n, _, j, η, hrec⟩ := hr ⟨B, hB.le, fun w ↦
    (show U w^2 ≤ helmholtzEnergy U w from le_add_of_nonneg_right (sq_nonneg _)).trans
      (by simpa only [Real.rpow_one] using hb w)⟩
  obtain ⟨K, hK, hsub⟩ := s.complex_energy_sublevel_bound hφ J hU hu hj
  obtain ⟨B₄, hB₄, hb₄⟩ := hg (1/4) (by norm_num)
  have hgrad := energy_disk_dirichlet_of_growth hK hsub hg (δ := 1/2) (by norm_num)
  have hrep := fun i m ↦ helmholtz_hankel_recovery hU hc hs hB₄.le hb₄ hgrad m (j i)
  obtain ⟨A, hA, hhead⟩ := helmholtz_coefficient_head_growth c E hE j η hrec hrep
    (fun δ hδ ↦ energy_disk_dirichlet_of_growth hK hsub hg hδ) (ε := 1/8) (by norm_num)
  obtain ⟨C, hC, hdec⟩ := s.energy_decay_of_coefficient_heads hφ J hU hΔ hu hc hs
    (δ := 1/8) (by norm_num) hA hhead ha hcircle
  obtain ⟨L, hL, htail⟩ := helmholtz_coefficient_tail c E hE j η hrec hrep hK hC
    (ε := 1/4) (by norm_num) (by norm_num) (by norm_num [E] at hdec ⊢; exact hdec) hsub
  apply s.false_of_bessel_coefficient_decay hφ (hU.continuous.comp J.continuous) hu c hne hs
    _ hL (by convert htail using 1; norm_num)
  intro r hpos z
  have heq : (U ∘ J) (r • Complex.orthonormalBasisOneI.repr (z : ℂ)) = U (r*z) := by
    change U (J (r • J.symm (z : ℂ))) = _
    rw [map_smul, J.apply_symm_apply, Complex.real_smul]
  rw [heq]
  exact hexp r hpos.le z z.norm_coe

end CriticalPoint.SphereWavelengthSequence
