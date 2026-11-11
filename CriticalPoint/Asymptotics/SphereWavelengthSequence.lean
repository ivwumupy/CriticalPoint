module

public import CriticalPoint.Geometry.SphereIsotropicCenter
public import CriticalPoint.Geometry.WavelengthCharts
public import CriticalPoint.Analysis.WavelengthNormalization
import CriticalPoint.Analysis.UniformOscillatoryPeaks
import Mathlib.Tactic

/-! The normalized sequence in §6.1, with all identities on their actual chart domains. -/

@[expose] public section
noncomputable section
open Bundle Filter MeasureTheory Metric Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- Wavelength charts for bounded-critical eigenfunctions centered at the isotropic
points of Lemma 6.1. The functions in the charts have unit energy on the unit disk. -/
structure SphereWavelengthSequence (g : SmoothMetric M) where
  N : ℕ
  u : ℕ → M → ℝ
  lam : ℕ → ℝ
  chart : ℕ → PartialDiffeomorph model model Plane M ∞
  ρ : ℕ → Plane → ℝ
  scale : ℕ → ℝ
  eigenvalue_limit : Tendsto lam atTop atTop
  eigen : letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
          ∀ j, IsEigenfunction (u j) (lam j)
  count : ∀ j, (criticalSet (u j)).encard ≤ N
  domains : ∀ R : ℝ, ∀ᶠ j in atTop, closedBall 0 R ⊆ (chart j).source
  isotropic :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ j in atTop, ∀ v w : TangentSpace model (chart j 0),
      mvfderiv model (u j) (chart j 0) v * mvfderiv model (u j) (chart j 0) w -
        u j (chart j 0) * inner ℝ (hessian (u j) (chart j 0) v) w =
        (energy (lam j) (u j (chart j 0)) (gradient (u j) (chart j 0)) / 2) * inner ℝ v w
  factor_center : ∀ j, ρ j 0 = 1
  factor_pos : ∀ j x, 0 < ρ j x
  factor_smooth : ∀ j, ContDiffOn ℝ ∞ (ρ j) (chart j).source
  factor_limit : ∀ R : ℝ, TendstoUniformlyOn ρ (fun _ ↦ 1) atTop (closedBall 0 R)
  factor_jet_limit : ∀ R : ℝ, ∀ k : ℕ, 0 < k →
    TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ k (ρ j)) (fun _ ↦ 0) atTop (closedBall 0 R)
  metric : ∀ᶠ j in atTop, ∀ x ∈ (chart j).source, ∀ v w : Plane,
    let D := mfderiv model model (chart j) x
    let ι := (NormedSpace.fromTangentSpace x).symm
    g.inner (chart j x) (D (ι v)) (D (ι w)) = (ρ j x / lam j) * inner ℝ v w
  scale_pos : ∀ j, 0 < scale j
  scalar_laplacian :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ j in atTop, ∀ f : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ f → ∀ x ∈ (chart j).source,
      Laplacian.laplacian (f ∘ chart j) x = (ρ j x / lam j) * laplacian f (chart j x)
  equation : ∀ᶠ j in atTop, ∀ x ∈ (chart j).source,
    -Laplacian.laplacian (fun y ↦ scale j * u j (chart j y)) x = ρ j x * (scale j * u j (chart j x))
  normalization : ∀ᶠ j in atTop,
    ∫ x in ball (0 : Plane) 1, ρ j x * (scale j * u j (chart j x)) ^ 2 +
      ‖fderiv ℝ (fun y ↦ scale j * u j (chart j y)) x‖ ^ 2 = 1

/-- Extract the centers, charts and positive normalization constants from the original
hypothesis of Theorem 1.2. -/
theorem exists_sphereWavelengthSequence [CompactSpace M] (g : SmoothMetric M)
    (hs : IsSphereSurface M) (hb : HasFiniteCriticalSequence g) :
    Nonempty (SphereWavelengthSequence g) := by
  classical
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨N, u, lam, hlam, hu⟩ := hb
  obtain ⟨φ, p, p₀, _, hp, hlam', hi⟩ :=
    exists_convergent_isotropic_centers hs u lam hlam (fun j ↦ (hu j).1)
  obtain ⟨Φ, ρ, hdom, hzero, hρ₀, hρs, hρp, hρ, hDρ, hg, hΔ⟩ :=
    exists_wavelength_charts_with_laplacian g hp hlam'
  have hc (j : ℕ) : ∃ c : ℝ, 0 < c ∧ (closedBall 0 1 ⊆ (Φ j).source →
      ∫ x in ball (0 : Plane) 1, ρ j x * (c * u (φ j) (Φ j x)) ^ 2 +
        ‖fderiv ℝ (fun y ↦ c * u (φ j) (Φ j y)) x‖ ^ 2 = 1) := by
    by_cases h : closedBall 0 1 ⊆ (Φ j).source
    · obtain ⟨c, hcp, he⟩ := exists_wavelength_energy_normalization _ (hu (φ j)).1.1
        (finite_of_encard_le_coe (hu (φ j)).2) (Φ j) h (ρ j) (hρs j).continuousOn
        (fun x _ ↦ hρp j x)
      exact ⟨c, hcp, fun _ ↦ he⟩
    · exact ⟨1, zero_lt_one, fun hd ↦ (h hd).elim⟩
  choose c hcp hc using hc
  refine ⟨⟨N, u ∘ φ, lam ∘ φ, Φ, ρ, c, hlam', fun j ↦ (hu (φ j)).1,
    fun j ↦ (hu (φ j)).2, hdom, ?_, hρ₀, hρp, hρs, hρ, hDρ, hg, hcp, hΔ, ?_, ?_⟩⟩
  · filter_upwards [hzero] with j hj
    rw [hj]
    exact hi j
  · filter_upwards [hΔ, hlam'.eventually_gt_atTop 0] with j hj hjpos
    exact wavelength_eigenfunction_equation g (Φ j) (ρ j) hjpos.ne' hj _ (hu (φ j)).1 (c j)
  · exact (hdom 1).mono fun j hj ↦ hc j hj

namespace SphereWavelengthSequence

variable {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The normalized functions denoted by `Uj` in (6.1). -/
def rescaled (j : ℕ) (x : Plane) : ℝ := s.scale j * s.u j (s.chart j x)

/-- Proposition 6.10 for every locally uniform limit of the normalized functions. -/
theorem disjoint_peaks_le {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : Continuous U)
    (hlim : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) U atTop K)
    {k : ℕ} (Ω : Fin k → Set Plane) (ho : ∀ i, IsOpen (Ω i))
    (hc : ∀ i, IsCompact (closure (Ω i))) (hd : Pairwise fun i j ↦ Disjoint (Ω i) (Ω j))
    (hpeak : ∀ i, ∃ z ∈ Ω i, ∀ y ∈ frontier (Ω i), |U y| < |U z|) : k ≤ s.N := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let v (j : ℕ) : M → ℝ := s.scale (φ j) • s.u (φ j)
  have hv (j : ℕ) : ContMDiff model 𝓘(ℝ, ℝ) ∞ (v j) :=
    ((contDiff_id.const_smul (s.scale (φ j)) : ContDiff ℝ ∞ (fun z : ℝ ↦ s.scale (φ j) • z)).contMDiff).comp
      (s.eigen (φ j)).1
  have hcrit (j : ℕ) : criticalSet (v j) = criticalSet (s.u (φ j)) := by
    ext x
    change mfderiv model 𝓘(ℝ, ℝ) (s.scale (φ j) • s.u (φ j)) x = 0 ↔ _
    rw [const_smul_mfderiv (((s.eigen (φ j)).1 x).mdifferentiableAt (by simp))]
    change s.scale (φ j) • (mfderiv model 𝓘(ℝ, ℝ) (s.u (φ j)) x : TangentSpace model x →L[ℝ] ℝ) = 0 ↔
      (mfderiv model 𝓘(ℝ, ℝ) (s.u (φ j)) x : TangentSpace model x →L[ℝ] ℝ) = 0
    simp [(s.scale_pos (φ j)).ne']
  refine disjoint_peaks_le_critical_bound hv (fun j ↦ (hcrit j) ▸ s.count (φ j))
    (s.chart ∘ φ) Ω ho hc hd ?_ hU (fun i ↦ hlim _ (hc i)) hpeak
  intro i
  obtain ⟨R, hR⟩ := (hc i).isBounded.subset_closedBall 0
  exact (hφ.eventually (s.domains R)).mono fun j hj ↦ hR.trans hj

/-- Corollary 6.11 applied to the normalized functions of (6.1), including
any further subsequence arising in Proposition 6.5. -/
theorem false_of_radial_asymptotic {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : Continuous U)
    (hlim : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) U atTop K)
    (A ψ : sphere (0 : Plane) 1 → ℝ) (hA : Continuous A) (hne : ∃ θ, A θ ≠ 0)
    (hψ : ContinuousOn ψ {θ | A θ ≠ 0})
    (hasym : ∀ ε > 0, ∀ᶠ r : ℝ in atTop, ∀ θ : sphere (0 : Plane) 1,
      |√r * U (r • (θ : Plane)) - A θ * Real.cos (r + ψ θ)| < ε) : False := by
  obtain ⟨Ω, ho, hc, hd, hp⟩ := exists_disjoint_peaks_of_uniform_angular_asymptotic
    U A ψ hA hne hψ hasym (s.N + 1)
  exact (Nat.not_succ_le_self s.N) (s.disjoint_peaks_le hφ hU hlim Ω ho hc hd hp)

end SphereWavelengthSequence

end CriticalPoint
