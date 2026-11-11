module

public import CriticalPoint.Geometry.NonzeroCriticalFluxAssembly
public import CriticalPoint.Geometry.ChartCutoffFluxLimit
public import CriticalPoint.Geometry.FiniteCriticalCircleFluxLimit
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Linarith

/-!
# Finite critical-count weighted energy estimate

The circle flux at a nonzero critical value has a genuine limit bounded by
`4π`. The weighted correction has zero cutoff limit, including at energy-zero
critical points when the weight vanishes at zero. Combining those local facts
with the actual finite-cutoff divergence identity gives the sharp global
energy estimate without Morse or regular-zero hypotheses.
-/

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem finiteEnergy_flux_smooth (g : SmoothMetric M) (u : M → ℝ)
    (lam : ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (x : M)
    (hx : x ∉ criticalSet u) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ContMDiffAt model model.tangent ∞
      (fun y ↦ (energyFlux u lam y : TangentBundle model M)) x := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  let a : M → ℝ := fun y ↦ ‖gradient u y‖ ^ 2
  have hg : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  have ha : a x ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu lam
  have hA : ContMDiff model 𝓘(ℝ, ℝ) ∞ a := by
    simpa only [a, energy, zero_mul, add_zero] using energy_contMDiff u hu 0
  exact ((hA x).inv₀ ha).smul_section (gradient_contMDiff E hE x)

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private theorem finiteEnergy_cutoff_bound_of_flux_limit
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hfinite : (criticalSet u).Finite) (p : M) (hp : p ∈ criticalSet u)
    (η : ContDiffBump (0 : ℝ)) (hin : η.rIn = (1 : ℝ) / 4) (hout : η.rOut = 1)
    (hflux : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∃ J : Plane ≃ₗᵢ[ℝ] ℂ, ∃ A : ℝ, |A| ≤ 4 * Real.pi ∧
        Tendsto (circularFlux (fun z ↦ J (densitizedChartField g p (energyFlux u lam)
          (J.symm z + extChartAt model p p)))) (𝓝[>] 0) (𝓝 A)) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∫ x, mvfderiv model (finiteCriticalEnergyCutoff η p r) x
        (energyFlux u lam x) ∂riemannianVolume g) ≤ 4 * Real.pi + ε := by
  classical
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨J, A, hA, hlim⟩ := hflux
  let S : Finset M := hfinite.toFinset
  have hS (x : M) : x ∈ S ↔ x ∈ criticalSet u := Set.Finite.mem_toFinset _
  have hX : ContMDiffOn model model.tangent ∞
      (fun x ↦ (energyFlux u lam x : TangentBundle model M)) (S : Set M)ᶜ := by
    intro x hx
    exact (finiteEnergy_flux_smooth g u lam hu.1 x
      (fun hc ↦ hx ((hS x).mpr hc))).contMDiffWithinAt
  have hpair := (tendsto_chartRadialCutoff_pairing_of_circularFlux
    g S p ((hS p).mpr hp) (energyFlux u lam) hX η hin hout J A hlim).2
  intro ε hε
  have hupper : -A < 4 * Real.pi + ε := by
    have ha := (neg_le_abs A).trans hA
    linarith
  exact (hpair.eventually_lt_const hupper).mono fun _ hr ↦ hr.le

/-- A smooth weight vanishing at zero satisfies the sharp critical-count energy
estimate for any eigenfunction with finite critical set. Neither Morse
nondegeneracy nor regularity of the zero value is assumed. -/
public theorem integral_weighted_energy_le_of_finite_criticalSet
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (N : ℕ) (hN : (criticalSet u).encard ≤ N)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (c : ℝ) (hc : 0 ≤ c)
    (hFc : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ x : M, 0 ≤ F (energy lam (u x) (gradient u x)) ∧
        F (energy lam (u x) (gradient u x)) ≤ c) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    (∫ x, deriv F (E x) * (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2)
      ∂riemannianVolume g) ≤
      (4 * Real.pi * (N : ℝ) + 2 * ∫ x, |gaussianCurvature x| ∂riemannianVolume g) * c := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let η : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
  apply integral_weighted_energy_le_of_nonzero_critical_flux_bound
    g u lam hu N hN F hF hF0 c hc hFc η rfl rfl
  intro p hp hv
  exact finiteEnergy_cutoff_bound_of_flux_limit g u lam hu
    (Set.finite_of_encard_le_coe hN) p hp η rfl rfl
      (exists_circularFlux_energyFlux_limit g u lam hu
        (Set.finite_of_encard_le_coe hN) p hp hv)

end CriticalPoint
