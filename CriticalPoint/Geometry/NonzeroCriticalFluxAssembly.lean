module

public import CriticalPoint.Geometry.FiniteCriticalEnergyFluxAssembly
public import CriticalPoint.Geometry.WeightedFluxResidueTransfer
import CriticalPoint.Geometry.ChartRadialCutoffPairing
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Linarith

/-!
# Weighted energy estimates from nonzero critical-value flux bounds

For smooth weights vanishing at zero, the actual weighted correction theorem
removes the boundary contribution of energy-zero critical points. At every
other critical point, an unweighted cutoff upper bound of 4π gives the weighted
upper bound of 4πc. The existing finite-cutoff divergence argument then gives
the global weighted-energy estimate. The unweighted local bound is an explicit
premise here; this module only proves the reduction and assembly.
-/

open Bundle Filter Function MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem ncf_energyFlux_smooth (g : SmoothMetric M) (u : M → ℝ)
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

private theorem ncf_eventually_integrable (g : SmoothMetric M) (u : M → ℝ)
    (lam : ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hfinite : (criticalSet u).Finite) (p : M) (hp : p ∈ criticalSet u)
    (η : ContDiffBump (0 : ℝ)) (hin : η.rIn = (1 : ℝ) / 4) (hout : η.rOut = 1) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      Integrable (fun x ↦ mvfderiv model (finiteCriticalEnergyCutoff η p r) x
        (energyFlux u lam x)) (riemannianVolume g) := by
  classical
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let S : Finset M := hfinite.toFinset
  have hS (x : M) : x ∈ S ↔ x ∈ criticalSet u := Set.Finite.mem_toFinset _
  have hX : ContMDiffOn model model.tangent ∞
      (fun x ↦ (energyFlux u lam x : TangentBundle model M)) (S : Set M)ᶜ := by
    intro x hx
    exact (ncf_energyFlux_smooth g u lam hu x
      (fun hc ↦ hx ((hS x).mpr hc))).contMDiffWithinAt
  have ht := eventually_integral_chartRadialCutoff_eq_circularFlux
    g S p ((hS p).mpr hp) (energyFlux u lam) hX η hin hout
    Complex.orthonormalBasisOneI.repr.symm
  filter_upwards [ht] with r hr
  have heq : (fun x ↦ inner ℝ (energyFlux u lam x)
      (gradient (finiteCriticalEnergyCutoff η p r) x)) =
      (fun x ↦ mvfderiv model (finiteCriticalEnergyCutoff η p r) x (energyFlux u lam x)) := by
    funext x
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  exact heq ▸ hr.2.1

private theorem ncf_integral_decomposition (g : SmoothMetric M) (u : M → ℝ)
    (lam : ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (χ : M → ℝ)
    (F : ℝ → ℝ) (hF : Continuous F) (d : ℝ)
    (hk : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      Integrable (fun x ↦ mvfderiv model χ x (energyFlux u lam x)) (riemannianVolume g)) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∫ x, mvfderiv model χ x (weightedEnergyFlux u lam F x) ∂riemannianVolume g) =
      (∫ x, mvfderiv model χ x (weightedEnergyFlux u lam (fun t ↦ F t - d) x)
        ∂riemannianVolume g) +
      d * (∫ x, mvfderiv model χ x (energyFlux u lam x) ∂riemannianVolume g) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let k : M → ℝ := fun x ↦ mvfderiv model χ x (energyFlux u lam x)
  have hw : Continuous (fun x ↦ F (E x) - d) :=
    (hF.comp (energy_contMDiff u hu lam).continuous).sub continuous_const
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hi : Integrable (fun x ↦ (F (E x) - d) * k x) (riemannianVolume g) :=
    hk.bdd_mul hw.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hB x (mem_univ x))
  simp only [weightedEnergyFlux, map_smul, smul_eq_mul]
  change (∫ x, F (E x) * k x ∂riemannianVolume g) =
    (∫ x, (F (E x) - d) * k x ∂riemannianVolume g) + d * (∫ x, k x ∂riemannianVolume g)
  rw [← integral_const_mul, ← integral_add hi (hk.const_mul d)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by ring

/-- A smooth weight vanishing at zero needs an unweighted local flux bound
only at critical points with nonzero eigenvalue times critical value. -/
public theorem integral_weighted_energy_le_of_nonzero_critical_flux_bound
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (N : ℕ) (hN : (criticalSet u).encard ≤ N)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (c : ℝ) (hc : 0 ≤ c)
    (hFc : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ x : M, 0 ≤ F (energy lam (u x) (gradient u x)) ∧
        F (energy lam (u x) (gradient u x)) ≤ c)
    (η : ContDiffBump (0 : ℝ)) (hin : η.rIn = (1 : ℝ) / 4) (hout : η.rOut = 1)
    (hlocal : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ p ∈ criticalSet u, lam * u p ≠ 0 → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ r : ℝ in 𝓝[>] 0,
          (∫ x, mvfderiv model (finiteCriticalEnergyCutoff η p r) x
            (energyFlux u lam x) ∂riemannianVolume g) ≤ 4 * Real.pi + ε) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    (∫ x, deriv F (E x) * (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2)
      ∂riemannianVolume g) ≤
      (4 * Real.pi * (N : ℝ) + 2 * ∫ x, |gaussianCurvature x| ∂riemannianVolume g) * c := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hfinite : (criticalSet u).Finite := Set.finite_of_encard_le_coe hN
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  apply integral_weighted_energy_le_of_cutoff_bounds g u lam hu N hN F
    (fun _ ↦ hF.contDiffAt) c hc hFc η hin hout
  intro ε hε p hp
  have hCorr := tendsto_chartCutoff_weightedEnergyFlux_correction
    g u lam hu hfinite p hp F hF η hin hout
  change Tendsto (fun r ↦ ∫ x,
    mvfderiv model (finiteCriticalEnergyCutoff η p r) x
      (weightedEnergyFlux u lam (fun t ↦ F t - F (E p)) x) ∂riemannianVolume g)
    (𝓝[>] (0 : ℝ)) (𝓝 0) at hCorr
  by_cases hv : lam * u p = 0
  · have hEp : E p = 0 := by
      dsimp only [E, energy]
      rw [(gradient_eq_zero_iff u p).mpr hp]
      simp only [norm_zero, zero_pow two_ne_zero, zero_add, pow_two, ← mul_assoc, hv, zero_mul]
    have hFp : F (E p) = 0 := hEp ▸ hF0
    simp only [hFp, sub_zero] at hCorr
    filter_upwards [hCorr.eventually_lt_const hε] with r hr
    exact hr.le.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) hc))
  · let δ : ℝ := ε / (2 * (F (E p) + 1))
    have hδ : 0 < δ := div_pos hε (by nlinarith [(hFc p).1])
    have hδeq : δ * (2 * (F (E p) + 1)) = ε :=
      div_mul_cancel₀ ε (by nlinarith [(hFc p).1])
    have hδbound : F (E p) * δ ≤ ε / 2 := by nlinarith
    have hbase : F (E p) * (4 * Real.pi) ≤ 4 * Real.pi * c := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hFc p).2
        (show 0 ≤ 4 * Real.pi by positivity)
    filter_upwards [hCorr.eventually_lt_const (half_pos hε),
      hlocal p hp hv δ hδ, ncf_eventually_integrable g u lam hu.1 hfinite p hp η hin hout]
      with r hcor hr hInt
    rw [ncf_integral_decomposition g u lam hu.1
      (finiteCriticalEnergyCutoff η p r) F hF.continuous (F (E p)) hInt]
    have hm := mul_le_mul_of_nonneg_left hr (hFc p).1
    nlinarith

end CriticalPoint
