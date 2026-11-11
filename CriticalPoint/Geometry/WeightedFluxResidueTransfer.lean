module

public import CriticalPoint.Geometry.WeightedFluxCutoffBound
public import CriticalPoint.Geometry.ChartScalarExtension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import CriticalPoint.Analysis.SmoothScalarFlattening
import CriticalPoint.Analysis.VanishingCutoffPairing
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import CriticalPoint.Geometry.WeightedEnergyIntegrability
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import CriticalPoint.Geometry.FiniteChartCutoffs
import CriticalPoint.Geometry.ChartRadialCutoffPairing
import Mathlib.Topology.Order.Compact
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Smooth weights preserve local energy-flux residues

At a critical point with finite surrounding critical set, the radial-cutoff
pairing of `(F(E)-F(E(p))) Y` tends to zero. Here `Y` is the actual singular
energy flux. No Morse hypothesis, regularity of zero, or bound on `Y` is used.

First flatten `F` near the critical energy, with a uniform derivative bound.
The flattened correction times the cutoff vanishes near every critical point,
so the actual global divergence theorem bounds its pairing by a shrinking
cutoff of an integrable curvature-and-energy expression. Dominated convergence
first removes the flattening, then shrinks the cutoff. The final theorem
derives all cutoff and pairing hypotheses for the literal chart cutoffs.
-/

open Bundle Filter Function MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- A smooth energy weight contributes only its value at the center to the
local cutoff residue. The correction tends to zero even when the unweighted
energy flux is not bounded near the critical point. -/
public theorem tendsto_weightedEnergyFlux_cutoff_correction
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hfinite : (criticalSet u).Finite) (p : M)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (χ : ℝ → M → ℝ)
    (hχ : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ r) ∧
      (∀ x : M, |χ r x| ≤ 1) ∧
      ∀ q ∈ criticalSet u, q ≠ p → χ r =ᶠ[𝓝 q] 0)
    (haway : ∀ x : M, x ≠ p → Tendsto (fun r ↦ χ r x) (𝓝[>] 0) (𝓝 0))
    (hPair : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        Integrable (fun x ↦ mvfderiv model (χ r) x (energyFlux u lam x))
          (riemannianVolume g)) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    Tendsto (fun r : ℝ ↦ ∫ x,
      mvfderiv model (χ r) x
        (weightedEnergyFlux u lam (fun t ↦ F t - F (E p)) x)
      ∂riemannianVolume g) (𝓝[>] 0) (𝓝 0) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let Q : M → ℝ := fun x ↦ ‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2
  have hE : Continuous E := (energy_contMDiff u hu.1 lam).continuous
  obtain ⟨a, ha⟩ := (isCompact_range hE).bddBelow
  obtain ⟨b, hb⟩ := (isCompact_range hE).bddAbove
  have hErange (x : M) : E x ∈ Icc a b :=
    ⟨ha (mem_range_self x), hb (mem_range_self x)⟩
  obtain ⟨C, hC, G, hG, hGlim⟩ :=
    exists_smooth_scalar_flattening F hF (E p) a b (hErange p)
  have hFE : Continuous (fun x ↦ F (E x) - F (E p)) :=
    (hF.continuous.comp hE).sub continuous_const
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hFE.continuousOn
  have hAval (x : M) : ‖F (E x) - F (E p)‖ ≤ A := hA x (mem_univ x)
  let w : ℝ → M → ℝ := fun δ x ↦ G δ (E x) - F (E p)
  let v : M → ℝ := fun x ↦ F (E x) - F (E p)
  let k : ℝ → M → ℝ := fun r x ↦ mvfderiv model (χ r) x (energyFlux u lam x)
  let B : M → ℝ := fun x ↦ 2 * |gaussianCurvature x| * A + C * Q x
  have hB : Integrable B (riemannianVolume g) := by
    have hcurv : Integrable (fun x : M ↦ 2 * |gaussianCurvature x| * A)
        (riemannianVolume g) :=
      ((continuous_const.mul gaussianCurvature_contMDiff.continuous.abs).mul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact hcurv.add (integrable_weighted_energyGradient_quotient g u hu.1 lam
      (fun _ ↦ C) continuous_const)
  have hwmeas : ∀ᶠ δ : ℝ in 𝓝[>] 0, AEStronglyMeasurable (w δ) (riemannianVolume g) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (((hG δ hδ).1.continuous.comp hE).sub continuous_const).measurable.aestronglyMeasurable
  have hwbound : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᵐ x ∂riemannianVolume g, |w δ x| ≤ A := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    apply Eventually.of_forall
    intro x
    exact ((hG δ hδ).2.2.2.1 (E x)).trans (hAval x)
  have hwlim : ∀ᵐ x ∂riemannianVolume g,
      Tendsto (fun δ ↦ w δ x) (𝓝[>] 0) (𝓝 (v x)) :=
    Eventually.of_forall fun x ↦ (hGlim (E x)).sub_const (F (E p))
  have hχlim : ∀ᵐ x ∂riemannianVolume g,
      Tendsto (fun r ↦ χ r x) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [(finite_singleton p).countable.ae_notMem (riemannianVolume g)] with x hx
    exact haway x (by simpa only [mem_singleton_iff] using hx)
  have hbound : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      |∫ x, w δ x * k r x ∂riemannianVolume g| ≤
        ∫ x, |χ r x| * B x ∂riemannianVolume g := by
    filter_upwards [hχ] with r hr
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    let H : ℝ → ℝ := fun t ↦ G δ t - F (E p)
    have hH : ContDiff ℝ ∞ H := (hG δ hδ).1.sub contDiff_const
    have hzero : ∀ q ∈ criticalSet u,
        (fun x ↦ χ r x * H (E x)) =ᶠ[𝓝 q] 0 := by
      intro q hq
      by_cases hqp : q = p
      · subst q
        have hgerm : (fun x ↦ G δ (E x)) =ᶠ[𝓝 p] fun _ ↦ F (E p) :=
          (hG δ hδ).2.1.comp_tendsto hE.continuousAt
        filter_upwards [hgerm] with x hx
        simp only [H, hx, sub_self, mul_zero, Pi.zero_apply]
      · filter_upwards [hr.2.2 q hq hqp] with x hx
        simp only [hx, Pi.zero_apply, zero_mul]
    have hAH (x : M) : |H (E x)| ≤ A :=
      ((hG δ hδ).2.2.2.1 (E x)).trans (hAval x)
    have hCH (x : M) : |deriv H (E x)| ≤ C := by
      have hd : deriv H (E x) = deriv (G δ) (E x) := by
        exact (((hG δ hδ).1.differentiable (by simp) (E x)).hasDerivAt.sub_const (F (E p))).deriv
      rw [hd]
      exact (hG δ hδ).2.2.1 (E x) (hErange x)
    have hi := abs_integral_cutoff_weightedEnergyFlux_le
      g u lam hu hfinite (χ r) hr.1 H (fun _ ↦ hH.contDiffAt) hzero A C hAH hCH
    simpa only [weightedEnergyFlux, map_smul, smul_eq_mul] using hi
  have ht := tendsto_cutoff_pairing_zero_of_approximation (riemannianVolume g)
    (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) χ k w v B A hwmeas hwbound hwlim hB
    (hχ.mono fun _ hr ↦ hr.1.continuous.measurable.aestronglyMeasurable)
    (hχ.mono fun _ hr ↦ Eventually.of_forall hr.2.1) hχlim hPair hbound
  simpa only [weightedEnergyFlux, map_smul, smul_eq_mul] using ht

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem transfer_energyFlux_smooth (g : SmoothMetric M) (u : M → ℝ)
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

/-- The literal radial chart cutoff has vanishing weighted correction at
every critical point of an eigenfunction with finite critical set. All cutoff
regularity and pairing integrability are derived here. -/
public theorem tendsto_chartCutoff_weightedEnergyFlux_correction
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hfinite : (criticalSet u).Finite) (p : M) (hp : p ∈ criticalSet u)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (η : ContDiffBump (0 : ℝ)) (hin : η.rIn = (1 : ℝ) / 4) (hout : η.rOut = 1) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    let χ : ℝ → M → ℝ := fun r ↦ chartScalarExtension p
      (fun z : Plane ↦ η (‖z - extChartAt model p p‖ ^ 2 / r ^ 2))
    Tendsto (fun r : ℝ ↦ ∫ x,
      mvfderiv model (χ r) x
        (weightedEnergyFlux u lam (fun t ↦ F t - F (E p)) x)
      ∂riemannianVolume g) (𝓝[>] 0) (𝓝 0) := by
  classical
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let S : Finset M := hfinite.toFinset
  let χ : ℝ → M → ℝ := fun r ↦ chartScalarExtension p
    (fun z : Plane ↦ η (‖z - extChartAt model p p‖ ^ 2 / r ^ 2))
  have hS (x : M) : x ∈ S ↔ x ∈ criticalSet u := Set.Finite.mem_toFinset _
  obtain ⟨hχ, haway⟩ := eventually_smooth_individualChartCutoff S p η hin hout
  apply tendsto_weightedEnergyFlux_cutoff_correction g u lam hu hfinite p F hF χ
  · filter_upwards [hχ] with r hr
    exact ⟨hr.1, hr.2.2.2.1, fun q hq hqp ↦ hr.2.2.2.2.2 q ((hS q).mpr hq) hqp⟩
  · intro x hx
    exact tendsto_const_nhds.congr' ((haway x hx).mono fun _ h ↦ h.symm)
  · have hX : ContMDiffOn model model.tangent ∞
        (fun x ↦ (energyFlux u lam x : TangentBundle model M)) (S : Set M)ᶜ := by
      intro x hx
      exact (transfer_energyFlux_smooth g u lam hu.1 x
        (fun hc ↦ hx ((hS x).mpr hc))).contMDiffWithinAt
    have ht := eventually_integral_chartRadialCutoff_eq_circularFlux
      g S p ((hS p).mpr hp) (energyFlux u lam) hX η hin hout
      Complex.orthonormalBasisOneI.repr.symm
    filter_upwards [ht] with r hr
    have heq : (fun x ↦ inner ℝ (energyFlux u lam x) (gradient (χ r) x)) =
        (fun x ↦ mvfderiv model (χ r) x (energyFlux u lam x)) := by
      funext x
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    exact heq ▸ hr.2.1

end CriticalPoint
