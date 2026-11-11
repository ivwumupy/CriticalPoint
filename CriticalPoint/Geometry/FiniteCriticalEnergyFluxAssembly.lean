module

public import CriticalPoint.Geometry.WeightedEnergyFlux
public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import CriticalPoint.Geometry.ChartScalarExtension
import CriticalPoint.Geometry.RiemannianDivergence
import CriticalPoint.Geometry.FiniteChartCutoffs
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import CriticalPoint.Geometry.WeightedEnergyIntegrability
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import CriticalPoint.Geometry.ChartRadialCutoffPairing
import CriticalPoint.Analysis.RadialIntegralLimit
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-cutoff assembly for weighted energy upper bounds

For the original eigenfunction and metric, a finite critical set and an upper
bound for each actual radial-cutoff pairing give the weighted energy estimate.
The local flux estimate is an explicit input: this module does not establish
it at degenerate critical points. No Morse or regular-zero hypothesis is used.

The finite chart cutoffs remove all singularities. Global smooth divergence,
the pointwise energy-flux identity and dominated convergence bound the total
divergence by the sum of local upper bounds. A nonnegative bounded primitive
bounds the curvature term and yields the stated critical-count constant.

Source: Gu–Yau, Proposition 2.2 and Eq. (2.8), replacing individual residue
limits with limsup bounds. The private cutoff arguments follow the existing
`WeightedEnergyIdentity` proof with the same geometric definitions.
-/

open Bundle Filter Function MeasureTheory Set
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

section Differential
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

attribute [local instance] energyFluxDivergenceMetricC1

private theorem finiteFlux_flux_contMDiffAt (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (F : ℝ → ℝ)
    (hF : ∀ x : M, ContDiffAt ℝ ∞ F (energy lam (u x) (gradient u x)))
    (x : M) (hx : x ∉ criticalSet u) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ ((F (energy lam (u y) (gradient u y)) • energyFlux u lam y :
        TangentSpace model y) : TangentBundle model M)) x := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  let a : M → ℝ := fun y ↦ ‖gradient u y‖ ^ 2
  have hg : gradient u x ≠ 0 := by
    intro h
    exact hx ((gradient_eq_zero_iff u x).mp h)
  have ha : a x ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu lam
  have hA : ContMDiff model 𝓘(ℝ, ℝ) ∞ a := by
    simpa only [a, energy, zero_mul, add_zero] using energy_contMDiff u hu 0
  have hY : ContMDiffAt model model.tangent ∞
      (fun y ↦ (energyFlux u lam y : TangentBundle model M)) x :=
    ((hA x).inv₀ ha).smul_section (gradient_contMDiff E hE x)
  exact ((hF x).contMDiffAt.comp x (hE x)).smul_section hY

private theorem finiteFlux_trace_smul (χ : M → ℝ)
    (X : ∀ x : M, TangentSpace model x) {x : M}
    (hχ : MDifferentiableAt model 𝓘(ℝ, ℝ) χ x)
    (hX : MDifferentiableAt model model.tangent
      (fun y ↦ (X y : TangentBundle model M)) x) :
    LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M (fun y ↦ χ y • X y) x).toLinearMap =
      χ x * LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap +
        mvfderiv model χ x (X x) := by
  change LinearMap.trace ℝ (TangentSpace model x)
    (CovariantDerivative.leviCivitaConnection model M (χ • X) x).toLinearMap = _
  rw [(CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.leibniz hX hχ]
  change LinearMap.trace ℝ (TangentSpace model x)
      (χ x • (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap +
        (mvfderiv model χ x).toLinearMap.smulRight (X x)) = _
  simp only [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
  rfl

end Differential

private theorem finiteFlux_cutoff_contMDiff (S : Set M) (Φ : M → ℝ)
    (hΦ : ContMDiff model 𝓘(ℝ, ℝ) ∞ Φ)
    (hzero : ∀ p ∈ S, Φ =ᶠ[𝓝 p] 0)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) x) :
    ContMDiff model model.tangent ∞
      (fun y ↦ ((Φ y • X y : TangentSpace model y) : TangentBundle model M)) := by
  intro x
  by_cases hx : x ∈ S
  · have h0 : ContMDiffAt model model.tangent ∞
        (fun y ↦ ((0 : TangentSpace model y) : TangentBundle model M)) x :=
      contMDiffAt_zeroSection ℝ (TangentSpace model)
    apply h0.congr_of_eventuallyEq
    filter_upwards [hzero x hx] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy, zero_smul]
  · exact (hΦ x).smul_section (hX x hx)

omit [IsManifold model ∞ M] in
private theorem finiteFlux_mvfderiv_cutoff (S : Finset M) (χ : M → M → ℝ)
    (hχ : ∀ p ∈ S, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ p)) (x : M)
    (v : TangentSpace model x) :
    mvfderiv model (fun y ↦ 1 - ∑ p ∈ S, χ p y) x v =
      -(∑ p ∈ S, mvfderiv model (χ p) x v) := by
  have hs : ContMDiff model 𝓘(ℝ, ℝ) ∞ (∑ p ∈ S, χ p) :=
    by simpa only [← Finset.sum_apply] using contMDiff_finsetSum hχ
  have hd : mvfderiv model (∑ p ∈ S, χ p) x = ∑ p ∈ S, mvfderiv model (χ p) x := by
    change mfderiv model 𝓘(ℝ, ℝ) (∑ p ∈ S, χ p) x =
      ∑ p ∈ S, mfderiv model 𝓘(ℝ, ℝ) (χ p) x
    exact (HasMFDerivAt.sum fun p hp ↦ ((hχ p hp x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have heq : (fun y ↦ 1 - ∑ p ∈ S, χ p y) = (fun _ : M ↦ (1 : ℝ)) - ∑ p ∈ S, χ p := by
    funext y
    simp only [Pi.sub_apply, Finset.sum_apply]
  rw [heq, mvfderiv_sub mdifferentiableAt_const (hs.mdifferentiable (by simp) x),
    mvfderiv_const, hd]
  simp only [zero_sub, neg_apply, sum_apply]

private theorem finiteFlux_cutoff_integral_limit {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [NullSingletonClass μ] (S : Finset A)
    (Φ : ℝ → A → ℝ) (d : A → ℝ) (hd : Integrable d μ) (B : ℝ)
    (hΦ : ∀ᶠ r : ℝ in 𝓝[>] 0, AEStronglyMeasurable (Φ r) μ)
    (hbound : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x, |Φ r x| ≤ B)
    (hone : ∀ x : A, x ∉ S → ∀ᶠ r : ℝ in 𝓝[>] 0, Φ r x = 1) :
    Tendsto (fun r : ℝ ↦ ∫ x, Φ r x * d x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, d x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ B * ‖d x‖)
  · filter_upwards [hΦ] with r hr
    exact hr.mul hd.aestronglyMeasurable
  · filter_upwards [hbound] with r hr
    exact Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hr x) (norm_nonneg _)
  · exact hd.norm.const_mul B
  · filter_upwards [S.finite_toSet.countable.ae_notMem μ] with x hx
    have heq : (fun r : ℝ ↦ d x) =ᶠ[𝓝[>] 0] (fun r ↦ Φ r x * d x) := by
      filter_upwards [hone x hx] with r hr
      simp only [hr, one_mul]
    exact tendsto_const_nhds.congr' heq

attribute [local instance] energyFluxDivergenceMetricC1

section Global
variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private theorem finiteFlux_finite_cutoff_balance (g : SmoothMetric M)
    (S : Finset M) (χ : M → M → ℝ)
    (hχ : ∀ p ∈ S, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ p))
    (X : ∀ x : M, TangentSpace model x)
    (hX : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) x)
    (d : M → ℝ) (hd : Integrable d (riemannianVolume g))
    (hdiv : letI _finiteFluxMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ x ∉ S, LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap = d x)
    (hzero : ∀ p ∈ S, (fun y ↦ 1 - ∑ q ∈ S, χ q y) =ᶠ[𝓝 p] 0)
    (B : ℝ) (hbound : ∀ x, |1 - ∑ p ∈ S, χ p x| ≤ B)
    (hPair : ∀ p ∈ S, Integrable (fun x ↦ mvfderiv model (χ p) x (X x))
      (riemannianVolume g)) :
    (∫ x, (1 - ∑ p ∈ S, χ p x) * d x ∂riemannianVolume g) =
      ∑ p ∈ S, ∫ x, mvfderiv model (χ p) x (X x) ∂riemannianVolume g := by
  let _finiteFluxMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let Φ : M → ℝ := fun x ↦ 1 - ∑ p ∈ S, χ p x
  have hΦ : ContMDiff model 𝓘(ℝ, ℝ) ∞ Φ :=
    contMDiff_const.sub (contMDiff_finsetSum hχ)
  have hZ : ContMDiff model model.tangent ∞
      (fun x ↦ ((Φ x • X x : TangentSpace model x) : TangentBundle model M)) :=
    finiteFlux_cutoff_contMDiff (S : Set M) Φ hΦ hzero X hX
  have hzeroInt := (integral_trace_leviCivita_eq_zero g (fun x ↦ Φ x • X x) hZ).2
  have hΦd : Integrable (fun x ↦ Φ x * d x) (riemannianVolume g) :=
    hd.bdd_mul hΦ.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbound x)
  have heq : (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ Φ y • X y) x).toLinearMap) =ᵐ[riemannianVolume g]
      (fun x ↦ Φ x * d x - ∑ p ∈ S, mvfderiv model (χ p) x (X x)) := by
    filter_upwards [S.finite_toSet.countable.ae_notMem (riemannianVolume g)] with x hx
    rw [finiteFlux_trace_smul Φ X (hΦ.mdifferentiable (by simp) x)
      ((hX x hx).mdifferentiableAt (by simp)), hdiv x hx]
    change Φ x * d x + mvfderiv model (fun y ↦ 1 - ∑ p ∈ S, χ p y) x (X x) = _
    rw [finiteFlux_mvfderiv_cutoff S χ hχ x (X x)]
    rfl
  have hI : (∫ x, Φ x * d x - ∑ p ∈ S, mvfderiv model (χ p) x (X x)
      ∂riemannianVolume g) = 0 :=
    (integral_congr_ae heq.symm).trans hzeroInt
  rw [integral_sub hΦd (integrable_finsetSum S hPair), integral_finsetSum S hPair] at hI
  exact sub_eq_zero.mp hI


end Global

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private theorem finiteFlux_weight_integrability (g : SmoothMetric M) (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ) (F : ℝ → ℝ)
    (hF : letI _finiteFluxMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ x : M, ContDiffAt ℝ ∞ F (energy lam (u x) (gradient u x))) :
    letI _finiteFluxMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    Integrable (fun x ↦ deriv F (E x) *
      (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2)) (riemannianVolume g) ∧
    Integrable (fun x ↦ gaussianCurvature x * F (E x)) (riemannianVolume g) := by
  let _finiteFluxMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  have hE : Continuous E := (energy_contMDiff u hu lam).continuous
  have hW : Continuous (fun x ↦ F (E x)) := continuous_iff_continuousAt.mpr
    (fun x ↦ (hF x).continuousAt.comp (f := E) (x := x) hE.continuousAt)
  have hDW : Continuous (fun x ↦ deriv F (E x)) := continuous_iff_continuousAt.mpr
    (fun x ↦ ((hF x).derivWithin (m := 0) (by simp)).continuousAt.comp (f := E) (x := x) hE.continuousAt)
  refine ⟨integrable_weighted_energyGradient_quotient g u hu lam
    (fun x ↦ deriv F (E x)) hDW, ?_⟩
  exact (gaussianCurvature_contMDiff.continuous.mul hW).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem finiteFlux_cutoff_upper_bound (g : SmoothMetric M)
    (S : Finset M) (χ : M → ℝ → M → ℝ)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) x)
    (d : M → ℝ) (hd : Integrable d (riemannianVolume g))
    (hdiv : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ x ∉ S, LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap = d x)
    (B : ℝ)
    (hcut : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∀ p ∈ S, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ p r)) ∧
      (∀ p ∈ S, (fun x ↦ 1 - ∑ q ∈ S, χ q r x) =ᶠ[𝓝 p] 0) ∧
      (∀ x, |1 - ∑ p ∈ S, χ p r x| ≤ B))
    (haway : ∀ x : M, x ∉ S → ∀ᶠ r : ℝ in 𝓝[>] 0, 1 - ∑ p ∈ S, χ p r x = 1)
    (hPair : ∀ p ∈ S, ∀ᶠ r : ℝ in 𝓝[>] 0,
      Integrable (fun x ↦ mvfderiv model (χ p r) x (X x)) (riemannianVolume g))
    (L : ℝ)
    (hL : ∀ ε : ℝ, 0 < ε → ∀ p ∈ S, ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∫ x, mvfderiv model (χ p r) x (X x) ∂riemannianVolume g) ≤ L + ε) :
    (∫ x, d x ∂riemannianVolume g) ≤ (S.card : ℝ) * L := by
  let Φ : ℝ → M → ℝ := fun r x ↦ 1 - ∑ p ∈ S, χ p r x
  have hmeas : ∀ᶠ r : ℝ in 𝓝[>] 0, AEStronglyMeasurable (Φ r) (riemannianVolume g) := by
    filter_upwards [hcut] with r hr
    have hs : ContMDiff model 𝓘(ℝ, ℝ) ∞ (Φ r) :=
      contMDiff_const.sub (contMDiff_finsetSum hr.1)
    exact hs.continuous.measurable.aestronglyMeasurable
  have hbound : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x, |Φ r x| ≤ B := hcut.mono fun _ hr ↦ hr.2.2
  have hIntLim := finiteFlux_cutoff_integral_limit (riemannianVolume g) S Φ d hd B hmeas hbound haway
  have hPairAll : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ S,
      Integrable (fun x ↦ mvfderiv model (χ p r) x (X x)) (riemannianVolume g) :=
    (eventually_all_finset S).mpr hPair
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / ((S.card : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hPairBounds : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ S,
      (∫ x, mvfderiv model (χ p r) x (X x) ∂riemannianVolume g) ≤ L + δ :=
    (eventually_all_finset S).mpr (hL δ hδ)
  have hsum : (∫ x, d x ∂riemannianVolume g) ≤ (S.card : ℝ) * (L + δ) := by
    apply le_of_tendsto hIntLim
    filter_upwards [hcut, hPairAll, hPairBounds] with r hr hPr hBr
    change (∫ x, (1 - ∑ p ∈ S, χ p r x) * d x ∂riemannianVolume g) ≤ _
    rw [finiteFlux_finite_cutoff_balance g S (fun p ↦ χ p r) hr.1 X hX d hd hdiv
      hr.2.1 B hr.2.2 hPr]
    calc
      _ ≤ ∑ _p ∈ S, (L + δ) := Finset.sum_le_sum hBr
      _ = _ := by simp [mul_add]
  have hδmul : δ * ((S.card : ℝ) + 1) = ε := by
    dsimp [δ]
    exact div_mul_cancel₀ ε (by positivity)
  nlinarith

/-- The actual chart-radial cutoff used at each critical point. -/
@[expose] public def finiteCriticalEnergyCutoff (η : ContDiffBump (0 : ℝ))
    (p : M) (r : ℝ) : M → ℝ :=
  chartScalarExtension p
    (fun z : Plane ↦ η (‖z - extChartAt model p p‖ ^ 2 / r ^ 2))

/-- The weighted energy estimate follows from the upper local cutoff flux bound.
The bound on the actual cutoff integrals is an explicit prerequisite; no Morse
or regular-zero property is used by this global assembly. -/
public theorem integral_weighted_energy_le_of_cutoff_bounds
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsEigenfunction u lam)
    (N : ℕ) (hN : (criticalSet u).encard ≤ N)
    (F : ℝ → ℝ)
    (hF : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ x : M, ContDiffAt ℝ ∞ F (energy lam (u x) (gradient u x)))
    (c : ℝ) (hc : 0 ≤ c)
    (hFc : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ x : M, 0 ≤ F (energy lam (u x) (gradient u x)) ∧
        F (energy lam (u x) (gradient u x)) ≤ c)
    (η : ContDiffBump (0 : ℝ)) (hin : η.rIn = (1 : ℝ) / 4) (hout : η.rOut = 1)
    (hcutoff : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ ε : ℝ, 0 < ε → ∀ p ∈ criticalSet u, ∀ᶠ r : ℝ in 𝓝[>] 0,
        (∫ x, mvfderiv model (finiteCriticalEnergyCutoff η p r) x
          (weightedEnergyFlux u lam F x) ∂riemannianVolume g) ≤ 4 * Real.pi * c + ε) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    (∫ x, deriv F (E x) * (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2)
      ∂riemannianVolume g) ≤
      (4 * Real.pi * (N : ℝ) + 2 * ∫ x, |gaussianCurvature x| ∂riemannianVolume g) * c := by
  classical
  let _finiteFluxMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hfinite : (criticalSet u).Finite := Set.finite_of_encard_le_coe hN
  let S : Finset M := hfinite.toFinset
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let X : ∀ x : M, TangentSpace model x := weightedEnergyFlux u lam F
  let Q : M → ℝ := fun x ↦ ‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2
  let d : M → ℝ := fun x ↦ 2 * (gaussianCurvature x * F (E x)) + deriv F (E x) * Q x
  let χ : M → ℝ → M → ℝ := finiteCriticalEnergyCutoff η
  have hS (x : M) : x ∈ S ↔ x ∈ criticalSet u := Set.Finite.mem_toFinset _
  have hX : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) x := by
    intro x hx
    exact finiteFlux_flux_contMDiffAt u lam hu.1 F hF x (fun hc ↦ hx ((hS x).mpr hc))
  have hXon : ContMDiffOn model model.tangent ∞
      (fun x ↦ (X x : TangentBundle model M)) (S : Set M)ᶜ :=
    fun x hx ↦ (hX x hx).contMDiffWithinAt
  obtain ⟨hQ, hK⟩ := finiteFlux_weight_integrability g u hu.1 lam F hF
  have hd : Integrable d (riemannianVolume g) := (hK.const_mul 2).add hQ
  have hdiv : ∀ x ∉ S, LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap = d x := by
    intro x hx
    have h := (mdifferentiableAt_trace_leviCivita_weightedEnergyFlux u lam hu F (deriv F (E x))
      x (fun hc ↦ hx ((hS x).mpr hc)) ((hF x).differentiableAt (by simp)).hasDerivAt).2
    simpa only [d, Q, E, X, mul_assoc] using h
  obtain ⟨δ, hδ, hCut, hAway⟩ := exists_eventually_smooth_finiteChartCutoff S η hin hout
  have hcut : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∀ p ∈ S, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ p r)) ∧
      (∀ p ∈ S, (fun x ↦ 1 - ∑ q ∈ S, χ q r x) =ᶠ[𝓝 p] 0) ∧
      (∀ x, |1 - ∑ p ∈ S, χ p r x| ≤ 1 + (S.card : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have h := hCut r hr.1 hr.2
    exact ⟨fun p hp ↦ (h.1 p hp).1, h.2.2⟩
  have hPair : ∀ p ∈ S, ∀ᶠ r : ℝ in 𝓝[>] 0,
      Integrable (fun x ↦ mvfderiv model (χ p r) x (X x)) (riemannianVolume g) := by
    intro p hp
    let J : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    have hTransfer := eventually_integral_chartRadialCutoff_eq_circularFlux g S p hp X hXon η hin hout J
    filter_upwards [hTransfer] with r hr
    have heq : (fun x ↦ mvfderiv model (χ p r) x (X x)) =
        (fun x ↦ inner ℝ (X x) (gradient (χ p r) x)) := by
      funext x
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply.symm
    rw [heq]
    exact hr.2.1
  have hlocal : ∀ ε : ℝ, 0 < ε → ∀ p ∈ S, ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∫ x, mvfderiv model (χ p r) x (X x) ∂riemannianVolume g) ≤ 4 * Real.pi * c + ε := by
    intro ε hε p hp
    exact hcutoff ε hε p ((hS p).mp hp)
  have hbalance := finiteFlux_cutoff_upper_bound g S χ X hX d hd hdiv
    (1 + (S.card : ℝ)) hcut hAway hPair (4 * Real.pi * c) hlocal
  have hcard : (S.card : ℝ) ≤ N := by
    have hn : S.card ≤ N := ENat.natCast_le_natCast.mp (by
      change (hfinite.toFinset.card : ℕ∞) ≤ N
      rwa [← hfinite.encard_eq_coe_toFinset_card])
    exact_mod_cast hn
  have htotal : (∫ x, d x ∂riemannianVolume g) ≤ (N : ℝ) * (4 * Real.pi * c) :=
    hbalance.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hKabs : Integrable (fun x : M ↦ |gaussianCurvature x|) (riemannianVolume g) :=
    gaussianCurvature_contMDiff.continuous.abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcurv : -(c * ∫ x, |gaussianCurvature x| ∂riemannianVolume g) ≤
      ∫ x, gaussianCurvature x * F (E x) ∂riemannianVolume g := by
    calc
      _ = ∫ x, -(c * |gaussianCurvature x|) ∂riemannianVolume g := by
        rw [integral_neg, integral_const_mul]
      _ ≤ _ := integral_mono (hKabs.const_mul c).neg hK fun x ↦ by
        have h₁ := mul_le_mul_of_nonneg_right (hFc x).2 (abs_nonneg (gaussianCurvature x))
        have h₂ := mul_le_mul_of_nonneg_right (neg_abs_le (gaussianCurvature x)) (hFc x).1
        nlinarith
  have hDint : (∫ x, d x ∂riemannianVolume g) =
      2 * (∫ x, gaussianCurvature x * F (E x) ∂riemannianVolume g) +
      ∫ x, deriv F (E x) * Q x ∂riemannianVolume g := by
    rw [show d = (fun x ↦ 2 * (gaussianCurvature x * F (E x)) + deriv F (E x) * Q x) from rfl,
      integral_add (hK.const_mul 2) hQ, integral_const_mul]
  rw [hDint] at htotal
  change (∫ x, deriv F (E x) * Q x ∂riemannianVolume g) ≤ _
  nlinarith

end CriticalPoint
