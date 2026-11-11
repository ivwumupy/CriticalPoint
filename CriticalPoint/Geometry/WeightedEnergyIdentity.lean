module

public import CriticalPoint.Geometry.WeightedEnergyFlux
public import CriticalPoint.Geometry.MorseCriticalFiniteness
public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import CriticalPoint.Geometry.RiemannianDivergence
import CriticalPoint.Geometry.FiniteChartCutoffs
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import CriticalPoint.Geometry.WeightedEnergyIntegrability
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import CriticalPoint.Geometry.MorseEnergyFluxResidue
import CriticalPoint.Geometry.ChartRadialCutoffPairing
import CriticalPoint.Analysis.RadialIntegralLimit
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The weighted critical-point energy identity

For an actual Morse eigenfunction on a compact Hausdorff smooth Borel surface,
the integral of F'(E) times the actual energy-gradient quotient is 4π times
the Hessian-sign-weighted critical-value sum, minus twice the integral of K F(E).
The original smooth metric, its Riemannian volume, and all tangent actions are
retained. The real spectral parameter is arbitrary. The weight need only be
smooth at every actual energy value; no global smooth extension through zero
is required for logarithmic weights when the energy is positive.

Use the actual finite Morse critical set and the literal chart cutoffs
Φ_r = 1 - Σ_p χ_{p,r}. Their true zero germs make Φ_r times the singular
weighted energy flux globally smooth. The guarded Levi-Civita product rule
and the actual global smooth divergence theorem yield
∫ Φ_r div(X) = Σ_p ∫ Dχ_{p,r}(X). The genuine chart-radial pairing theorem
transports each term with the actual density and a real linear isometry.
The radial weight 2t η'(t²) has integral -1; hence the actual outward residue
A_p = -4π F(E(p)) det(H_p)/|det(H_p)| gives the cutoff limit -A_p. This is the
punctured-boundary sign, derived rather than supplied.

The actual weighted quotient and curvature weights are integrable, including
signed weights. The finite critical set has zero Riemannian volume, and the
cutoffs have a uniform absolute bound and converge pointwise off that set.
Dominated convergence and finite-sum limits therefore give the global identity.
At each critical point E(p) = λu(p)². There are no assumed residue, cutoff,
integrability or Stokes identities in the public declaration.

Source: Gu–Yau, Proposition 2.2, Eq. (2.6), and its local flux computation
Eqs. (2.7). This proves the smooth-weight case on the actual energy range,
including the source's positive-eigenvalue case; piecewise C1 weights and the
later uniform estimates are not asserted here.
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

private theorem identity_flux_contMDiffAt (u : M → ℝ) (lam : ℝ)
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

private theorem identity_trace_smul (χ : M → ℝ)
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

private theorem identity_cutoff_contMDiff (S : Set M) (Φ : M → ℝ)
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
private theorem identity_mvfderiv_cutoff (S : Finset M) (χ : M → M → ℝ)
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

private theorem identity_cutoff_integral_limit {A : Type*} [MeasurableSpace A]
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

private theorem identity_finite_cutoff_balance (g : SmoothMetric M)
    (S : Finset M) (χ : M → M → ℝ)
    (hχ : ∀ p ∈ S, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ p))
    (X : ∀ x : M, TangentSpace model x)
    (hX : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) x)
    (d : M → ℝ) (hd : Integrable d (riemannianVolume g))
    (hdiv : letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ x ∉ S, LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap = d x)
    (hzero : ∀ p ∈ S, (fun y ↦ 1 - ∑ q ∈ S, χ q y) =ᶠ[𝓝 p] 0)
    (B : ℝ) (hbound : ∀ x, |1 - ∑ p ∈ S, χ p x| ≤ B)
    (hPair : ∀ p ∈ S, Integrable (fun x ↦ mvfderiv model (χ p) x (X x))
      (riemannianVolume g)) :
    (∫ x, (1 - ∑ p ∈ S, χ p x) * d x ∂riemannianVolume g) =
      ∑ p ∈ S, ∫ x, mvfderiv model (χ p) x (X x) ∂riemannianVolume g := by
  let _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let Φ : M → ℝ := fun x ↦ 1 - ∑ p ∈ S, χ p x
  have hΦ : ContMDiff model 𝓘(ℝ, ℝ) ∞ Φ :=
    contMDiff_const.sub (contMDiff_finsetSum hχ)
  have hZ : ContMDiff model model.tangent ∞
      (fun x ↦ ((Φ x • X x : TangentSpace model x) : TangentBundle model M)) :=
    identity_cutoff_contMDiff (S : Set M) Φ hΦ hzero X hX
  have hzeroInt := (integral_trace_leviCivita_eq_zero g (fun x ↦ Φ x • X x) hZ).2
  have hΦd : Integrable (fun x ↦ Φ x * d x) (riemannianVolume g) :=
    hd.bdd_mul hΦ.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbound x)
  have heq : (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ Φ y • X y) x).toLinearMap) =ᵐ[riemannianVolume g]
      (fun x ↦ Φ x * d x - ∑ p ∈ S, mvfderiv model (χ p) x (X x)) := by
    filter_upwards [S.finite_toSet.countable.ae_notMem (riemannianVolume g)] with x hx
    rw [identity_trace_smul Φ X (hΦ.mdifferentiable (by simp) x)
      ((hX x hx).mdifferentiableAt (by simp)), hdiv x hx]
    change Φ x * d x + mvfderiv model (fun y ↦ 1 - ∑ p ∈ S, χ p y) x (X x) = _
    rw [identity_mvfderiv_cutoff S χ hχ x (X x)]
    rfl
  have hI : (∫ x, Φ x * d x - ∑ p ∈ S, mvfderiv model (χ p) x (X x)
      ∂riemannianVolume g) = 0 :=
    (integral_congr_ae heq.symm).trans hzeroInt
  rw [integral_sub hΦd (integrable_finsetSum S hPair), integral_finsetSum S hPair] at hI
  exact sub_eq_zero.mp hI

private theorem identity_finite_cutoff_limit (g : SmoothMetric M)
    (S : Finset M) (χ : M → ℝ → M → ℝ)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) x)
    (d : M → ℝ) (hd : Integrable d (riemannianVolume g))
    (hdiv : letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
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
    (L : M → ℝ)
    (hL : ∀ p ∈ S, Tendsto (fun r : ℝ ↦
      ∫ x, mvfderiv model (χ p r) x (X x) ∂riemannianVolume g)
      (𝓝[>] 0) (𝓝 (L p))) :
    (∫ x, d x ∂riemannianVolume g) = ∑ p ∈ S, L p := by
  let Φ : ℝ → M → ℝ := fun r x ↦ 1 - ∑ p ∈ S, χ p r x
  have hmeas : ∀ᶠ r : ℝ in 𝓝[>] 0, AEStronglyMeasurable (Φ r) (riemannianVolume g) := by
    filter_upwards [hcut] with r hr
    have hs : ContMDiff model 𝓘(ℝ, ℝ) ∞ (Φ r) :=
      contMDiff_const.sub (contMDiff_finsetSum hr.1)
    exact hs.continuous.measurable.aestronglyMeasurable
  have hbound : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x, |Φ r x| ≤ B := hcut.mono fun _ hr ↦ hr.2.2
  have hIntLim := identity_cutoff_integral_limit (riemannianVolume g) S Φ d hd B hmeas hbound haway
  have hPairAll : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ S,
      Integrable (fun x ↦ mvfderiv model (χ p r) x (X x)) (riemannianVolume g) :=
    (eventually_all_finset S).mpr hPair
  have hEq : (fun r : ℝ ↦ ∫ x, Φ r x * d x ∂riemannianVolume g) =ᶠ[𝓝[>] 0]
      (fun r ↦ ∑ p ∈ S, ∫ x, mvfderiv model (χ p r) x (X x) ∂riemannianVolume g) := by
    filter_upwards [hcut, hPairAll] with r hr hPr
    exact identity_finite_cutoff_balance g S (fun p ↦ χ p r) hr.1 X hX d hd hdiv
      hr.2.1 B hr.2.2 hPr
  have hSumLim := tendsto_finsetSum S hL
  exact tendsto_nhds_unique hIntLim (hSumLim.congr' hEq.symm)

end Global

private theorem identity_weighted_flux_residue (g : SmoothMetric M)
    (u : M → ℝ) (lam : ℝ)
    (hu : letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsEigenfunction u lam)
    (p : M) (hp : p ∈ criticalSet u)
    (hH : letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      Function.Bijective (hessian u p))
    (F : ℝ → ℝ)
    (hF : letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      Continuous (fun x ↦ F (energy lam (u x) (gradient u x))))
    (J : Plane ≃ₗᵢ[ℝ] ℂ) :
    letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    let Y : ℂ → ℂ := fun z ↦ J (densitizedChartField g p (weightedEnergyFlux u lam F)
      (J.symm z + extChartAt model p p))
    Tendsto (circularFlux Y) (𝓝[>] 0)
      (𝓝 (-4 * Real.pi * F (E p) * LinearMap.det (hessian u p).toLinearMap /
        |LinearMap.det (hessian u p).toLinearMap|)) := by
  let _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  have h := (tendsto_integral_energyFlux_at_critical g u lam hu p hp hH
    (fun x ↦ F (E x)) hF J).2
  dsimp only at h ⊢
  unfold circularFlux weightedEnergyFlux energyFlux
  simpa only [div_eq_mul_inv, smul_smul] using h

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private theorem identity_weight_integrability (g : SmoothMetric M) (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ) (F : ℝ → ℝ)
    (hF : letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ x : M, ContDiffAt ℝ ∞ F (energy lam (u x) (gradient u x))) :
    letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    Integrable (fun x ↦ deriv F (E x) *
      (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2)) (riemannianVolume g) ∧
    Integrable (fun x ↦ gaussianCurvature x * F (E x)) (riemannianVolume g) := by
  let _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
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

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem identity_critical_energy
    [RiemannianBundle (TangentSpace model : M → Type _)]
    [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]
    (u : M → ℝ) (lam : ℝ) (p : M) (hp : p ∈ criticalSet u) :
    energy lam (u p) (gradient u p) = lam * (u p) ^ 2 := by
  have hg := (gradient_eq_zero_iff u p).mpr hp
  simp only [energy, hg, norm_zero, zero_pow two_ne_zero, zero_add]

private theorem identity_signed_radial_limit (g : SmoothMetric M)
    (X : ∀ x : M, TangentSpace model x) (χ : ℝ → M → ℝ)
    (Y : ℂ → ℂ) (A : ℝ) (η : ContDiffBump (0 : ℝ))
    (hIn : η.rIn = 1 / 4) (hOut : η.rOut = 1)
    (hY : Tendsto (circularFlux Y) (𝓝[>] 0) (𝓝 A))
    (hTransfer : letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        Integrable (fun x ↦ inner ℝ (X x) (gradient (χ r) x)) (riemannianVolume g) ∧
        IntervalIntegrable (fun t : ℝ ↦
          2 * t * deriv (η : ℝ → ℝ) (t ^ 2) * circularFlux Y (r * t)) volume (1 / 2) 1 ∧
        (∫ x, inner ℝ (X x) (gradient (χ r) x) ∂riemannianVolume g) =
          ∫ t in (1 / 2 : ℝ)..1,
            2 * t * deriv (η : ℝ → ℝ) (t ^ 2) * circularFlux Y (r * t)) :
    (∀ᶠ r : ℝ in 𝓝[>] 0,
      Integrable (fun x ↦ mvfderiv model (χ r) x (X x)) (riemannianVolume g)) ∧
    Tendsto (fun r : ℝ ↦ ∫ x, mvfderiv model (χ r) x (X x) ∂riemannianVolume g)
      (𝓝[>] 0) (𝓝 (-A)) := by
  let _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hpair (r : ℝ) : (fun x ↦ inner ℝ (X x) (gradient (χ r) x)) =
      (fun x ↦ mvfderiv model (χ r) x (X x)) := by
    funext x
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  simp_rw [hpair] at hTransfer
  have hrLim := tendsto_weighted_radial_integral (1 / 2) 1 A
    (fun t : ℝ ↦ 2 * t * deriv (η : ℝ → ℝ) (t ^ 2)) (circularFlux Y)
    (by norm_num) (by norm_num) (continuous_radialCutoff_weight η).continuousOn hY
    (hTransfer.mono fun _ hr ↦ hr.2.1)
  have hrLim' : Tendsto (fun r : ℝ ↦ ∫ t in (1 / 2 : ℝ)..1,
      2 * t * deriv (η : ℝ → ℝ) (t ^ 2) * circularFlux Y (r * t))
      (𝓝[>] 0) (𝓝 (-A)) := by
    simpa only [integral_radialCutoff_weight η hIn hOut, mul_neg_one] using hrLim
  exact ⟨hTransfer.mono fun _ hr ↦ hr.1,
    hrLim'.congr' (hTransfer.mono fun _ hr ↦ hr.2.2.symm)⟩

/-- Gu–Yau's weighted energy identity for weights smooth at every actual
energy value. The finite sum uses the intrinsic critical-point index det(H)/|det(H)|;
no positivity, regular-zero, orientation or connectedness premise is needed. -/
public theorem integral_weighted_energy_identity
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsEigenfunction u lam)
    (hm : letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsMorse u)
    (F : ℝ → ℝ)
    (hF : letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ x : M, ContDiffAt ℝ ∞ F (energy lam (u x) (gradient u x))) :
    letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    let S : Finset M := (criticalSet_finite_of_isMorse u hm).toFinset
    (∫ x, deriv F (E x) * (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2) ∂riemannianVolume g) =
      4 * Real.pi * (∑ p ∈ S,
        (LinearMap.det (hessian u p).toLinearMap / |LinearMap.det (hessian u p).toLinearMap|) *
          F (lam * (u p) ^ 2)) -
      2 * ∫ x, gaussianCurvature x * F (E x) ∂riemannianVolume g := by
  classical
  let _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let S : Finset M := (criticalSet_finite_of_isMorse u hm).toFinset
  let X : ∀ x : M, TangentSpace model x := weightedEnergyFlux u lam F
  let Q : M → ℝ := fun x ↦ ‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2
  let d : M → ℝ := fun x ↦ 2 * (gaussianCurvature x * F (E x)) + deriv F (E x) * Q x
  let η : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
  let J : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let χ : M → ℝ → M → ℝ := fun p r ↦ chartScalarExtension p
    (fun z ↦ η (‖z - extChartAt model p p‖ ^ 2 / r ^ 2))
  let Y : M → ℂ → ℂ := fun p z ↦ J (densitizedChartField g p X
    (J.symm z + extChartAt model p p))
  let A : M → ℝ := fun p ↦ -4 * Real.pi * F (E p) * LinearMap.det (hessian u p).toLinearMap /
    |LinearMap.det (hessian u p).toLinearMap|
  have hS (x : M) : x ∈ S ↔ x ∈ criticalSet u := Set.Finite.mem_toFinset _
  have hX : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) x := by
    intro x hx
    exact identity_flux_contMDiffAt u lam hu.1 F hF x (fun hc ↦ hx ((hS x).mpr hc))
  have hXon : ContMDiffOn model model.tangent ∞
      (fun x ↦ (X x : TangentBundle model M)) (S : Set M)ᶜ :=
    fun x hx ↦ (hX x hx).contMDiffWithinAt
  obtain ⟨hQ, hK⟩ := identity_weight_integrability g u hu.1 lam F hF
  have hd : Integrable d (riemannianVolume g) := (hK.const_mul 2).add hQ
  have hdiv : ∀ x ∉ S, LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap = d x := by
    intro x hx
    have h := (mdifferentiableAt_trace_leviCivita_weightedEnergyFlux u lam hu F (deriv F (E x))
      x (fun hc ↦ hx ((hS x).mpr hc)) ((hF x).differentiableAt (by simp)).hasDerivAt).2
    simpa only [d, Q, E, X, mul_assoc] using h
  have hE : Continuous E := (energy_contMDiff u hu.1 lam).continuous
  have hW : Continuous (fun x ↦ F (E x)) := continuous_iff_continuousAt.mpr
    (fun x ↦ (hF x).continuousAt.comp (f := E) (x := x) hE.continuousAt)
  obtain ⟨δ, hδ, hCut, hAway⟩ := exists_eventually_smooth_finiteChartCutoff S η rfl rfl
  have hcut : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∀ p ∈ S, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ p r)) ∧
      (∀ p ∈ S, (fun x ↦ 1 - ∑ q ∈ S, χ q r x) =ᶠ[𝓝 p] 0) ∧
      (∀ x, |1 - ∑ p ∈ S, χ p r x| ≤ 1 + (S.card : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have h := hCut r hr.1 hr.2
    exact ⟨fun p hp ↦ (h.1 p hp).1, h.2.2⟩
  have hPairData (p : M) (hp : p ∈ S) :
      (∀ᶠ r : ℝ in 𝓝[>] 0,
        Integrable (fun x ↦ mvfderiv model (χ p r) x (X x)) (riemannianVolume g)) ∧
      Tendsto (fun r : ℝ ↦ ∫ x, mvfderiv model (χ p r) x (X x) ∂riemannianVolume g)
        (𝓝[>] 0) (𝓝 (-A p)) := by
    have hTransfer := eventually_integral_chartRadialCutoff_eq_circularFlux g S p hp X hXon η rfl rfl J
    have hResidue := identity_weighted_flux_residue g u lam hu p ((hS p).mp hp)
      (hm.2 p ((hS p).mp hp)) F hW J
    exact identity_signed_radial_limit g X (χ p) (Y p) (A p) η rfl rfl hResidue
      (hTransfer.mono fun _ h ↦ h.2)
  have hbalance := identity_finite_cutoff_limit g S χ X hX d hd hdiv (1 + (S.card : ℝ))
    hcut hAway (fun p hp ↦ (hPairData p hp).1) (fun p ↦ -A p)
    (fun p hp ↦ (hPairData p hp).2)
  have hsum : (∑ p ∈ S, -A p) = 4 * Real.pi * (∑ p ∈ S,
      (LinearMap.det (hessian u p).toLinearMap / |LinearMap.det (hessian u p).toLinearMap|) *
        F (lam * (u p) ^ 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only [A, E]
    rw [identity_critical_energy u lam p ((hS p).mp hp)]
    ring
  have hDint : (∫ x, d x ∂riemannianVolume g) =
      2 * (∫ x, gaussianCurvature x * F (E x) ∂riemannianVolume g) +
      ∫ x, deriv F (E x) * Q x ∂riemannianVolume g := by
    rw [show d = (fun x ↦ 2 * (gaussianCurvature x * F (E x)) + deriv F (E x) * Q x) from rfl,
      integral_add (hK.const_mul 2) hQ, integral_const_mul]
  rw [hDint, hsum] at hbalance
  change (∫ x, deriv F (E x) * Q x ∂riemannianVolume g) = _
  linarith

end CriticalPoint
