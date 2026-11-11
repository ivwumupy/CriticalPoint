module

public import CriticalPoint.Asymptotics.LogEnergyLimitAllExponents
public import CriticalPoint.Asymptotics.GlobalProjectionLimitRealization
public import CriticalPoint.Analysis.SurfaceScalarWeakLocalizationLp
public import CriticalPoint.Analysis.BoundedTensorProjectionProductLp
import CriticalPoint.Asymptotics.OriginalTensorCorrection
import CriticalPoint.Asymptotics.ProjectionLimitOfCorrection
import CriticalPoint.Asymptotics.ProjectionLimitAlignment
import CriticalPoint.Asymptotics.ProjectionLimitDivergence
import CriticalPoint.Geometry.MetricChartUniformBounds
import CriticalPoint.Geometry.SurfaceCutoffLocalizationLp

/-!
# One original projection limit for all source exponents

For a sequence of Morse eigenfunctions on a compact connected smooth surface,
with regular zero level, uniformly bounded critical-point count and eigenvalues
tending to infinity, we choose positive normalizations and one strict subsequence.
One scalar limit `v`, its actual weak metric gradient `G`, and one global tangent
endomorphism `Q` work for every source exponent: scalar and intrinsic
Hilbert–Schmidt projection convergence in every finite Lq, and genuine weak
coordinate derivatives of `Q` in every Lp with `1 < p < 2`. The limit is an
orthogonal rank-one projection almost everywhere. Its canonical Levi-Civita
divergence is `-Q G`, and `Q G = G`, on every relatively compact cutoff-one chart
patch, with the gradient identified with the coordinates of the same `G`.
All intrinsic norms and integrals use the original smooth metric and its volume.

First retain all scalar conclusions while extracting a further tensor subsequence
from the original H1 correction. Realize the compatible chart limits as
`Q = (1 + v²) T + I/2` and use the proved global realization theorem for all finite
Lq convergence. Localize the actual weak scalar gradient. The original-data
weak divergence and alignment theorems supply the two balances and a genuine
weak tensor derivative. On a compact chart patch the projection identities
bound `Q - I/2`; the bounded tensor product theorem and Hölder upgrade this same
derivative to every `1 < p < 2`. Chart coherence transfers the identities and
all derivative memberships to the coordinates of the global `Q`.

Source: Gu–Yau, `critical-points.pdf`, Propositions 4.3–4.5, pp.13–15, retaining
the common scalar limits and all exponents of Proposition 4.1, p.12.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

attribute [local instance] finiteAtlasEndNormed finiteAtlasEndSpace
  finiteAtlasDerivativeEndNormed finiteAtlasDerivativeEndSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

private theorem exists_common_scalar_tensor_limits
    (g : SmoothMetric M)
    (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ)
    (hlam : Tendsto lam atTop atTop)
    (hdata : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ j, IsEigenfunction (u j) (lam j) ∧ IsMorse (u j) ∧
        ZeroIsRegular (u j) ∧ (criticalSet (u j)).encard ≤ N) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ) (v : M → ℝ) (G : ∀ x : M, TangentSpace model x)
      (a : TracefreeCompletion g .mass),
      let U : ℕ → M → ℝ := fun j x ↦ c j * u (φ j) x
      let V : ℕ → M → ℝ := fun j x ↦
        Real.log (energy (lam (φ j)) (U j x) (gradient (U j) x))
      StrictMono φ ∧ Tendsto (lam ∘ φ) atTop atTop ∧
      (∀ j, 0 < c j ∧ 1 ≤ lam (φ j) ∧ IsEigenfunction (U j) (lam (φ j)) ∧
        IsMorse (U j) ∧ ZeroIsRegular (U j) ∧
        criticalSet (U j) = criticalSet (u (φ j)) ∧
        (criticalSet (U j)).encard ≤ N ∧
        Integrable (V j) (riemannianVolume g) ∧ (∫ x, V j x ∂riemannianVolume g) = 0) ∧
      Measurable v ∧
      @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (G x : TangentBundle model M)) ∧
      (∀ q : ℝ, 1 ≤ q → MemLp v (ENNReal.ofReal q) (riemannianVolume g) ∧
        Tendsto (fun j ↦ eLpNorm (V j - v) (ENNReal.ofReal q)
          (riemannianVolume g)) atTop (𝓝 0)) ∧
      (∀ X : ∀ x : M, TangentSpace model x,
        ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
        Integrable (fun x ↦ v x * LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap)
          (riemannianVolume g) ∧
        Integrable (fun x ↦ inner ℝ (G x) (X x)) (riemannianVolume g) ∧
        (∫ x, v x * LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
          ∂riemannianVolume g) = -(∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g)) ∧
      (∀ p : ℝ, 1 < p → p < 2 →
        MemLp (fun x ↦ ‖G x‖) (ENNReal.ofReal p) (riemannianVolume g) ∧
        (∀ a : M → ℝ, MemLp a (ENNReal.ofReal (p / (p - 1))) (riemannianVolume g) →
          Tendsto (fun j ↦ ∫ x, V j x * a x ∂riemannianVolume g) atTop
            (𝓝 (∫ x, v x * a x ∂riemannianVolume g))) ∧
        (∀ X : ∀ x : M, TangentSpace model x,
          @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
            (fun x ↦ (X x : TangentBundle model M)) →
          MemLp (fun x ↦ ‖X x‖) (ENNReal.ofReal (p / (p - 1))) (riemannianVolume g) →
          Tendsto (fun j ↦ ∫ x, inner ℝ (gradient (V j) x) (X x)
            ∂riemannianVolume g) atTop
            (𝓝 (∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g)))) ∧
      ∀ (p : M) (χ : C^∞⟮model, M; ℝ⟯)
        (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
        (Ω : TopologicalSpace.Opens Plane),
        IsCompact (closure (Ω : Set Plane)) →
        closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
        (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
      let V := chartScalarLocalization p (fun x ↦ χ x * v x)
      let A : Plane → Plane →L[ℝ] Plane := tracefreeMassChart g p χ hs a
      let C : Plane → Plane →L[ℝ] Plane := fun z ↦
        (1 + V z ^ 2) • A z + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane
      ∃ K : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane,
        MemLp K 2 volume ∧
        (∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (d : Plane)
          (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
          (∫ z, ell (A z) * fderiv ℝ (ψ : Plane → ℝ) z d) =
            -(∫ z, ell (K z d) * ψ z)) ∧
        MemLp C 3 (volume.restrict (Ω : Set Plane)) ∧
        Tendsto (fun n ↦ eLpNorm
          (endomorphismCoordinate p (weightedAuxiliaryTensor (U n) (lam (φ n))) - A)
          (3 / 2) (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm
          (endomorphismCoordinate p (gradientProjection (U n)) - C)
          3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) ∧
        (∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z) := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨φ, c, v, G, hφ, hlamφ, hn, hvm, hGm, hstrong, hweak, hdual⟩ :=
    exists_logEnergy_limit_all_exponents g N u lam hlam hdata
  let U : ℕ → M → ℝ := fun j x ↦ c j * u (φ j) x
  let L : ℕ → ℝ := lam ∘ φ
  have hnormalized (n : ℕ) : 1 ≤ L n ∧ IsEigenfunction (U n) (L n) ∧
      IsMorse (U n) ∧ ZeroIsRegular (U n) ∧ (criticalSet (U n)).encard ≤ N ∧
      (∫ x, Real.log (energy (L n) (U n x) (gradient (U n) x))
        ∂riemannianVolume g) = 0 :=
    ⟨(hn n).2.1, (hn n).2.2.1, (hn n).2.2.2.1, (hn n).2.2.2.2.1,
      (hn n).2.2.2.2.2.2.1, (hn n).2.2.2.2.2.2.2.2⟩
  have hv12 : MemLp v 12 (riemannianVolume g) := by
    simpa using (hstrong 12 (by norm_num)).1
  have hv3 : Tendsto (fun n ↦ eLpNorm
      ((fun x ↦ Real.log (energy (L n) (U n x) (gradient (U n) x))) - v)
      3 (riemannianVolume g)) atTop (𝓝 0) := by
    simpa only [U, L, Function.comp_apply, ENNReal.ofReal_ofNat] using (hstrong 3 (by norm_num)).2
  obtain ⟨H, _hH, D, _hD, hcorr⟩ := exists_original_weightedAuxiliary_correction g N
  choose B hB _hBV herr using fun n ↦ hcorr (U n) (L n) (hnormalized n).2.1
    (hnormalized n).1 (hnormalized n).2.2.1 (hnormalized n).2.2.2.1
    (hnormalized n).2.2.2.2.1
  have hdecay (p : M) (χ : C^∞⟮model, M; ℝ⟯)
      (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
      Tendsto (fun n ↦ eLpNorm (tracefreeMassChart g p χ hs
        (tracefreeSmoothToCompletion g .mass
          (weightedAuxiliaryTracefree g (U n) (L n) (hnormalized n).2.1
            (lt_of_lt_of_le zero_lt_one (hnormalized n).1) (hnormalized n).2.2.2.1) -
          tracefreeH1Mass g (B n))) (3 / 2) volume) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n ↦ D p χ hs / Real.sqrt (L n)) atTop (𝓝 0) := by
      simpa only [L, div_eq_mul_inv, Function.comp_apply, Pi.inv_apply, mul_zero] using
        (Real.tendsto_sqrt_atTop.comp hlamφ).inv_tendsto_atTop.const_mul (D p χ hs)
    have hENN : Tendsto (fun n ↦ ENNReal.ofReal (D p χ hs / Real.sqrt (L n)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hENN
      (fun _ ↦ bot_le) (fun n ↦ herr n p χ hs)
  obtain ⟨σ, hσ, a, _ha, htensor⟩ := exists_projection_limit_of_correction g
    N U L hlamφ hnormalized v hvm hv12 hv3 B H hB hdecay
  refine ⟨φ ∘ σ, c ∘ σ, v, G, a, hφ.comp hσ,
    hlamφ.comp hσ.tendsto_atTop, (fun n ↦ hn (σ n)), hvm, hGm, ?_, hweak, ?_, htensor⟩
  · intro q hq
    exact ⟨(hstrong q hq).1, (hstrong q hq).2.comp hσ.tendsto_atTop⟩
  · intro p hp hp2
    obtain ⟨hGp, hscalar, hgradient⟩ := hdual p hp hp2
    exact ⟨hGp, fun a ha ↦ (hscalar a ha).comp hσ.tendsto_atTop,
      fun X hX hXp ↦ (hgradient X hX hXp).comp hσ.tendsto_atTop⟩

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
private theorem all_exponents_compact_projection_bound (g : SmoothMetric M) (p : M)
    (K : Set Plane) (hK : IsCompact K)
    (htarget : K ⊆ (extChartAt model p).target) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K, ∀ C ∈ chartProjectionFiber g p z, ‖C‖ ≤ R := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨c, d, hc, hcd, hmetric⟩ := exists_metricChart_uniformBounds g p K hK htarget
  refine ⟨Real.sqrt (d / c), Real.sqrt_nonneg _, ?_⟩
  intro z hz C hC
  let L := (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
    ((extChartAt model p).symm z)
  have hquad (a : Plane) : c * ‖a‖ ^ 2 ≤ ‖L a‖ ^ 2 ∧
      ‖L a‖ ^ 2 ≤ d * ‖a‖ ^ 2 := by
    have h := (hmetric z hz).2.2 a
    change c * ‖a‖ ^ 2 ≤ inner ℝ (L a) (L a) ∧
      inner ℝ (L a) (L a) ≤ d * ‖a‖ ^ 2 at h
    simpa only [real_inner_self_eq_norm_sq] using h
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro a
  have hidem : C (C a) = C a := congrArg (fun T : Plane →L[ℝ] Plane ↦ T a) hC.1
  have hself : inner ℝ (L (C a)) (L (C a)) = inner ℝ (L a) (L (C a)) := by
    have h := hC.2.2 a (C a)
    rwa [hidem] at h
  have hcontract : ‖L (C a)‖ ≤ ‖L a‖ := by
    have hbound := real_inner_le_norm (L a) (L (C a))
    rw [← hself, real_inner_self_eq_norm_sq] at hbound
    nlinarith [norm_nonneg (L (C a)), norm_nonneg (L a)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (div_nonneg (hc.le.trans hcd) hc.le)]
  have hsq : ‖L (C a)‖ ^ 2 ≤ ‖L a‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcontract 2
  have hh : c * ‖C a‖ ^ 2 ≤ d * ‖a‖ ^ 2 :=
    (hquad (C a)).1.trans (hsq.trans (hquad a).2)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).2
  simpa only [mul_comm] using hh

private theorem all_exponents_restrict_weak_tests {Ω : TopologicalSpace.Opens Plane}
    {f : Plane → ℝ} {D : Plane → Plane → ℝ}
    (hweak : ∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, f z * fderiv ℝ (ψ : Plane → ℝ) z a) = -(∫ z, D z a * ψ z)) :
    ∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), f z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), D z a * ψ z) := by
  intro a ψ
  let Ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩
  have hleft : (∫ z in (Ω : Set Plane), f z * fderiv ℝ (ψ : Plane → ℝ) z a) =
      ∫ z, f z * fderiv ℝ (ψ : Plane → ℝ) z a := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (ψ.tsupport_subset h))]
    simp
  have hright : (∫ z in (Ω : Set Plane), D z a * ψ z) = ∫ z, D z a * ψ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp only [ψ.zero_on_compl hz, Pi.zero_apply, mul_zero]
  rw [hleft, hright]
  exact hweak a Ψ

/-- Propositions 4.3–4.5 for the supplied eigenfunction sequence: one normalized
subsequence and one actual global projection, with every finite strong exponent,
every source weak derivative exponent, and both original Levi-Civita balances.
The scalar limit and its gradient retain all conclusions of Proposition 4.1. -/
public theorem exists_projection_limit_all_exponents
    (g : SmoothMetric M)
    (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ)
    (hlam : Tendsto lam atTop atTop)
    (hdata : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ j, IsEigenfunction (u j) (lam j) ∧ IsMorse (u j) ∧
        ZeroIsRegular (u j) ∧ (criticalSet (u j)).encard ≤ N) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ) (v : M → ℝ) (G : ∀ x : M, TangentSpace model x)
      (a : TracefreeCompletion g .mass)
      (T Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x),
      let U : ℕ → M → ℝ := fun j x ↦ c j * u (φ j) x
      let V : ℕ → M → ℝ := fun j x ↦
        Real.log (energy (lam (φ j)) (U j x) (gradient (U j) x))
      StrictMono φ ∧ Tendsto (lam ∘ φ) atTop atTop ∧
      (∀ j, 0 < c j ∧ 1 ≤ lam (φ j) ∧ IsEigenfunction (U j) (lam (φ j)) ∧
        IsMorse (U j) ∧ ZeroIsRegular (U j) ∧
        criticalSet (U j) = criticalSet (u (φ j)) ∧
        (criticalSet (U j)).encard ≤ N ∧
        Integrable (V j) (riemannianVolume g) ∧ (∫ x, V j x ∂riemannianVolume g) = 0) ∧
      Measurable v ∧
      @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (G x : TangentBundle model M)) ∧
      (∀ q : ℝ, 1 ≤ q → MemLp v (ENNReal.ofReal q) (riemannianVolume g) ∧
        Tendsto (fun j ↦ eLpNorm (V j - v) (ENNReal.ofReal q)
          (riemannianVolume g)) atTop (𝓝 0)) ∧
      (∀ X : ∀ x : M, TangentSpace model x,
        ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
        Integrable (fun x ↦ v x * LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap)
          (riemannianVolume g) ∧
        Integrable (fun x ↦ inner ℝ (G x) (X x)) (riemannianVolume g) ∧
        (∫ x, v x * LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
          ∂riemannianVolume g) = -(∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g)) ∧
      (∀ p : ℝ, 1 < p → p < 2 →
        MemLp (fun x ↦ ‖G x‖) (ENNReal.ofReal p) (riemannianVolume g) ∧
        (∀ a : M → ℝ, MemLp a (ENNReal.ofReal (p / (p - 1))) (riemannianVolume g) →
          Tendsto (fun j ↦ ∫ x, V j x * a x ∂riemannianVolume g) atTop
            (𝓝 (∫ x, v x * a x ∂riemannianVolume g))) ∧
        (∀ X : ∀ x : M, TangentSpace model x,
          @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
            (fun x ↦ (X x : TangentBundle model M)) →
          MemLp (fun x ↦ ‖X x‖) (ENNReal.ofReal (p / (p - 1))) (riemannianVolume g) →
          Tendsto (fun j ↦ ∫ x, inner ℝ (gradient (V j) x) (X x)
            ∂riemannianVolume g) atTop
            (𝓝 (∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g)))) ∧
      TracefreeCorrectionLpReview.MassRepresentative g a T ∧
      (∀ x, Q x = (1 + v x ^ 2) • T x +
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace model x)) ∧
      SectionChartMeasurable (F := Plane →L[ℝ] Plane) Q ∧
      (∀ᵐ x ∂riemannianVolume g,
        (Q x).adjoint = Q x ∧ (Q x).comp (Q x) = Q x ∧
        LinearMap.trace ℝ (TangentSpace model x) (Q x).toLinearMap = 1) ∧
      (∀ q : ℝ, 1 ≤ q →
        MemLp (tracefreeFieldMassNorm g Q) (ENNReal.ofReal q) (riemannianVolume g) ∧
        Tendsto (fun n ↦ eLpNorm
          (tracefreeFieldMassNorm g (fun x ↦ gradientProjection (U n) x - Q x))
          (ENNReal.ofReal q) (riemannianVolume g)) atTop (𝓝 0)) ∧
      ∀ (p : M) (χ : C^∞⟮model, M; ℝ⟯),
        tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source →
        ∀ (Ω : TopologicalSpace.Opens Plane),
          IsCompact (closure (Ω : Set Plane)) →
          closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
          (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
          let W := chartScalarLocalization p (fun x ↦ χ x * v x)
          let C := endomorphismCoordinate p Q
          ∃ (D : Plane → Plane) (H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane),
            (∀ r : ℝ, 1 < r → r < 2 →
              MemLp D (ENNReal.ofReal r) volume ∧
              MemLp C (ENNReal.ofReal r) (volume.restrict (Ω : Set Plane)) ∧
              MemLp H (ENNReal.ofReal r) (volume.restrict (Ω : Set Plane))) ∧
            (∀ (b : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
              (∫ z, W z * fderiv ℝ (ψ : Plane → ℝ) z b) =
                -(∫ z, inner ℝ (D z) b * ψ z)) ∧
            (∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (b : Plane)
              (ψ : TestFunction Ω ℝ ⊤),
              (∫ z in (Ω : Set Plane), ell (C z) * fderiv ℝ (ψ : Plane → ℝ) z b) =
                -(∫ z in (Ω : Set Plane), ell (H z b) * ψ z)) ∧
            (∀ᵐ z ∂volume.restrict (Ω : Set Plane),
              canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (D z)) =
                (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
                  ((extChartAt model p).symm z) (G ((extChartAt model p).symm z))) ∧
            (∀ᵐ z ∂volume.restrict (Ω : Set Plane),
              C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (D z))) =
                canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (D z))) ∧
            (∀ᵐ z ∂volume.restrict (Ω : Set Plane),
              canonicalEndomorphismDivergence g p z (C z) (H z) =
                -(C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (D z))))) := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  obtain ⟨φ, c, v, G, a, hφ, hlamφ, hn, hvm, hGm, hstrong, hweak, hdual, htensor⟩ :=
    exists_common_scalar_tensor_limits g N u lam hlam hdata
  let U : ℕ → M → ℝ := fun n x ↦ c n * u (φ n) x
  let L : ℕ → ℝ := lam ∘ φ
  have hnormalized (n : ℕ) : 1 ≤ L n ∧ IsEigenfunction (U n) (L n) ∧
      IsMorse (U n) ∧ ZeroIsRegular (U n) ∧ (criticalSet (U n)).encard ≤ N ∧
      (∫ x, Real.log (energy (L n) (U n x) (gradient (U n) x))
        ∂riemannianVolume g) = 0 :=
    ⟨(hn n).2.1, (hn n).2.2.1, (hn n).2.2.2.1, (hn n).2.2.2.2.1,
      (hn n).2.2.2.2.2.2.1, (hn n).2.2.2.2.2.2.2.2⟩
  obtain ⟨T, Q, hT, hQform, hQm, hQproj, hQlim, hQchart⟩ :=
    exists_global_projection_limit_of_chart_limits g U v a hvm (fun n ↦ ⟨(hnormalized n).2.1.1,
      finite_of_encard_le_coe (hnormalized n).2.2.2.2.1⟩)
      (fun p χ hs Ω hc ht hplateau ↦ by
        obtain ⟨K, hK, hKA, hC, hAlim, hClim, hfiber⟩ := htensor p χ hs Ω hc ht hplateau
        exact ⟨hClim, hfiber⟩)
  refine ⟨φ, c, v, G, a, T, Q, hφ, hlamφ, hn, hvm, hGm, hstrong,
    hweak, hdual, hT, hQform, hQm, hQproj, hQlim, ?_⟩
  intro p χ hs Ω hc ht hplateau
  let V := chartScalarLocalization p (fun x ↦ χ x * v x)
  let A : Plane → Plane →L[ℝ] Plane := tracefreeMassChart g p χ hs a
  let Ihalf : Plane →L[ℝ] Plane := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane
  let C : Plane → Plane →L[ℝ] Plane := fun z ↦ (1 + V z ^ 2) • A z + Ihalf
  let μ := volume.restrict (Ω : Set Plane)
  have hfinite : volume (Ω : Set Plane) < ⊤ :=
    (measure_mono subset_closure).trans_lt hc.measure_lt_top
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  obtain ⟨D, hDp, hDweak, hDmetric⟩ :=
    exists_surface_scalar_weak_gradient_localization_lp g v G hvm hGm
    (fun q hq ↦ (hstrong q hq).1) (fun r hr hr2 ↦ (hdual r hr hr2).1)
    hweak p χ hs
  have hD32 : MemLp D (3 / 2) volume := by
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat] using hDp (3 / 2) (by norm_num) (by norm_num)
  have hv12 : MemLp v 12 (riemannianVolume g) := by
    simpa using (hstrong 12 (by norm_num)).1
  have hv3 : Tendsto (fun n ↦ eLpNorm
      ((fun x ↦ Real.log (energy (L n) (U n x) (gradient (U n) x))) - v)
      3 (riemannianVolume g)) atTop (𝓝 0) := by
    simpa only [U, L, Function.comp_apply, ENNReal.ofReal_ofNat] using
      (hstrong 3 (by norm_num)).2
  obtain ⟨K, hK, hKA, hC, hAlim, hClim, hfiber⟩ := htensor p χ hs Ω hc ht hplateau
  obtain ⟨H, hH, hHC, hHformula, hdiv⟩ :=
    exists_projection_limit_weak_derivative_and_divergence g N U L hlamφ hnormalized
      v hvm hv12 hv3 p χ χ.contMDiff hs Ω hc ht hplateau D hD32 hDweak A C K
      ((Lp.memLp (tracefreeMassChart g p χ hs a)).restrict _) (hK.restrict _)
      hC.aestronglyMeasurable (fun ell ↦ all_exponents_restrict_weak_tests (hKA ell))
      hAlim hClim (Eventually.of_forall (fun _ ↦ rfl)) hfiber
  have halign := projection_limit_gradient_alignment g N U L hlamφ hnormalized
    v hvm (hv12.mono_exponent (by norm_num)) hv3 p χ χ.contMDiff hs Ω hc ht hplateau
    D hD32 hDweak C H hC.aestronglyMeasurable hH hHC hClim hfiber hdiv
  have hcoh : endomorphismCoordinate p Q =ᵐ[μ] C :=
    hQchart p χ hs Ω hc ht hplateau
  have hVp (q : ℝ) (hq : 1 ≤ q) : MemLp V (ENNReal.ofReal q) μ := by
    obtain ⟨F, _, hlocalV, _⟩ := exists_surface_cutoff_localization_lp_bounds
      g p χ χ.contMDiff hs (ENNReal.ofReal q)
      (by simpa using ENNReal.ofReal_le_ofReal hq) ENNReal.ofReal_ne_top
    have hVwhole : MemLp V (ENNReal.ofReal q) volume :=
      lt_of_le_of_lt (hlocalV v hvm).2
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hstrong q hq).1.eLpNorm_lt_top)
    exact hVwhole.restrict _
  obtain ⟨R, hR, hbound⟩ := all_exponents_compact_projection_bound g p
    (closure (Ω : Set Plane)) hc ht
  let B : Plane → Plane →L[ℝ] Plane := fun z ↦ C z - Ihalf
  have hBb : ∀ᵐ z ∂μ, ‖B z‖ ≤ R + ‖Ihalf‖ := by
    filter_upwards [hfiber, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
    exact (norm_sub_le _ _).trans
      (add_le_add (hbound z (subset_closure hzΩ) (C z) hz) le_rfl)
  have hBform : ∀ᵐ z ∂μ, B z = (1 + V z ^ 2) • A z := by
    filter_upwards [] with z
    exact add_sub_cancel_right _ _
  obtain ⟨hLp, _⟩ := bounded_tensor_projection_product_weak_derivative_all_exponents
    hVp (fun r hr hr2 ↦ (hDp r hr hr2).restrict _)
    (Lp.memLp (tracefreeMassChart g p χ hs a)).aestronglyMeasurable.restrict
    (hK.restrict _) (all_exponents_restrict_weak_tests hDweak)
    (fun ell ↦ all_exponents_restrict_weak_tests (hKA ell))
    (add_nonneg hR (norm_nonneg _)) hBb hBform
  refine ⟨D, H, ?_, hDweak, ?_, hDmetric Ω hc ht hplateau, ?_, ?_⟩
  · intro r hr hr2
    refine ⟨hDp r hr hr2, ?_, ?_⟩
    · have hlocalC : MemLp C (ENNReal.ofReal r) μ := by
        have := ((hLp r hr hr2).1).add (memLp_const Ihalf)
        convert this using 1
        funext z
        exact (sub_add_cancel (C z) Ihalf).symm
      exact hlocalC.ae_eq hcoh.symm
    · apply ((hLp r hr hr2).2).ae_eq
      filter_upwards [hHformula] with z hz
      apply ContinuousLinearMap.ext
      intro b
      simpa only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
        smul_eq_mul] using (hz b).symm
  · intro ell b ψ
    calc
      _ = ∫ z in (Ω : Set Plane), ell (C z) * fderiv ℝ (ψ : Plane → ℝ) z b := by
        apply integral_congr_ae
        filter_upwards [hcoh] with z hz
        rw [hz]
      _ = _ := hHC ell b ψ
  · filter_upwards [halign, hcoh] with z hz hzc
    rwa [hzc]
  · filter_upwards [hdiv, hcoh] with z hz hzc
    rwa [hzc]

end CriticalPoint
