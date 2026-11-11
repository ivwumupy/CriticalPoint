module

public import CriticalPoint.Analysis.CanonicalComplementaryProductLimit
public import CriticalPoint.Asymptotics.FiniteCriticalComplementaryChartData
public import CriticalPoint.Geometry.KillingFromCoordinateProjection
import CriticalPoint.Geometry.ChartEnergyPairing
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

/-!
# Transverse alignment for finite-critical eigenfunction sequences

For a positive-eigenvalue sequence with finite critical sets on a compact smooth
surface, assume logarithmic L3 integrability, a uniform L3/2 weighted-gradient
bound and a uniform L1 logarithmic-gradient bound. Given strong L3 scalar and
projection limits, their genuine
weak derivatives, and the first canonical divergence balance. Then the limiting
projection fixes the actual metric gradient of the localized scalar almost
everywhere on the relatively compact canonical patch.

`finite_critical_complementary_projection_chart_data` supplies the original weighted
complementary projections W_j and their Levi-Civita divergences D_j, including
both weak test systems and the weak-star limit (2/pi)(id-C). The local scalar
weak gradient and complement jet -H let
`canonical_complementary_product_limit` pass the identity
`div(V_j W_j) = V_j D_j - 2(id-C_j)D_j` to the limit. Its proof derives weak
convergence of D_j from the genuine tests and uniform bounds.

The remaining pointwise calculation uses the inverse of the actual pulled-back
metric: self-adjointness in `chartProjectionFiber` identifies the scalar product
contraction with (id-C) applied to the metric gradient. The first balance gives
`div(id-C) = C grad(V)`, so idempotence cancels the complementary divergence term
and proves alignment. Restriction to the patch uses compact test support, and
the weak derivative of the identity tensor is zero by integration by parts.
The original Riemannian volume, metric instance, operators and operator norms
are retained throughout. No Morse or regular-zero premise is used. Existence
of the given limits belongs to the sequence assembly, which also supplies the
first balance.

Source: Gu--Yau, `critical-points.pdf`, Proposition 4.5, p.15, equations
(4.5)--(4.6) and the final cancellation using Proposition 4.4, equation (4.3).
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Bundle Manifold Module Matrix Filter MeasureTheory Set
open scoped Manifold ContDiff Topology BigOperators ENNReal

noncomputable section
namespace CriticalPoint

local instance finiteCriticalProjectionAlignmentEndNorm : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance finiteCriticalProjectionAlignmentEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance finiteCriticalProjectionAlignmentJetNorm : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance finiteCriticalProjectionAlignmentJetSpace : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem metricGradient_component (g : SmoothMetric M) (p : M) (z : Plane)
    (D : Plane →L[ℝ] ℝ) (i : Fin 2) :
    canonicalMetricGradient g p z D i =
      ∑ j : Fin 2, coordinateMetricInverse g p z i j * D (EuclideanSpace.single j 1) := by
  fin_cases i <;> simp [canonicalMetricGradient, PiLp.smul_apply]

private theorem metricGradient_pairing (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) (D : Plane →L[ℝ] ℝ) (a : Plane) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let L := (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
      ((extChartAt model p).symm z)
    inner ℝ (L (canonicalMetricGradient g p z D)) (L a) = D a := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  let L := τ.symmL ℝ x
  let Z := canonicalMetricGradient g p z D
  have hx : x ∈ τ.baseSet := by
    simpa only [x, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  have hforward (b : Plane) : τ.linearMapAt ℝ x (L b) = b :=
    τ.continuousLinearMapAt_symmL hx b
  have hmetric := chartEnergy_metric_mulVec g p hz (L Z)
  dsimp only at hmetric
  change Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z) *ᵥ
    (fun k ↦ (τ.linearMapAt ℝ x (L Z)) k) =
      (fun l ↦ inner ℝ (L Z) (coordinateFrame p l x)) at hmetric
  rw [hforward] at hmetric
  have hcoord : (fun k ↦ Z k) = coordinateMetricInverse g p z *ᵥ
      (fun j ↦ D (EuclideanSpace.single j 1)) := by
    funext k
    exact metricGradient_component g p z D k
  rw [hcoord, Matrix.mulVec_mulVec, metric_mul_coordinateMetricInverse g p hz,
    Matrix.one_mulVec] at hmetric
  have hb (j : Fin 2) : inner ℝ (L Z) (L (EuclideanSpace.single j 1)) =
      D (EuclideanSpace.single j 1) := (congrFun hmetric j).symm
  change inner ℝ (L Z) (L a) = D a
  have ha : a = ∑ j : Fin 2, a j • EuclideanSpace.single j 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr a).symm
  rw [ha]
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, hb, smul_eq_mul]

private theorem metricGradient_comp_projection (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) (C : Plane →L[ℝ] Plane)
    (hC : C ∈ chartProjectionFiber g p z) (D : Plane →L[ℝ] ℝ) :
    canonicalMetricGradient g p z (D.comp C) = C (canonicalMetricGradient g p z D) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  let L := τ.symmL ℝ x
  let Z := canonicalMetricGradient g p z D
  have hx : x ∈ τ.baseSet := by
    simpa only [x, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  have hself : ∀ a b, inner ℝ (L (C a)) (L b) = inner ℝ (L a) (L (C b)) := hC.2.2
  have hpair : ∀ b, inner ℝ (L (canonicalMetricGradient g p z (D.comp C))) (L b) =
      inner ℝ (L (C Z)) (L b) := by
    intro b
    rw [hself]
    exact (metricGradient_pairing g p hz (D.comp C) b).trans
      (metricGradient_pairing g p hz D (C b)).symm
  have hEq : L (canonicalMetricGradient g p z (D.comp C)) = L (C Z) := by
    apply ext_inner_right ℝ
    intro b
    have h := hpair (τ.continuousLinearMapAt ℝ x b)
    rwa [τ.symmL_continuousLinearMapAt hx] at h
  have h := congrArg (τ.continuousLinearMapAt ℝ x) hEq
  simpa only [L, τ.continuousLinearMapAt_symmL hx] using h

private theorem covector_apply_sum (D : Plane →L[ℝ] ℝ) (b : Plane) :
    D b = ∑ i : Fin 2, D (EuclideanSpace.single i 1) * b i := by
  have h := congrArg D ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr b)
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, smul_eq_mul, mul_comm] using h.symm

private theorem divergence_product (g : SmoothMetric M) (p : M) (z : Plane)
    (v : ℝ) (C : Plane →L[ℝ] Plane) (H : Plane →L[ℝ] Plane →L[ℝ] Plane)
    (D : Plane →L[ℝ] ℝ) :
    canonicalEndomorphismDivergence g p z (v • C) (D.smulRight C + v • H) =
      v • canonicalEndomorphismDivergence g p z C H +
        canonicalMetricGradient g p z (D.comp C) := by
  have hD0 := covector_apply_sum D (C (EuclideanSpace.single 0 1))
  have hD1 := covector_apply_sum D (C (EuclideanSpace.single 1 1))
  simp only [Fin.sum_univ_two] at hD0 hD1
  ext k
  fin_cases k <;>
    simp [canonicalEndomorphismDivergence, canonicalMetricGradient,
      ContinuousLinearMap.smulRight_apply, map_smul, PiLp.smul_apply,
      hD0, hD1] <;> ring

private theorem divergence_complement (g : SmoothMetric M) (p : M) (z : Plane)
    (C : Plane →L[ℝ] Plane) (H : Plane →L[ℝ] Plane →L[ℝ] Plane) :
    canonicalEndomorphismDivergence g p z (ContinuousLinearMap.id ℝ Plane - C) (-H) =
      -canonicalEndomorphismDivergence g p z C H := by
  ext k
  fin_cases k <;>
    simp [canonicalEndomorphismDivergence, map_sub, PiLp.smul_apply] <;> ring

private theorem metricGradient_comp_complement (g : SmoothMetric M) (p : M) (z : Plane)
    (D : Plane →L[ℝ] ℝ) (C : Plane →L[ℝ] Plane) :
    canonicalMetricGradient g p z (D.comp (ContinuousLinearMap.id ℝ Plane - C)) =
      canonicalMetricGradient g p z D - canonicalMetricGradient g p z (D.comp C) := by
  ext k
  fin_cases k <;> simp [canonicalMetricGradient, PiLp.smul_apply] <;> ring

/-- The first balance and complementary product balance force alignment. -/
private theorem alignment_of_complement_product_balance
    (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) (v : ℝ) (G : Plane)
    (C : Plane →L[ℝ] Plane) (H : Plane →L[ℝ] Plane →L[ℝ] Plane)
    (hC : C ∈ chartProjectionFiber g p z) :
    let P := ContinuousLinearMap.id ℝ Plane - C
    let D := canonicalEndomorphismDivergence g p z P (-H)
    let Z := canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane G)
    let J := (InnerProductSpace.toDual ℝ Plane G).smulRight P + v • (-H)
    canonicalEndomorphismDivergence g p z C H = -(C Z) →
    canonicalEndomorphismDivergence g p z (v • P) J = v • D - (2 : ℝ) • P D →
    C Z = Z := by
  dsimp only
  intro hfirst hproduct
  have hdiv := divergence_complement g p z C H
  rw [hfirst, neg_neg (C (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane G)))] at hdiv
  rw [divergence_product, metricGradient_comp_complement,
    metricGradient_comp_projection g p hz C hC, hdiv] at hproduct
  have hfix (a : Plane) : C (C a) = C a :=
    congrArg (fun A : Plane →L[ℝ] Plane ↦ A a) hC.1
  simp only [_root_.sub_apply, ContinuousLinearMap.id_apply,
    hfix, sub_self, smul_zero, sub_zero] at hproduct
  exact (sub_eq_zero.mp (add_eq_left.mp hproduct)).symm

private theorem restrict_scalar_weak_gradient
    {Ω : TopologicalSpace.Opens Plane} {V : Plane → ℝ} {G : Plane → Plane}
    (hweak : ∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, V z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, inner ℝ (G z) a * ψ z)) :
    ∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), V z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), inner ℝ (G z) a * ψ z) := by
  intro a ψ
  let Ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩
  have hleft : (∫ z in (Ω : Set Plane), V z * fderiv ℝ (ψ : Plane → ℝ) z a) =
      ∫ z, V z * fderiv ℝ (ψ : Plane → ℝ) z a := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (ψ.tsupport_subset h))]
    simp
  have hright : (∫ z in (Ω : Set Plane), inner ℝ (G z) a * ψ z) =
      ∫ z, inner ℝ (G z) a * ψ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp only [ψ.zero_on_compl hz, Pi.zero_apply, mul_zero]
  rw [hleft, hright]
  exact hweak a Ψ

private theorem test_derivative_integrable {Ω : TopologicalSpace.Opens Plane}
    (a : Plane) (ψ : TestFunction Ω ℝ ⊤) :
    Integrable (fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z a) volume := by
  have hc : Continuous (fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z a) :=
    (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z a) :=
    ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_fderiv_apply_subset ℝ _)
  exact hc.integrable_of_hasCompactSupport hs

private theorem test_derivative_memLp_top {Ω : TopologicalSpace.Opens Plane}
    (a : Plane) (ψ : TestFunction Ω ℝ ⊤) :
    MemLp (fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z a) ⊤
      (volume.restrict (Ω : Set Plane)) := by
  let dψ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ a ψ
  have heq : (dψ : Plane → ℝ) = fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z a := by
    funext z
    simp only [dψ, TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)]
  rw [← heq]
  exact dψ.memLp_top

private theorem test_derivative_integral_zero {Ω : TopologicalSpace.Opens Plane}
    (a : Plane) (ψ : TestFunction Ω ℝ ⊤) :
    (∫ z in (Ω : Set Plane), fderiv ℝ (ψ : Plane → ℝ) z a) = 0 := by
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : Plane ↦ (1 : ℝ)) (g := (ψ : Plane → ℝ)) (v := a)
    (by simp)
    (by simpa using test_derivative_integrable a ψ)
    (by simpa using ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)
    (fun _ _ ↦ differentiableAt_const _)
    (fun z _ ↦ ψ.contDiff.differentiable (by simp) z)
  have hset : (∫ z in (Ω : Set Plane), fderiv ℝ (ψ : Plane → ℝ) z a) =
      ∫ z, fderiv ℝ (ψ : Plane → ℝ) z a := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (ψ.tsupport_subset h))]
    rfl
  rw [hset]
  simpa using hi

private theorem weak_derivative_complement
    {Ω : TopologicalSpace.Opens Plane}
    {C : Plane → Plane →L[ℝ] Plane} {H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane}
    (hC : IntegrableOn C (Ω : Set Plane) volume)
    (hweak : ∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (C z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (H z a) * ψ z)) :
    ∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (ContinuousLinearMap.id ℝ Plane - C z) *
        fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell ((-H z) a) * ψ z) := by
  intro ell a ψ
  have hci : IntegrableOn (fun z ↦ ell (C z) * fderiv ℝ (ψ : Plane → ℝ) z a)
      (Ω : Set Plane) volume :=
    (ell.integrable_comp hC).mul_of_top_left (test_derivative_memLp_top a ψ)
  simp_rw [map_sub, sub_mul, _root_.neg_apply, map_neg, neg_mul]
  rw [integral_sub ((test_derivative_integrable a ψ).restrict.const_mul _) hci,
    integral_const_mul, test_derivative_integral_zero, mul_zero, zero_sub, hweak,
    integral_neg, neg_neg]

/-- Given finite-critical scalar estimates, compatible scalar and projection
limits and the first divergence
balance, the limiting projection fixes the metric gradient almost everywhere.
This is the transverse alignment conclusion of Proposition 4.5. -/
theorem finite_critical_projection_limit_gradient_alignment
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
    (g : SmoothMetric M) :
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
    Tendsto lam atTop atTop →
    (∀ n, IsEigenfunction (u n) (lam n)) →
    (∀ n, 0 < lam n) →
    (∀ n, (criticalSet (u n)).Finite) →
    (∀ n, MemLp (fun x ↦ Real.log (energy (lam n) (u n x) (gradient (u n) x)))
      3 (riemannianVolume g)) →
    (∀ n, MemLp (weightedLogEnergyGradient (u n) (lam n)) (3 / 2) (riemannianVolume g)) →
  ∀ K : ℝ, 0 ≤ K →
    (∀ n, eLpNorm (weightedLogEnergyGradient (u n) (lam n)) (3 / 2) (riemannianVolume g) ≤
      ENNReal.ofReal K) →
    (∀ n, Integrable (fun x ↦ ‖gradient (fun y ↦ Real.log
      (energy (lam n) (u n y) (gradient (u n) y))) x‖) (riemannianVolume g)) →
  ∀ Cgrad : ℝ,
    (∀ n, (∫ x, ‖gradient (fun y ↦ Real.log
      (energy (lam n) (u n y) (gradient (u n) y))) x‖ ∂riemannianVolume g) ≤ Cgrad) →
  ∀ (v : M → ℝ), Measurable v → MemLp v 3 (riemannianVolume g) →
    Tendsto (fun n ↦ eLpNorm
      ((fun x ↦ Real.log (energy (lam n) (u n x) (gradient (u n) x))) - v)
      3 (riemannianVolume g)) atTop (𝓝 0) →
  ∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ χ →
    tsupport χ ⊆ (extChartAt model p).source →
  ∀ (Ω : TopologicalSpace.Opens Plane), IsCompact (closure (Ω : Set Plane)) →
    closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
    (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
  let V := chartScalarLocalization p (fun x ↦ χ x * v x)
  ∀ (G : Plane → Plane), MemLp G (3 / 2) volume →
    (∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, V z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, inner ℝ (G z) a * ψ z)) →
  ∀ (C : Plane → Plane →L[ℝ] Plane)
    (H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane),
    AEStronglyMeasurable C (volume.restrict (Ω : Set Plane)) →
    MemLp H (3 / 2) (volume.restrict (Ω : Set Plane)) →
    (∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (C z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (H z a) * ψ z)) →
    Tendsto (fun n ↦ eLpNorm
      (endomorphismCoordinate p (gradientProjection (u n)) - C)
      3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    (∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z) →
    (∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      canonicalEndomorphismDivergence g p z (C z) (H z) =
        -(C z (canonicalMetricGradient g p z ((InnerProductSpace.toDual ℝ Plane) (G z))))) →
    ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      C z (canonicalMetricGradient g p z ((InnerProductSpace.toDual ℝ Plane) (G z))) =
        canonicalMetricGradient g p z ((InnerProductSpace.toDual ℝ Plane) (G z)) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro u lam hlamTop hu hlam hfinite hvseq hAseq K hK hAbound hlog Cgrad hGbound
    v hv hvLp hvStrong p χ hχ hχs Ω hΩc hΩt hχone
  dsimp only
  intro G hG hweakV C H hC hH hweakC hCstrong hfiber hbalance
  let μ := (volume : Measure Plane).restrict (Ω : Set Plane)
  let V := chartScalarLocalization p (fun x ↦ χ x * v x)
  let Vseq := fun n ↦ chartScalarLocalization p (fun x ↦ χ x *
    Real.log (energy (lam n) (u n x) (gradient (u n) x)))
  let P := fun z ↦ ContinuousLinearMap.id ℝ Plane - C z
  let Pseq := fun n z ↦ ContinuousLinearMap.id ℝ Plane -
    endomorphismCoordinate p (gradientProjection (u n)) z
  let Wseq := fun n ↦ endomorphismCoordinate p (weightedComplementaryProjection (u n) (lam n))
  let Dseq := fun n z ↦
    (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
      ((extChartAt model p).symm z)
      (endomorphismDivergence (weightedComplementaryProjection (u n) (lam n))
        ((extChartAt model p).symm z))
  obtain ⟨B, hB, hVlp, hVseq, hVstrong, hPbound, hPseq, hPstrong,
    hWseq, hWbound, hDseq, hDbound, hWeakStar, hDweak, hProductWeak⟩ :=
    finite_critical_complementary_projection_chart_data g u lam hlamTop hu hlam hfinite
      hvseq hAseq K hK hAbound hlog Cgrad hGbound v hv hvLp hvStrong
      p χ hχ hχs Ω hΩc hΩt hχone C hC hCstrong hfiber
  have hvol : (volume : Measure Plane) (Ω : Set Plane) < ⊤ :=
    (measure_mono subset_closure).trans_lt hΩc.measure_lt_top
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hvol.ne
  have hPmeas : AEStronglyMeasurable P μ := aestronglyMeasurable_const.sub hC
  have hPint : Integrable P μ :=
    (memLp_top_of_bound hPmeas B hPbound).integrable (by simp)
  have hCint : Integrable C μ := by
    have hi : Integrable (fun z ↦ ContinuousLinearMap.id ℝ Plane - P z) μ :=
      (integrable_const _).sub hPint
    simpa only [P, sub_sub_cancel] using hi
  have hproduct := canonical_complementary_product_limit g p Ω hΩc hΩt V G P (fun z ↦ -H z)
    hVlp (hG.restrict _) hPmeas hH.neg
    (restrict_scalar_weak_gradient hweakV) (weak_derivative_complement hCint hweakC)
    Vseq Pseq Wseq Dseq B (2 / Real.pi) hB
    (div_ne_zero (by norm_num) Real.pi_ne_zero) hPbound
    hVseq hVstrong hPseq hPstrong hWseq hWbound hDseq hDbound hWeakStar hDweak hProductWeak
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hfiber, hbalance, hproduct]
    with z hz hCz hfirst hprod
  exact alignment_of_complement_product_balance g p (hΩt (subset_closure hz))
    (V z) (G z) (C z) (H z) hCz hfirst hprod

end CriticalPoint
