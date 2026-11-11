module

public import CriticalPoint.Geometry.CriticalGradientComponent
public import CriticalPoint.Geometry.ChartScalarCurve
public import CriticalPoint.Analysis.NormalizedLoopAngularBound
public import CriticalPoint.Analysis.RegularLinearizationCircleZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Small gradient circles with bounded angular integral

For a smooth eigenfunction with finite critical set, a critical point with
nonzero eigenvalue times value has a regular scalar gradient component in a
smooth local orthonormal frame. Aligning that component's differential by an
actual planar isometry gives at most two zeros on sufficiently small circles.
The circle avoids all critical points, so the normalized gradient is a closed
nonvanishing C1 loop. Its actual angular integral has absolute value at most
2π, by the proved two-zero rotation estimate.

All chart, metric, derivative and gradient data are the original ones. No
Morse hypothesis, regular-zero hypothesis, or supplied rotation equation occurs.
-/

open Bundle Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

omit [IsManifold model ∞ M] in
private lemma loop_small_ball (S : Set M) (hS : S.Finite) (p : M) :
    ∃ δ > 0, closedBall (extChartAt model p p) δ ⊆ (extChartAt model p).target ∧
      ∀ q ∈ S, q ≠ p → q ∉ (extChartAt model p).symm ''
        closedBall (extChartAt model p p) δ := by
  classical
  let e := extChartAt model p
  let bad : Set Plane := e '' ((S \ {p}) ∩ e.source)
  have hbad : bad.Finite := (hS.subset (by
    intro q hq
    exact hq.1.1)).image e
  have hc : e p ∉ bad := by
    rintro ⟨q, hq, heq⟩
    have hqp : q = p := e.injOn hq.2 (mem_extChartAt_source p) heq
    exact hq.1.2 (by simpa only [mem_singleton_iff] using hqp)
  have hN : e.target ∩ badᶜ ∈ 𝓝 (e p) :=
    ((isOpen_extChartAt_target (I := model) p).inter hbad.isClosed.isOpen_compl).mem_nhds
      ⟨mem_extChartAt_target p, hc⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hN
  refine ⟨δ, hδ, fun z hz ↦ (hball hz).1, ?_⟩
  intro q hq hqp
  rintro ⟨z, hz, hzq⟩
  have hzt := (hball hz).1
  have hqs : q ∈ e.source := hzq ▸ e.map_target hzt
  have hqz : e q = z := by rw [← hzq, e.right_inv hzt]
  exact (hball hz).2 ⟨q, ⟨⟨hq, by simpa only [mem_singleton_iff] using hqp⟩, hqs⟩, hqz⟩

omit [IsManifold model ∞ M] in
/-- Every sufficiently small centered chart circle avoids a finite marked
set, except for the center itself, which is not on a positive-radius circle. -/
public theorem eventually_chart_circle_avoids_finite_set
    (S : Set M) (hS : S.Finite) (p : M) (J : Plane ≃ₗᵢ[ℝ] ℂ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ θ : ℝ,
      let z := J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p
      z ∈ (extChartAt model p).target ∧ (extChartAt model p).symm z ∉ S := by
  obtain ⟨δ, hδ, htarget, havoid⟩ := loop_small_ball S hS p
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr θ
  let z := J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p
  have hnorm : ‖z - extChartAt model p p‖ = r := by
    simp only [z, add_sub_cancel_right, LinearIsometryEquiv.norm_map, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr.1]
    simp
  have hz : z ∈ closedBall (extChartAt model p p) δ := by
    simpa only [mem_closedBall, dist_eq_norm, hnorm] using hr.2.le
  have hzt := htarget hz
  refine ⟨hzt, ?_⟩
  intro hmem
  apply havoid ((extChartAt model p).symm z) hmem _ ⟨z, hz, rfl⟩
  intro heq
  have he := congrArg (extChartAt model p) heq
  rw [(extChartAt model p).right_inv hzt] at he
  rw [he, sub_self, norm_zero] at hnorm
  exact hr.1.ne hnorm

variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- The actual localized component of the gradient along a centered chart circle. -/
@[expose] public def gradientCircleComponent (u : M → ℝ) (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (J : Plane ≃ₗᵢ[ℝ] ℂ) (r : ℝ) (i : Fin 2) (θ : ℝ) : ℝ :=
  chartScalarLocalization p (fun x ↦ inner ℝ (b x i) (gradient u x))
    (J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p)

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
/-- On the true chart target, the localized component is the actual metric
gradient component at the inverse-chart point. -/
public theorem gradientCircleComponent_eq (u : M → ℝ) (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (J : Plane ≃ₗᵢ[ℝ] ℂ) (r θ : ℝ) (i : Fin 2)
    (hz : J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p ∈
      (extChartAt model p).target) :
    gradientCircleComponent u p b J r i θ =
      inner ℝ (b ((extChartAt model p).symm
        (J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p)) i)
      (gradient u ((extChartAt model p).symm
        (J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p))) := by
  unfold gradientCircleComponent chartScalarLocalization
  exact Subtype.val_injective.extend_apply _ _ ⟨_, hz⟩

/-- Smoothness of each actual gradient component along a chart circle. -/
public theorem gradientCircleComponent_smooth (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (hb : ∀ i, ContMDiffOn model model.tangent ∞
      (fun x ↦ (b x i : TangentBundle model M)) (extChartAt model p).source)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) (r θ : ℝ) (i : Fin 2)
    (hz : J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p ∈
      (extChartAt model p).target) :
    ContDiffAt ℝ ∞ (gradientCircleComponent u p b J r i) θ := by
  let z := J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p
  have hsource : (extChartAt model p).symm z ∈ (extChartAt model p).source :=
    (extChartAt model p).map_target hz
  have hbAt := (hb i).contMDiffAt
    ((isOpen_extChartAt_source (I := model) p).mem_nhds hsource)
  have hlocal := contDiffAt_chartScalarLocalization_of_contMDiffAt p
    (fun x ↦ inner ℝ (b x i) (gradient u x)) z hz
    (hbAt.inner_bundle (gradient_contMDiff u hu ((extChartAt model p).symm z)))
  apply hlocal.comp θ
  have hcurve : ContDiff ℝ ∞
      (fun t : ℝ ↦ J.symm (r • Complex.exp (t * Complex.I)) + extChartAt model p p) := by
    exact (J.symm.toContinuousLinearEquiv.contDiff.comp
      ((((Complex.ofRealCLM.contDiff (n := ∞)).mul contDiff_const).cexp).const_smul r)).add contDiff_const
  exact hcurve.contDiffAt

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
/-- The actual gradient components agree at the endpoints of one circle. -/
public theorem gradientCircleComponent_periodic (u : M → ℝ) (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (J : Plane ≃ₗᵢ[ℝ] ℂ) (r : ℝ) (i : Fin 2) :
    gradientCircleComponent u p b J r i (2 * Real.pi) =
      gradientCircleComponent u p b J r i 0 := by
  simp [gradientCircleComponent]

/-- At a nonzero critical value, finite critical count yields small-circle
gradient loops whose actual angular integral has absolute value at most 2π. -/
public theorem exists_gradient_circle_angular_bound
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam)
    (hfinite : (criticalSet u).Finite) (p : M) (hp : p ∈ criticalSet u)
    (hvalue : lam * u p ≠ 0) :
    ∃ b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x),
      (∀ i, ContMDiffOn model model.tangent ∞
        (fun x ↦ (b x i : TangentBundle model M)) (extChartAt model p).source) ∧
      ∃ J : Plane ≃ₗᵢ[ℝ] ℂ, ∀ᶠ r : ℝ in 𝓝[>] 0,
        (∀ θ : ℝ,
          let z := J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p
          z ∈ (extChartAt model p).target ∧ (extChartAt model p).symm z ∉ criticalSet u) ∧
        (∀ i θ, ContDiffAt ℝ ∞ (gradientCircleComponent u p b J r i) θ) ∧
        (∀ θ, 0 < gradientCircleComponent u p b J r 0 θ ^ 2 +
          gradientCircleComponent u p b J r 1 θ ^ 2) ∧
        |∫ θ in (0 : ℝ)..2 * Real.pi,
          (gradientCircleComponent u p b J r 0 θ *
            deriv (gradientCircleComponent u p b J r 1) θ -
          gradientCircleComponent u p b J r 1 θ *
            deriv (gradientCircleComponent u p b J r 0) θ) /
          (gradientCircleComponent u p b J r 0 θ ^ 2 +
            gradientCircleComponent u p b J r 1 θ ^ 2)| ≤ 2 * Real.pi := by
  obtain ⟨b, hb, i, J, a, ha, hf, hf0, hdf⟩ :=
    exists_regular_gradient_component_complex_chart u lam hu p hp hvalue
  let F : ℂ → ℝ := fun z ↦ chartScalarLocalization p
    (fun x ↦ inner ℝ (b x i) (gradient u x)) (J.symm z + extChartAt model p p)
  have hzero := eventually_circle_param_zeros_subset_pair ha.ne'
    (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) hdf hf0
  refine ⟨b, hb, J, ?_⟩
  filter_upwards [eventually_chart_circle_avoids_finite_set
    (criticalSet u) hfinite p J, hzero] with r hr hz
  have hsmooth (j : Fin 2) (θ : ℝ) :=
    gradientCircleComponent_smooth u hu.1 p b hb J r θ j (hr θ).1
  have hpos (θ : ℝ) : 0 < gradientCircleComponent u p b J r 0 θ ^ 2 +
      gradientCircleComponent u p b J r 1 θ ^ 2 := by
    let x := (extChartAt model p).symm
      (J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p)
    have hgrad : gradient u x ≠ 0 := by
      intro h
      exact (hr θ).2 ((gradient_eq_zero_iff u x).mp h)
    rw [gradientCircleComponent_eq u p b J r θ 0 (hr θ).1,
      gradientCircleComponent_eq u p b J r θ 1 (hr θ).1]
    have he := (b x).sum_inner_mul_inner (gradient u x) (gradient u x)
    simp only [Fin.sum_univ_two, real_inner_comm (gradient u x), ← pow_two,
      real_inner_self_eq_norm_sq] at he
    change 0 < inner ℝ (b x 0) (gradient u x) ^ 2 +
      inner ℝ (b x 1) (gradient u x) ^ 2
    rw [← real_inner_comm (b x 0) (gradient u x), ← real_inner_comm (b x 1) (gradient u x), he]
    exact sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  refine ⟨hr, hsmooth, hpos, ?_⟩
  have hi0 : gradientCircleComponent u p b J r i 0 ≠ 0 := by
    simpa [gradientCircleComponent] using hz.1
  have hiz : ∃ s t : ℝ, ∀ θ ∈ Icc 0 (2 * Real.pi),
      gradientCircleComponent u p b J r i θ = 0 → θ = s ∨ θ = t := by
    simpa only [gradientCircleComponent, Complex.real_smul] using hz.2
  fin_cases i
  · exact normalized_loop_angular_integral_abs_le_of_two_zeros
      (gradientCircleComponent u p b J r 0) (gradientCircleComponent u p b J r 1)
      (2 * Real.pi) (by positivity)
      (fun θ _ ↦ (hsmooth 0 θ).of_le (by simp))
      (fun θ _ ↦ (hsmooth 1 θ).of_le (by simp))
      (fun θ _ ↦ hpos θ)
      (gradientCircleComponent_periodic u p b J r 0)
      (gradientCircleComponent_periodic u p b J r 1) hi0 hiz
  · have h := normalized_loop_angular_integral_abs_le_of_two_zeros
      (gradientCircleComponent u p b J r 1) (gradientCircleComponent u p b J r 0)
      (2 * Real.pi) (by positivity)
      (fun θ _ ↦ (hsmooth 1 θ).of_le (by simp))
      (fun θ _ ↦ (hsmooth 0 θ).of_le (by simp))
      (fun θ _ ↦ by simpa only [add_comm] using hpos θ)
      (gradientCircleComponent_periodic u p b J r 1)
      (gradientCircleComponent_periodic u p b J r 0) hi0 hiz
    have he : (fun θ ↦
        (gradientCircleComponent u p b J r 1 θ * deriv (gradientCircleComponent u p b J r 0) θ -
          gradientCircleComponent u p b J r 0 θ * deriv (gradientCircleComponent u p b J r 1) θ) /
        (gradientCircleComponent u p b J r 1 θ ^ 2 + gradientCircleComponent u p b J r 0 θ ^ 2)) =
      fun θ ↦ -((gradientCircleComponent u p b J r 0 θ * deriv (gradientCircleComponent u p b J r 1) θ -
          gradientCircleComponent u p b J r 1 θ * deriv (gradientCircleComponent u p b J r 0) θ) /
        (gradientCircleComponent u p b J r 0 θ ^ 2 + gradientCircleComponent u p b J r 1 θ ^ 2)) := by
      funext θ
      rw [add_comm, ← neg_div]
      congr 1
      ring
    rw [he, intervalIntegral.integral_neg, abs_neg] at h
    exact h

end CriticalPoint
