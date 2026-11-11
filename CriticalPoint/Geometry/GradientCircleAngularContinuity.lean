module

public import CriticalPoint.Geometry.GradientCircleLoop
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Continuity in the radius of the gradient angular integral

Whenever the actual chart circles stay in the chart and avoid the critical
set, the angular gradient integral is continuous in their radius. Joint
smoothness of the localized gradient components proves continuity of their
angular derivatives. Integration over the fixed compact angular interval
then preserves continuity. No continuity premise about the integral is used.
-/

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

private theorem angular_continuousAt_partial_deriv
    {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : ContDiffAt ℝ ∞ f x) :
    ContinuousAt (fun p : ℝ × ℝ ↦ deriv (fun t : ℝ ↦ f (p.1,t)) p.2) x := by
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p t ↦ f (p.1,t)
  have hF : ContDiffAt ℝ ∞ F.uncurry (x,x.2) := by
    exact h.comp (x,x.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd : ContDiffAt ℝ 0 (fun p : ℝ × ℝ ↦ fderiv ℝ (F p) p.2) x :=
    hF.fderiv contDiffAt_snd (by simp)
  change ContinuousAt (fun p : ℝ × ℝ ↦ (fderiv ℝ (F p) p.2) 1) x
  exact hd.continuousAt.clm_apply continuousAt_const

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem angular_gradientCircleComponent_joint_smooth
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (hb : ∀ i, ContMDiffOn model model.tangent ∞
      (fun x ↦ (b x i : TangentBundle model M)) (extChartAt model p).source)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) (r θ : ℝ) (i : Fin 2)
    (hz : J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p ∈
      (extChartAt model p).target) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ gradientCircleComponent u p b J q.1 i q.2) (r,θ) := by
  let z := J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p
  have hsource : (extChartAt model p).symm z ∈ (extChartAt model p).source :=
    (extChartAt model p).map_target hz
  have hbAt := (hb i).contMDiffAt
    ((isOpen_extChartAt_source (I := model) p).mem_nhds hsource)
  have hlocal := contDiffAt_chartScalarLocalization_of_contMDiffAt p
    (fun x ↦ inner ℝ (b x i) (gradient u x)) z hz
    (hbAt.inner_bundle (gradient_contMDiff u hu ((extChartAt model p).symm z)))
  have hcurve : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦
      J.symm (q.1 • Complex.exp (q.2 * Complex.I)) + extChartAt model p p) := by
    apply ContDiff.add _ contDiff_const
    apply J.symm.toContinuousLinearEquiv.contDiff.comp
    exact contDiff_fst.smul (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp)
  exact hlocal.comp (r,θ) hcurve.contDiffAt

/-- On an interval of radii whose chart circles avoid the critical set, the
actual angular gradient integral depends continuously on the radius. -/
public theorem continuousOn_gradientCircle_angular_integral
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (hb : ∀ i, ContMDiffOn model model.tangent ∞
      (fun x ↦ (b x i : TangentBundle model M)) (extChartAt model p).source)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) (δ : ℝ)
    (htarget : ∀ r ∈ Ioo 0 δ, ∀ θ : ℝ,
      let z := J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p
      z ∈ (extChartAt model p).target ∧ (extChartAt model p).symm z ∉ criticalSet u) :
    ContinuousOn (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi,
      (gradientCircleComponent u p b J r 0 θ *
        deriv (gradientCircleComponent u p b J r 1) θ -
      gradientCircleComponent u p b J r 1 θ *
        deriv (gradientCircleComponent u p b J r 0) θ) /
      (gradientCircleComponent u p b J r 0 θ ^ 2 +
        gradientCircleComponent u p b J r 1 θ ^ 2)) (Ioo 0 δ) := by
  let f : Fin 2 → ℝ × ℝ → ℝ := fun i q ↦ gradientCircleComponent u p b J q.1 i q.2
  let q : ℝ × ℝ → ℝ := fun z ↦
    (f 0 z * deriv (fun t ↦ f 1 (z.1,t)) z.2 -
      f 1 z * deriv (fun t ↦ f 0 (z.1,t)) z.2) / (f 0 z ^ 2 + f 1 z ^ 2)
  have hq (z : ℝ × ℝ) (hz : z.1 ∈ Ioo 0 δ) : ContinuousAt q z := by
    have hf (i : Fin 2) : ContDiffAt ℝ ∞ (f i) z :=
      angular_gradientCircleComponent_joint_smooth u hu p b hb J z.1 z.2 i (htarget z.1 hz z.2).1
    have hn : f 0 z ^ 2 + f 1 z ^ 2 ≠ 0 := by
      let x := (extChartAt model p).symm
        (J.symm (z.1 • Complex.exp (z.2 * Complex.I)) + extChartAt model p p)
      have hgrad : gradient u x ≠ 0 := by
        intro h
        exact (htarget z.1 hz z.2).2 ((gradient_eq_zero_iff u x).mp h)
      dsimp only [f]
      rw [gradientCircleComponent_eq u p b J z.1 z.2 0 (htarget z.1 hz z.2).1,
        gradientCircleComponent_eq u p b J z.1 z.2 1 (htarget z.1 hz z.2).1]
      have he := (b x).sum_inner_mul_inner (gradient u x) (gradient u x)
      simp only [Fin.sum_univ_two, real_inner_comm (gradient u x), ← pow_two,
        real_inner_self_eq_norm_sq] at he
      change inner ℝ (b x 0) (gradient u x) ^ 2 +
        inner ℝ (b x 1) (gradient u x) ^ 2 ≠ 0
      rw [← real_inner_comm (b x 0) (gradient u x),
        ← real_inner_comm (b x 1) (gradient u x), he]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad)
    exact (((hf 0).continuousAt.mul (angular_continuousAt_partial_deriv (hf 1))).sub
      ((hf 1).continuousAt.mul (angular_continuousAt_partial_deriv (hf 0)))).div
      (((hf 0).continuousAt.pow 2).add ((hf 1).continuousAt.pow 2)) hn
  let _angularRadiusLocallyCompact : LocallyCompactSpace (Ioo (0 : ℝ) δ) :=
    isOpen_Ioo.locallyCompactSpace
  have hc : Continuous (fun z : (Ioo (0 : ℝ) δ) × ℝ ↦ q (z.1,z.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (hq (z.1,z.2) z.1.property).comp
      (f := fun w : (Ioo (0 : ℝ) δ) × ℝ ↦ ((w.1 : ℝ), w.2)) (x := z)
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt
  have hi : Continuous (fun r : Ioo (0 : ℝ) δ ↦
      ∫ θ in Icc (0 : ℝ) (2 * Real.pi), q (r,θ)) :=
    continuous_parametric_integral_of_continuous hc isCompact_Icc
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert hi using 1
  funext r
  change (∫ θ in (0 : ℝ)..2 * Real.pi, q (r,θ)) =
    ∫ θ in Icc (0 : ℝ) (2 * Real.pi), q (r,θ)
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    integral_Icc_eq_integral_Ioc]

end CriticalPoint
