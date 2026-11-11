module

public import CriticalPoint.Geometry.FiniteCriticalCircleFlux
public import CriticalPoint.Geometry.GradientCircleAngularContinuity
public import CriticalPoint.Analysis.NormalizedLoopAngularQuantization
public import CriticalPoint.Analysis.QuantizedIntervalConstancy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The actual circular energy-flux limit without nondegeneracy

The angular integral of the nonvanishing gradient loop is continuous in radius
and quantized, so it is constant on a small punctured interval. The smooth
orthonormal-frame connection contributes a vanishing `O(r)` error. Consequently
the canonical circular energy flux has a true limit of absolute value at most
`4π` at an isolated critical point with nonzero eigenvalue times value.
-/

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section
public section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- The actual circular energy flux has a finite limit with absolute value at
most `4π`, without a Morse or regular-zero assumption. -/
theorem exists_circularFlux_energyFlux_limit (g : SmoothMetric M)
    (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hfinite : (criticalSet u).Finite) (p : M) (hp : p ∈ criticalSet u)
    (hvalue : lam * u p ≠ 0) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ J : Plane ≃ₗᵢ[ℝ] ℂ, ∃ L : ℝ, |L| ≤ 4 * Real.pi ∧
      let Y : ℂ → ℂ := fun z ↦ J (densitizedChartField g p (energyFlux u lam)
        (J.symm z + extChartAt model p p))
      Tendsto (circularFlux Y) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b, hb, J, hloop⟩ := exists_gradient_circle_angular_bound u lam hu hfinite p hp hvalue
  have hbAt (i : Fin 2) : ContMDiffAt model model.tangent ∞
      (fun y ↦ (b y i : TangentBundle model M)) p :=
    (hb i).contMDiffAt ((isOpen_extChartAt_source (I := model) p).mem_nhds
      (mem_extChartAt_source p))
  obtain ⟨s, C, δc, hs, hC, hδc, hcontrol⟩ := exists_chartFrame_controls p b (hbAt 0) (hbAt 1)
  obtain ⟨t, ht, hrotation⟩ := exists_sign_frameRotation_complex J
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hloop.and (Ioo_mem_nhdsGT hδc))
  change 0 < δ at hδ
  let A : ℝ → ℝ := fun r ↦ ∫ θ in (0 : ℝ)..2 * Real.pi,
    (gradientCircleComponent u p b J r 0 θ * deriv (gradientCircleComponent u p b J r 1) θ -
      gradientCircleComponent u p b J r 1 θ * deriv (gradientCircleComponent u p b J r 0) θ) /
      (gradientCircleComponent u p b J r 0 θ ^ 2 + gradientCircleComponent u p b J r 1 θ ^ 2)
  have hAc : ContinuousOn A (Ioo 0 δ) :=
    continuousOn_gradientCircle_angular_integral u hu.1 p b hb J δ
      (fun r hr θ ↦ ((hsmall hr).1.1 θ))
  have hAq : ∀ r ∈ Ioo 0 δ, ∃ k : ℤ, A r = (k : ℝ) * (2 * Real.pi) := by
    intro r hr
    have hrLoop := (hsmall hr).1
    exact normalized_loop_angular_integral_quantized
      (gradientCircleComponent u p b J r 0) (gradientCircleComponent u p b J r 1)
      (2 * Real.pi) (by positivity)
      (fun θ _ ↦ (hrLoop.2.1 0 θ).of_le (by simp))
      (fun θ _ ↦ (hrLoop.2.1 1 θ).of_le (by simp))
      (fun θ _ ↦ hrLoop.2.2.1 θ)
      (gradientCircleComponent_periodic u p b J r 0)
      (gradientCircleComponent_periodic u p b J r 1)
  obtain ⟨k, hk⟩ := exists_const_on_Ioo_of_continuousOn_quantized A 0 δ
    (2 * Real.pi) hδ (by positivity) hAc hAq
  let L : ℝ := (-2 * s * t) * ((k : ℝ) * (2 * Real.pi))
  have hcoeff : |-2 * s * t| = 2 := by rw [abs_mul,abs_mul,hs,ht]; norm_num
  have hL : |L| ≤ 4 * Real.pi := by
    have hr : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨by positivity, by linarith⟩
    have hbound := (hsmall hr).1.2.2.2
    change |A (δ / 2)| ≤ 2 * Real.pi at hbound
    rw [hk _ hr] at hbound
    dsimp only [L]
    rw [abs_mul,hcoeff]
    nlinarith
  let Y : ℂ → ℂ := fun z ↦ J (densitizedChartField g p (energyFlux u lam)
    (J.symm z + extChartAt model p p))
  have herror : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ‖circularFlux Y r - L‖ ≤ (4 * Real.pi * C) * r := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hrδsmall
    have hr := (hsmall hrδsmall).1
    have hrδ := (hsmall hrδsmall).2
    let γ : ℝ → Plane := fun θ ↦ J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p
    let v : ℝ → Plane := fun θ ↦ r • J.symm (Complex.I * Complex.exp (θ * Complex.I))
    let f : Fin 2 → ℝ → ℝ := gradientCircleComponent u p b J r
    let q : ℝ → ℝ := fun θ ↦
      (f 0 θ * deriv (f 1) θ - f 1 θ * deriv (f 0) θ) / (f 0 θ ^ 2 + f 1 θ ^ 2)
    let omega : ℝ → ℝ := fun θ ↦ inner ℝ
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ b y 0)
        ((extChartAt model p).symm (γ θ))
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
          ((extChartAt model p).symm (γ θ)) (v θ)))
      (b ((extChartAt model p).symm (γ θ)) 1)
    have hdist (θ : ℝ) : ‖γ θ - extChartAt model p p‖ < δc := by
      simpa only [γ,add_sub_cancel_right,J.symm.norm_map,norm_smul,Real.norm_eq_abs,
        abs_of_pos hrδ.1,Complex.norm_exp_ofReal_mul_I,mul_one] using hrδ.2
    have hvnorm (θ : ℝ) : ‖v θ‖ = r := by
      simp [v,norm_smul,Real.norm_eq_abs,abs_of_pos hrδ.1]
    have homega (θ : ℝ) : |omega θ| ≤ C * r := by
      have h := (hcontrol (γ θ) (hdist θ)).2.2.2 (v θ)
      simpa only [hvnorm] using h
    have homegaCont : Continuous omega := continuous_circle_frame_connection p b hb J r
      (fun θ ↦ (hr.1 θ).1)
    have homegaInt : IntervalIntegrable omega volume 0 (2 * Real.pi) :=
      homegaCont.intervalIntegrable _ _
    have hqCont : Continuous q := by
      apply continuous_iff_continuousAt.mpr
      intro θ
      have hf0 : ContDiffAt ℝ ∞ (f 0) θ := hr.2.1 0 θ
      have hf1 : ContDiffAt ℝ ∞ (f 1) θ := hr.2.1 1 θ
      have hd0 := (hf0.derivWithin (m := 0) (by simp)).continuousAt
      have hd1 := (hf1.derivWithin (m := 0) (by simp)).continuousAt
      exact ((hf0.continuousAt.mul hd1).sub (hf1.continuousAt.mul hd0)).div
        ((hf0.continuousAt.pow 2).add (hf1.continuousAt.pow 2)) (hr.2.2.1 θ).ne'
    have hqInt : IntervalIntegrable q volume 0 (2 * Real.pi) := hqCont.intervalIntegrable _ _
    have hflux : circularFlux (fun z ↦ J (densitizedChartField g p (energyFlux u lam)
        (J.symm z + extChartAt model p p))) r =
        (-2 * s * t) * ((∫ θ in (0 : ℝ)..2 * Real.pi, q θ) +
          ∫ θ in (0 : ℝ)..2 * Real.pi, omega θ) := by
      unfold circularFlux
      have heq (θ : ℝ) :
          r * inner ℝ (J (densitizedChartField g p (energyFlux u lam) (γ θ)))
            (Complex.exp (θ * Complex.I)) = (-2 * s * t) * (q θ + omega θ) := by
        have h := circle_energyFlux_pairing g u lam hu p J r θ t hrotation b hb
          (hr.1 θ).1 (hr.1 θ).2
        dsimp only at h
        have hsign := (hcontrol (γ θ) (hdist θ)).2.2.1
        rw [chartFrameDet_eq_chartTangentEquiv_det p b (γ θ) (hr.1 θ).1] at hsign
        rw [hsign] at h
        dsimp only [γ,q,f,omega,v]
        unfold gradientCircleComponent
        simpa only [chartTangentEquiv_apply] using h
      rw [show (fun θ : ℝ ↦ r * inner ℝ
        (J (densitizedChartField g p (energyFlux u lam)
          (J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p)))
        (Complex.exp (θ * Complex.I))) = fun θ ↦ (-2 * s * t) * (q θ + omega θ)
          from funext heq]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hqInt homegaInt]
    have homegaBound : |∫ θ in (0 : ℝ)..2 * Real.pi, omega θ| ≤ C * r * (2 * Real.pi) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := omega) (C := C * r) (a := (0 : ℝ)) (b := 2 * Real.pi)
          (fun θ _ ↦ by simpa only [Real.norm_eq_abs] using homega θ)
      simpa only [Real.norm_eq_abs,sub_zero,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        using h
    have hconst : (∫ θ in (0 : ℝ)..2 * Real.pi, q θ) = (k : ℝ) * (2 * Real.pi) :=
      hk r hrδsmall
    change |circularFlux Y r - L| ≤ _
    change circularFlux Y r = _ at hflux
    rw [hflux,hconst]
    have heq : (-2 * s * t) * ((k : ℝ) * (2 * Real.pi) +
        ∫ θ in (0 : ℝ)..2 * Real.pi, omega θ) - L =
      (-2 * s * t) * (∫ θ in (0 : ℝ)..2 * Real.pi, omega θ) := by
      dsimp only [L]
      ring
    rw [heq,abs_mul,hcoeff]
    nlinarith only [homegaBound]
  have hlim : Tendsto (fun r : ℝ ↦ circularFlux Y r - L)
      (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' herror
    have hrad : Tendsto (fun r : ℝ ↦ r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hrad.const_mul (4 * Real.pi * C)
  refine ⟨J, L, hL, ?_⟩
  simpa only [sub_add_cancel, zero_add] using hlim.add_const L

end CriticalPoint
