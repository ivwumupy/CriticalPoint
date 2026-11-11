module

public import CriticalPoint.Geometry.CircleFrameConnection
public import CriticalPoint.Geometry.GradientCircleLoop
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circular energy-flux bound at an isolated critical point

For a smooth eigenfunction with finite critical set, every critical point with
nonzero eigenvalue times value has actual small-circle energy flux bounded in
absolute value by `4π + C r`. The proof uses the regular scalar gradient
component, the two-zero angular estimate, and the smooth local frame connection.
All coordinate densities, gradients and chart circles are the canonical ones.
No Morse or regular-zero assumption is required.
-/

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section
public section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- At a critical point of nonzero eigenvalue times value, the actual
canonical-chart circular energy flux has absolute value at most `4π + C r`
for all sufficiently small positive radii. -/
theorem exists_circularFlux_energyFlux_abs_bound (g : SmoothMetric M)
    (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hfinite : (criticalSet u).Finite) (p : M) (hp : p ∈ criticalSet u)
    (hvalue : lam * u p ≠ 0) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ J : Plane ≃ₗᵢ[ℝ] ℂ, ∃ C : ℝ, 0 ≤ C ∧
      let Y : ℂ → ℂ := fun z ↦ J (densitizedChartField g p (energyFlux u lam)
        (J.symm z + extChartAt model p p))
      ∀ᶠ r : ℝ in 𝓝[>] 0, |circularFlux Y r| ≤ 4 * Real.pi + C * r := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b, hb, J, hloop⟩ := exists_gradient_circle_angular_bound u lam hu hfinite p hp hvalue
  have hbAt (i : Fin 2) : ContMDiffAt model model.tangent ∞
      (fun y ↦ (b y i : TangentBundle model M)) p :=
    (hb i).contMDiffAt ((isOpen_extChartAt_source (I := model) p).mem_nhds
      (mem_extChartAt_source p))
  obtain ⟨s, C, δ, hs, hC, hδ, hcontrol⟩ := exists_chartFrame_controls p b (hbAt 0) (hbAt 1)
  obtain ⟨t, ht, hrotation⟩ := exists_sign_frameRotation_complex J
  refine ⟨J, 4 * Real.pi * C, by positivity, ?_⟩
  filter_upwards [hloop, Ioo_mem_nhdsGT hδ] with r hr hrδ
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
  have hdist (θ : ℝ) : ‖γ θ - extChartAt model p p‖ < δ := by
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
  have hqBound : |∫ θ in (0 : ℝ)..2 * Real.pi, q θ| ≤ 2 * Real.pi := hr.2.2.2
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
  rw [hflux,abs_mul]
  have hcoeff : |-2 * s * t| = 2 := by rw [abs_mul,abs_mul,hs,ht]; norm_num
  rw [hcoeff]
  calc
    _ ≤ 2 * (|∫ θ in (0 : ℝ)..2 * Real.pi, q θ| +
        |∫ θ in (0 : ℝ)..2 * Real.pi, omega θ|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ 2 * (2 * Real.pi + C * r * (2 * Real.pi)) := by
      gcongr
    _ = 4 * Real.pi + 4 * Real.pi * C * r := by ring

end CriticalPoint
