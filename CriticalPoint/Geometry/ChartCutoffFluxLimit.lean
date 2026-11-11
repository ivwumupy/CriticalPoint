module

public import CriticalPoint.Geometry.ChartRadialCutoffPairing
public import CriticalPoint.Geometry.ChartScalarExtension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import CriticalPoint.Analysis.RadialIntegralLimit

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- A genuine chart circle-flux limit transfers to the actual radial cutoff
pairing with opposite sign. No monotonicity of the bump function is needed. -/
public theorem tendsto_chartRadialCutoff_pairing_of_circularFlux
    (g : SmoothMetric M) (S : Finset M) (p : M) (hp : p ∈ S)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiffOn model model.tangent ∞
      (fun x ↦ (X x : TangentBundle model M)) (S : Set M)ᶜ)
    (η : ContDiffBump (0 : ℝ)) (hin : η.rIn = (1 : ℝ) / 4) (hout : η.rOut = 1)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) (A : ℝ)
    (hflux : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      Tendsto (circularFlux (fun z ↦ J (densitizedChartField g p X
        (J.symm z + extChartAt model p p)))) (𝓝[>] 0) (𝓝 A)) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let χ : ℝ → M → ℝ := fun r ↦ chartScalarExtension p
      (fun z : Plane ↦ η (‖z - extChartAt model p p‖ ^ 2 / r ^ 2))
    (∀ᶠ r : ℝ in 𝓝[>] 0,
      Integrable (fun x ↦ mvfderiv model (χ r) x (X x)) (riemannianVolume g)) ∧
    Tendsto (fun r : ℝ ↦ ∫ x, mvfderiv model (χ r) x (X x) ∂riemannianVolume g)
      (𝓝[>] 0) (𝓝 (-A)) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let χ : ℝ → M → ℝ := fun r ↦ chartScalarExtension p
    (fun z : Plane ↦ η (‖z - extChartAt model p p‖ ^ 2 / r ^ 2))
  let Y : ℂ → ℂ := fun z ↦ J (densitizedChartField g p X
    (J.symm z + extChartAt model p p))
  have ht := eventually_integral_chartRadialCutoff_eq_circularFlux g S p hp X hX η hin hout J
  have hpair (r : ℝ) : (fun x ↦ inner ℝ (X x) (gradient (χ r) x)) =
      (fun x ↦ mvfderiv model (χ r) x (X x)) := by
    funext x
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  change ∀ᶠ r : ℝ in 𝓝[>] 0,
    ContinuousOn Y {z : ℂ | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r} ∧
    Integrable (fun x ↦ inner ℝ (X x) (gradient (χ r) x)) (riemannianVolume g) ∧
    IntervalIntegrable (fun t : ℝ ↦ 2 * t * deriv (η : ℝ → ℝ) (t ^ 2) *
      circularFlux Y (r * t)) volume (1 / 2) 1 ∧
    (∫ x, inner ℝ (X x) (gradient (χ r) x) ∂riemannianVolume g) =
      ∫ t in (1 / 2 : ℝ)..1, 2 * t * deriv (η : ℝ → ℝ) (t ^ 2) * circularFlux Y (r * t) at ht
  simp_rw [hpair] at ht
  have hlim := tendsto_weighted_radial_integral (1 / 2) 1 A
    (fun t : ℝ ↦ 2 * t * deriv (η : ℝ → ℝ) (t ^ 2)) (circularFlux Y)
    (by norm_num) (by norm_num) (continuous_radialCutoff_weight η).continuousOn hflux
    (ht.mono fun _ hr ↦ hr.2.2.1)
  have hlim' : Tendsto (fun r : ℝ ↦ ∫ t in (1 / 2 : ℝ)..1,
      2 * t * deriv (η : ℝ → ℝ) (t ^ 2) * circularFlux Y (r * t))
      (𝓝[>] 0) (𝓝 (-A)) := by
    simpa only [integral_radialCutoff_weight η hin hout, mul_neg_one] using hlim
  exact ⟨ht.mono fun _ hr ↦ hr.2.1, hlim'.congr' (ht.mono fun _ hr ↦ hr.2.2.2.symm)⟩

end CriticalPoint
