module

public import CriticalPoint.Geometry.CircleEnergyFluxPairing
public import CriticalPoint.Geometry.ChartFrameControls
import CriticalPoint.Geometry.ConnectionSmoothness
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Continuity of the smooth frame connection on chart circles

The genuine Levi-Civita connection coefficients in a smooth local frame are
continuous throughout the chart source. Their evaluation on the actual
circle tangent is consequently continuous, hence integrable on a period.
-/

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section
public section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance circleMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

theorem chartFrameConnectionCoeff_continuousAt_of_mem_source (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (hb : ∀ i, ContMDiffOn model model.tangent ∞
      (fun x ↦ (b x i : TangentBundle model M)) (extChartAt model p).source)
    (x : M) (hx : x ∈ (extChartAt model p).source) (i : Fin 2) :
    ContinuousAt (chartFrameConnectionCoeff p b i) x := by
  have hbAt (j : Fin 2) := (hb j).contMDiffAt
    ((isOpen_extChartAt_source (I := model) p).mem_nhds hx)
  exact ((leviCivita_contMDiffAt (coordinateFrame p i) (fun y ↦ b y 0)
    (coordinateFrame_contMDiffAt p i hx) (hbAt 0)).inner_bundle (hbAt 1)).continuousAt

theorem continuous_circle_frame_connection (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (hb : ∀ i, ContMDiffOn model model.tangent ∞
      (fun x ↦ (b x i : TangentBundle model M)) (extChartAt model p).source)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) (r : ℝ)
    (htarget : ∀ t : ℝ, J.symm (r • Complex.exp (t * Complex.I)) +
      extChartAt model p p ∈ (extChartAt model p).target) :
    Continuous (fun t : ℝ ↦ inner ℝ
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ b y 0)
        ((extChartAt model p).symm
          (J.symm (r • Complex.exp (t * Complex.I)) + extChartAt model p p))
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
          ((extChartAt model p).symm
            (J.symm (r • Complex.exp (t * Complex.I)) + extChartAt model p p))
          (r • J.symm (Complex.I * Complex.exp (t * Complex.I)))))
      (b ((extChartAt model p).symm
        (J.symm (r • Complex.exp (t * Complex.I)) + extChartAt model p p)) 1)) := by
  let γ : ℝ → Plane := fun t ↦ J.symm (r • Complex.exp (t * Complex.I)) + extChartAt model p p
  let v : ℝ → Plane := fun t ↦ r • J.symm (Complex.I * Complex.exp (t * Complex.I))
  have hγ : Continuous γ := by fun_prop
  have hv : Continuous v := by fun_prop
  have hx : Continuous (fun t ↦ (extChartAt model p).symm (γ t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((contMDiffOn_extChartAt_symm (I := model) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds (htarget t))).continuousAt.comp
        (f := γ) (x := t) hγ.continuousAt
  have hc (i : Fin 2) : Continuous (fun t ↦
      chartFrameConnectionCoeff p b i ((extChartAt model p).symm (γ t))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (chartFrameConnectionCoeff_continuousAt_of_mem_source p b hb _
      ((extChartAt model p).map_target (htarget t)) i).comp
        (f := fun t ↦ (extChartAt model p).symm (γ t)) (x := t) hx.continuousAt
  have hv0 : Continuous (fun t ↦ v t 0) := (PiLp.continuous_apply 2 _ 0).comp hv
  have hv1 : Continuous (fun t ↦ v t 1) := (PiLp.continuous_apply 2 _ 1).comp hv
  convert (hv0.mul (hc 0)).add (hv1.mul (hc 1)) using 1
  funext t
  simp only [chartFrameConnection_eq_sum, Pi.add_apply, Pi.mul_apply]
  rfl

end CriticalPoint
