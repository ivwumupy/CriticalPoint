module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Compactly supported canonical-plane divergence

A globally C1, genuinely compactly supported vector field on the actual
Euclidean plane has integrable derivative trace, with integral zero for the
canonical planar volume. No derivative integrability or finite total volume is
assumed, and the original plane structures are unchanged.

C1 continuity and native compact derivative support first give directional L1.
Native integration by parts with the constant scalar one uses only the three
integrable products zero, the directional derivative, and the original field;
it does not require that the constant one itself be integrable. The actual
finite orthonormal-basis trace identity, guarded continuous-linear-map integral
transport, and guarded finite integral sum then prove the trace assertion.
This is the Euclidean compact-support ingredient for Gu–Yau's surface
integration, not a global Riemannian divergence theorem or new Fubini theory.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

noncomputable section
namespace CriticalPoint

/-- Directional native integration by parts, after deriving both required L1 facts. -/
private theorem compactSupportDivergence_directional (Y : Plane → Plane)
    (hY : ContDiff ℝ 1 Y) (hYs : HasCompactSupport Y) (v : Plane) :
    Integrable (fun x : Plane ↦ fderiv ℝ Y x v) (volume : Measure Plane) ∧
      (∫ x : Plane, fderiv ℝ Y x v ∂(volume : Measure Plane)) = 0 := by
  have hDc : Continuous (fun x : Plane ↦ fderiv ℝ Y x v) :=
    (hY.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDi : Integrable (fun x : Plane ↦ fderiv ℝ Y x v) (volume : Measure Plane) :=
    hDc.integrable_of_hasCompactSupport (hYs.fderiv_apply ℝ v)
  have hYi : Integrable Y (volume : Measure Plane) :=
    hY.continuous.integrable_of_hasCompactSupport hYs
  refine ⟨hDi, ?_⟩
  have hIBP := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := (volume : Measure Plane)) (f := fun _ : Plane ↦ (1 : ℝ)) (g := Y) (v := v)
    (by
      simp only [fderiv_const_apply, zero_apply, zero_smul]
      exact integrable_zero _ _ _)
    (by simpa only [one_smul] using hDi)
    (by simpa only [one_smul] using hYi)
    (fun _ _ ↦ differentiableAt_const (1 : ℝ))
    (fun x _ ↦ (contDiff_one_iff_fderiv.mp hY).1 x)
  simpa only [one_smul, fderiv_const_apply, zero_apply, zero_smul,
    integral_zero, neg_zero] using hIBP

/-- The actual trace divergence of a compactly supported C1 planar field is L1 with integral zero. -/
theorem integral_trace_fderiv_eq_zero_of_hasCompactSupport (Y : Plane → Plane)
    (hY : ContDiff ℝ 1 Y) (hYs : HasCompactSupport Y) :
    Integrable (fun x : Plane ↦ LinearMap.trace ℝ Plane (fderiv ℝ Y x).toLinearMap)
        (volume : Measure Plane) ∧
      (∫ x : Plane, LinearMap.trace ℝ Plane (fderiv ℝ Y x).toLinearMap
        ∂(volume : Measure Plane)) = 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let F : Fin 2 → Plane → ℝ := fun i x ↦ inner ℝ (b i) (fderiv ℝ Y x (b i))
  have hFi (i : Fin 2) : Integrable (F i) (volume : Measure Plane) :=
    (innerSL ℝ (b i)).integrable_comp
      (compactSupportDivergence_directional Y hY hYs (b i)).1
  have hF0 (i : Fin 2) : (∫ x : Plane, F i x ∂(volume : Measure Plane)) = 0 := by
    change (∫ x : Plane, (innerSL ℝ (b i)) (fderiv ℝ Y x (b i))
      ∂(volume : Measure Plane)) = 0
    rw [(innerSL ℝ (b i)).integral_comp_comm
      (compactSupportDivergence_directional Y hY hYs (b i)).1,
      (compactSupportDivergence_directional Y hY hYs (b i)).2]
    exact map_zero _
  have htrace : (fun x : Plane ↦ LinearMap.trace ℝ Plane (fderiv ℝ Y x).toLinearMap) =
      (fun x : Plane ↦ ∑ i : Fin 2, F i x) := by
    funext x
    exact LinearMap.trace_eq_sum_inner (fderiv ℝ Y x).toLinearMap b
  rw [htrace]
  refine ⟨integrable_finsetSum Finset.univ (fun i _ ↦ hFi i), ?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hFi i)]
  exact Finset.sum_eq_zero (fun i _ ↦ hF0 i)

end CriticalPoint
