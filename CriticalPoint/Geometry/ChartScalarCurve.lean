module

public import CriticalPoint.Geometry.ChartAngularFlux
public import CriticalPoint.Geometry.ChartScalarLocalizationDerivative
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Scalar chart localization along a planar curve

Local scalar smoothness transfers to the true canonical chart target, and the
actual derivative along a planar curve uses its inverse tangent chart map.
-/

open Bundle Filter Set
open scoped Manifold ContDiff Topology

noncomputable section
public section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- Smooth scalar localization at a point of the true chart target. -/
theorem contDiffAt_chartScalarLocalization_of_contMDiffAt
    (p : M) (f : M → ℝ) (z : Plane)
    (hz : z ∈ (extChartAt model p).target)
    (hf : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ f ((extChartAt model p).symm z)) :
    ContDiffAt ℝ ∞ (chartScalarLocalization p f) z := by
  have hgerm : chartScalarLocalization p f =ᶠ[𝓝 z] f ∘ (extChartAt model p).symm := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
    dsimp only [chartScalarLocalization, Function.comp_apply]
    exact Subtype.val_injective.extend_apply _ _ ⟨w, hw⟩
  have hi := (contMDiffOn_extChartAt_symm (I := model) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  exact (hf.comp z hi).contDiffAt.congr_of_eventuallyEq hgerm

/-- Differentiate an actual localized scalar along a planar curve. -/
theorem hasDerivAt_chartScalarLocalization_comp
    (p : M) (f : M → ℝ) (γ : ℝ → Plane) (t : ℝ) (v : Plane)
    (ht : γ t ∈ (extChartAt model p).target)
    (hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f ((extChartAt model p).symm (γ t)))
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ chartScalarLocalization p f (γ s))
      (mvfderiv model f ((extChartAt model p).symm (γ t))
        (chartTangentEquiv p (γ t) ht v)) t := by
  have hd := (hasFDerivAt_chartScalarLocalization p f ht hf).comp_hasDerivAt t hγ
  convert hd using 1
  · rfl
  · simp only [ContinuousLinearMap.comp_apply, chartTangentEquiv_apply]

end CriticalPoint
