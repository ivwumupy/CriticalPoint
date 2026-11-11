module

public import CriticalPoint.Geometry.ChartScalarLocalization
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The genuine first derivative of scalar chart localization

Inside the true target of an actual surface chart, the literal zero extension
`chartScalarLocalization p f` has the real Fréchet derivative obtained by
composing `mvfderiv model f` at the inverse-chart point with the inverse canonical
tangent trivialization there. The function need only be manifold-differentiable
at that one point. The manifold need only be C¹; no metric, support, global
regularity, compactness, Hausdorffness, or measure is required.

The open true target gives a neighborhood where the zero extension equals
inverse-chart composition. The native inverse-chart derivative is identified
with the inverse tangent trivialization only after deriving its chart-source
guard and using the true-target inverse law. The full-plane model removes the
native within-range restriction. The ordinary manifold chain rule, with the
canonical `fromTangentSpace` identifications, gives a real derivative of that
composition. Neighborhood equality then transfers it to the actual localization.
The canonical trivialization is not assumed isometric.

Source: the scalar first-derivative localization needed for the metric Sobolev
and compactness arguments in Gu–Yau, `critical-points.pdf`, §4. The metric/Riesz
interpretation and actual finite chart-partition products are consumers; this
module does not assert norm comparison, a Sobolev estimate, or compact embedding.
-/

@[expose] public section

open Bundle Function Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private theorem chartScalarLocalization_germ (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p f =ᶠ[𝓝 z] f ∘ (extChartAt model p).symm := by
  filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
  dsimp only [chartScalarLocalization, Function.comp_apply]
  exact Subtype.val_injective.extend_apply _ _ ⟨w, hw⟩

variable [IsManifold model 1 M]

private theorem localization_inverseChart_derivative (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) (v : Plane) :
    (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v =
      mfderiv model model (extChartAt model p).symm z
        ((NormedSpace.fromTangentSpace z).symm v) := by
  have hx : (extChartAt model p).symm z ∈ (chartAt Plane p).source := by
    simpa only [extChartAt_source] using (extChartAt model p).map_target hz
  have h := congrArg
    (fun L : Plane →L[ℝ] TangentSpace model ((extChartAt model p).symm z) ↦ L v)
    (TangentBundle.symmL_trivializationAt (I := model) hx)
  change (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
      ((extChartAt model p).symm z) v =
    mfderivWithin model model (extChartAt model p).symm (Set.range model)
      (extChartAt model p ((extChartAt model p).symm z))
      ((NormedSpace.fromTangentSpace (extChartAt model p ((extChartAt model p).symm z))).symm v)
    at h
  rw [(extChartAt model p).right_inv hz] at h
  simpa [model] using h

/-- The actual zero-extension localization has the canonical inverse-chart
chain-rule derivative at every true-target point of differentiability. -/
theorem hasFDerivAt_chartScalarLocalization (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f ((extChartAt model p).symm z)) :
    HasFDerivAt (chartScalarLocalization p f)
      ((mvfderiv model f ((extChartAt model p).symm z)).comp
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
          ((extChartAt model p).symm z))) z := by
  have hi : MDifferentiableAt model model (extChartAt model p).symm z := by
    simpa [model, mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extChartAt_symm (I := model) hz
  have h := (hf.hasMFDerivAt.comp z hi.hasMFDerivAt).hasFDerivAt
  have hc : HasFDerivAt (f ∘ (extChartAt model p).symm)
      ((mvfderiv model f ((extChartAt model p).symm z)).comp
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
          ((extChartAt model p).symm z))) z := by
    apply h.congr_fderiv
    ext v
    change mvfderiv model f ((extChartAt model p).symm z)
        (mfderiv model model (extChartAt model p).symm z
          ((NormedSpace.fromTangentSpace z).symm v)) = _
    rw [← localization_inverseChart_derivative p hz v]
    rfl
  exact hc.congr_of_eventuallyEq (chartScalarLocalization_germ p f hz)

end CriticalPoint
