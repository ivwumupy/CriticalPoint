module

public import CriticalPoint.Geometry.LaplacianCoordinates
import CriticalPoint.Geometry.Gradient
import CriticalPoint.Geometry.ChartScalarLocalizationDerivative
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Intrinsic and coordinate Hessian nondegeneracy

For a smooth real function on the actual smooth surface, at a critical point
in the true target of any chart, bijectivity of its Levi-Civita Hessian is
equivalent to surjectivity of the derivative of its coordinate differential.
The Riemannian bundle and its smoothness instance are exactly the caller's.
Neither compactness nor a chart centered at the critical point is required.

The metric-compatible directional Hessian identity expresses each coordinate
pairing as an iterated scalar derivative minus the differential applied to the
connection of the coordinate frame. Criticality makes that correction vanish.
The smooth coordinate frame, inverse-chart partial formula, and genuine scalar
localization derivative identify the remaining term with the actual second
Fréchet derivative. Equality on the model basis gives equality of bilinear maps.
The inverse tangent-chart equivalence and metric duality then transport
surjectivity; finite dimension makes this equivalent to Hessian bijectivity.
The tangent trivialization is not assumed isometric.

Source: Gu–Yau, `critical-points.pdf`, p. 2, §2.1, defines Morse functions using
the actual metric Hessian. This standard critical-point coordinate comparison
connects that definition to local transversality and C² openness arguments.
-/

open Bundle Filter Function Set Module
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

attribute [local instance] connectionCoordinatesMetricC1

private theorem critical_hessian_coordinate_pairing
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hcrit : (extChartAt model p).symm z ∈ criticalSet u) (i j : Fin 2) :
    inner ℝ (hessian u ((extChartAt model p).symm z)
        (coordinateFrame p i ((extChartAt model p).symm z)))
        (coordinateFrame p j ((extChartAt model p).symm z)) =
      fderiv ℝ (fderiv ℝ (u ∘ (extChartAt model p).symm)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let x := (extChartAt model p).symm z
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have hY := coordinateFrame_contMDiffAt p j hx
  have hf : MDifferentiableAt model 𝓘(ℝ, ℝ)
      (fun y ↦ mvfderiv model u y (coordinateFrame p j y)) x := by
    have h := ((gradient_contMDiff u hu x).inner_bundle (IB := model) hY).mdifferentiableAt
      (by simp)
    have hpair : (fun y ↦ inner ℝ (gradient u y) (coordinateFrame p j y)) =
        (fun y ↦ mvfderiv model u y (coordinateFrame p j y)) := by
      funext y
      exact InnerProductSpace.toDual_symm_apply
    rwa [hpair] at h
  have heq : (fun w ↦ coordinatePartial (u ∘ (extChartAt model p).symm) w j) =ᶠ[𝓝 z]
      ((fun y ↦ mvfderiv model u y (coordinateFrame p j y)) ∘ (extChartAt model p).symm) := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
    exact coordinatePartial_comp_inverseChart p u hw ((hu _).mdifferentiableAt (by simp)) j
  have hsecond :
      coordinatePartial (fun w ↦ coordinatePartial (u ∘ (extChartAt model p).symm) w j) z i =
        mvfderiv model (fun y ↦ mvfderiv model u y (coordinateFrame p j y)) x
          (coordinateFrame p i x) := by
    change (fderiv ℝ (fun w ↦ coordinatePartial (u ∘ (extChartAt model p).symm) w j) z)
      (EuclideanSpace.single i 1) = _
    have hlocal : chartScalarLocalization p
        (fun y ↦ mvfderiv model u y (coordinateFrame p j y)) =ᶠ[𝓝 z]
        ((fun y ↦ mvfderiv model u y (coordinateFrame p j y)) ∘
          (extChartAt model p).symm) := by
      filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
      dsimp only [chartScalarLocalization, Function.comp_apply]
      exact Subtype.val_injective.extend_apply _ _ ⟨w, hw⟩
    rw [heq.fderiv_eq, ← hlocal.fderiv_eq,
      (hasFDerivAt_chartScalarLocalization p _ hz hf).fderiv]
    rfl
  have hzero : mvfderiv model u x = 0 := hcrit
  rw [hessian_pairing_directional u hu (coordinateFrame p i) (coordinateFrame p j) hY,
    hzero, zero_apply, sub_zero, ← hsecond]
  have hc := (contMDiffOn_extChartAt_symm (I := model) (n := ∞) p z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  have huc : ContDiffAt ℝ ∞ (u ∘ (extChartAt model p).symm) z :=
    ((hu x).comp z hc).contDiffAt
  have hd : DifferentiableAt ℝ (fderiv ℝ (u ∘ (extChartAt model p).symm)) z :=
    (huc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) z)
  change fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ (extChartAt model p).symm) w
    (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1) = _
  rw [h.fderiv]
  simp

/-- At any critical point in a chart, the intrinsic Hessian is bijective exactly
when the derivative of the coordinate differential is surjective. -/
public theorem hessian_bijective_iff_chart_second_derivative_surjective
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (p : M) (z : Plane)
    (hz : z ∈ (extChartAt model p).target)
    (hcrit : (extChartAt model p).symm z ∈ criticalSet u) :
    Function.Bijective (hessian u ((extChartAt model p).symm z)) ↔
      Function.Surjective (fderiv ℝ (fderiv ℝ (u ∘ (extChartAt model p).symm)) z) := by
  let x := (extChartAt model p).symm z
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hx : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  let e : TangentSpace model x ≃L[ℝ] Plane := τ.continuousLinearEquivAt ℝ x hx
  let m : TangentSpace model x ≃L[ℝ] (Plane →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (TangentSpace model x)).toContinuousLinearEquiv.trans
      (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  have he (i : Fin 2) : e.symm (EuclideanSpace.single i 1) = coordinateFrame p i x := by
    change (e.symm : Plane →L[ℝ] TangentSpace model x) (EuclideanSpace.single i 1) = _
    rw [τ.symm_continuousLinearEquivAt_eq' hx]
    rfl
  have hm (v : TangentSpace model x) (w : Plane) : m v w = inner ℝ v (e.symm w) := rfl
  have hD : fderiv ℝ (fderiv ℝ (u ∘ (extChartAt model p).symm)) z =
      (m : TangentSpace model x →L[ℝ] (Plane →L[ℝ] ℝ)).comp
        ((hessian u x).comp (e.symm : Plane →L[ℝ] TangentSpace model x)) := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
    intro j
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change fderiv ℝ (fderiv ℝ (u ∘ (extChartAt model p).symm)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      m (hessian u x (e.symm (EuclideanSpace.single i 1))) (EuclideanSpace.single j 1)
    rw [hm, he, he]
    exact (critical_hessian_coordinate_pairing u hu p hz hcrit i j).symm
  constructor
  · intro h φ
    obtain ⟨v, hv⟩ := h.2 (m.symm φ)
    change hessian u x v = m.symm φ at hv
    refine ⟨e v, ?_⟩
    rw [hD]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, hv, ContinuousLinearEquiv.apply_symm_apply]
  · intro h
    have hs : Function.Surjective (hessian u x) := by
      intro v
      obtain ⟨w, hw⟩ := h (m v)
      refine ⟨e.symm w, m.injective ?_⟩
      simpa only [hD, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using hw
    exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩

end CriticalPoint
