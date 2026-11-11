module

public import CriticalPoint.Geometry.EnergyFluxDivergence
public import CriticalPoint.Geometry.ChartScalarLocalizationDerivative
public import CriticalPoint.Geometry.LocalOrthonormalFrame
public import CriticalPoint.Analysis.PlanarFunctionalAlignment
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Linarith

/-!
# A regular gradient component at nonzero critical values

At a critical point with `lam * u p ≠ 0`, the eigenfunction equation makes
the Hessian trace nonzero. In a smooth local orthonormal frame at least one
diagonal Hessian component is nonzero. Metric compatibility identifies it
with the differential of the corresponding gradient component, because the
gradient vanishes at the critical point.

The genuine inverse chart transports that nonzero differential to the plane.
A real linear isometry then aligns it with a positive multiple of complex
real-part, giving the exact input for small-circle zero counting. No Morse,
regular-zero, finite-critical-set or compactness hypothesis is used.
-/

@[expose] public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance criticalComponentMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- At a critical point the derivative of a gradient component is its Hessian
component, even when the auxiliary frame vector varies. -/
theorem mvfderiv_gradient_component_at_critical
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (p : M) (hp : p ∈ criticalSet u)
    (V : ∀ x : M, TangentSpace model x)
    (hV : MDifferentiableAt model model.tangent
      (fun x ↦ (V x : TangentBundle model M)) p)
    (w : TangentSpace model p) :
    mvfderiv model (fun x ↦ inner ℝ (V x) (gradient u x)) p w =
      inner ℝ (V p) (hessian u p w) := by
  have hmetric := CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)
  have hd := hmetric.mvfderiv_inner_eq (FiberBundle.extend Plane w) hV
    ((gradient_contMDiff u hu p).mdifferentiableAt (by simp))
  simpa only [FiberBundle.extend_apply_self, (gradient_eq_zero_iff u p).mpr hp,
    inner_zero_right, zero_add, hessian] using hd

/-- At a critical point with nonzero eigenvalue times value, at least one
component in a differentiable orthonormal frame has nonzero differential. -/
theorem exists_regular_gradient_component_at_critical
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam)
    (p : M) (hp : p ∈ criticalSet u) (hvalue : lam * u p ≠ 0)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (hb : ∀ i : Fin 2, ContMDiffAt model model.tangent ∞
      (fun x ↦ (b x i : TangentBundle model M)) p) :
    ∃ i : Fin 2,
      ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (fun x ↦ inner ℝ (b x i) (gradient u x)) p ∧
      inner ℝ (b p i) (gradient u p) = 0 ∧
      mvfderiv model (fun x ↦ inner ℝ (b x i) (gradient u x)) p ≠ 0 := by
  have ht : LinearMap.trace ℝ (TangentSpace model p) (hessian u p).toLinearMap ≠ 0 := by
    intro h
    have he := hu.2.2 p
    change -(LinearMap.trace ℝ (TangentSpace model p) (hessian u p).toLinearMap) =
      lam * u p at he
    exact hvalue (by simpa only [h, neg_zero] using he.symm)
  have hi : ∃ i : Fin 2, inner ℝ (b p i) (hessian u p (b p i)) ≠ 0 := by
    by_contra hn
    push Not at hn
    apply ht
    rw [LinearMap.trace_eq_sum_inner _ (b p)]
    exact Finset.sum_eq_zero (fun i _ ↦ hn i)
  obtain ⟨i, hi⟩ := hi
  refine ⟨i, (hb i).inner_bundle (gradient_contMDiff u hu.1 p), ?_, ?_⟩
  · rw [(gradient_eq_zero_iff u p).mpr hp, inner_zero_right]
  · intro hz
    apply hi
    rw [← mvfderiv_gradient_component_at_critical u hu.1 p hp (fun x ↦ b x i)
      ((hb i).mdifferentiableAt (by simp)) (b p i), hz]
    rfl

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
/-- A smooth scalar with nonzero intrinsic differential retains this property
under actual centered scalar chart localization. -/
theorem regular_scalar_centered_chart
    (f : M → ℝ) (p : M)
    (hf : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ f p)
    (hf0 : f p = 0) (hdf : mvfderiv model f p ≠ 0) :
    let F : Plane → ℝ := fun z ↦
      chartScalarLocalization p f (z + extChartAt model p p)
    ContDiffAt ℝ ∞ F 0 ∧ F 0 = 0 ∧ fderiv ℝ F 0 ≠ 0 := by
  let e := extChartAt model p
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hpSource : p ∈ e.source := mem_extChartAt_source p
  have hpTarget : e p ∈ e.target := mem_extChartAt_target p
  have heInv : e.symm (e p) = p := e.left_inv hpSource
  have hgerm : chartScalarLocalization p f =ᶠ[𝓝 (e p)] f ∘ e.symm := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hpTarget] with z hz
    dsimp only [chartScalarLocalization, Function.comp_apply]
    exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩
  have hraw : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (f ∘ e.symm) (e p) := by
    have hi := (contMDiffOn_extChartAt_symm (I := model) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hpTarget)
    exact (show ContMDiffAt model 𝓘(ℝ, ℝ) ∞ f (e.symm (e p)) by
      rwa [heInv]).comp (e p) hi
  have hloc : ContDiffAt ℝ ∞ (chartScalarLocalization p f) (e p) :=
    hraw.contDiffAt.congr_of_eventuallyEq hgerm
  have hlocD := hasFDerivAt_chartScalarLocalization p f hpTarget
    (show MDifferentiableAt model 𝓘(ℝ, ℝ) f (e.symm (e p)) by
      rw [heInv]; exact hf.mdifferentiableAt (by simp))
  rw [heInv] at hlocD
  have hshift : HasFDerivAt (fun z : Plane ↦ z + e p) (ContinuousLinearMap.id ℝ Plane) 0 :=
    (hasFDerivAt_id (0 : Plane)).add_const (e p)
  have hD := (show HasFDerivAt (chartScalarLocalization p f)
      ((mvfderiv model f p).comp (τ.symmL ℝ p)) (0 + e p) by
        simpa only [zero_add] using hlocD).comp (0 : Plane) hshift
  change ContDiffAt ℝ ∞ (fun z : Plane ↦ chartScalarLocalization p f (z + e p)) 0 ∧
    chartScalarLocalization p f (0 + e p) = 0 ∧
    fderiv ℝ (chartScalarLocalization p f ∘ fun z : Plane ↦ z + e p) 0 ≠ 0
  refine ⟨?_, ?_, ?_⟩
  · have hloc' : ContDiffAt ℝ ∞ (chartScalarLocalization p f) (id (0 : Plane) + e p) := by
      simpa only [id_eq, zero_add] using hloc
    exact hloc'.comp (0 : Plane) (contDiffAt_id.add contDiffAt_const)
  · rw [zero_add, hgerm.self_of_nhds]
    simpa only [Function.comp_apply, heInv] using hf0
  · rw [hD.fderiv, ContinuousLinearMap.comp_id]
    intro hz
    apply hdf
    ext v
    have hpBase : p ∈ τ.baseSet := by
      simpa only [τ, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hpSource
    have hzero := congrArg (fun L : Plane →L[ℝ] ℝ ↦
      L (τ.continuousLinearMapAt ℝ p v)) hz
    simpa only [ContinuousLinearMap.comp_apply,
      τ.symmL_continuousLinearMapAt hpBase, zero_apply] using hzero

/-- Some component of a smooth local orthonormal frame has regular centered
chart linearization at a critical point with nonzero eigenvalue times value. -/
theorem exists_regular_gradient_component_centered_chart
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam)
    (p : M) (hp : p ∈ criticalSet u) (hvalue : lam * u p ≠ 0) :
    ∃ b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x),
      (∀ i, ContMDiffOn model model.tangent ∞
        (fun x ↦ (b x i : TangentBundle model M)) (extChartAt model p).source) ∧
      ∃ i : Fin 2,
        let F : Plane → ℝ := fun z ↦ chartScalarLocalization p
          (fun x ↦ inner ℝ (b x i) (gradient u x)) (z + extChartAt model p p)
        ContDiffAt ℝ ∞ F 0 ∧ F 0 = 0 ∧ fderiv ℝ F 0 ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_chart_tangent_orthonormalBasis p
  have hbAt (i : Fin 2) : ContMDiffAt model model.tangent ∞
      (fun x ↦ (b x i : TangentBundle model M)) p :=
    (hb i).contMDiffAt ((isOpen_extChartAt_source (I := model) p).mem_nhds
      (mem_extChartAt_source p))
  obtain ⟨i, hi, hzero, hne⟩ :=
    exists_regular_gradient_component_at_critical u lam hu p hp hvalue b hbAt
  exact ⟨b, hb, i, regular_scalar_centered_chart _ p hi hzero hne⟩

/-- A gradient component at a nonzero critical value admits regular
linearization aligned with complex real-part in genuine isometric coordinates. -/
theorem exists_regular_gradient_component_complex_chart
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam)
    (p : M) (hp : p ∈ criticalSet u) (hvalue : lam * u p ≠ 0) :
    ∃ b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x),
      (∀ i, ContMDiffOn model model.tangent ∞
        (fun x ↦ (b x i : TangentBundle model M)) (extChartAt model p).source) ∧
      ∃ i : Fin 2, ∃ J : Plane ≃ₗᵢ[ℝ] ℂ, ∃ a : ℝ, 0 < a ∧
        let F : ℂ → ℝ := fun z ↦ chartScalarLocalization p
          (fun x ↦ inner ℝ (b x i) (gradient u x)) (J.symm z + extChartAt model p p)
        ContDiffAt ℝ ∞ F 0 ∧ F 0 = 0 ∧ HasFDerivAt F (a • Complex.reCLM) 0 := by
  obtain ⟨b, hb, i, hi, hi0, hdi⟩ :=
    exists_regular_gradient_component_centered_chart u lam hu p hp hvalue
  let F : Plane → ℝ := fun z ↦ chartScalarLocalization p
    (fun x ↦ inner ℝ (b x i) (gradient u x)) (z + extChartAt model p p)
  change ContDiffAt ℝ ∞ F 0 at hi
  change F 0 = 0 at hi0
  change fderiv ℝ F 0 ≠ 0 at hdi
  obtain ⟨J, a, ha, hJ⟩ := exists_planar_functional_alignment (fderiv ℝ F 0) hdi
  refine ⟨b, hb, i, J, a, ha, ?_, ?_, ?_⟩
  · have hc : ContDiffAt ℝ ∞ F (J.symm 0) := by simpa only [map_zero] using hi
    exact hc.comp 0 J.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  · simpa only [map_zero] using hi0
  · have hd : HasFDerivAt F (fderiv ℝ F 0) (J.symm 0) := by
      simpa only [map_zero] using (hi.differentiableAt (by simp)).hasFDerivAt
    have hc := hd.comp 0 J.symm.toContinuousLinearEquiv.hasFDerivAt
    rw [hJ] at hc
    exact hc

end CriticalPoint
