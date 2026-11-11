module

public import CriticalPoint.Geometry.ChartScalarLocalization

public import CriticalPoint.Geometry.EndomorphismDivergenceCoordinates
public import CriticalPoint.Geometry.ChartProjectionFiber
public import CriticalPoint.Geometry.KillingFromProjection
import CriticalPoint.Geometry.ChartScalarLocalizationDerivative
import CriticalPoint.Geometry.ChartEnergyPairing
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Native local Killing fields from actual canonical projection balances

On a nonempty open subset of a true canonical chart, suppose a locally smooth
matrix field lies in the original metric's rank-one projection fiber. Suppose
its actual inverse-metric scalar gradient is aligned with that projection and
its actual derivative/output divergence balances the negative projected gradient.
Then the original smooth metric has a nonzero local Killing field.

The proof constructs a genuine tangent Hom section with the inverse of its
native Hom-bundle trivialization, not an assumed field representative. The
trivialization smoothness criterion proves local smoothness. Actual conjugacy
transfers idempotency, trace and metric self-adjointness. The original Gram
identity and the true scalar chart derivative identify the Riemannian gradient;
the proved canonical divergence formula identifies the Levi-Civita divergence.
The original smooth projection-to-Killing theorem then applies on the genuine
inverse-chart patch. No global smoothness, orientation or isometric-chart
assumption is needed, and neither native balance is supplied as a hypothesis.

Source role: Gu–Yau, `critical-points.pdf`, the smooth projection conclusion of
Section5 and the local geometric construction of Section2. This closes only
the smooth coordinate-to-native geometric implication; constructing smooth
representatives satisfying these balances from the original eigenfunction
sequence remains a separate weak-limit and regularity argument.
-/

open Bundle Filter Manifold Module Matrix Set
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private def liftedProjection (p : M) (C : Plane → Plane →L[ℝ] Plane)
    (x : M) : TangentSpace model x →L[ℝ] TangentSpace model x :=
  (trivializationAt (Plane →L[ℝ] Plane)
    (fun y : M ↦ TangentSpace model y →L[ℝ] TangentSpace model y) p).symmL ℝ x
      (C (extChartAt model p x))

private theorem liftedProjection_coordinate (p : M) (C : Plane → Plane →L[ℝ] Plane)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    endomorphismCoordinate p (liftedProjection p C) z = C z := by
  let T := trivializationAt (Plane →L[ℝ] Plane)
    (fun y : M ↦ TangentSpace model y →L[ℝ] TangentSpace model y) p
  let x := (extChartAt model p).symm z
  have hxT : x ∈ T.baseSet := by
    simpa only [T, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
      extChartAt_source, mem_inter_iff, and_self] using (extChartAt model p).map_target hz
  change (T ⟨x, T.symmL ℝ x (C (extChartAt model p x))⟩).2 = C z
  rw [T.symmL_apply hxT, T.apply_mk_symm hxT]
  exact congrArg C ((extChartAt model p).right_inv hz)

private theorem liftedProjection_contMDiffAt (p : M)
    (C : Plane → Plane →L[ℝ] Plane) {x : M}
    (hx : x ∈ (extChartAt model p).source)
    (hC : ContDiffAt ℝ ∞ C (extChartAt model p x)) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q)
        y (liftedProjection p C y)) x := by
  let T := trivializationAt (Plane →L[ℝ] Plane)
    (fun y : M ↦ TangentSpace model y →L[ℝ] TangentSpace model y) p
  have hxT : x ∈ T.baseSet := by
    simpa only [T, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
      extChartAt_source, mem_inter_iff, and_self] using hx
  rw [T.contMDiffAt_section_iff hxT]
  have heOn : ContMDiffOn model model ∞ (extChartAt model p) (extChartAt model p).source := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := model) (n := ∞) (x := p))
  have he := heOn.contMDiffAt ((isOpen_extChartAt_source (I := model) p).mem_nhds hx)
  apply (hC.contMDiffAt.comp x he).congr_of_eventuallyEq
  filter_upwards [T.open_baseSet.mem_nhds hxT] with y hy
  change (T ⟨y, T.symmL ℝ y (C (extChartAt model p y))⟩).2 = _
  rw [T.symmL_apply hy, T.apply_mk_symm hy]
  rfl

private theorem liftedProjection_apply (p : M) (C : Plane → Plane →L[ℝ] Plane)
    {x : M} (hx : x ∈ (extChartAt model p).source) (v : TangentSpace model x) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    τ.continuousLinearMapAt ℝ x (liftedProjection p C x v) =
      C (extChartAt model p x) (τ.continuousLinearMapAt ℝ x v) := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let T := trivializationAt (Plane →L[ℝ] Plane)
    (fun y : M ↦ TangentSpace model y →L[ℝ] TangentSpace model y) p
  have hxτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  have hxT : x ∈ T.baseSet := by
    simpa only [T, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
      extChartAt_source, mem_inter_iff, and_self] using hx
  have heq : (T ⟨x, liftedProjection p C x⟩).2 = C (extChartAt model p x) := by
    change (T ⟨x, T.symmL ℝ x (C (extChartAt model p x))⟩).2 = _
    rw [T.symmL_apply hxT, T.apply_mk_symm hxT]
  have h := congrArg (fun A : Plane →L[ℝ] Plane ↦ A (τ.continuousLinearMapAt ℝ x v)) heq
  change τ.continuousLinearMapAt ℝ x
    (liftedProjection p C x (τ.symmL ℝ x (τ.continuousLinearMapAt ℝ x v))) = _ at h
  rw [τ.symmL_continuousLinearMapAt hxτ] at h
  exact h

/-- Literal inverse-metric raising of a coordinate scalar differential. -/
@[expose] public def canonicalMetricGradient (g : SmoothMetric M) (p : M) (z : Plane)
    (D : Plane →L[ℝ] ℝ) : Plane :=
  ∑ i : Fin 2, (∑ j : Fin 2, coordinateMetricInverse g p z i j *
    D (EuclideanSpace.single j 1)) • EuclideanSpace.single i 1

public theorem gradient_eq_canonicalMetricGradient (g : SmoothMetric M) (p : M)
    (u : M → ℝ) {z : Plane} (hz : z ∈ (extChartAt model p).target)
    (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z)) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z)
        (gradient u ((extChartAt model p).symm z)) =
      canonicalMetricGradient g p z (fderiv ℝ (chartScalarLocalization p u) z) := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  let D := fderiv ℝ (chartScalarLocalization p u) z
  have hd (j : Fin 2) : D (EuclideanSpace.single j 1) =
      inner ℝ (gradient u x) (coordinateFrame p j x) := by
    rw [show D = (mvfderiv model u x).comp (τ.symmL ℝ x) from
      (hasFDerivAt_chartScalarLocalization p u hz hu).fderiv]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (E := TangentSpace model x) (y := mvfderiv model u x)
      (x := coordinateFrame p j x)).symm
  have hraise : coordinateMetricInverse g p z *ᵥ (fun j ↦ D (EuclideanSpace.single j 1)) =
      fun i ↦ (τ.continuousLinearMapAt ℝ x (gradient u x)) i := by
    simp_rw [hd]
    rw [← chartEnergy_metric_mulVec g p hz (gradient u x), Matrix.mulVec_mulVec,
      coordinateMetricInverse_mul_metric g p hz, Matrix.one_mulVec]
    rfl
  dsimp only
  rw [canonicalMetricGradient]
  have hrepr := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr
    (τ.continuousLinearMapAt ℝ x (gradient u x))
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, ← hraise,
    Matrix.mulVec, dotProduct, D] using hrepr.symm

/-- Genuine smooth coordinate projection balances imply a Killing field for the original metric. -/
public theorem hasLocalKillingField_of_coordinate_projection_balances
    (g : SmoothMetric M) (p : M) {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (htarget : Ω ⊆ (extChartAt model p).target)
    (C : Plane → Plane →L[ℝ] Plane) (f : Plane → ℝ)
    (hC : ContDiffOn ℝ ∞ C Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hfiber : ∀ z ∈ Ω, C z ∈ chartProjectionFiber g p z)
    (halign : ∀ z ∈ Ω,
      C z (canonicalMetricGradient g p z (fderiv ℝ f z)) =
        canonicalMetricGradient g p z (fderiv ℝ f z))
    (hbalance : ∀ z ∈ Ω,
      canonicalEndomorphismDivergence g p z (C z) (fderiv ℝ C z) =
        -(C z (canonicalMetricGradient g p z (fderiv ℝ f z)))) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    HasLocalKillingField (M := M) := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let V := (extChartAt model p).source ∩ (extChartAt model p) ⁻¹' Ω
  have hV : IsOpen V := (continuousOn_extChartAt (I := model) p).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := model) p) hΩ
  have hVne : V.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    refine ⟨(extChartAt model p).symm z, (extChartAt model p).map_target (htarget hz), ?_⟩
    change extChartAt model p ((extChartAt model p).symm z) ∈ Ω
    rwa [(extChartAt model p).right_inv (htarget hz)]
  let Q := liftedProjection p C
  let u : M → ℝ := f ∘ extChartAt model p
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hQ : ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) y (Q y)) V := by
    intro x hx
    exact (liftedProjection_contMDiffAt p C hx.1 (hC.contDiffAt (hΩ.mem_nhds hx.2))).contMDiffWithinAt
  have hu : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ u V := by
    intro x hx
    have heOn : ContMDiffOn model model ∞ (extChartAt model p) (extChartAt model p).source := by
      simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := model) (n := ∞) (x := p))
    exact ((hf.contDiffAt (hΩ.mem_nhds hx.2)).contMDiffAt.comp x
      (heOn.contMDiffAt ((isOpen_extChartAt_source (I := model) p).mem_nhds hx.1))).contMDiffWithinAt
  have hτ (x : M) (hx : x ∈ V) : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx.1
  have hq (x : M) (hx : x ∈ V) (v : TangentSpace model x) :
      τ.continuousLinearMapAt ℝ x (Q x v) =
        C (extChartAt model p x) (τ.continuousLinearMapAt ℝ x v) :=
    liftedProjection_apply p C hx.1 v
  have hgrad (x : M) (hx : x ∈ V) :
      τ.continuousLinearMapAt ℝ x (gradient u x) =
        canonicalMetricGradient g p (extChartAt model p x) (fderiv ℝ f (extChartAt model p x)) := by
    let z := extChartAt model p x
    have hz : z ∈ (extChartAt model p).target := (extChartAt model p).map_source hx.1
    have hux : MDifferentiableAt model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z) := by
      simpa only [z, (extChartAt model p).left_inv hx.1] using
        (hu.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp)
    have heq : chartScalarLocalization p u =ᶠ[𝓝 z] f := by
      filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
      have hext : chartScalarLocalization p u w = u ((extChartAt model p).symm w) := by
        dsimp only [chartScalarLocalization, Function.comp_apply]
        exact Subtype.val_injective.extend_apply _ _ ⟨w, hw⟩
      rw [hext]
      change f (extChartAt model p ((extChartAt model p).symm w)) = f w
      rw [(extChartAt model p).right_inv hw]
    have h := gradient_eq_canonicalMetricGradient g p u hz hux
    rw [heq.fderiv_eq] at h
    dsimp only at h
    dsimp only [z] at h
    rw [(extChartAt model p).left_inv hx.1] at h
    exact h
  have hconstraints (x : M) (hx : x ∈ V) :
      (∀ v w, inner ℝ (Q x v) w = inner ℝ v (Q x w)) ∧
      (∀ v, Q x (Q x v) = Q x v) ∧
      LinearMap.trace ℝ (TangentSpace model x) (Q x).toLinearMap = 1 := by
    let e := τ.continuousLinearEquivAt ℝ x (hτ x hx)
    have he : (e : TangentSpace model x → Plane) = τ.continuousLinearMapAt ℝ x :=
      τ.coe_continuousLinearEquivAt_eq (hτ x hx)
    have hei : (e.symm : Plane → TangentSpace model x) = τ.symmL ℝ x :=
      τ.symm_continuousLinearEquivAt_eq (hτ x hx)
    have hc : (C (extChartAt model p x)).comp (C (extChartAt model p x)) = C (extChartAt model p x) ∧
        LinearMap.trace ℝ Plane (C (extChartAt model p x)).toLinearMap = 1 ∧
        ∀ a b, inner ℝ (e.symm (C (extChartAt model p x) a)) (e.symm b) =
          inner ℝ (e.symm a) (e.symm (C (extChartAt model p x) b)) := by
      have hc := hfiber _ hx.2
      dsimp only [chartProjectionFiber] at hc
      rw [(extChartAt model p).left_inv hx.1] at hc
      simpa only [Set.mem_ofPred_eq, hei] using hc
    have heq (v : TangentSpace model x) : e (Q x v) = C (extChartAt model p x) (e v) := by
      simpa only [he] using hq x hx v
    have hinv (v : TangentSpace model x) : e.symm (C (extChartAt model p x) (e v)) = Q x v := by
      rw [← heq v, e.symm_apply_apply]
    refine ⟨?_, ?_, ?_⟩
    · intro v w
      simpa only [hinv, e.symm_apply_apply] using hc.2.2 (e v) (e w)
    · intro v
      apply e.injective
      simp only [heq]
      exact congrArg (fun A : Plane →L[ℝ] Plane ↦ A (e v)) hc.1
    · have hconj : e.toLinearEquiv.conj (Q x).toLinearMap = (C (extChartAt model p x)).toLinearMap := by
        ext v
        simp only [LinearEquiv.conj_apply_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
          ContinuousLinearEquiv.coe_symm_toLinearEquiv, ContinuousLinearMap.coe_coe,
          heq, e.apply_symm_apply]
      have h := congrArg (LinearMap.trace ℝ Plane) hconj
      rw [LinearMap.trace_conj', hc.2.1] at h
      exact h
  apply hasLocalKillingField_of_projection_balances hV hVne Q u hQ hu
  · exact fun x hx ↦ (hconstraints x hx).1
  · exact fun x hx ↦ (hconstraints x hx).2.1
  · exact fun x hx ↦ (hconstraints x hx).2.2
  · intro x hx
    apply (τ.continuousLinearEquivAt ℝ x (hτ x hx)).injective
    simp only [τ.coe_continuousLinearEquivAt_eq (hτ x hx)]
    rw [hq x hx, hgrad x hx]
    exact halign _ hx.2
  · intro x hx
    let z := extChartAt model p x
    have hz : z ∈ (extChartAt model p).target := (extChartAt model p).map_source hx.1
    have hQx : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
        (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
          (E := fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) y (Q y))
        ((extChartAt model p).symm z) := by
      simpa only [z, (extChartAt model p).left_inv hx.1] using
        (hQ.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp)
    have hcoord : endomorphismCoordinate p Q =ᶠ[𝓝 z] C := by
      filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
      exact liftedProjection_coordinate p C hw
    have hdiv := endomorphismDivergence_coordinate_formula g p Q hz hQx
    rw [hcoord.eq_of_nhds, hcoord.fderiv_eq] at hdiv
    have hdivx : τ.continuousLinearMapAt ℝ x (endomorphismDivergence Q x) =
        canonicalEndomorphismDivergence g p z (C z) (fderiv ℝ C z) := by
      dsimp only at hdiv
      dsimp only [z] at hdiv
      rw [(extChartAt model p).left_inv hx.1] at hdiv
      exact hdiv
    apply (τ.continuousLinearEquivAt ℝ x (hτ x hx)).injective
    simp only [τ.coe_continuousLinearEquivAt_eq (hτ x hx)]
    rw [map_neg, hq x hx, hgrad x hx, hdivx]
    exact hbalance _ hx.2

end CriticalPoint
