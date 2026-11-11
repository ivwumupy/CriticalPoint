module

public import CriticalPoint.Geometry.EndomorphismCoordinates
public import CriticalPoint.Geometry.GradientProjectionDivergence
public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic

/-!
# Closed actual-metric projection fibers in native chart coordinates

For the original smooth metric g and an actual chart at p, chartProjectionFiber
g p z is the set of native plane endomorphisms C satisfying C*C=C, trace C=1,
and symmetry for the original metric pulled back through the actual inverse
tangent trivialization at x=(extChartAt model p).symm z. No Euclidean adjoint
or isometric-chart hypothesis is substituted for that original-metric symmetry.
At every true chart-target point this fiber is closed, all its members have
operator norm at most norm(tangent chart map)*norm(inverse tangent chart map),
and the actual canonical coordinate of gradientProjection u belongs to it at
every noncritical point of every real function u. Pointwise membership needs
no smoothness, eigenfunction equation, positive eigenvalue or critical-count
assumption. The idempotent, trace-one, original-metric self-adjoint algebra is
the rank-one orthogonal-projection condition in real dimension two.

For any fixed inverse frame L, the fiber is an intersection of closed
equalizers: continuous operator composition, finite-dimensional continuous
trace, and every pulled-back inner-product symmetry identity. Idempotence and
that symmetry imply norm(L(Cv))<=norm(Lv). When L is invertible, this genuine
metric contraction yields the stated chart operator bound through L and its
inverse; there is no norm-isometry assertion. True chart-target membership
supplies the actual tangent continuous linear equivalence. Its literal
conjugation preserves idempotence and trace, and the proved self-adjointness of
gradientProjection supplies pulled-back symmetry, giving the actual membership.

These pointwise closed fibers are intended as the constraint S(x) in the
separate positive-weight projection-limit transfer. This module supplies no
global measurable tensor realization or tensor compactness.

Source: Gu-Yau, `critical-points.pdf`, preservation of the rank-one metric
projection constraint when passing to local-coordinate projection limits.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Bundle ContinuousLinearMap Set
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint.ChartProjectionFiber

private def pulledBackFiber {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Plane →L[ℝ]H) : Set (Plane →L[ℝ]Plane) :=
  {C | C.comp C=C ∧ LinearMap.trace ℝ Plane C.toLinearMap=1 ∧
    ∀ a b, inner ℝ (L (C a)) (L b)=inner ℝ (L a) (L (C b))}

private theorem continuous_trace : Continuous (fun C : Plane →L[ℝ]Plane ↦
    LinearMap.trace ℝ Plane C.toLinearMap) := by
  let t : (Plane →L[ℝ]Plane) →ₗ[ℝ]ℝ := (LinearMap.trace ℝ Plane).comp (ContinuousLinearMap.coeLM ℝ)
  exact t.continuous_of_finiteDimensional

private theorem pulledBackFiber_closed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Plane →L[ℝ]H) : IsClosed (pulledBackFiber L) := by
  have h1 : IsClosed {C : Plane →L[ℝ]Plane | C.comp C=C} :=
    isClosed_eq (continuous_id.clm_comp continuous_id) continuous_id
  have h2 : IsClosed {C : Plane →L[ℝ]Plane | LinearMap.trace ℝ Plane C.toLinearMap=1} :=
    isClosed_eq continuous_trace continuous_const
  have h3 : IsClosed {C : Plane →L[ℝ]Plane | ∀ a b,
      inner ℝ (L (C a)) (L b)=inner ℝ (L a) (L (C b))} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro a
    apply isClosed_iInter
    intro b
    exact isClosed_eq
      ((L.continuous.comp (continuous_id.clm_apply continuous_const)).inner continuous_const)
      (continuous_const.inner (L.continuous.comp (continuous_id.clm_apply continuous_const)))
  exact h1.inter (h2.inter h3)

private theorem pulledBack_contraction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Plane →L[ℝ]H) (C : Plane →L[ℝ]Plane) (hC : C∈pulledBackFiber L) (v : Plane) :
    ‖L (C v)‖≤‖L v‖ := by
  have hidem : C (C v)=C v := congrArg (fun A : Plane →L[ℝ]Plane ↦ A v) hC.1
  have hsq : ‖L (C v)‖^2=inner ℝ (L v) (L (C v)) := by
    rw [← real_inner_self_eq_norm_sq]
    rw [hC.2.2 v (C v),hidem]
  have hn := norm_inner_le_norm (𝕜 := ℝ) (L v) (L (C v))
  have hle : ‖L (C v)‖^2≤‖L v‖*‖L (C v)‖ :=
    hsq.le.trans ((le_abs_self _).trans hn)
  nlinarith [norm_nonneg (L v),norm_nonneg (L (C v))]

private theorem pulledBack_norm_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Plane ≃L[ℝ]H) (C : Plane →L[ℝ]Plane) (hC : C∈pulledBackFiber L.toContinuousLinearMap) :
    ‖C‖≤‖L.symm.toContinuousLinearMap‖*‖L.toContinuousLinearMap‖ := by
  apply C.opNorm_le_bound (by positivity)
  intro v
  calc
    ‖C v‖=‖L.symm (L (C v))‖ := by rw [L.symm_apply_apply]
    _ ≤ ‖L.symm.toContinuousLinearMap‖*‖L (C v)‖ := L.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖L.symm.toContinuousLinearMap‖*‖L v‖ :=
      mul_le_mul_of_nonneg_left (pulledBack_contraction L.toContinuousLinearMap C hC v) (norm_nonneg _)
    _ ≤ ‖L.symm.toContinuousLinearMap‖*(‖L.toContinuousLinearMap‖*‖v‖) :=
      mul_le_mul_of_nonneg_left (L.toContinuousLinearMap.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

private theorem conjugate_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Plane ≃L[ℝ]H) (Q : H →L[ℝ]H)
    (hidem : Q.comp Q=Q) (htrace : LinearMap.trace ℝ H Q.toLinearMap=1)
    (hsym : ∀ a b, inner ℝ (Q a) b=inner ℝ a (Q b)) :
    L.symm.toContinuousLinearMap.comp (Q.comp L.toContinuousLinearMap)∈
      pulledBackFiber L.toContinuousLinearMap := by
  let C := L.symm.toContinuousLinearMap.comp (Q.comp L.toContinuousLinearMap)
  have happ (a : Plane) : L (C a)=Q (L a) := by simp only [C,comp_apply,ContinuousLinearEquiv.coe_coe,L.apply_symm_apply]
  refine ⟨?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro a
    apply L.injective
    change L (C (C a))=L (C a)
    rw [happ,happ]
    exact congrArg (fun A : H →L[ℝ]H ↦ A (L a)) hidem
  · have hC : C.toLinearMap=L.symm.toLinearEquiv.conj Q.toLinearMap := rfl
    change LinearMap.trace ℝ Plane C.toLinearMap=1
    rw [hC,LinearMap.trace_conj',htrace]
  · intro a b
    change inner ℝ (L (C a)) (L b)=inner ℝ (L a) (L (C b))
    rw [happ,happ]
    exact hsym (L a) (L b)

end CriticalPoint.ChartProjectionFiber

open CriticalPoint.ChartProjectionFiber
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

@[expose] public def chartProjectionFiber (g : SmoothMetric M) (p : M) (z : Plane) : Set (Plane →L[ℝ]Plane) :=
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let x := (extChartAt model p).symm z
  let L := (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ x
  {C | C.comp C=C ∧ LinearMap.trace ℝ Plane C.toLinearMap=1 ∧
    ∀ a b, inner ℝ (L (C a)) (L b)=inner ℝ (L a) (L (C b))}

public theorem chartProjectionFiber_closed_and_gradientProjection_mem
    (g : SmoothMetric M) (p : M) {z : Plane} (hz : z∈(extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let x := (extChartAt model p).symm z
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    IsClosed (chartProjectionFiber g p z) ∧
      (∀ C∈chartProjectionFiber g p z, ‖C‖≤‖τ.continuousLinearMapAt ℝ x‖*‖τ.symmL ℝ x‖) ∧
      ∀ u : M → ℝ, x∉criticalSet u →
        endomorphismCoordinate p (gradientProjection u) z∈chartProjectionFiber g p z := by
  let _chartProjectionMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let x := (extChartAt model p).symm z
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hx : x∈τ.baseSet := by
    simpa only [x,τ,TangentBundle.trivializationAt_baseSet,extChartAt_source] using
      (extChartAt model p).map_target hz
  let e := τ.continuousLinearEquivAt ℝ x hx
  have hforward : e.toContinuousLinearMap=τ.continuousLinearMapAt ℝ x :=
    τ.coe_continuousLinearEquivAt_eq' hx
  have hinverse : e.symm.toContinuousLinearMap=τ.symmL ℝ x :=
    τ.symm_continuousLinearEquivAt_eq' hx
  have hfiber : chartProjectionFiber g p z=pulledBackFiber e.symm.toContinuousLinearMap := by
    rw [hinverse]
    rfl
  change IsClosed (chartProjectionFiber g p z) ∧ _
  rw [hfiber]
  refine ⟨pulledBackFiber_closed _,?_,?_⟩
  · intro C hC
    simpa only [ContinuousLinearEquiv.symm_symm,hforward,hinverse] using
      pulledBack_norm_bound e.symm C hC
  · intro u hxu
    have hself (a b : TangentSpace model x) : inner ℝ (gradientProjection u x a) b=
        inner ℝ a (gradientProjection u x b) := by
      rw [← ContinuousLinearMap.adjoint_inner_right,gradientProjection_adjoint u x]
    have hmem := conjugate_mem e.symm (gradientProjection u x)
      (gradientProjection_idempotent u x) (trace_gradientProjection u hxu) hself
    have heq : endomorphismCoordinate p (gradientProjection u) z=
        e.toContinuousLinearMap.comp ((gradientProjection u x).comp e.symm.toContinuousLinearMap) := by
      rw [hforward,hinverse]
      rfl
    rw [heq]
    exact hmem

end CriticalPoint
