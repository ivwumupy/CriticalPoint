module

public import CriticalPoint.Geometry.EndomorphismCoordinates
import CriticalPoint.Geometry.ConnectionCoordinates
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Topology.Algebra.Support

/-!
# Compact tangent tests with prescribed chart coordinates

On a Hausdorff smooth surface with its original smooth metric, every smooth
plane-vector test with compact closed support inside a genuine extended-chart
target is the coordinate representative of a globally smooth tangent field.
The field is zero off the chart source, and the closed support of its actual
metric norm is compact and contained in that source. Its Levi-Civita derivative
has the literal coordinates `Dξ(z)[v] + Γ(z)[v](ξ(z))`, where Γ is the existing
`endomorphismConnectionCoordinate` of the original metric. No extension or
connection identity is assumed as a hypothesis.

The construction applies the actual inverse tangent trivialization to ξ on
the chart source and extends by zero. The inverse-chart image of the compact
support is compact and, by Hausdorffness, closed. The native section criterion
proves smoothness on source; outside that compact set the field agrees locally
with the zero section. The connection-coordinate theorem differentiates its
literal coordinates. The inverse-chart chain rule identifies the derivative
with Dξ, and the proved coordinate-frame Christoffel identity supplies Γ.
All norms and connection terms use exactly the input metric's bundle instance.

Source: `critical-points.pdf`, pp. 14–16, Propositions 4.4–4.5 and Section 5.1.
These are the genuine compact tangent tests needed to localize the surface
weak divergence identity. Transport of the integrals with the original
Riemannian volume belongs to the consuming weak-divergence theorem.
-/

@[expose] public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [T2Space M]

/-- A smooth compact plane-vector test supported inside the true chart target
extends to a genuine smooth compact tangent test. Its chart values and actual
Levi-Civita derivative are the prescribed vector and its ordinary derivative
plus the original metric's Christoffel term. -/
theorem exists_chart_vector_test_extension (g : SmoothMetric M) (p : M)
    (ξ : Plane → Plane) (hξ : ContDiff ℝ ∞ ξ) (hcompact : HasCompactSupport ξ)
    (htarget : tsupport ξ ⊆ (extChartAt model p).target) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    ∃ X : ∀ x : M, TangentSpace model x,
      ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) ∧
      HasCompactSupport (fun x : M ↦ ‖X x‖) ∧
      tsupport (fun x : M ↦ ‖X x‖) ⊆ (extChartAt model p).source ∧
      (∀ x, x ∉ (extChartAt model p).source → X x = 0) ∧
      (∀ z ∈ (extChartAt model p).target,
        τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z)
          (X ((extChartAt model p).symm z)) = ξ z) ∧
      (∀ z ∈ (extChartAt model p).target, ∀ v : Plane,
        τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z)
          (CovariantDerivative.leviCivitaConnection model M X ((extChartAt model p).symm z)
            (τ.symmL ℝ ((extChartAt model p).symm z) v)) =
          fderiv ℝ ξ z v + endomorphismConnectionCoordinate g p z v (ξ z)) := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let e := extChartAt model p
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let X : ∀ x : M, TangentSpace model x := fun x ↦
    if x ∈ e.source then τ.symmL ℝ x (ξ (e x)) else 0
  let K : Set M := e.symm '' tsupport ξ
  have hK : IsCompact K :=
    hcompact.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono htarget)
  have hKsource : K ⊆ e.source := by
    rintro x ⟨z, hz, rfl⟩
    exact e.map_target (htarget hz)
  have hbase {x : M} (hx : x ∈ e.source) : x ∈ τ.baseSet := by
    simpa only [e, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  have hzero (x : M) (hx : x ∉ K) : X x = 0 := by
    by_cases hs : x ∈ e.source
    · have hz : ξ (e x) = 0 := by
        by_contra hn
        exact hx ⟨e x, subset_tsupport ξ hn, e.left_inv hs⟩
      simp only [X, ite_eq_left hs, hz, map_zero]
    · simp only [X, ite_eq_right hs]
  have hsupport : tsupport (fun x : M ↦ ‖X x‖) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    apply Function.support_subset_iff'.mpr
    intro x hx
    rw [hzero x hx, norm_zero]
  have hcoord {x : M} (hx : x ∈ e.source) :
      (τ (TotalSpace.mk' Plane x (X x))).2 = ξ (e x) := by
    dsimp only [X]
    rw [ite_eq_left hx, τ.symmL_apply (hbase hx)]
    exact congrArg Prod.snd (τ.apply_mk_symm (hbase hx) (ξ (e x)))
  have hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) := by
    intro x
    by_cases hx : x ∈ e.source
    · apply (τ.contMDiffAt_section_iff (IB := model) (n := ∞) (hbase hx)).mpr
      have hchart : ContMDiffAt model model ∞ e x :=
        contMDiffAt_extChartAt' (by simpa only [e, extChartAt_source] using hx)
      apply (hξ.contMDiff.contMDiffAt.comp x hchart).congr_of_eventuallyEq
      filter_upwards [(isOpen_extChartAt_source (I := model) p).mem_nhds hx] with y hy
      exact hcoord hy
    · have hxK : x ∉ K := fun h ↦ hx (hKsource h)
      apply (contMDiffAt_zeroSection ℝ (TangentSpace model : M → Type _)).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact congrArg (fun v : TangentSpace model y ↦ (v : TangentBundle model M)) (hzero y hy)
  have hlin (z : Plane) (hz : z ∈ e.target) :
      τ.continuousLinearMapAt ℝ (e.symm z) (X (e.symm z)) = ξ z := by
    rw [τ.continuousLinearMapAt_apply_of_mem ℝ (hbase (e.map_target hz)),
      hcoord (e.map_target hz), e.right_inv hz]
  refine ⟨X, hX, HasCompactSupport.intro hK ?_, hsupport.trans hKsource, ?_, hlin, ?_⟩
  · intro x hx
    rw [hzero x hx, norm_zero]
  · intro x hx
    exact ite_eq_right hx
  · intro z hz v
    let x := e.symm z
    let c : M → Plane := fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2
    have hx : x ∈ e.source := e.map_target hz
    have hXd := (hX x).mdifferentiableAt (by simp)
    have hc : MDifferentiableAt model model c x :=
      (τ.mdifferentiableAt_section_iff model X (hbase hx)).mp hXd
    have heq : c ∘ e.symm =ᶠ[𝓝 z] ξ := by
      filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
      change (τ (TotalSpace.mk' Plane (e.symm w) (X (e.symm w)))).2 = ξ w
      rw [hcoord (e.map_target hw), e.right_inv hw]
    have hinv : τ.symmL ℝ x v =
        mfderiv model model e.symm z ((NormedSpace.fromTangentSpace z).symm v) := by
      have hchart : e.symm z ∈ (chartAt Plane p).source := by
        simpa only [e, extChartAt_source] using hx
      have h := congrArg (fun L : Plane →L[ℝ] TangentSpace model (e.symm z) ↦ L v)
        (TangentBundle.symmL_trivializationAt (I := model) hchart)
      change τ.symmL ℝ x v = mfderivWithin model model e.symm (Set.range model)
        (e (e.symm z)) ((NormedSpace.fromTangentSpace (e (e.symm z))).symm v) at h
      rw [e.right_inv hz] at h
      simpa [model] using h
    have hd : mvfderiv model c x (τ.symmL ℝ x v) = fderiv ℝ ξ z v := by
      have hi := (contMDiffOn_extChartAt_symm (I := model) (n := ∞) p z hz).contMDiffAt
        ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
      have h := mvfderiv_comp_apply (f := e.symm) z hc (hi.mdifferentiableAt (by simp))
        ((NormedSpace.fromTangentSpace z).symm v)
      have hdcomp : fderiv ℝ (c ∘ e.symm) z v = mvfderiv model c x (τ.symmL ℝ x v) := by
        rw [hinv]
        simpa only [e, x, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using h
      rw [heq.fderiv_eq] at hdcomp
      exact hdcomp.symm
    have hvsum : τ.symmL ℝ x v =
        v 0 • coordinateFrame p 0 x + v 1 • coordinateFrame p 1 x := by
      simpa only [τ, coordinateFrame, Fin.sum_univ_two, map_add, map_smul,
        EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
          congrArg (τ.symmL ℝ x) ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v).symm
    have hΓframe (i j : Fin 2) :
        τ.continuousLinearMapAt ℝ x
          (CovariantDerivative.leviCivitaConnection model M (coordinateFrame p j) x
            (coordinateFrame p i x)) =
          ∑ k : Fin 2, coordinateChristoffel g p z k i j • EuclideanSpace.single k 1 := by
      rw [covariantDerivative_coordinateFrame g p hz i j, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul]
      congr 1
      exact τ.continuousLinearMapAt_symmL (hbase hx) _
    have hΓ (j : Fin 2) :
        τ.continuousLinearMapAt ℝ x
          (CovariantDerivative.leviCivitaConnection model M (coordinateFrame p j) x
            (τ.symmL ℝ x v)) =
          endomorphismConnectionCoordinate g p z v (EuclideanSpace.single j 1) := by
      rw [hvsum, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        hΓframe 0 j, hΓframe 1 j, endomorphismConnectionCoordinate_apply]
      simp only [Fin.sum_univ_two]
      fin_cases j <;> simp
    have hsum : (∑ j : Fin 2, (τ.linearMapAt ℝ x (X x)) j •
        τ.linearMapAt ℝ x
          (CovariantDerivative.leviCivitaConnection model M (coordinateFrame p j) x
            (τ.symmL ℝ x v))) = endomorphismConnectionCoordinate g p z v (ξ z) := by
      change (∑ j : Fin 2, (τ.continuousLinearMapAt ℝ x (X x)) j •
        τ.continuousLinearMapAt ℝ x
          (CovariantDerivative.leviCivitaConnection model M (coordinateFrame p j) x
            (τ.symmL ℝ x v))) = _
      simp_rw [hΓ, ← map_smul]
      rw [← map_sum]
      have hb := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr
        (τ.continuousLinearMapAt ℝ x (X x))
      simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hb
      rw [hb, hlin z hz]
    have hconn := covariantDerivative_coordinates τ
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis X (hbase hx) hXd (τ.symmL ℝ x v)
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hconn
    change τ.linearMapAt ℝ x
      (CovariantDerivative.leviCivitaConnection model M X x (τ.symmL ℝ x v)) =
        mvfderiv model c x (τ.symmL ℝ x v) +
          ∑ j : Fin 2, (τ.linearMapAt ℝ x (X x)) j •
            τ.linearMapAt ℝ x
              (CovariantDerivative.leviCivitaConnection model M (coordinateFrame p j) x
                (τ.symmL ℝ x v)) at hconn
    rw [hd, hsum] at hconn
    exact hconn

end CriticalPoint
