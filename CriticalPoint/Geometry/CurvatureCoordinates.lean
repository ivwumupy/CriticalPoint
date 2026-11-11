module

public import CriticalPoint.Geometry.MetricChristoffel
public import CriticalPoint.Geometry.GaussianCurvature
import CriticalPoint.Geometry.ConnectionCoordinates
import Mathlib.Tactic.Ring

/-!
# Gaussian curvature in the actual metric coordinates

At every point of the true target of a surface chart, the Gaussian curvature
of a smooth metric is the standard positive-sign Christoffel expression,
contracted with its literal coordinate metric and divided by its positive
Gram determinant. The frame and Christoffel symbols are the actual canonical
ones from `MetricChristoffel`; no chart isometry or replacement curvature is
assumed. Holding on the whole open target makes this equality available for
subsequent coordinate differentiation, not merely evaluation at the chart center.

The proof takes scalar components of the actual connection-coordinate law.
Apply it to a first covariant derivative of a frame field, whose smoothness is
already proved. On the open target its scalar components agree with the proved
rational Christoffel coefficients, so their derivatives agree there as well.
Subtract the two iterated derivatives and use the actual coordinate-frame
bracket theorem. Only then reconstruct the curvature vector once, pointwise,
to pair it with frame vector zero. The actual Gauss form identifies that pairing
with Gaussian curvature times the positive Gram determinant. In particular no
vector-valued frame expansion is differentiated.

Source: the standard-sign Levi-Civita coordinate curvature identity, using the
actual connection and Gauss APIs underlying Gu–Yau, `critical-points.pdf`, §2.
-/

@[expose] public section

open Bundle Filter
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem coordinate_connection_component (g : SmoothMetric M) (p : M)
    (X : ∀ y : M, TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hX : MDifferentiableAt model model.tangent
      (fun y ↦ (X y : TangentBundle model M)) ((extChartAt model p).symm z))
    (k i : Fin 2) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    (τ.linearMapAt ℝ x (CovariantDerivative.leviCivitaConnection model M X x
      (coordinateFrame p i x))) k =
      coordinatePartial (fun w ↦ (τ (TotalSpace.mk' Plane ((extChartAt model p).symm w)
        (X ((extChartAt model p).symm w)))).2 k) z i +
      ∑ l : Fin 2, (τ.linearMapAt ℝ x (X x)) l * coordinateChristoffel g p z k i l := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have hxτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  let c : M → Plane := fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2
  have hc : MDifferentiableAt model model c x :=
    (τ.mdifferentiableAt_section_iff model X hxτ).mp hX
  have hscalar (v : TangentSpace model x) :
      mvfderiv model (fun y ↦ c y k) x v = (mvfderiv model c x v) k := by
    change mvfderiv model ((EuclideanSpace.proj (𝕜 := ℝ) k) ∘ c) x v =
      (EuclideanSpace.proj (𝕜 := ℝ) k) (mvfderiv model c x v)
    rw [mvfderiv_comp_apply x
      (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.mdifferentiableAt hc v]
    simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
    rfl
  have hpartial := coordinatePartial_comp_inverseChart p (fun y ↦ c y k) hz
    ((EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.mdifferentiableAt.comp x hc) i
  have hconn := covariantDerivative_coordinates τ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    X hxτ hX (coordinateFrame p i x)
  have h := congrArg (fun v : Plane ↦ v k) hconn
  change (τ.linearMapAt ℝ x (_)) k =
    coordinatePartial ((fun y ↦ c y k) ∘ (extChartAt model p).symm) z i + _
  rw [hpartial, hscalar]
  rw [h]
  simp only [mvfderiv, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  exact covariantDerivative_coordinateChristoffel g p hz k i l

private theorem iterated_coordinate_component (g : SmoothMetric M) (p : M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) (k i j a : Fin 2) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    (τ.linearMapAt ℝ x (CovariantDerivative.leviCivitaConnection model M
      (fun y ↦ CovariantDerivative.leviCivitaConnection model M
        (coordinateFrame p a) y (coordinateFrame p j y)) x (coordinateFrame p i x))) k =
      coordinatePartial (fun w ↦ coordinateChristoffel g p w k j a) z i +
        ∑ l : Fin 2, coordinateChristoffel g p z l j a * coordinateChristoffel g p z k i l := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  let X : ∀ y : M, TangentSpace model y := fun y ↦
    CovariantDerivative.leviCivitaConnection model M (coordinateFrame p a) y (coordinateFrame p j y)
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have hX := leviCivita_contMDiffAt (coordinateFrame p j) (coordinateFrame p a)
    (coordinateFrame_contMDiffAt p j hx) (coordinateFrame_contMDiffAt p a hx)
  have heq : (fun w ↦ (τ (TotalSpace.mk' Plane ((extChartAt model p).symm w)
      (X ((extChartAt model p).symm w)))).2 k) =ᶠ[𝓝 z]
        (fun w ↦ coordinateChristoffel g p w k j a) := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
    have hwτ : (extChartAt model p).symm w ∈ τ.baseSet := by
      simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt model p).map_target hw
    have hcoef := covariantDerivative_coordinateChristoffel g p hw k j a
    change (τ.linearMapAt ℝ ((extChartAt model p).symm w)
      (X ((extChartAt model p).symm w))) k = _ at hcoef
    simpa only [τ.coe_linearMapAt_of_mem hwτ] using hcoef
  have h := coordinate_connection_component g p X hz (hX.mdifferentiableAt (by simp)) k i
  dsimp only at h ⊢
  rw [show coordinatePartial (fun w ↦ (τ (TotalSpace.mk' Plane ((extChartAt model p).symm w)
      (X ((extChartAt model p).symm w)))).2 k) z i =
      coordinatePartial (fun w ↦ coordinateChristoffel g p w k j a) z i by
        unfold coordinatePartial
        rw [heq.fderiv_eq]] at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [show (τ.linearMapAt ℝ x (X x)) l = coordinateChristoffel g p z l j a from
    covariantDerivative_coordinateChristoffel g p hz l j a]

private theorem curvature_coordinate_component (g : SmoothMetric M) (p : M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) (k i j a : Fin 2) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    (τ.linearMapAt ℝ x (curvature (coordinateFrame p i) (coordinateFrame p j)
      (coordinateFrame p a) x)) k =
      coordinatePartial (fun w ↦ coordinateChristoffel g p w k j a) z i -
        coordinatePartial (fun w ↦ coordinateChristoffel g p w k i a) z j +
        ∑ l : Fin 2, (coordinateChristoffel g p z l j a * coordinateChristoffel g p z k i l -
          coordinateChristoffel g p z l i a * coordinateChristoffel g p z k j l) := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have hbr : VectorField.mlieBracket model (coordinateFrame p i) (coordinateFrame p j) x = 0 :=
    mlieBracket_coordinateConstant_eq_zero p (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) hx
  dsimp only
  unfold curvature
  rw [hbr, map_zero, sub_zero]
  simp only [map_sub, WithLp.ofLp_sub, Pi.sub_apply]
  rw [iterated_coordinate_component g p hz k i j a,
    iterated_coordinate_component g p hz k j i a]
  simp only [Fin.sum_univ_two]
  ring

/-- The standard-sign Gaussian curvature of the actual smooth metric is the
usual rational coordinate formula at every point of the true chart target. -/
theorem gaussianCurvature_coordinate_formula (g : SmoothMetric M) (p : M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    gaussianCurvature ((extChartAt model p).symm z) =
      (∑ k : Fin 2, metricComponent g p 0 k z *
        (coordinatePartial (fun w ↦ coordinateChristoffel g p w k 1 1) z 0 -
          coordinatePartial (fun w ↦ coordinateChristoffel g p w k 0 1) z 1 +
          ∑ l : Fin 2, (coordinateChristoffel g p z l 1 1 * coordinateChristoffel g p z k 0 l -
            coordinateChristoffel g p z l 0 1 * coordinateChristoffel g p z k 1 l))) /
        Matrix.det (fun i j : Fin 2 ↦ metricComponent g p i j z) := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  let R := curvature (coordinateFrame p 0) (coordinateFrame p 1) (coordinateFrame p 1) x
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have h0 := coordinateFrame_contMDiffAt p 0 hx
  have h1 := coordinateFrame_contMDiffAt p 1 hx
  have hgauss := curvatureTensor_eq_gauss_form x (coordinateFrame p 0 x)
    (coordinateFrame p 1 x) (coordinateFrame p 1 x)
  rw [curvatureTensor_apply (coordinateFrame p 0) (coordinateFrame p 1)
    (coordinateFrame p 1) h0 h1 h1] at hgauss
  have hp := congrArg (fun V : TangentSpace model x ↦ inner ℝ V (coordinateFrame p 0 x)) hgauss
  have hG (i j : Fin 2) := metricComponent_eq_coordinateFrame_inner g p i j hz
  have hdet : 0 < Matrix.det (fun i j : Fin 2 ↦ metricComponent g p i j z) :=
    (metricComponent_posDef g p hz).det_pos
  have hpair : inner ℝ R (coordinateFrame p 0 x) = gaussianCurvature x *
      Matrix.det (fun i j : Fin 2 ↦ metricComponent g p i j z) := by
    simp only [real_inner_smul_left, inner_sub_left] at hp
    rw [← hG 1 1, ← hG 0 1, ← hG 0 0, ← hG 1 0] at hp
    change inner ℝ R (coordinateFrame p 0 x) = gaussianCurvature x *
      Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z))
    rw [Matrix.det_fin_two]
    change inner ℝ R (coordinateFrame p 0 x) = _ at hp
    simpa only [Matrix.of_apply, mul_comm (metricComponent g p 0 0 z)] using hp
  have hcoord : inner ℝ R (coordinateFrame p 0 x) =
      ∑ k : Fin 2, metricComponent g p 0 k z * (τ.linearMapAt ℝ x R) k := by
    conv_lhs => rw [← coordinateFrame_sum p hx R]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro k _
    rw [real_inner_smul_left, hG 0 k, real_inner_comm, mul_comm]
  dsimp only
  apply (eq_div_iff hdet.ne').mpr
  change gaussianCurvature x * _ = _
  rw [← hpair, hcoord]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (τ.linearMapAt ℝ x R) k = _ from curvature_coordinate_component g p hz k 0 1 1]

end CriticalPoint
