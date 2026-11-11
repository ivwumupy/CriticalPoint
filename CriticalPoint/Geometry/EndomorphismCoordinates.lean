module

public import CriticalPoint.Geometry.EndomorphismDerivative
public import CriticalPoint.Geometry.MetricChristoffel
import CriticalPoint.Geometry.ConnectionCoordinates
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Module

/-!
# Actual tangent endomorphism derivatives in canonical chart coordinates

For a tangent endomorphism field U, its raw coordinate representative C is the
actual tangent trivialization conjugating U at the inverse-chart point. The
operator Γ(v) is the original metric's coordinate Christoffel expression in
the direction v. At a true chart-target point where the original Hom section
is differentiable, the actual Fréchet derivative is
`DC(v) = coordinate(∇U(v)) - Γ(v) ∘ C + C ∘ Γ(v)`.
The formula is an equality of continuous linear operators on the native plane.
It retains the input smooth metric's Riemannian bundle and Levi-Civita connection;
there is no assumed coordinate connection law, frame isometry or supplied
endomorphism derivative. The raw coordinate function has no target zero
extension. Its additive and constant-scalar laws hold everywhere, while its
smoothness is asserted on the actual chart target for actual smooth Hom data.

The canonical coordinate-constant vector field W is smooth on the source. Its
actual Levi-Civita derivative has coordinates Γ(v)w by the existing proved
Christoffel formula and linear basis expansion. Native Hom trivializations first
establish genuine differentiability of C. Applying the proved connection
coordinate law to UW, composing with the true inverse chart, and evaluating
`endomorphismDerivative U` on W gives the two correction terms. A Fréchet
application rule identifies the derivative of Cw with DC applied to w. Thus no
totalized derivative is manipulated without its genuine differentiability.

Source role: the standard induced connection formula for tangent endomorphisms,
used to realize trace-free tensor H1 norms in genuine surface charts in the
geometric compactness argument underlying Gu–Yau, `critical-points.pdf`.
-/

@[expose] public section

open Bundle ContinuousLinearMap Filter Set
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- The raw canonical tangent Hom representative at the inverse-chart point. -/
def endomorphismCoordinate (p : M)
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) (z : Plane) :
    Plane →L[ℝ] Plane :=
  inCoordinates Plane (TangentSpace model : M → Type _) Plane
    (TangentSpace model : M → Type _) p ((extChartAt model p).symm z)
    p ((extChartAt model p).symm z) (U ((extChartAt model p).symm z))

/-- The actual Christoffel operator, linear in both coordinate direction and vector. -/
def endomorphismConnectionCoordinate (g : SmoothMetric M) (p : M) (z : Plane) :
    Plane →L[ℝ] (Plane →L[ℝ] Plane) :=
  ∑ i : Fin 2, (EuclideanSpace.proj i).smulRight
    (∑ j : Fin 2, (EuclideanSpace.proj j).smulRight
      (∑ k : Fin 2, coordinateChristoffel g p z k i j • EuclideanSpace.single k 1))

theorem endomorphismConnectionCoordinate_apply (g : SmoothMetric M) (p : M)
    (z v w : Plane) :
    endomorphismConnectionCoordinate g p z v w =
      ∑ i : Fin 2, v i • ∑ j : Fin 2, w j •
        ∑ k : Fin 2, coordinateChristoffel g p z k i j • EuclideanSpace.single k 1 := by
  simp only [endomorphismConnectionCoordinate, sum_apply, smulRight_apply, smul_apply]
  rfl

private theorem endomorphismCoordinates_constant_smooth (p : M) (w : Plane) {x : M}
    (hx : x ∈ (extChartAt model p).source) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ TotalSpace.mk' Plane y
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ y w)) x := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  rw [τ.contMDiffAt_section_iff hτ]
  apply (contMDiffAt_const (c := w)).congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hτ] with y hy
  change (τ ⟨y, τ.symmL ℝ y w⟩).2 = w
  rw [τ.symmL_apply hy]
  exact congrArg Prod.snd (τ.apply_mk_symm hy w)

private theorem endomorphismCoordinates_inverseChart (p : M) (v : Plane) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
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

private theorem endomorphismCoordinates_fderiv_inverseChart
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : M) (f : M → F) {z : Plane} (hz : z ∈ (extChartAt model p).target)
    (hf : MDifferentiableAt model 𝓘(ℝ, F) f ((extChartAt model p).symm z)) (v : Plane) :
    fderiv ℝ (f ∘ (extChartAt model p).symm) z v =
      mvfderiv model f ((extChartAt model p).symm z)
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
          ((extChartAt model p).symm z) v) := by
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) p z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  have h := mvfderiv_comp_apply z hf (hi.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace z).symm v)
  simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ← endomorphismCoordinates_inverseChart p v hz] using h

attribute [local instance] connectionCoordinatesMetricC1

private theorem endomorphismCoordinates_connection_constant
    (g : SmoothMetric M) (p : M) {z : Plane} (hz : z ∈ (extChartAt model p).target)
    (v w : Plane) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    τ.continuousLinearMapAt ℝ x
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ τ.symmL ℝ y w) x
        (τ.symmL ℝ x v)) = endomorphismConnectionCoordinate g p z v w := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  let W : ∀ y : M, TangentSpace model y := fun y ↦ τ.symmL ℝ y w
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have hD (i : Fin 2) := (coordinateFrame_contMDiffAt p i hx).mdifferentiableAt (by simp)
  have hWsum : W = w 0 • coordinateFrame p 0 + w 1 • coordinateFrame p 1 := by
    funext y
    simpa only [W, τ, coordinateFrame, Fin.sum_univ_two, map_add, map_smul,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, Pi.add_apply,
      Pi.smul_apply] using congrArg (τ.symmL ℝ y)
        ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr w).symm
  have hvsum : τ.symmL ℝ x v = v 0 • coordinateFrame p 0 x + v 1 • coordinateFrame p 1 x := by
    simpa only [τ, coordinateFrame, Fin.sum_univ_two, map_add, map_smul,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        congrArg (τ.symmL ℝ x) ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v).symm
  have hLC : CovariantDerivative.leviCivitaConnection model M W x =
      w 0 • CovariantDerivative.leviCivitaConnection model M (coordinateFrame p 0) x +
      w 1 • CovariantDerivative.leviCivitaConnection model M (coordinateFrame p 1) x := by
    rw [hWsum, (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.add
      ((hD 0).smul_const_section (a := w 0)) ((hD 1).smul_const_section (a := w 1)),
      (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.smul_const
        (w 0) (hD 0),
      (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.smul_const
        (w 1) (hD 1)]
  change τ.continuousLinearMapAt ℝ x
    (CovariantDerivative.leviCivitaConnection model M W x (τ.symmL ℝ x v)) = _
  rw [hLC, hvsum, endomorphismConnectionCoordinate_apply]
  simp only [Fin.sum_univ_two, add_apply, smul_apply, map_add, map_smul]
  have hΓ (i j : Fin 2) : τ.continuousLinearMapAt ℝ x
      (CovariantDerivative.leviCivitaConnection model M (coordinateFrame p j) x
        (coordinateFrame p i x)) =
      ∑ k : Fin 2, coordinateChristoffel g p z k i j • EuclideanSpace.single k 1 := by
    calc
      τ.continuousLinearMapAt ℝ x
          (CovariantDerivative.leviCivitaConnection model M (coordinateFrame p j) x
            (coordinateFrame p i x)) = ∑ k : Fin 2,
          (τ.continuousLinearMapAt ℝ x
            (CovariantDerivative.leviCivitaConnection model M (coordinateFrame p j) x
              (coordinateFrame p i x))) k • EuclideanSpace.single k (1 : ℝ) := by
        simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr
            (τ.continuousLinearMapAt ℝ x
              (CovariantDerivative.leviCivitaConnection model M (coordinateFrame p j) x
                (coordinateFrame p i x)))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        exact congrArg (fun c : ℝ ↦ c • EuclideanSpace.single k (1 : ℝ))
          (covariantDerivative_coordinateChristoffel g p hz k i j)
  simp only [hΓ, Fin.sum_univ_two]

private theorem endomorphismCoordinates_section_connection
    (g : SmoothMetric M) (p : M) (X : ∀ y : M, TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M))
      ((extChartAt model p).symm z)) (v : Plane) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    let c := fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2
    τ.continuousLinearMapAt ℝ x
      (CovariantDerivative.leviCivitaConnection model M X x (τ.symmL ℝ x v)) =
      fderiv ℝ (c ∘ (extChartAt model p).symm) z v +
        endomorphismConnectionCoordinate g p z v (τ.continuousLinearMapAt ℝ x (X x)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  let c := fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have hτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  have hc := (τ.mdifferentiableAt_section_iff model X hτ).mp hX
  have h := covariantDerivative_coordinates τ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis X hτ hX
    (τ.symmL ℝ x v)
  have hΓ (i : Fin 2) : τ.linearMapAt ℝ x
      (CovariantDerivative.leviCivitaConnection model M (coordinateFrame p i) x
        (τ.symmL ℝ x v)) =
      endomorphismConnectionCoordinate g p z v (EuclideanSpace.single i 1) :=
    endomorphismCoordinates_connection_constant g p hz v (EuclideanSpace.single i 1)
  have hsum : (∑ i : Fin 2, (τ.linearMapAt ℝ x (X x)) i •
      τ.linearMapAt ℝ x
        (CovariantDerivative.leviCivitaConnection model M (coordinateFrame p i) x
          (τ.symmL ℝ x v))) =
      endomorphismConnectionCoordinate g p z v (τ.continuousLinearMapAt ℝ x (X x)) := by
    simp_rw [hΓ, ← map_smul]
    rw [← map_sum]
    congr 1
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      Trivialization.continuousLinearMapAt_apply] using
      (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (τ.continuousLinearMapAt ℝ x (X x))
  change τ.continuousLinearMapAt ℝ x
      (CovariantDerivative.leviCivitaConnection model M X x (τ.symmL ℝ x v)) = _
  rw [endomorphismCoordinates_fderiv_inverseChart p c hz hc]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
  change τ.linearMapAt ℝ x
      (CovariantDerivative.leviCivitaConnection model M X x (τ.symmL ℝ x v)) =
      mvfderiv model c x (τ.symmL ℝ x v) +
        ∑ i : Fin 2, (τ.linearMapAt ℝ x (X x)) i •
          τ.linearMapAt ℝ x
            (CovariantDerivative.leviCivitaConnection model M (coordinateFrame p i) x
              (τ.symmL ℝ x v)) at h
  rwa [hsum] at h

private theorem endomorphismCoordinates_differentiableAt (p : M)
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hU : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) y (U y))
      ((extChartAt model p).symm z)) :
    DifferentiableAt ℝ (endomorphismCoordinate p U) z := by
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) p
  have hx : (extChartAt model p).symm z ∈ e.baseSet := by
    simpa only [e, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
      extChartAt_source, mem_inter_iff, and_self] using (extChartAt model p).map_target hz
  have hc := (e.mdifferentiableAt_section_iff model U hx).mp hU
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) p z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  exact (hc.comp z (hi.mdifferentiableAt (by simp))).differentiableAt

/-- Genuine directional Fréchet derivative of canonical endomorphism coordinates. -/
theorem fderiv_endomorphismCoordinate (g : SmoothMetric M) (p : M)
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hU : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) y (U y))
      ((extChartAt model p).symm z)) (v : Plane) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    fderiv ℝ (endomorphismCoordinate p U) z v =
      inCoordinates Plane (TangentSpace model : M → Type _) Plane
        (TangentSpace model : M → Type _) p x p x
        (endomorphismDerivative U x (τ.symmL ℝ x v)) -
      (endomorphismConnectionCoordinate g p z v).comp (endomorphismCoordinate p U z) +
      (endomorphismCoordinate p U z).comp (endomorphismConnectionCoordinate g p z v) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have hτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  have hC := endomorphismCoordinates_differentiableAt p U hz hU
  apply ContinuousLinearMap.ext
  intro w
  let W : ∀ y : M, TangentSpace model y := fun y ↦ τ.symmL ℝ y w
  have hW := (endomorphismCoordinates_constant_smooth p w hx).mdifferentiableAt (by simp)
  have hUW := hU.clm_bundle_apply hW
  let c := fun y ↦ (τ (TotalSpace.mk' Plane y (U y (W y)))).2
  have heq : (fun t ↦ endomorphismCoordinate p U t w) =ᶠ[𝓝 z]
      c ∘ (extChartAt model p).symm := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with t ht
    have hbase : (extChartAt model p).symm t ∈ τ.baseSet := by
      simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt model p).map_target ht
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ τ hbase _
  have hdc : fderiv ℝ (c ∘ (extChartAt model p).symm) z v =
      fderiv ℝ (endomorphismCoordinate p U) z v w := by
    rw [← heq.fderiv_eq]
    rw [fderiv_clm_apply hC (differentiableAt_const w)]
    simp only [fderiv_const_apply, comp_zero, zero_add, flip_apply]
  have hsec := endomorphismCoordinates_section_connection g p
    (fun y ↦ U y (W y)) hz hUW v
  have hconn := endomorphismCoordinates_connection_constant g p hz v w
  have hDU := endomorphismDerivative_apply U hU W hW (τ.symmL ℝ x v)
  have hCw : endomorphismCoordinate p U z w = τ.continuousLinearMapAt ℝ x (U x (W x)) := rfl
  have hUconn : τ.continuousLinearMapAt ℝ x
      (U x (CovariantDerivative.leviCivitaConnection model M W x (τ.symmL ℝ x v))) =
      endomorphismCoordinate p U z (endomorphismConnectionCoordinate g p z v w) := by
    rw [← hconn]
    change τ.continuousLinearMapAt ℝ x (U x _) =
      τ.continuousLinearMapAt ℝ x
        (U x (τ.symmL ℝ x (τ.continuousLinearMapAt ℝ x _)))
    rw [τ.symmL_continuousLinearMapAt hτ]
  change fderiv ℝ (endomorphismCoordinate p U) z v w =
    τ.continuousLinearMapAt ℝ x (endomorphismDerivative U x (τ.symmL ℝ x v) (W x)) -
      endomorphismConnectionCoordinate g p z v (endomorphismCoordinate p U z w) +
      endomorphismCoordinate p U z (endomorphismConnectionCoordinate g p z v w)
  rw [hDU, map_sub, hUconn]
  change τ.continuousLinearMapAt ℝ x
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ U y (W y)) x
        (τ.symmL ℝ x v)) =
      fderiv ℝ (c ∘ (extChartAt model p).symm) z v +
        endomorphismConnectionCoordinate g p z v (τ.continuousLinearMapAt ℝ x (U x (W x)))
    at hsec
  rw [hdc, ← hCw] at hsec
  rw [hsec]
  module

/-- Literal canonical tangent endomorphism coordinates, without a target zero extension. -/
@[simp] theorem endomorphismCoordinate_apply (p : M)
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) (z w : Plane) :
    endomorphismCoordinate p U z w =
      (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z)
        (U ((extChartAt model p).symm z)
          ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
            ((extChartAt model p).symm z) w)) := rfl

@[simp] theorem endomorphismCoordinate_add (p : M)
    (U V : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) :
    endomorphismCoordinate p (U + V) = endomorphismCoordinate p U + endomorphismCoordinate p V := by
  funext z
  apply ContinuousLinearMap.ext
  intro w
  simp only [Pi.add_apply, endomorphismCoordinate_apply, add_apply, map_add]

@[simp] theorem endomorphismCoordinate_smul (p : M) (c : ℝ)
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) :
    endomorphismCoordinate p (c • U) = c • endomorphismCoordinate p U := by
  funext z
  apply ContinuousLinearMap.ext
  intro w
  simp only [Pi.smul_apply, endomorphismCoordinate_apply, smul_apply, map_smul]

/-- An actual smooth tangent Hom section has smooth raw coordinates on the true target. -/
theorem endomorphismCoordinate_contDiffOn (p : M)
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) y (U y))) :
    ContDiffOn ℝ ∞ (endomorphismCoordinate p U) (extChartAt model p).target := by
  intro z hz
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) p
  have hx : (extChartAt model p).symm z ∈ e.baseSet := by
    simpa only [e, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
      extChartAt_source, mem_inter_iff, and_self] using (extChartAt model p).map_target hz
  have hc := (e.contMDiffAt_section_iff (IB := model) (n := ∞) hx).mp
    (hU.contMDiffAt (x := (extChartAt model p).symm z))
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) p z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  exact (hc.comp z hi).contDiffAt.contDiffWithinAt

end CriticalPoint
