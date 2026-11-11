module

public import CriticalPoint.Geometry.SectionDerivativeAtZero
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The actual real chart derivative at a zero section

A tangent section that is manifold-differentiable at `x` and vanishes there
has a genuine real Fréchet derivative in the canonical recentered chart.
If `τ` is the canonical tangent trivialization, `e` its continuous linear
equivalence at `x`, and `z0 = extChartAt model x x`, the literal coordinate
field at `z + z0` has derivative `e ∘ (∇ X x) ∘ e⁻¹` at the origin.
The original metric and tangent norms are retained. In particular, `e` is
not assumed isometric, and no normal/parallel frame, stronger section
regularity, or supplied coordinate-derivative law is used.

The actual zero-section coordinate formula gives the manifold derivative.
Compose with the actual inverse chart and only then pass between normed
model spaces to a real derivative. The native inverse tangent-trivialization
identity identifies the inverse-chart derivative; its within-set is the
whole model space here. The canonical `fromTangentSpace` maps are kept in
this comparison. Finally, transport the actual inverse-center identity
through the dependent fiber and differentiate a genuine real translation.

Source: Gu–Yau, `critical-points.pdf`, Proposition 2.2. This is the real
coordinate input for Morse-zero isolation and the energy-gradient local
model. Actual consumers give the conjugated intrinsic Hessian, its unchanged
determinant, and the energy coefficient `(-2 * det Hess) • id`. No geodesic
normal coordinates, isometric coordinate identification, or weighted
Riemannian boundary-flux conclusion is asserted.
-/

@[expose] public section

open Bundle FiberBundle Module
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance sectionChartDerivativeMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private theorem section_coordinate_chart_pullback
    (p : M) {z : Plane} (hz : z ∈ (extChartAt model p).target)
    (τ : Trivialization Plane
      (TotalSpace.proj : TotalSpace Plane (TangentSpace model : M → Type _) → M))
    [MemTrivializationAtlas τ] (X : ∀ y : M, TangentSpace model y)
    (hτ : (extChartAt model p).symm z ∈ τ.baseSet)
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M))
      ((extChartAt model p).symm z))
    (hzero : X ((extChartAt model p).symm z) = 0) :
    HasFDerivAt
      (fun t : Plane ↦ (τ (TotalSpace.mk' Plane ((extChartAt model p).symm t)
        (X ((extChartAt model p).symm t)))).2)
      (((τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z)).comp
        (∇ X ((extChartAt model p).symm z))).comp
          ((mfderiv model model (extChartAt model p).symm z).comp
            (NormedSpace.fromTangentSpace z).symm.toContinuousLinearMap)) z := by
  have hc := (τ.mdifferentiableAt_section_iff model X hτ).mp hX
  have hi : MDifferentiableAt model model (extChartAt model p).symm z := by
    simpa [model, mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extChartAt_symm (I := model) hz
  have hd : mfderiv model model
      (fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2) ((extChartAt model p).symm z) =
      (τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z)).comp
        (∇ X ((extChartAt model p).symm z)) := by
    ext v
    exact mfderiv_coordinates_eq_covariantDerivative_of_eq_zero τ X hτ hX hzero v
  have h := hc.hasMFDerivAt.comp z hi.hasMFDerivAt
  rw [hd] at h
  apply h.hasFDerivAt.congr_fderiv
  ext v
  rfl

private theorem section_coordinate_chart_conjugacy
    (p : M) {z : Plane} (hz : z ∈ (extChartAt model p).target)
    (X : ∀ y : M, TangentSpace model y)
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M))
      ((extChartAt model p).symm z))
    (hzero : X ((extChartAt model p).symm z) = 0) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let hx : (extChartAt model p).symm z ∈ τ.baseSet := by
      simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt model p).map_target hz
    let e := τ.continuousLinearEquivAt ℝ ((extChartAt model p).symm z) hx
    HasFDerivAt
      (fun t : Plane ↦ (τ (TotalSpace.mk' Plane ((extChartAt model p).symm t)
        (X ((extChartAt model p).symm t)))).2)
      ((e : TangentSpace model ((extChartAt model p).symm z) →L[ℝ] Plane).comp
        ((∇ X ((extChartAt model p).symm z)).comp e.symm.toContinuousLinearMap)) z := by
  dsimp only
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hx : (extChartAt model p).symm z ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  have h := section_coordinate_chart_pullback p hz τ X hx hX hzero
  have hi : τ.symmL ℝ ((extChartAt model p).symm z) =
      (mfderiv model model (extChartAt model p).symm z).comp
        (NormedSpace.fromTangentSpace z).symm.toContinuousLinearMap := by
    have hn := TangentBundle.symmL_trivializationAt (I := model) hx
    simp only [τ] at *
    rw [(extChartAt model p).right_inv hz] at hn
    have hn' : τ.symmL ℝ ((extChartAt model p).symm z) =
        mfderiv model model (extChartAt model p).symm z := by simpa [model] using hn
    rw [hn']
    ext v
    rfl
  apply h.congr_fderiv
  rw [τ.coe_continuousLinearEquivAt_eq' hx,
    τ.symm_continuousLinearEquivAt_eq' hx, hi]
  rfl

private theorem section_coordinate_chart_conjugacy_at_point
    (p y : M) {z : Plane} (hz : z ∈ (extChartAt model p).target)
    (hy : (extChartAt model p).symm z = y) (X : ∀ q : M, TangentSpace model q)
    (hX : MDifferentiableAt model model.tangent (fun q ↦ (X q : TangentBundle model M)) y)
    (hzero : X y = 0) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let hx : y ∈ τ.baseSet := by
      rw [← hy]
      simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt model p).map_target hz
    let e := τ.continuousLinearEquivAt ℝ y hx
    HasFDerivAt
      (fun t : Plane ↦ (τ (TotalSpace.mk' Plane ((extChartAt model p).symm t)
        (X ((extChartAt model p).symm t)))).2)
      (e.toContinuousLinearMap.comp ((∇ X y).comp e.symm.toContinuousLinearMap)) z := by
  subst y
  exact section_coordinate_chart_conjugacy p hz X hX hzero

private theorem recenter_section_hasFDerivAt
    {F : Plane → Plane} {L : Plane →L[ℝ] Plane} {z : Plane}
    (h : HasFDerivAt F L z) : HasFDerivAt (fun v : Plane ↦ F (v + z)) L 0 := by
  have h' : HasFDerivAt F L (z + (0 : Plane)) := by simpa only [add_zero] using h
  have hs : HasFDerivAt (fun v : Plane ↦ F (z + v)) L 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      h'.comp (0 : Plane) ((hasFDerivAt_id (0 : Plane)).const_add z)
  convert hs using 1
  funext v
  rw [add_comm]

/-- Real differentiation of the actual recentered section at a zero gives
canonical-trivialization conjugacy of the actual Levi-Civita derivative. -/
theorem hasFDerivAt_recentered_section_of_eq_zero
    (X : ∀ y : M, TangentSpace model y) {x : M}
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M)) x)
    (hzero : X x = 0) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) x
    let hx : x ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
    let e := τ.continuousLinearEquivAt ℝ x hx
    let z0 := extChartAt model x x
    HasFDerivAt
      (fun z : Plane ↦ (τ (TotalSpace.mk' Plane ((extChartAt model x).symm (z + z0))
        (X ((extChartAt model x).symm (z + z0))))).2)
      (e.toContinuousLinearMap.comp ((∇ X x).comp e.symm.toContinuousLinearMap))
      (0 : Plane) := by
  dsimp only
  have hz := mem_extChartAt_target (I := model) x
  have h := section_coordinate_chart_conjugacy_at_point x x hz
    (extChartAt_to_inv (I := model) x) X hX hzero
  dsimp only at h
  exact recenter_section_hasFDerivAt h

end CriticalPoint
