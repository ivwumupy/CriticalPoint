module

public import CriticalPoint.Geometry.EndomorphismScalarDivergence
public import CriticalPoint.Geometry.HessianDivergence
public import CriticalPoint.Geometry.RankOneDivergence
import CriticalPoint.Geometry.Hessian
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.Module

/-!
# Divergence of the smooth eigenfunction tensor numerator

For an actual smooth eigenfunction `u` of `-laplacian` with any real eigenvalue,
`endomorphismDivergence_eigenfunctionTensor` proves
`div(gradient u ⊗ gradient u - u hessian u) = -K u gradient u`
for the given metric, including at critical points. The tensor is the smooth
numerator `E P` from Gu–Yau, `critical-points.pdf`, §3.2, Proposition 3.3.
No positivity, Morse, regular-zero, compactness, or supplied tensor identity is
assumed. In particular, division by the energy is not used here.

Genuine Hom-bundle smoothness of the rank-one tensor and Hessian supplies all
covariant product and subtraction guards. Their actual divergence formulas,
self-adjointness of the Hessian, and differentiation of the global eigenfunction
equation cancel the Hessian and eigenvalue terms, leaving the curvature term.
This is the numerator identity only; the normalized auxiliary tensor and its
later quantitative estimates are separate results.
-/

@[expose] public section

open Bundle ContinuousLinearMap Filter Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance eigenfunctionTensorDivergenceMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma eigenfunctionTensor_rankOne_smooth
    (n : ∀ y : M, TangentSpace model y) {x : M}
    (hn : ContMDiffAt model model.tangent ∞ (fun y ↦ (n y : TangentBundle model M)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        ((innerSL ℝ (n y)).smulRight (n y))) x := by
  let Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ (innerSL ℝ (n y)).smulRight (n y)
  let e := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have htest (v : Plane) : ContMDiffAt model model ∞
      (fun y ↦ inCoordinates Plane (TangentSpace model : M → Type _) Plane
        (TangentSpace model : M → Type _) x y x y (Q y) v) x := by
    have hv : ContMDiffAt model (model.prod 𝓘(ℝ, Plane)) ∞
        (fun y : M ↦ TotalSpace.mk' Plane (E := fun _ : M ↦ Plane) y v) x := by
      rw [contMDiffAt_section]
      exact contMDiffAt_const
    have hZ := (e.contMDiffAt_symmL (n := ∞) hx).clm_bundle_apply hv
    have hQZ := (hn.inner_bundle hZ).smul_section hn
    have hc := (e.contMDiffAt_section_iff hx).mp hQZ
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    change e.continuousLinearMapAt ℝ y (Q y (e.symmL ℝ y v)) =
      (e ⟨y, Q y (e.symmL ℝ y v)⟩).2
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy _
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_clm_apply.mpr (fun v ↦ (htest v).continuousAt), ?_⟩
  apply contDiffWithinAt_clm_apply.mpr
  intro v
  exact (contMDiffAt_iff.mp (htest v)).2

private lemma eigenfunctionTensor_gradient_laplacian
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) :
    gradient (laplacian u) = fun y ↦ (-lam) • gradient u y := by
  have hpde : laplacian u = fun y ↦ (-lam) * u y := by
    funext y
    have h := congrArg Neg.neg (hu.2.2 y)
    simpa only [neg_neg, neg_mul] using h
  rw [hpde]
  funext x
  apply ext_inner_right ℝ
  intro w
  have hgrad : inner ℝ (gradient (fun y ↦ (-lam) * u y) x) w =
      mvfderiv model (fun y ↦ (-lam) * u y) x w := InnerProductSpace.toDual_symm_apply
  have hdu : inner ℝ (gradient u x) w = mvfderiv model u x w :=
    InnerProductSpace.toDual_symm_apply
  rw [hgrad, real_inner_smul_left, hdu,
    mvfderiv_fun_mul mdifferentiableAt_const (hu.1.mdifferentiableAt (by simp)),
    mvfderiv_const]
  simp only [add_apply, smul_apply, zero_apply, smul_eq_mul, mul_zero, add_zero]

private lemma eigenfunctionTensor_divergence_sub
    (Q R : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (hR : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (R y)) x) :
    endomorphismDivergence (Q - R) x = endomorphismDivergence Q x - endomorphismDivergence R x := by
  have hsub := mdifferentiableAt_sub_section hQ hR
  apply ext_inner_right ℝ
  intro w
  rw [inner_sub_left, inner_endomorphismDivergence, inner_endomorphismDivergence,
    inner_endomorphismDivergence]
  have hmaps : ((endomorphismDerivative (Q - R) x).flip w).toLinearMap =
      ((endomorphismDerivative Q x).flip w).toLinearMap -
        ((endomorphismDerivative R x).flip w).toLinearMap := by
    ext v
    let W : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane w
    have hW := FiberBundle.mdifferentiableAt_extend model Plane w
    have hWx : W x = w := FiberBundle.extend_apply_self Plane w
    have hQW := hQ.clm_bundle_apply hW
    have hRW := hR.clm_bundle_apply hW
    have heq : (fun y ↦ (Q - R) y (W y)) =
        (fun y ↦ Q y (W y)) + (-1 : ℝ) • (fun y ↦ R y (W y)) := by
      funext y
      change Q y (W y) - R y (W y) = Q y (W y) + (-1 : ℝ) • R y (W y)
      simp only [neg_one_smul, sub_eq_add_neg]
    change endomorphismDerivative (Q - R) x v w =
      endomorphismDerivative Q x v w - endomorphismDerivative R x v w
    rw [← hWx, endomorphismDerivative_apply (Q - R) hsub W hW v,
      endomorphismDerivative_apply Q hQ W hW v, endomorphismDerivative_apply R hR W hW v,
      heq, (∇).isCovariantDerivativeOnUniv.add hQW
        (hRW.smul_const_section (a := (-1 : ℝ))),
      (∇).isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hRW]
    change (∇ (fun y ↦ Q y (W y)) x v + (-1 : ℝ) • ∇ (fun y ↦ R y (W y)) x v) -
      (Q x (∇ W x v) - R x (∇ W x v)) =
        (∇ (fun y ↦ Q y (W y)) x v - Q x (∇ W x v)) -
          (∇ (fun y ↦ R y (W y)) x v - R x (∇ W x v))
    simp only [neg_one_smul]
    abel
  rw [hmaps, map_sub]

/-- The actual smooth numerator of the auxiliary eigenfunction tensor has
curvature divergence at every point, with no sign restriction on the eigenvalue. -/
theorem endomorphismDivergence_eigenfunctionTensor
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) (x : M) :
    endomorphismDivergence
      (fun y ↦ (innerSL ℝ (gradient u y)).smulRight (gradient u y) - u y • hessian u y) x =
      -(gaussianCurvature x * u x) • gradient u x := by
  let Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ (innerSL ℝ (gradient u y)).smulRight (gradient u y)
  have hG := gradient_contMDiff u hu.1 x
  have hQ := (eigenfunctionTensor_rankOne_smooth (gradient u) hG).mdifferentiableAt (by simp)
  have hH := (hessian_contMDiff u hu.1 x).mdifferentiableAt (by simp)
  have huH := (hu.1.mdifferentiableAt (x := x) (by simp)).smul_section hH
  have hscalar := endomorphismDivergence_smul u (hessian u)
    (hu.1.mdifferentiableAt (x := x) (by simp)) hH
  have hrep : ∀ᶠ y in 𝓝 x, ∀ z, Q y z = inner ℝ (gradient u y) z • gradient u y :=
    Filter.Eventually.of_forall (fun _ _ ↦ rfl)
  have hrank := endomorphismDivergence_rankOne Q (gradient u) hQ
    (hG.mdifferentiableAt (by simp)) hrep
  have hAdj : (hessian u x).adjoint (gradient u x) = hessian u x (gradient u x) := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, hessian_inner_comm u hu.1]
  change endomorphismDivergence (Q - (fun y ↦ u y • hessian u y)) x = _
  rw [eigenfunctionTensor_divergence_sub Q (fun y ↦ u y • hessian u y) hQ huH,
    hrank, hscalar, endomorphismDivergence_hessian u hu.1 x, hAdj]
  change laplacian u x • gradient u x + hessian u x (gradient u x) -
    (u x • (gradient (laplacian u) x + gaussianCurvature x • gradient u x) +
      hessian u x (gradient u x)) = _
  rw [eigenfunctionTensor_gradient_laplacian u lam hu]
  have hpde : laplacian u x = (-lam) * u x := by
    have h := congrArg Neg.neg (hu.2.2 x)
    simpa only [neg_neg, neg_mul] using h
  rw [hpde]
  module

end CriticalPoint
