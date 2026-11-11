module

public import CriticalPoint.Geometry.GradientProjectionDivergence
import CriticalPoint.Geometry.HessianSmoothness
import CriticalPoint.Algebra.EndomorphismHessian
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact difference between the actual auxiliary tensor and gradient projection

The actual normalized auxiliary tensor is
`P = E⁻¹ • (grad u ⊗ grad u - u • hessian u)`.
No previous normalized geometric P existed: the existing numerator-divergence
module computes only the literal unnormalized numerator. The definition here
uses the unchanged actual metric, Levi-Civita Hessian and energy, with ordinary
totalized real inversion. It is smooth wherever the energy is nonzero,
self-adjoint for smooth u, and has trace one for an actual eigenfunction there.

At each noncritical point of a smooth eigenfunction with positive energy, the
principal theorem proves both identities
`HS²(P-Q) = u²/(2*‖grad u‖²) * ‖grad(log E)‖²` and
`(P-Q)(grad(log E)) = -u*‖grad(log E)‖²/(2*‖grad u‖²) • grad u`.
The Hilbert–Schmidt squared norm is the sum of squared vector norms over any
actual-metric orthonormal basis, not the continuous-linear-map operator norm.
No Morse, compactness, eigenvalue positivity, normalization, or global
regular-zero hypothesis is required for these pointwise identities.

Set `D=P-Q`. Actual Hessian symmetry and the eigenfunction trace equation make
D self-adjoint and trace-free. The genuine energy-gradient formula and logarithm
chain rule give `D(grad u)=-(u/2) • grad(log E)`. The imported intrinsic
two-dimensional Cayley–Hamilton identity implies `D²=c id`. Pairing this identity
with a vector yields `‖D z‖²=c*‖z‖²`, and summing over an orthonormal basis gives
`HS²(D)=2c`. Evaluating at the nonzero gradient proves the norm identity; applying
D once more proves the action identity. The `u=0` case is handled directly,
without dividing by a possibly zero function value.

Source: Gu–Yau, `critical-points.pdf`, Proposition 3.4, p. 9. The normalized
tensor divergence and eigenfunction-uniform weighted estimates are separate
results, not premises of the pointwise calculation.
-/

@[expose] public section

open Bundle ContinuousLinearMap Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- The actual normalized auxiliary tensor of Gu–Yau §3.2, with the minus
Hessian numerator and the unchanged actual energy. -/
def auxiliaryTensor (u : M → ℝ) (lam : ℝ) (x : M) :
    TangentSpace model x →L[ℝ] TangentSpace model x :=
  (energy lam (u x) (gradient u x))⁻¹ •
    ((innerSL ℝ (gradient u x)).smulRight (gradient u x) - u x • hessian u x)

private lemma rankOne_hom_smooth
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

/-- Actual Hom-bundle smoothness wherever the actual energy is nonzero. -/
theorem auxiliaryTensor_contMDiffAt (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M}
    (hEne : energy lam (u x) (gradient u x) ≠ 0) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        (auxiliaryTensor u lam y)) x :=
  ((energy_contMDiff u hu lam x).inv₀ hEne).smul_section
    ((rankOne_hom_smooth (gradient u) (gradient_contMDiff u hu x)).sub_section
      ((hu x).smul_section (hessian_contMDiff u hu x)))

/-- The actual auxiliary tensor is self-adjoint for every smooth function. -/
theorem auxiliaryTensor_adjoint (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    (auxiliaryTensor u lam x).adjoint = auxiliaryTensor u lam x := by
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [auxiliaryTensor, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_smul_right, inner_sub_right, inner_sub_left,
    real_inner_smul_left]
  rw [hessian_inner_comm u hu x, real_inner_comm (gradient u x) v]
  ring

/-- The normalized auxiliary tensor of an actual eigenfunction has trace one. -/
theorem trace_auxiliaryTensor (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam) {x : M}
    (hEne : energy lam (u x) (gradient u x) ≠ 0) :
    LinearMap.trace ℝ (TangentSpace model x) (auxiliaryTensor u lam x).toLinearMap = 1 := by
  have hpde : LinearMap.trace ℝ (TangentSpace model x) (hessian u x).toLinearMap = -lam * u x := by
    change laplacian u x = -lam * u x
    linarith [hu.2.2 x]
  change LinearMap.trace ℝ (TangentSpace model x)
    ((energy lam (u x) (gradient u x))⁻¹ •
      ((innerSL ℝ (gradient u x)).toLinearMap.smulRight (gradient u x) -
        u x • (hessian u x).toLinearMap)) = 1
  rw [map_smul, map_sub, map_smul, LinearMap.trace_smulRight, hpde]
  change (energy lam (u x) (gradient u x))⁻¹ *
    (inner ℝ (gradient u x) (gradient u x) - u x * (-lam * u x)) = 1
  rw [real_inner_self_eq_norm_sq]
  have he : ‖gradient u x‖ ^ 2 - u x * (-lam * u x) = energy lam (u x) (gradient u x) := by
    simp only [energy]; ring
  rw [he, inv_mul_cancel₀ hEne]

private lemma log_energy_gradient (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M}
    (hEpos : 0 < energy lam (u x) (gradient u x)) :
    gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x =
      (energy lam (u x) (gradient u x))⁻¹ •
        gradient (fun y ↦ energy lam (u y) (gradient u y)) x := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  have hE := energy_contMDiff u hu lam
  apply ext_inner_right ℝ
  intro v
  have hleft : inner ℝ (gradient (fun y ↦ Real.log (E y)) x) v =
      mvfderiv model (fun y ↦ Real.log (E y)) x v := InnerProductSpace.toDual_symm_apply
  have hright : inner ℝ (gradient E x) v = mvfderiv model E x v :=
    InnerProductSpace.toDual_symm_apply
  rw [hleft, real_inner_smul_left, hright]
  change mvfderiv model (Real.log ∘ E) x v = _
  rw [mvfderiv_comp x (Real.hasDerivAt_log hEpos.ne').differentiableAt.mdifferentiableAt
    ((hE x).mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ Real.log (E x) (mvfderiv model E x v) = _
  rw [(Real.hasDerivAt_log hEpos.ne').hasFDerivAt.fderiv]
  change mvfderiv model E x v * (E x)⁻¹ = (E x)⁻¹ * mvfderiv model E x v
  ring

private lemma difference_gradient (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam) {x : M}
    (hx : x ∉ criticalSet u) (hEpos : 0 < energy lam (u x) (gradient u x)) :
    (auxiliaryTensor u lam x - gradientProjection u x) (gradient u x) =
      (-(u x) / 2) • gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x := by
  rw [sub_apply, gradientProjection_gradient u hx,
    log_energy_gradient u lam hu.1 hEpos, gradient_energy u hu.1 lam x]
  apply ext_inner_right ℝ
  intro v
  simp only [auxiliaryTensor, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, smul_smul]
  have hEne := hEpos.ne'
  simp only [energy] at hEne ⊢
  field_simp [hEne]
  ring

private lemma tracefree_square_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (D : E →L[ℝ] E)
    (hsym : ∀ v w, inner ℝ (D v) w = inner ℝ v (D w))
    (htrace : LinearMap.trace ℝ E D.toLinearMap = 0)
    (b : OrthonormalBasis (Fin 2) ℝ E) :
    ∃ c : ℝ, (∀ v, D (D v) = c • v) ∧
      (∀ v, ‖D v‖ ^ 2 = c * ‖v‖ ^ 2) ∧ (∑ i, ‖D (b i)‖ ^ 2) = 2 * c := by
  let c : ℝ := -LinearMap.det D.toLinearMap
  have hsq (v : E) : D (D v) = c • v := by
    have h := shifted_endomorphism_comp hdim D.toLinearMap 0 0 (by simpa using htrace)
    have hp := congrArg (fun A : E →ₗ[ℝ] E ↦ A v) h
    simp only [zero_mul, zero_smul, add_zero, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply] at hp
    exact hp
  have hnorm (v : E) : ‖D v‖ ^ 2 = c * ‖v‖ ^ 2 := by
    calc
      _ = inner ℝ (D v) (D v) := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ v (D (D v)) := hsym v (D v)
      _ = _ := by rw [hsq, real_inner_smul_right, real_inner_self_eq_norm_sq]
  refine ⟨c, hsq, hnorm, ?_⟩
  simp only [Fin.sum_univ_two, hnorm, b.orthonormal.1, one_pow, mul_one]
  ring

/-- Both exact actual-geometric identities of Gu–Yau Proposition 3.4. The
explicit orthonormal-basis sum is the squared Hilbert–Schmidt norm. -/
theorem auxiliaryTensor_sub_gradientProjection_identities
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) {x : M}
    (hx : x ∉ criticalSet u) (hEpos : 0 < energy lam (u x) (gradient u x))
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    (∑ i, ‖(auxiliaryTensor u lam x - gradientProjection u x) (b i)‖ ^ 2) =
      (u x) ^ 2 / (2 * ‖gradient u x‖ ^ 2) *
        ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖ ^ 2 ∧
    (auxiliaryTensor u lam x - gradientProjection u x)
        (gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x) =
      (-(u x) * ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖ ^ 2 /
        (2 * ‖gradient u x‖ ^ 2)) • gradient u x := by
  let D := auxiliaryTensor u lam x - gradientProjection u x
  let g := gradient u x
  let v := gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x
  have hg : g ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  have ha : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hsym (a b : TangentSpace model x) : inner ℝ (D a) b = inner ℝ a (D b) := by
    have hAdj : D.adjoint = D := by
      simp only [D, map_sub, auxiliaryTensor_adjoint u lam hu.1 x, gradientProjection_adjoint]
    rw [← ContinuousLinearMap.adjoint_inner_right, hAdj]
  have htrace : LinearMap.trace ℝ (TangentSpace model x) D.toLinearMap = 0 := by
    simp only [D, ContinuousLinearMap.toLinearMap_sub, map_sub,
      trace_auxiliaryTensor u lam hu hEpos.ne', trace_gradientProjection u hx, sub_self]
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  obtain ⟨c, hsq, hnorm, hHS⟩ := tracefree_square_norm hdim D hsym htrace b
  have hDg : D g = (-(u x) / 2) • v := difference_gradient u lam hu hx hEpos
  have hcg : c * ‖g‖ ^ 2 = (u x) ^ 2 / 4 * ‖v‖ ^ 2 := by
    rw [← hnorm, hDg, norm_smul]
    simp only [mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  constructor
  · change (∑ i, ‖D (b i)‖ ^ 2) = (u x) ^ 2 / (2 * ‖g‖ ^ 2) * ‖v‖ ^ 2
    rw [hHS]
    field_simp [ha]
    nlinarith [hcg]
  · change D v = (-(u x) * ‖v‖ ^ 2 / (2 * ‖g‖ ^ 2)) • g
    by_cases hu0 : u x = 0
    · have hD0 : D = 0 := by
        simp only [D, auxiliaryTensor, gradientProjection, hu0, energy,
          zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_smul, sub_zero, sub_self]
      simp only [hD0, zero_apply, hu0, neg_zero, zero_mul, zero_div, zero_smul]
    · have hDv : (-(u x) / 2) • D v = c • g := by
        have h := congrArg D hDg
        rw [hsq, map_smul] at h
        exact h.symm
      calc
        D v = (-2 / u x) • ((-(u x) / 2) • D v) := by
          rw [smul_smul]
          have hmul : (-2 / u x) * (-(u x) / 2) = 1 := by field_simp
          rw [hmul, one_smul]
        _ = ((-2 / u x) * c) • g := by rw [hDv, smul_smul]
        _ = _ := by
          congr 1
          field_simp [ha, hu0]
          nlinarith [hcg]

end CriticalPoint
