module

public import CriticalPoint.Geometry.EndomorphismDerivative
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic.Abel

/-!
# Trace commutes with the actual endomorphism covariant derivative

For a tangent endomorphism field differentiable at a point in the actual Hom
bundle, the trace of its Levi-Civita covariant derivative in any tangent
direction equals the scalar directional derivative of its trace. Only this
first-order, pointwise differentiability is required; the ambient metric and
all tangent-bundle structures are unchanged.

In a smooth local frame, apply the connection's finite additivity and Leibniz
rule to the finite coefficient expansion of the endomorphism on each frame
section. Connection locality permits this expansion, which holds only near
the point. The coefficients are differentiable at the point by the genuine
Hom-bundle and local-frame APIs. The resulting expression is the derivative
of the coefficient matrix plus a commutator with the matrix of actual frame
derivatives. Basis-invariance of trace and `trace(AB) = trace(BA)` cancel that
commutator; differentiating the diagonal sum gives the asserted scalar rule.

This is the trace-contraction prerequisite for the Hessian divergence and
Bochner calculus used in Gu–Yau, `critical-points.pdf`, §2. It uses the actual
`endomorphismDerivative_apply`, not an assumed Hom connection or trace rule.
-/

@[expose] public section

open Bundle FiberBundle Filter Module
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance endomorphismTraceMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma leviCivita_sum_apply {ι : Type*} {s : Finset ι} {x : M}
    (V : ι → ∀ y : M, TangentSpace model y)
    (hV : ∀ i ∈ s, MDifferentiableAt model model.tangent
      (fun y ↦ (V i y : TangentBundle model M)) x)
    (X₀ : TangentSpace model x) :
    ∇ (fun y ↦ ∑ i ∈ s, V i y) x X₀ = ∑ i ∈ s, ∇ (V i) x X₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A X₀)
        ((∇).isCovariantDerivativeOnUniv.zero (x := x))
  | insert i s hi ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp] at hV
      simp only [Finset.sum_insert hi, ← ih hV.2]
      exact congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A X₀)
        ((∇).isCovariantDerivativeOnUniv.add hV.1 (.sum_section hV.2))

omit [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma scalar_mvfderiv_sum_apply {ι : Type*} {s : Finset ι} {x : M}
    (f : ι → M → ℝ)
    (hf : ∀ i ∈ s, MDifferentiableAt model 𝓘(ℝ, ℝ) (f i) x)
    (X₀ : TangentSpace model x) :
    mvfderiv model (fun y ↦ ∑ i ∈ s, f i y) x X₀ =
      ∑ i ∈ s, mvfderiv model (f i) x X₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mvfderiv_const, zero_apply]
  | insert i s hi ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp] at hf
      simp only [Finset.sum_insert hi]
      have hsum : MDifferentiableAt model 𝓘(ℝ, ℝ) (fun y ↦ ∑ j ∈ s, f j y) x := by
        simpa only [← Finset.sum_apply] using MDifferentiableAt.sum hf.2
      rw [mvfderiv_fun_add hf.1 hsum, add_apply, ih hf.2]

/-- Trace commutes with the actual induced covariant derivative at every
point where the endomorphism field is differentiable in the tangent Hom bundle. -/
theorem trace_endomorphismDerivative
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (X₀ : TangentSpace model x) :
    LinearMap.trace ℝ (TangentSpace model x)
      ((endomorphismDerivative Q x X₀).toLinearMap) =
    mvfderiv model
      (fun y ↦ LinearMap.trace ℝ (TangentSpace model y) (Q y).toLinearMap) x X₀ := by
  classical
  let t := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
  let b := Basis.ofVectorSpace ℝ Plane
  let s := t.localFrame b
  let c := t.localFrameCoeff model b
  let bx := t.basisAt b hx
  have hsb (i) : s i x = bx i := t.localFrame_apply_of_mem_baseSet b hx
  have hc (i) (v : TangentSpace model x) : c i x v = bx.repr v i := by
    simpa only [FiberBundle.extend_apply_self] using
      t.localFrameCoeff_apply_of_mem_baseSet (I := model) b hx (FiberBundle.extend Plane v) i
  have hs (i) : MDifferentiableAt model model.tangent
      (fun y ↦ (s i y : TangentBundle model M)) x :=
    (contMDiffAt_localFrame_of_mem ∞ t b i hx).mdifferentiableAt (by simp)
  let a (i j) : M → ℝ := fun y ↦ c i y (Q y (s j y))
  have ha (i j) : MDifferentiableAt model 𝓘(ℝ, ℝ) (a i j) x :=
    mdifferentiableAt_localFrameCoeff b hx (hQ.clm_bundle_apply (hs j)) i
  let Γ : Module.End ℝ (TangentSpace model x) :=
    bx.constr ℝ (fun i ↦ ∇ (s i) x X₀)
  have hΓ (v : TangentSpace model x) :
      Γ v = ∑ i, c i x v • ∇ (s i) x X₀ := by
    simp only [Γ, Basis.constr_apply_fintype, Basis.equivFun_apply, hc]
  have hΓs (i) : Γ (s i x) = ∇ (s i) x X₀ := by
    rw [hsb]
    exact bx.constr_basis ℝ _ i
  let L : Module.End ℝ (TangentSpace model x) :=
    bx.constr ℝ (fun j ↦ ∑ i, mvfderiv model (a i j) x X₀ • bx i)
  have hLs (j) : L (s j x) = ∑ i, mvfderiv model (a i j) x X₀ • s i x := by
    rw [hsb]
    simp only [L, Basis.constr_basis, hsb]
  have hcov (j) :
      ∇ (fun y ↦ Q y (s j y)) x X₀ =
        ∑ i, (a i j x • ∇ (s i) x X₀ + mvfderiv model (a i j) x X₀ • s i x) := by
    have hsum : MDifferentiableAt model model.tangent
        (fun y ↦ ((∑ i, a i j y • s i y : TangentSpace model y) : TangentBundle model M)) x :=
      .sum_section fun i _ ↦ (ha i j).smul_section (hs i)
    have heq : ∀ᶠ y in 𝓝 x, Q y (s j y) = ∑ i, a i j y • s i y :=
      t.eventually_eq_localFrame_sum_coeff_smul b hx
    have hcong := (∇).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hQ.clm_bundle_apply (hs j)) hsum (by simp) heq
    rw [hcong, leviCivita_sum_apply (s := Finset.univ)
      (fun i y ↦ a i j y • s i y) (fun i _ ↦ (ha i j).smul_section (hs i)) X₀]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Pi.smul_def', add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply] using
      congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A X₀)
        ((∇).isCovariantDerivativeOnUniv.leibniz (hs i) (ha i j))
  have hD : (endomorphismDerivative Q x X₀).toLinearMap =
      L + Γ * (Q x).toLinearMap - (Q x).toLinearMap * Γ := by
    apply bx.ext
    intro j
    rw [← hsb j]
    change endomorphismDerivative Q x X₀ (s j x) =
      L (s j x) + Γ (Q x (s j x)) - Q x (Γ (s j x))
    rw [endomorphismDerivative_apply Q hQ (s j) (hs j) X₀,
      hcov j, hLs j, hΓ (Q x (s j x)), hΓs j]
    simp only [Finset.sum_add_distrib, a]
    abel
  have htraceL : LinearMap.trace ℝ (TangentSpace model x) L =
      ∑ i, mvfderiv model (a i i) x X₀ := by
    rw [LinearMap.trace_eq_matrix_trace ℝ bx]
    simp [Matrix.trace, LinearMap.toMatrix_apply, L, Finsupp.single_apply]
  have htraceD : LinearMap.trace ℝ (TangentSpace model x)
      ((endomorphismDerivative Q x X₀).toLinearMap) =
        ∑ i, mvfderiv model (a i i) x X₀ := by
    rw [hD, map_sub, map_add,
      LinearMap.trace_mul_comm ℝ Γ (Q x).toLinearMap, add_sub_cancel_right, htraceL]
  have htrace : (fun y ↦ LinearMap.trace ℝ (TangentSpace model y) (Q y).toLinearMap)
      =ᶠ[𝓝 x] (fun y ↦ ∑ i, a i i y) := by
    filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
    rw [LinearMap.trace_eq_matrix_trace ℝ (t.basisAt b hy)]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (t.basisAt b hy).repr (Q y (t.basisAt b hy i)) i = a i i y
    rw [← t.localFrame_apply_of_mem_baseSet b hy]
    exact (t.localFrameCoeff_apply_of_mem_baseSet (I := model) b hy
      (fun z ↦ Q z (s i z)) i).symm
  have hdtrace : mvfderiv model
      (fun y ↦ LinearMap.trace ℝ (TangentSpace model y) (Q y).toLinearMap) x =
      mvfderiv model (fun y ↦ ∑ i, a i i y) x := by
    unfold mvfderiv
    rw [htrace.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))]
    rfl
  rw [hdtrace, scalar_mvfderiv_sum_apply (s := Finset.univ)
    (fun i ↦ a i i) (fun i _ ↦ ha i i) X₀]
  exact htraceD

end CriticalPoint
