module

public import CriticalPoint.Geometry.EndomorphismDivergence
public import CriticalPoint.Geometry.GaussianCurvature
public import CriticalPoint.Geometry.RiemannianVolume
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CriticalPoint.Geometry.EndomorphismTraceSmoothness
import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import CriticalPoint.Geometry.EndomorphismCurvature
import CriticalPoint.Geometry.EndomorphismDerivativeMetric
import CriticalPoint.Geometry.EndomorphismTrace
import CriticalPoint.Geometry.EndomorphismProductDivergence
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import CriticalPoint.Geometry.RiemannianDivergence
import CriticalPoint.Geometry.Gradient
import CriticalPoint.Geometry.HessianSmoothness
import CriticalPoint.Geometry.NormalExtension
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The tracefree surface coercive identity

For every smooth self-adjoint trace-zero tangent endomorphism `U` on a compact
Hausdorff smooth Borel surface, the principal theorem proves the actual identity
`2 ∫ |div U|² = ∫ |DU|² + 2 ∫ K |U|²`. All derivatives, curvature and volume use
the given smooth metric and its genuine Levi-Civita connection. The squared norms
are Hilbert–Schmidt contractions, written as sums in an arbitrary actual metric
orthonormal-basis family; no regularity of that family is assumed.

The proof first establishes smoothness and product rules for the actual induced
derivative and its divergence. Genuine local extensions with zero covariant first
jet allow the second-derivative contractions to be computed at a point. The
endomorphism curvature commutator and the two-dimensional tracefree symmetric
matrix form give the curvature term with the standard positive Gauss sign.
For `f = tr(U²)` and `V = U(div U)` the resulting pointwise identity is
`2 div V = 2 |div U|² + (1/2) Δf - |DU|² - 2 K |U|²`. Integrating the two actual
smooth divergences gives the theorem. The contractions reduce to intrinsic smooth
scalars, proving all required integrability independently of the chosen bases.

Source: Gu–Yau, `critical-points.pdf`, Theorem 3.6, the identity cited from
[5, Proposition 3.2]. This is the smooth identity underlying H1 coercivity; Sobolev
completion, Lax–Milgram and elliptic correction estimates are separate results.
-/

@[expose] public section

open Bundle Filter ContinuousLinearMap MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma tracefree_matrix (b : OrthonormalBasis (Fin 2) ℝ E)
    (U : E →L[ℝ] E)
    (hsym : ∀ v w, inner ℝ (U v) w = inner ℝ v (U w))
    (htr : LinearMap.trace ℝ E U.toLinearMap = 0) :
    U (b 0) = inner ℝ (b 0) (U (b 0)) • b 0 + inner ℝ (b 0) (U (b 1)) • b 1 ∧
    U (b 1) = inner ℝ (b 0) (U (b 1)) • b 0 - inner ℝ (b 0) (U (b 0)) • b 1 := by
  have ht := LinearMap.trace_eq_sum_inner U.toLinearMap b
  simp only [Fin.sum_univ_two, coe_coe] at ht
  have h01 : inner ℝ (b 1) (U (b 0)) = inner ℝ (b 0) (U (b 1)) := by
    rw [← hsym, real_inner_comm]
  have ht11 : inner ℝ (b 1) (U (b 1)) = -inner ℝ (b 0) (U (b 0)) := by linarith
  constructor
  · simpa only [Fin.sum_univ_two, b.repr_apply_apply, h01] using (b.sum_repr (U (b 0))).symm
  · simpa only [Fin.sum_univ_two, b.repr_apply_apply, ht11, neg_smul, sub_eq_add_neg]
      using (b.sum_repr (U (b 1))).symm

private lemma square_trace (b : OrthonormalBasis (Fin 2) ℝ E)
    (U : E →L[ℝ] E) (hsym : ∀ v w, inner ℝ (U v) w = inner ℝ v (U w)) :
    LinearMap.trace ℝ E (U.comp U).toLinearMap = ∑ i, ‖U (b i)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (U (U (b i))) = ‖U (b i)‖ ^ 2
  rw [← hsym]
  exact real_inner_self_eq_norm_sq _

private lemma mixed_curvature (b : OrthonormalBasis (Fin 2) ℝ E)
    (U : E →L[ℝ] E) (H : Fin 2 → Fin 2 → E →L[ℝ] E) (K : ℝ)
    (hU : ∀ v w, inner ℝ (U v) w = inner ℝ v (U w))
    (htU : LinearMap.trace ℝ E U.toLinearMap = 0)
    (hH : ∀ i j v w, inner ℝ (H i j v) w = inner ℝ v (H i j w))
    (htH : ∀ i j, LinearMap.trace ℝ E (H i j).toLinearMap = 0)
    (hcomm : ∀ v, H 0 1 v - H 1 0 v = K •
      (inner ℝ (b 1) (U v) • b 0 - inner ℝ (b 0) (U v) • b 1 -
        U (inner ℝ (b 1) v • b 0 - inner ℝ (b 0) v • b 1))) :
    2 * (∑ i, ∑ j, inner ℝ (U (b i)) (H i j (b j))) =
      (∑ i, LinearMap.trace ℝ E ((U.comp (H i i)).toLinearMap)) -
        2 * K * LinearMap.trace ℝ E (U.comp U).toLinearMap := by
  have hUm := tracefree_matrix b U hU htU
  have h00 := tracefree_matrix b (H 0 0) (hH 0 0) (htH 0 0)
  have h01 := tracefree_matrix b (H 0 1) (hH 0 1) (htH 0 1)
  have h10 := tracefree_matrix b (H 1 0) (hH 1 0) (htH 1 0)
  have h11 := tracefree_matrix b (H 1 1) (hH 1 1) (htH 1 1)
  have hc0 := congrArg (fun v : E ↦ inner ℝ (b 0) v) (hcomm (b 0))
  have hc1 := congrArg (fun v : E ↦ inner ℝ (b 1) v) (hcomm (b 0))
  simp only [Fin.sum_univ_two]
  simp only [LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_two, coe_coe, comp_apply]
  generalize ha : inner ℝ (b 0) (U (b 0)) = a at *
  generalize hc : inner ℝ (b 0) (U (b 1)) = c at *
  generalize hp : inner ℝ (b 0) (H 0 0 (b 0)) = p at *
  generalize hq : inner ℝ (b 0) (H 0 0 (b 1)) = q at *
  generalize hr : inner ℝ (b 0) (H 0 1 (b 0)) = r at *
  generalize hs : inner ℝ (b 0) (H 0 1 (b 1)) = s at *
  generalize ht : inner ℝ (b 0) (H 1 0 (b 0)) = t at *
  generalize hv : inner ℝ (b 0) (H 1 0 (b 1)) = v at *
  generalize hw : inner ℝ (b 0) (H 1 1 (b 0)) = w at *
  generalize hz : inner ℝ (b 0) (H 1 1 (b 1)) = z at *
  simp only [hUm.1, hUm.2, h00.1, h00.2, h01.1, h01.2, h10.1,
    h11.1, h11.2, inner_sub_right, inner_sub_left, inner_add_left, inner_add_right,
    inner_smul_right, real_inner_smul_left, map_add, map_smul, map_sub, b.inner_eq_ite,
    Fin.zero_eq_one_iff, ↓reduceIte, one_mul, mul_one] at hc0 hc1 ⊢
  norm_num at hc0 hc1 ⊢
  linear_combination 2 * a * hc1 - 2 * c * hc0


end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

section Riemannian
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private abbrev homSection
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) :=
  fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
    (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (U y)

private abbrev dualSection
    (U : ∀ y : M, TangentSpace model y →L[ℝ] ℝ) :=
  fun y ↦ TotalSpace.mk' (Plane →L[ℝ] ℝ)
    (E := fun z : M ↦ TangentSpace model z →L[ℝ] ℝ) y (U y)

omit [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma clm_smooth_of_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : M → Plane →L[ℝ] F} {x : M}
    (h : ∀ v : Plane, ContMDiffAt model 𝓘(ℝ, F) ∞ (fun y ↦ A y v) x) :
    ContMDiffAt model 𝓘(ℝ, Plane →L[ℝ] F) ∞ A x := by
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_clm_apply.mpr (fun v ↦ (h v).continuousAt), ?_⟩
  apply contDiffWithinAt_clm_apply.mpr
  intro v
  exact (contMDiffAt_iff.mp (h v)).2

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma hom_smooth_of_apply
    (A : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (h : ∀ Z : ∀ y : M, TangentSpace model y,
      ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x →
      ContMDiffAt model model.tangent ∞ (fun y ↦ (A y (Z y) : TangentBundle model M)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (A y)) x := by
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply clm_smooth_of_apply
  intro v
  let e := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hv : ContMDiffAt model (model.prod 𝓘(ℝ, Plane)) ∞
      (fun y : M ↦ TotalSpace.mk' Plane (E := fun _ : M ↦ Plane) y v) x := by
    rw [contMDiffAt_section]
    exact contMDiffAt_const
  have hZ := (e.contMDiffAt_symmL (n := ∞) hx).clm_bundle_apply hv
  have hAZ := h (fun y ↦ e.symmL ℝ y v) hZ
  have hc := (e.contMDiffAt_section_iff hx).mp hAZ
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  change e.continuousLinearMapAt ℝ y (A y (e.symmL ℝ y v)) =
    (e ⟨y, A y (e.symmL ℝ y v)⟩).2
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy _

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma dual_smooth_of_apply
    (A : ∀ y : M, TangentSpace model y →L[ℝ] ℝ) {x : M}
    (h : ∀ Z : ∀ y : M, TangentSpace model y,
      ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x →
      ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (fun y ↦ A y (Z y)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] ℝ) y (A y)) x := by
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply clm_smooth_of_apply
  intro v
  let e := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hv : ContMDiffAt model (model.prod 𝓘(ℝ, Plane)) ∞
      (fun y : M ↦ TotalSpace.mk' Plane (E := fun _ : M ↦ Plane) y v) x := by
    rw [contMDiffAt_section]
    exact contMDiffAt_const
  have hZ := (e.contMDiffAt_symmL (n := ∞) hx).clm_bundle_apply hv
  have hAZ := h (fun y ↦ e.symmL ℝ y v) hZ
  convert hAZ using 1
  funext y
  simp [inCoordinates, e]

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma hom_comp_smooth
    (U V : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hU : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U) x)
    (hV : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection V) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (homSection (fun y ↦ (U y).comp (V y))) x := by
  apply hom_smooth_of_apply
  intro Z hZ
  exact hU.clm_bundle_apply (hV.clm_bundle_apply hZ)

private lemma derivative_comp
    (U V : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hU : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U) x)
    (hV : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection V) x)
    (v : TangentSpace model x) :
    endomorphismDerivative (fun y ↦ (U y).comp (V y)) x v =
      (endomorphismDerivative U x v).comp (V x) +
        (U x).comp (endomorphismDerivative V x v) := by
  ext w
  let Z : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane w
  have hZ := FiberBundle.contMDiffAt_extend (k := ∞) model Plane w
  have hUZ := hU.clm_bundle_apply (hV.clm_bundle_apply hZ)
  have hUV := hom_comp_smooth U V hU hV
  have h1 := endomorphismDerivative_apply (fun y ↦ (U y).comp (V y))
    (hUV.mdifferentiableAt (by simp)) Z (hZ.mdifferentiableAt (by simp)) v
  have h2 := endomorphismDerivative_apply U (hU.mdifferentiableAt (by simp))
    (fun y ↦ V y (Z y)) ((hV.clm_bundle_apply hZ).mdifferentiableAt (by simp)) v
  have h3 := endomorphismDerivative_apply V (hV.mdifferentiableAt (by simp))
    Z (hZ.mdifferentiableAt (by simp)) v
  simp only [Z, FiberBundle.extend_apply_self, comp_apply, add_apply] at *
  rw [h1, h2, h3]
  simp only [map_sub]
  abel

private lemma trace_comp_derivative
    (U V : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hU : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U) x)
    (hV : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection V) x)
    (v : TangentSpace model x) :
    mvfderiv model (fun y ↦ LinearMap.trace ℝ (TangentSpace model y)
      ((U y).comp (V y)).toLinearMap) x v =
      LinearMap.trace ℝ (TangentSpace model x)
        ((endomorphismDerivative U x v).comp (V x)).toLinearMap +
      LinearMap.trace ℝ (TangentSpace model x)
        ((U x).comp (endomorphismDerivative V x v)).toLinearMap := by
  rw [← trace_endomorphismDerivative _ ((hom_comp_smooth U V hU hV).mdifferentiableAt (by simp)),
    derivative_comp U V hU hV, toLinearMap_add, map_add]

private lemma flip_derivative_smooth
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (Y : ∀ y : M, TangentSpace model y) {x : M}
    (hU : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (homSection (fun y ↦ (endomorphismDerivative U y).flip (Y y))) x := by
  apply hom_smooth_of_apply
  intro Z hZ
  exact (endomorphismDerivative_hom_contMDiffAt U Z hU hZ).clm_bundle_apply hY

/-- The canonical divergence of a locally smooth actual Hom field is smooth. -/
theorem endomorphismDivergence_contMDiffAt
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hU : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (U y)) x) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ (endomorphismDivergence U y : TangentBundle model M)) x := by
  let A : ∀ y : M, TangentSpace model y →L[ℝ] ℝ := fun y ↦
    (((LinearMap.trace ℝ (TangentSpace model y)).comp
      ((coeLM ℝ).comp (endomorphismDerivative U y).flip.toLinearMap)).toContinuousLinearMap)
  have hA : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] ℝ)) ∞ (dualSection A) x := by
    apply dual_smooth_of_apply
    intro Z hZ
    exact contMDiffAt_trace_endomorphism _ (flip_derivative_smooth U Z hU hZ)
  have h := (innerSL_inverse_contMDiff (M := M) x).clm_bundle_apply hA
  convert h using 1
  funext y
  apply TotalSpace.ext
  · rfl
  · apply heq_of_eq
    change (InnerProductSpace.toDual ℝ (TangentSpace model y)).symm _ =
      (innerSL ℝ : TangentSpace model y →L[ℝ]
        (TangentSpace model y →L[ℝ] ℝ)).inverse _
    let e : TangentSpace model y ≃L[ℝ] (TangentSpace model y →L[ℝ] ℝ) :=
      (InnerProductSpace.toDual ℝ (TangentSpace model y)).toContinuousLinearEquiv
    change e.symm _ = (e : TangentSpace model y →L[ℝ] (TangentSpace model y →L[ℝ] ℝ)).inverse _
    rw [inverse_equiv]
    rfl

private lemma derivative_symmetric
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U))
    (hsym : ∀ y v w, inner ℝ (U y v) w = inner ℝ v (U y w))
    (x : M) (v a b : TangentSpace model x) :
    inner ℝ (endomorphismDerivative U x v a) b =
      inner ℝ a (endomorphismDerivative U x v b) := by
  simpa only [one_mul] using endomorphismDerivative_inner_relation U 1 (hU x)
    (Eventually.of_forall (fun y a b ↦ by simpa only [one_mul] using hsym y a b)) v a b

private lemma derivative_trace_zero
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U))
    (htr : ∀ y, LinearMap.trace ℝ (TangentSpace model y) (U y).toLinearMap = 0)
    (x : M) (v : TangentSpace model x) :
    LinearMap.trace ℝ (TangentSpace model x) (endomorphismDerivative U x v).toLinearMap = 0 := by
  rw [trace_endomorphismDerivative U ((hU x).mdifferentiableAt (by simp))]
  have he : (fun y ↦ LinearMap.trace ℝ (TangentSpace model y) (U y).toLinearMap) =
      (fun _ : M ↦ (0 : ℝ)) := funext htr
  rw [he, mvfderiv_const, zero_apply]

private lemma flip_derivative_derivative
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (Y Z : ∀ y : M, TangentSpace model y) {x : M}
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U))
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x)
    (hY0 : ∇ Y x = 0) (hZ0 : ∇ Z x = 0) (v : TangentSpace model x) :
    endomorphismDerivative (fun y ↦ (endomorphismDerivative U y).flip (Y y)) x v (Z x) =
      endomorphismDerivative (fun y ↦ endomorphismDerivative U y (Z y)) x v (Y x) := by
  have hf := flip_derivative_smooth U Y (hU x) hY
  have hd := endomorphismDerivative_hom_contMDiffAt U Z (hU x) hZ
  rw [endomorphismDerivative_apply _ (hf.mdifferentiableAt (by simp)) Z
    (hZ.mdifferentiableAt (by simp)),
    endomorphismDerivative_apply _ (hd.mdifferentiableAt (by simp)) Y
    (hY.mdifferentiableAt (by simp))]
  simp only [flip_apply, hZ0, hY0, zero_apply, map_zero, sub_zero]

private lemma covariant_divergence_pairing
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (Y : ∀ y : M, TangentSpace model y) {x : M}
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U))
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hY0 : ∇ Y x = 0) (v : TangentSpace model x) :
    inner ℝ (∇ (endomorphismDivergence U) x v) (Y x) =
      LinearMap.trace ℝ (TangentSpace model x)
        (endomorphismDerivative (fun y ↦ (endomorphismDerivative U y).flip (Y y)) x v).toLinearMap := by
  have hdiv := endomorphismDivergence_contMDiffAt U (hU x)
  have hf := flip_derivative_smooth U Y (hU x) hY
  have hm := CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)
  have hd := hm.mvfderiv_inner_eq (FiberBundle.extend Plane v)
    (hdiv.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  simp only [FiberBundle.extend_apply_self, hY0, zero_apply, inner_zero_right, add_zero] at hd
  rw [← hd, trace_endomorphismDerivative _ (hf.mdifferentiableAt (by simp))]
  simp_rw [inner_endomorphismDivergence]

private lemma trace_square_derivative
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U))
    (x : M) (v : TangentSpace model x) :
    mvfderiv model (fun y ↦ LinearMap.trace ℝ (TangentSpace model y)
      ((U y).comp (U y)).toLinearMap) x v =
      2 * LinearMap.trace ℝ (TangentSpace model x)
        ((U x).comp (endomorphismDerivative U x v)).toLinearMap := by
  rw [trace_comp_derivative U U (hU x) (hU x)]
  have hc := LinearMap.trace_mul_comm ℝ
    (endomorphismDerivative U x v).toLinearMap (U x).toLinearMap
  change LinearMap.trace ℝ (TangentSpace model x)
    ((endomorphismDerivative U x v).comp (U x)).toLinearMap =
    LinearMap.trace ℝ (TangentSpace model x)
      ((U x).comp (endomorphismDerivative U x v)).toLinearMap at hc
  rw [hc]
  ring

private lemma laplacian_trace_square
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U))
    (E : Fin 2 → ∀ y : M, TangentSpace model y) (x : M)
    (hE : ∀ i, ContMDiffAt model model.tangent ∞ (fun y ↦ (E i y : TangentBundle model M)) x)
    (hE0 : ∀ i, ∇ (E i) x = 0)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) (hb : ∀ i, E i x = b i) :
    laplacian (fun y ↦ LinearMap.trace ℝ (TangentSpace model y)
      ((U y).comp (U y)).toLinearMap) x =
      2 * (∑ i, LinearMap.trace ℝ (TangentSpace model x)
        ((endomorphismDerivative U x (b i)).comp (endomorphismDerivative U x (b i))).toLinearMap) +
      2 * (∑ i, LinearMap.trace ℝ (TangentSpace model x)
        ((U x).comp (endomorphismDerivative
          (fun y ↦ endomorphismDerivative U y (E i y)) x (b i))).toLinearMap) := by
  let f : M → ℝ := fun y ↦ LinearMap.trace ℝ (TangentSpace model y)
    ((U y).comp (U y)).toLinearMap
  have hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f := fun y ↦
    contMDiffAt_trace_endomorphism _ (hom_comp_smooth U U (hU y) (hU y))
  have hdiag (i : Fin 2) : inner ℝ (b i) (hessian f x (b i)) =
      2 * LinearMap.trace ℝ (TangentSpace model x)
        ((endomorphismDerivative U x (b i)).comp (endomorphismDerivative U x (b i))).toLinearMap +
      2 * LinearMap.trace ℝ (TangentSpace model x)
        ((U x).comp (endomorphismDerivative
          (fun y ↦ endomorphismDerivative U y (E i y)) x (b i))).toLinearMap := by
    let V : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
      fun y ↦ endomorphismDerivative U y (E i y)
    have hV := endomorphismDerivative_hom_contMDiffAt U (E i) (hU x) (hE i)
    have hgrad := gradient_contMDiff f hf
    have hm := CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)
    have hd := hm.mvfderiv_inner_eq (E i) ((hgrad x).mdifferentiableAt (by simp))
      ((hE i).mdifferentiableAt (by simp))
    have he : (fun y ↦ inner ℝ (gradient f y) (E i y)) =
        (fun y ↦ 2 * LinearMap.trace ℝ (TangentSpace model y) ((U y).comp (V y)).toLinearMap) := by
      funext y
      rw [show inner ℝ (gradient f y) (E i y) = mvfderiv model f y (E i y) from
        InnerProductSpace.toDual_symm_apply]
      exact trace_square_derivative U hU y (E i y)
    rw [he, mvfderiv_fun_mul mdifferentiableAt_const
      ((contMDiffAt_trace_endomorphism _ (hom_comp_smooth U V (hU x) hV)).mdifferentiableAt (by simp))] at hd
    simp only [mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul,
      hE0, zero_apply, inner_zero_right, add_zero, hb] at hd
    rw [trace_comp_derivative U V (hU x) hV] at hd
    change _ = inner ℝ (hessian f x (b i)) (b i) at hd
    rw [real_inner_comm] at hd
    dsimp only [V] at hd
    rw [hb] at hd
    linarith
  change LinearMap.trace ℝ (TangentSpace model x) (hessian f x).toLinearMap = _
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [coe_coe, hdiag, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma contraction_divergence_derivative [T2Space M]
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U))
    (hsym : ∀ y v w, inner ℝ (U y v) w = inner ℝ v (U y w))
    (E : Fin 2 → ∀ y : M, TangentSpace model y) (x : M)
    (hE : ∀ i, ContMDiffAt model model.tangent ∞ (fun y ↦ (E i y : TangentBundle model M)) x)
    (hE0 : ∀ i, ∇ (E i) x = 0)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) (hb : ∀ i, E i x = b i) :
    LinearMap.trace ℝ (TangentSpace model x) ((U x).comp (∇ (endomorphismDivergence U) x)).toLinearMap =
      ∑ i, ∑ j, inner ℝ (U x (b i))
        (endomorphismDerivative (fun y ↦ endomorphismDerivative U y (E j y)) x (b i) (b j)) := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨Y, hYv, hY, hY0⟩ := exists_smooth_tangentField_value_covDeriv_eq_zero x (U x (b i))
  have hp := covariant_divergence_pairing U Y hU hY hY0 (b i)
  rw [LinearMap.trace_eq_sum_inner _ b] at hp
  simp only [coe_coe, comp_apply, hYv] at hp ⊢
  rw [← hsym, real_inner_comm]
  rw [hp]
  apply Finset.sum_congr rfl
  intro j _
  have hd := flip_derivative_derivative U Y (E j) hU hY (hE j) hY0 (hE0 j) (b i)
  rw [hb j, hYv] at hd
  rw [hd]
  have hD := endomorphismDerivative_hom_contMDiffAt U (E j) (hU x) (hE j)
  have hmetric : ∀ᶠ y in 𝓝 x, ∀ a c : TangentSpace model y,
      inner ℝ (endomorphismDerivative U y (E j y) a) c =
        1 * inner ℝ a (endomorphismDerivative U y (E j y) c) :=
    Eventually.of_forall fun y a c ↦ by
      simpa only [one_mul] using derivative_symmetric U hU hsym y (E j y) a c
  have hm := endomorphismDerivative_inner_relation
    (fun y ↦ endomorphismDerivative U y (E j y)) 1 hD hmetric
    (b i) (U x (b i)) (b j)
  simpa only [one_mul, real_inner_comm] using hm

/-- Pointwise divergence identity underlying the tracefree surface coercive formula. -/
theorem tracefree_endomorphism_pointwise_identity [T2Space M]
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (U y)))
    (hsym : ∀ y v w, inner ℝ (U y v) w = inner ℝ v (U y w))
    (htr : ∀ y, LinearMap.trace ℝ (TangentSpace model y) (U y).toLinearMap = 0)
    (x : M) (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    2 * LinearMap.trace ℝ (TangentSpace model x)
      (∇ (fun y ↦ U y (endomorphismDivergence U y)) x).toLinearMap =
      2 * ‖endomorphismDivergence U x‖ ^ 2 +
      (1 / 2 : ℝ) * laplacian (fun y ↦ LinearMap.trace ℝ (TangentSpace model y)
        ((U y).comp (U y)).toLinearMap) x -
      (∑ i, ∑ j, ‖endomorphismDerivative U x (b i) (b j)‖ ^ 2) -
      2 * gaussianCurvature x * (∑ i, ‖U x (b i)‖ ^ 2) := by
  classical
  choose E hEv hEs hE0 using
    (fun i : Fin 2 ↦ exists_smooth_tangentField_value_covDeriv_eq_zero x (b i))
  let H : Fin 2 → Fin 2 → TangentSpace model x →L[ℝ] TangentSpace model x :=
    fun i j ↦ endomorphismDerivative (fun y ↦ endomorphismDerivative U y (E j y)) x (b i)
  have hHsym (i j : Fin 2) (v w : TangentSpace model x) :
      inner ℝ (H i j v) w = inner ℝ v (H i j w) := by
    have hD := endomorphismDerivative_hom_contMDiffAt U (E j) (hU x) (hEs j)
    have hm : ∀ᶠ y in 𝓝 x, ∀ a c : TangentSpace model y,
        inner ℝ (endomorphismDerivative U y (E j y) a) c =
          1 * inner ℝ a (endomorphismDerivative U y (E j y) c) :=
      Eventually.of_forall fun y a c ↦ by
        simpa only [one_mul] using derivative_symmetric U hU hsym y (E j y) a c
    simpa only [H, one_mul] using endomorphismDerivative_inner_relation
      (fun y ↦ endomorphismDerivative U y (E j y)) 1 hD hm (b i) v w
  have hHtr (i j : Fin 2) :
      LinearMap.trace ℝ (TangentSpace model x) (H i j).toLinearMap = 0 := by
    have hD := endomorphismDerivative_hom_contMDiffAt U (E j) (hU x) (hEs j)
    rw [show LinearMap.trace ℝ (TangentSpace model x) (H i j).toLinearMap =
      mvfderiv model (fun y ↦ LinearMap.trace ℝ (TangentSpace model y)
        (endomorphismDerivative U y (E j y)).toLinearMap) x (b i) from
      trace_endomorphismDerivative _ (hD.mdifferentiableAt (by simp)) (b i)]
    have he : (fun y ↦ LinearMap.trace ℝ (TangentSpace model y)
        (endomorphismDerivative U y (E j y)).toLinearMap) = (fun _ : M ↦ (0 : ℝ)) :=
      funext fun y ↦ derivative_trace_zero U hU htr y (E j y)
    rw [he, mvfderiv_const, zero_apply]
  have hbr : VectorField.mlieBracket model (E 0) (E 1) x = 0 := by
    have ht := (CovariantDerivative.torsion_eq_zero_iff (∇)).mp
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero model (M := M))
      ((hEs 0).mdifferentiableAt (by simp)) ((hEs 1).mdifferentiableAt (by simp))
    simpa only [hE0, zero_apply, sub_self] using ht.symm
  have hcomm (v : TangentSpace model x) : H 0 1 v - H 1 0 v = gaussianCurvature x •
      (inner ℝ (b 1) (U x v) • b 0 - inner ℝ (b 0) (U x v) • b 1 -
        U x (inner ℝ (b 1) v • b 0 - inner ℝ (b 0) v • b 1)) := by
    have hc := endomorphismDerivative_commutator U (E 0) (E 1) (hU x) (hEs 0) (hEs 1) v
    simp only [hbr, hEv, map_zero, zero_apply, sub_zero] at hc
    rw [curvatureTensor_eq_gauss_form, curvatureTensor_eq_gauss_form, map_smul,
      ← smul_sub] at hc
    exact hc
  have hM := mixed_curvature b (U x) H (gaussianCurvature x) (hsym x) (htr x)
    hHsym hHtr hcomm
  have hC := contraction_divergence_derivative U hU hsym E x hEs hE0 b hEv
  change _ = ∑ i, ∑ j, inner ℝ (U x (b i)) (H i j (b j)) at hC
  rw [← hC] at hM
  have hL := laplacian_trace_square U hU E x hEs hE0 b hEv
  have hS : (∑ i, LinearMap.trace ℝ (TangentSpace model x)
      ((endomorphismDerivative U x (b i)).comp (endomorphismDerivative U x (b i))).toLinearMap) =
      ∑ i, ∑ j, ‖endomorphismDerivative U x (b i) (b j)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    exact square_trace b _ (derivative_symmetric U hU hsym x (b i))
  rw [hS] at hL
  have hQ := square_trace b (U x) (hsym x)
  rw [hQ] at hM
  have hP := trace_leviCivita_endomorphism_apply U (endomorphismDivergence U)
    ((hU x).mdifferentiableAt (by simp)) ((endomorphismDivergence_contMDiffAt U (hU x)).mdifferentiableAt (by simp))
  rw [real_inner_self_eq_norm_sq] at hP
  change _ = _ + LinearMap.trace ℝ (TangentSpace model x)
    ((U x).comp (∇ (endomorphismDivergence U) x)).toLinearMap at hP
  change _ = _ + 2 * (∑ i, LinearMap.trace ℝ (TangentSpace model x)
    ((U x).comp (H i i)).toLinearMap) at hL
  linarith

end Riemannian

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The actual Levi-Civita coercive identity for a smooth symmetric tracefree
endomorphism field on a compact surface. Every contraction uses the given metric;
the arbitrary orthonormal-basis family needs no regularity assumption. -/
theorem integral_tracefree_endomorphism_coercive_identity (g : SmoothMetric M)
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) :
    letI _tracefreeCoercivityMetricG :
        RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
      (_hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
        (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
          (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (U y)))
      (_hsym : ∀ y v w, inner ℝ (U y v) w = inner ℝ v (U y w))
      (_htr : ∀ y, LinearMap.trace ℝ (TangentSpace model y) (U y).toLinearMap = 0),
      2 * (∫ x, ‖endomorphismDivergence U x‖ ^ 2 ∂riemannianVolume g) =
        (∫ x, ∑ i, ∑ j, ‖endomorphismDerivative U x (b x i) (b x j)‖ ^ 2
          ∂riemannianVolume g) +
        2 * (∫ x, gaussianCurvature x * (∑ i, ‖U x (b x i)‖ ^ 2) ∂riemannianVolume g) := by
  let _tracefreeCoercivityMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  intro b hU hsym htr
  let f : M → ℝ := fun y ↦ LinearMap.trace ℝ (TangentSpace model y)
    ((U y).comp (U y)).toLinearMap
  let V : ∀ y : M, TangentSpace model y := fun y ↦ U y (endomorphismDivergence U y)
  let d : M → ℝ := fun x ↦ ‖endomorphismDivergence U x‖ ^ 2
  let n : M → ℝ := fun x ↦ ∑ i, ∑ j, ‖endomorphismDerivative U x (b x i) (b x j)‖ ^ 2
  let k : M → ℝ := fun x ↦ gaussianCurvature x * (∑ i, ‖U x (b x i)‖ ^ 2)
  let D : M → ℝ := fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
    (CovariantDerivative.leviCivitaConnection model M V x).toLinearMap
  have hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f := fun y ↦
    contMDiffAt_trace_endomorphism _ (hom_comp_smooth U U (hU y) (hU y))
  have hdiv : ContMDiff model model.tangent ∞
      (fun x ↦ (endomorphismDivergence U x : TangentBundle model M)) :=
    fun x ↦ endomorphismDivergence_contMDiffAt U (hU x)
  have hV : ContMDiff model model.tangent ∞ (fun x ↦ (V x : TangentBundle model M)) :=
    hU.clm_bundle_apply hdiv
  have hdC : Continuous d := by
    have hc : ContMDiff model 𝓘(ℝ, ℝ) ∞ d := fun x ↦ by
      simpa only [d, real_inner_self_eq_norm_sq] using (hdiv x).inner_bundle (hdiv x)
    exact hc.continuous
  have hkC : Continuous k := by
    have he : k = fun x ↦ gaussianCurvature x * f x := by
      funext x
      exact congrArg (gaussianCurvature x * ·) (square_trace (b x) (U x) (hsym x)).symm
    rw [he]
    exact gaussianCurvature_contMDiff.continuous.mul hf.continuous
  have hD := integral_trace_leviCivita_eq_zero g V hV
  have hLap := integral_trace_leviCivita_eq_zero g (gradient f) (gradient_contMDiff f hf)
  change Integrable D (riemannianVolume g) ∧ (∫ x, D x ∂riemannianVolume g) = 0 at hD
  change Integrable (laplacian f) (riemannianVolume g) ∧
    (∫ x, laplacian f x ∂riemannianVolume g) = 0 at hLap
  have hdL : Integrable d (riemannianVolume g) :=
    hdC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hkL : Integrable k (riemannianVolume g) :=
    hkC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : M) : n x = 2 * d x + (1 / 2 : ℝ) * laplacian f x -
      2 * k x - 2 * D x := by
    have hp := tracefree_endomorphism_pointwise_identity U hU hsym htr x (b x)
    change 2 * D x = 2 * d x + (1 / 2 : ℝ) * laplacian f x - n x -
      2 * gaussianCurvature x * (∑ i, ‖U x (b x i)‖ ^ 2) at hp
    dsimp only [k]
    linarith
  have hnL : Integrable n (riemannianVolume g) :=
    (((hdL.const_mul 2).add (hLap.1.const_mul (1 / 2 : ℝ))).sub
      (hkL.const_mul 2)).sub (hD.1.const_mul 2) |>.congr (Eventually.of_forall fun x ↦ (he x).symm)
  have hN : (∫ x, n x ∂riemannianVolume g) =
      2 * (∫ x, d x ∂riemannianVolume g) - 2 * (∫ x, k x ∂riemannianVolume g) := by
    calc
      (∫ x, n x ∂riemannianVolume g) =
          ∫ x, (2 * d x + (1 / 2 : ℝ) * laplacian f x - 2 * k x - 2 * D x)
            ∂riemannianVolume g := integral_congr_ae (Eventually.of_forall he)
      _ = _ := by
        have hI₁ := integral_sub (((hdL.const_mul 2).add (hLap.1.const_mul (1 / 2 : ℝ))).sub
          (hkL.const_mul 2)) (hD.1.const_mul 2)
        have hI₂ := integral_sub ((hdL.const_mul 2).add (hLap.1.const_mul (1 / 2 : ℝ)))
          (hkL.const_mul 2)
        have hI₃ := integral_add (hdL.const_mul 2) (hLap.1.const_mul (1 / 2 : ℝ))
        simp only [Pi.add_apply, Pi.sub_apply] at hI₁ hI₂ hI₃
        rw [hI₁, hI₂, hI₃, integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const_mul, hD.2, hLap.2]
        ring
  change 2 * (∫ x, d x ∂riemannianVolume g) =
    (∫ x, n x ∂riemannianVolume g) + 2 * (∫ x, k x ∂riemannianVolume g)
  linarith

end CriticalPoint
