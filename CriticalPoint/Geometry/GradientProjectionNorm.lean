module

public import CriticalPoint.Geometry.GradientProjectionDivergence
import CriticalPoint.Geometry.RankOneDerivative
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Hilbert–Schmidt derivative norm of the actual gradient projection

At a noncritical point of an actual smooth eigenfunction, the genuine
Levi-Civita derivative of `gradientProjection u` has squared Hilbert–Schmidt
norm `E² / (2 * ‖grad u‖⁴) * ‖grad (log E)‖²`, provided the actual energy is
positive at that point. The norm is written as a double sum of squared vector
norms over an arbitrary orthonormal basis of the actual metric tangent fiber.
It is not the operator norm of either continuous-linear-map argument. No
Morse, normalization, compactness, or global energy-positivity assumption enters.

Normalize the genuine gradient locally. Metric compatibility makes every
covariant derivative of this unit field perpendicular to it. The actual
rank-one derivative formula and Parseval reduce the squared tensor norm to
twice the squared divergence: in dimension two the unit field's orthogonal
complement is one-dimensional. A basis adapted to the unit vector proves that
last pointwise calculation; trace of `A* ∘ A` transfers it to any orthonormal
basis. The already proved actual projection divergence identity finishes the
proof because `id - 2 Q` is an orthogonal reflection.

Source: Gu–Yau, `critical-points.pdf`, Proposition 3.1, second identity,
pp. 7–8. This proves the noncritical pointwise norm formula, not its subsequent
weighted or distributional extensions.
-/

@[expose] public section

open Bundle ContinuousLinearMap Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

private lemma exists_pair_basis_of_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.finrank ℝ E = 2) (n : E)
    (hn : inner ℝ n n = 1) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ E, b 0 = n := by
  have hn0 : n ≠ 0 := by
    intro hz
    simp [hz] at hn
  let : Fact (Module.finrank ℝ E = 1 + 1) := ⟨hdim⟩
  let bperp := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (E := E) 1 hn0
  let e : E := bperp 0
  have he : inner ℝ e e = 1 := by
    have heNorm : ‖e‖ = 1 := bperp.orthonormal.1 0
    rw [real_inner_self_eq_norm_sq, heNorm]
    simp
  have hne : inner ℝ n e = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bperp 0).property
  let f : Fin 2 → E := ![n, e]
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · exact hn
    · exact hne
    · exact (real_inner_comm e n).symm.trans hne
    · exact he
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    rw [hf.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hdim])]
  refine ⟨OrthonormalBasis.mk hf hsp, ?_⟩
  simp [OrthonormalBasis.coe_mk, f]

private lemma sum_norm_sq_invariant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (b c : OrthonormalBasis (Fin 2) ℝ E) :
    (∑ i, ‖A (b i)‖ ^ 2) = ∑ i, ‖A (c i)‖ ^ 2 := by
  have htrace (d : OrthonormalBasis (Fin 2) ℝ E) :
      LinearMap.trace ℝ E (A.adjoint.comp A).toLinearMap = ∑ i, ‖A (d i)‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ d]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ (d i) (A.adjoint (A (d i))) = _
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  exact (htrace b).symm.trans (htrace c)

private lemma sum_norm_sq_orthogonal_image {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (n : E) (hn : inner ℝ n n = 1)
    (A : E →L[ℝ] E) (horth : ∀ v, inner ℝ n (A v) = 0)
    (b : OrthonormalBasis (Fin 2) ℝ E) :
    (∑ i, ‖A (b i)‖ ^ 2) =
      (LinearMap.trace ℝ E A.toLinearMap) ^ 2 + ‖A n‖ ^ 2 := by
  obtain ⟨c, hcn⟩ := exists_pair_basis_of_unit hdim n hn
  rw [sum_norm_sq_invariant A b c, LinearMap.trace_eq_sum_inner _ c]
  have hA1 : inner ℝ (c 0) (A (c 1)) = 0 := by rw [hcn]; exact horth (c 1)
  have hnorm := c.sum_sq_inner_right (A (c 1))
  simp only [Fin.sum_univ_two, hA1, zero_pow (by decide : 2 ≠ 0), zero_add] at hnorm
  simp only [Fin.sum_univ_two, hcn]
  change ‖A n‖ ^ 2 + ‖A (c 1)‖ ^ 2 =
    (inner ℝ n (A n) + inner ℝ (c 1) (A (c 1))) ^ 2 + ‖A n‖ ^ 2
  rw [horth, zero_add, ← hnorm]
  ring

private lemma rankOne_derivative_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (n : E) (hn : inner ℝ n n = 1)
    (A : E →L[ℝ] E) (horth : ∀ v, inner ℝ n (A v) = 0)
    (b : OrthonormalBasis (Fin 2) ℝ E) :
    (∑ i, ∑ j, ‖inner ℝ (A (b i)) (b j) • n + inner ℝ n (b j) • A (b i)‖ ^ 2) =
      2 * ‖LinearMap.trace ℝ E A.toLinearMap • n + A n‖ ^ 2 := by
  have hnNorm : ‖n‖ ^ 2 = 1 := by rwa [real_inner_self_eq_norm_sq] at hn
  have hnorm (v w : E) :
      ‖inner ℝ (A v) w • n + inner ℝ n w • A v‖ ^ 2 =
        inner ℝ (A v) w ^ 2 + inner ℝ n w ^ 2 * ‖A v‖ ^ 2 := by
    rw [norm_add_sq_real]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnNorm, mul_one,
      real_inner_smul_left, real_inner_smul_right, horth, mul_zero, add_zero]
  simp_rw [hnorm, Finset.sum_add_distrib, ← Finset.sum_mul,
    b.sum_sq_inner_left, hnNorm, one_mul, ← two_mul]
  rw [sum_norm_sq_orthogonal_image hdim n hn A horth b, norm_add_sq_real]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnNorm,
    mul_one, real_inner_smul_left, horth, mul_zero, add_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance gradientProjectionNormMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma inner_leviCivita_unit
    (n : ∀ y : M, TangentSpace model y) {x : M}
    (hn : MDifferentiableAt model model.tangent (fun y ↦ (n y : TangentBundle model M)) x)
    (hunit : ∀ᶠ y in 𝓝 x, inner ℝ (n y) (n y) = 1) (v : TangentSpace model x) :
    inner ℝ (n x) (∇ n x v) = 0 := by
  have heq : (fun y ↦ inner ℝ (n y) (n y)) =ᶠ[𝓝 x] (fun _ : M ↦ (1 : ℝ)) := hunit
  have hzero : mvfderiv model (fun y ↦ inner ℝ (n y) (n y)) x = 0 := by
    have hmf : mfderiv model 𝓘(ℝ, ℝ) (fun y ↦ inner ℝ (n y) (n y)) x = 0 := by
      simpa [mfderiv_const] using heq.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
    simp [mvfderiv, hmf]
  have hinner :=
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)).mvfderiv_inner_eq
      (FiberBundle.extend Plane v) hn hn
  have hsum : inner ℝ (∇ n x v) (n x) + inner ℝ (n x) (∇ n x v) = 0 := by
    simpa only [hzero, zero_apply, FiberBundle.extend_apply_self] using hinner.symm
  have hcomm := real_inner_comm (∇ n x v) (n x)
  linarith

private lemma sum_norm_sq_gradientProjection_eq_divergence
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M}
    (hx : x ∉ criticalSet u) (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    (∑ i, ∑ j, ‖endomorphismDerivative (gradientProjection u) x (b i) (b j)‖ ^ 2) =
      2 * ‖endomorphismDivergence (gradientProjection u) x‖ ^ 2 := by
  let n : ∀ y : M, TangentSpace model y := fun y ↦ ‖gradient u y‖⁻¹ • gradient u y
  have hg : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  have hG := gradient_contMDiff u hu x
  have hr : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (fun y ↦ ‖gradient u y‖) x := by
    have hs := hG.inner_bundle hG
    have hpos : 0 < inner ℝ (gradient u x) (gradient u x) := real_inner_self_pos.mpr hg
    have h := (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x hs
    simpa only [Function.comp_def, ← norm_eq_sqrt_real_inner] using h
  have hn : MDifferentiableAt model model.tangent
      (fun y ↦ (n y : TangentBundle model M)) x :=
    ((hr.inv₀ (norm_ne_zero_iff.mpr hg)).smul_section hG).mdifferentiableAt (by simp)
  have hunit : ∀ᶠ y in 𝓝 x, inner ℝ (n y) (n y) = 1 := by
    filter_upwards [hr.continuousAt.eventually_ne (norm_ne_zero_iff.mpr hg)] with y hy
    rw [real_inner_self_eq_norm_sq]
    have hnorm : ‖n y‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_ne_zero_iff.mp hy)
    rw [hnorm, one_pow]
  have hQ := (gradientProjection_contMDiffAt u hu hx).mdifferentiableAt (by simp)
  have hrep : ∀ᶠ y in 𝓝 x, ∀ z, gradientProjection u y z = inner ℝ (n y) z • n y := by
    apply Filter.Eventually.of_forall
    intro y z
    simp only [gradientProjection, n, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_smul]
    module
  simp_rw [endomorphismDerivative_rankOne (gradientProjection u) n hQ hn hrep]
  rw [endomorphismDivergence_rankOne (gradientProjection u) n hQ hn hrep]
  apply rankOne_derivative_norm
  · change Module.finrank ℝ Plane = 2
    simp [Plane]
  · exact hunit.self_of_nhds
  · exact inner_leviCivita_unit n hn hunit

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma norm_sq_gradientProjection_reflection
    (u : M → ℝ) (x : M) (v : TangentSpace model x) :
    ‖(ContinuousLinearMap.id ℝ (TangentSpace model x) -
        (2 : ℝ) • gradientProjection u x) v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hfix : gradientProjection u x (gradientProjection u x v) = gradientProjection u x v :=
    congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A v)
      (gradientProjection_idempotent u x)
  have hinner : inner ℝ v (gradientProjection u x v) = ‖gradientProjection u x v‖ ^ 2 := by
    calc
      inner ℝ v (gradientProjection u x v) =
          inner ℝ v ((gradientProjection u x).adjoint (gradientProjection u x v)) := by
            rw [gradientProjection_adjoint, hfix]
      _ = inner ℝ (gradientProjection u x v) (gradientProjection u x v) :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = _ := real_inner_self_eq_norm_sq _
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply]
  rw [norm_sub_sq_real]
  simp only [norm_smul, Real.norm_ofNat, mul_pow, real_inner_smul_right, hinner]
  ring

/-- Squared Hilbert–Schmidt norm of the genuine Levi-Civita derivative of the
actual gradient-line projection, as in Gu–Yau Proposition 3.1. The explicit
orthonormal-basis double sum is not a continuous-linear-map operator norm. -/
theorem sum_norm_sq_endomorphismDerivative_gradientProjection
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) {x : M}
    (hx : x ∉ criticalSet u) (hEpos : 0 < energy lam (u x) (gradient u x))
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    (∑ i, ∑ j, ‖endomorphismDerivative (gradientProjection u) x (b i) (b j)‖ ^ 2) =
      energy lam (u x) (gradient u x) ^ 2 / (2 * ‖gradient u x‖ ^ 4) *
        ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖ ^ 2 := by
  rw [sum_norm_sq_gradientProjection_eq_divergence u hu.1 hx b,
    endomorphismDivergence_gradientProjection u lam hu hx hEpos, norm_smul, mul_pow]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [norm_sq_gradientProjection_reflection]
  ring

end CriticalPoint
