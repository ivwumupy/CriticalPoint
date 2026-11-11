module

public import CriticalPoint.Geometry.Surface
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A local Killing field from the limit-frame equations

On an open subset of a smooth Riemannian surface, let `n,e` be a smooth
orthonormal frame and `v` a smooth real function. The equations
`∇ₙn = 0`, `div n = -dv(n)`, and `dv(e) = 0` imply that
`X = exp(-v)e` is a genuine Killing field, nonzero at every point of the set.
Here divergence is the trace of the actual Levi-Civita derivative; neither
orthonormality nor smoothness is required outside the open set.

Metric compatibility differentiates the constant frame inner products.
The trace identity and two-dimensional spanning then give `∇ₙe = 0` and
`∇ₑe = dv(n)n`. The connection Leibniz rule gives
`∇ₙX = -exp(-v)dv(n)e` and `∇ₑX = exp(-v)dv(n)n`.
Their matrix in the orthonormal frame is skew symmetric, hence the Killing
equation holds for all tangent vectors. Positivity of the exponential and
the unit length of `e` give nonvanishing.

These are the smooth limit-frame equations derived after (5.2) in Gu–Yau,
`critical-points.pdf`, §5.3. This direct construction replaces the final
isoparametric-coordinate/Derdziński step, not the analytic hypotheses of
Theorem 1.1. The same Riemannian bundle instance is retained throughout.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

private lemma exists_pair_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) (n e : E)
    (hn : inner ℝ n n = 1) (he : inner ℝ e e = 1) (hne : inner ℝ n e = 0) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ E, b 0 = n ∧ b 1 = e := by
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
  refine ⟨OrthonormalBasis.mk hf hsp, ?_, ?_⟩ <;>
    simp [OrthonormalBasis.coe_mk, f]

private lemma pair_decomposition {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) (n e : E)
    (hn : inner ℝ n n = 1) (he : inner ℝ e e = 1) (hne : inner ℝ n e = 0) (z : E) :
    inner ℝ n z • n + inner ℝ e z • e = z := by
  obtain ⟨b, hb0, hb1⟩ := exists_pair_basis hdim n e hn he hne
  simpa [Fin.sum_univ_two, hb0, hb1] using b.sum_repr' z

private lemma trace_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) (n e : E)
    (hn : inner ℝ n n = 1) (he : inner ℝ e e = 1) (hne : inner ℝ n e = 0)
    (A : E →L[ℝ] E) :
    LinearMap.trace ℝ E A.toLinearMap = inner ℝ n (A n) + inner ℝ e (A e) := by
  obtain ⟨b, hb0, hb1⟩ := exists_pair_basis hdim n e hn he hne
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp [Matrix.trace, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    Fin.sum_univ_two, hb0, hb1]

private lemma skew_of_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) (n e : E)
    (hn : inner ℝ n n = 1) (he : inner ℝ e e = 1) (hne : inner ℝ n e = 0)
    (A : E →L[ℝ] E) (c : ℝ) (hAn : A n = -c • e) (hAe : A e = c • n)
    (z w : E) : inner ℝ (A z) w + inner ℝ z (A w) = 0 := by
  have hspan := pair_decomposition hdim n e hn he hne
  have hen : inner ℝ e n = 0 := (real_inner_comm e n).symm.trans hne
  rw [← hspan z, ← hspan w]
  simp only [map_add, map_smul, hAn, hAe, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hn, he, hne, hen]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma tangent_finrank (x : M) : Module.finrank ℝ (TangentSpace model x) = 2 := by
  change Module.finrank ℝ Plane = 2
  simp [Plane]

private lemma mvfderiv_eq_zero_of_eventually_const {f : M → ℝ} {x : M} {c : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ ↦ c) : mvfderiv model f x = 0 := by
  have H := h.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
  have hm : mfderiv model 𝓘(ℝ, ℝ) f x = 0 := by
    simpa [mfderiv_const] using H
  simp [mvfderiv, hm]

private lemma mvfderiv_exp_neg {v : M → ℝ} {x : M}
    (hv : MDifferentiableAt model 𝓘(ℝ, ℝ) v x) (z : TangentSpace model x) :
    mvfderiv model (fun y ↦ Real.exp (-v y)) x z =
      -Real.exp (-v x) * mvfderiv model v x z := by
  change mvfderiv model (Real.exp ∘ (-v)) x z = _
  rw [mvfderiv_comp x Real.differentiableAt_exp.mdifferentiableAt hv.neg]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change (fderiv ℝ Real.exp ((-v) x)) (mvfderiv model (-v) x z) = _
  rw [(Real.hasDerivAt_exp ((-v) x)).hasFDerivAt.fderiv]
  change mvfderiv model (-v) x z * Real.exp (-v x) = _
  simp [mvfderiv_neg, mul_comm]

variable [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance killingFrameMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private lemma inner_covariant_add_eq_zero {U : Set M} (hU : IsOpen U)
    (Y Z : ∀ x : M, TangentSpace model x)
    (hY : ContMDiffOn model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M)) U)
    (hZ : ContMDiffOn model model.tangent ∞ (fun x ↦ (Z x : TangentBundle model M)) U)
    {c : ℝ} (hYZ : ∀ x ∈ U, inner ℝ (Y x) (Z x) = c)
    {x : M} (hx : x ∈ U) (W : ∀ x : M, TangentSpace model x) :
    inner ℝ (CovariantDerivative.leviCivitaConnection model M Y x (W x)) (Z x) +
      inner ℝ (Y x) (CovariantDerivative.leviCivitaConnection model M Z x (W x)) = 0 := by
  have hd : mvfderiv model (fun y ↦ inner ℝ (Y y) (Z y)) x = 0 :=
    mvfderiv_eq_zero_of_eventually_const
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hYZ y hy)
  have hmetric := CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)
  have hc := hmetric.mvfderiv_inner_eq W
      ((hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hZ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  simpa only [hd, zero_apply] using hc.symm

private lemma frame_connection_coefficients {U : Set M} (hU : IsOpen U)
    (n e : ∀ x : M, TangentSpace model x)
    (hn : ContMDiffOn model model.tangent ∞ (fun x ↦ (n x : TangentBundle model M)) U)
    (he : ContMDiffOn model model.tangent ∞ (fun x ↦ (e x : TangentBundle model M)) U)
    (hnn : ∀ x ∈ U, inner ℝ (n x) (n x) = 1)
    (hee : ∀ x ∈ U, inner ℝ (e x) (e x) = 1)
    (hne : ∀ x ∈ U, inner ℝ (n x) (e x) = 0)
    (a : M → ℝ)
    (hgeod : ∀ x ∈ U, CovariantDerivative.leviCivitaConnection model M n x (n x) = 0)
    (hdiv : ∀ x ∈ U, LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M n x).toLinearMap = -a x)
    {x : M} (hx : x ∈ U) :
    CovariantDerivative.leviCivitaConnection model M e x (n x) = 0 ∧
      CovariantDerivative.leviCivitaConnection model M e x (e x) = a x • n x := by
  let cov := CovariantDerivative.leviCivitaConnection model M
  have hne_n := inner_covariant_add_eq_zero hU n e hn he hne hx n
  have hee_n := inner_covariant_add_eq_zero hU e e he he hee hx n
  have hne_e := inner_covariant_add_eq_zero hU n e hn he hne hx e
  have hee_e := inner_covariant_add_eq_zero hU e e he he hee hx e
  change inner ℝ (cov n x (n x)) (e x) + inner ℝ (n x) (cov e x (n x)) = 0 at hne_n
  change inner ℝ (cov e x (n x)) (e x) + inner ℝ (e x) (cov e x (n x)) = 0 at hee_n
  change inner ℝ (cov n x (e x)) (e x) + inner ℝ (n x) (cov e x (e x)) = 0 at hne_e
  change inner ℝ (cov e x (e x)) (e x) + inner ℝ (e x) (cov e x (e x)) = 0 at hee_e
  have hgeod' : cov n x (n x) = 0 := hgeod x hx
  have hne_n' : inner ℝ (n x) (cov e x (n x)) = 0 := by
    simpa only [hgeod', inner_zero_left, zero_add] using hne_n
  have hee_n' : inner ℝ (e x) (cov e x (n x)) = 0 := by
    rw [real_inner_comm (e x) (cov e x (n x))] at hee_n
    linarith
  have hee_e' : inner ℝ (e x) (cov e x (e x)) = 0 := by
    rw [real_inner_comm (e x) (cov e x (e x))] at hee_e
    linarith
  have htrace := trace_pair (tangent_finrank x) (n x) (e x)
    (hnn x hx) (hee x hx) (hne x hx) (cov n x)
  have hne_e' : inner ℝ (n x) (cov e x (e x)) = a x := by
    rw [real_inner_comm (e x) (cov n x (e x))] at hne_e
    rw [hgeod', inner_zero_right, zero_add] at htrace
    have hh := hdiv x hx
    change LinearMap.trace ℝ (TangentSpace model x) (cov n x).toLinearMap = -a x at hh
    linarith
  have hspan := pair_decomposition (tangent_finrank x) (n x) (e x)
    (hnn x hx) (hee x hx) (hne x hx)
  constructor
  · simpa only [hne_n', hee_n', zero_smul, add_zero] using (hspan (cov e x (n x))).symm
  · simpa only [hne_e', hee_e', zero_smul, add_zero] using (hspan (cov e x (e x))).symm

/-- A smooth unit geodesic frame with the limit divergence and transverse equations
produces the genuine Killing field `exp(-v)e` on the same open set. -/
theorem isKillingOn_exp_neg_smul_of_frame {U : Set M} (hU : IsOpen U)
    (n e : ∀ x : M, TangentSpace model x) (v : M → ℝ)
    (hn : ContMDiffOn model model.tangent ∞ (fun x ↦ (n x : TangentBundle model M)) U)
    (he : ContMDiffOn model model.tangent ∞ (fun x ↦ (e x : TangentBundle model M)) U)
    (hv : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ v U)
    (hnn : ∀ x ∈ U, inner ℝ (n x) (n x) = 1)
    (hee : ∀ x ∈ U, inner ℝ (e x) (e x) = 1)
    (hne : ∀ x ∈ U, inner ℝ (n x) (e x) = 0)
    (hgeod : ∀ x ∈ U, CovariantDerivative.leviCivitaConnection model M n x (n x) = 0)
    (hdiv : ∀ x ∈ U, LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M n x).toLinearMap =
        -mvfderiv model v x (n x))
    (htrans : ∀ x ∈ U, mvfderiv model v x (e x) = 0) :
    IsKillingOn (fun x ↦ Real.exp (-v x) • e x) U := by
  let f : M → ℝ := fun x ↦ Real.exp (-v x)
  have hf : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f U :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn hv.neg
  change IsKillingOn (f • e) U
  refine ⟨hf.smul_section he, ?_⟩
  intro x hx z w
  let cov := CovariantDerivative.leviCivitaConnection model M
  have hxU := hU.mem_nhds hx
  have hex := (he.contMDiffAt hxU).mdifferentiableAt (by simp)
  have hfx := (hf.contMDiffAt hxU).mdifferentiableAt (by simp)
  have hvx := (hv.contMDiffAt hxU).mdifferentiableAt (by simp)
  have hprod : cov (f • e) x = f x • cov e x + (mvfderiv model f x).smulRight (e x) :=
    cov.isCovariantDerivativeOn.leibniz hex hfx
  obtain ⟨hEn, hEe⟩ := frame_connection_coefficients hU n e hn he hnn hee hne
    (fun y ↦ mvfderiv model v y (n y)) hgeod hdiv hx
  change cov e x (n x) = 0 at hEn
  change cov e x (e x) = mvfderiv model v x (n x) • n x at hEe
  have hAn : cov (f • e) x (n x) = -(f x * mvfderiv model v x (n x)) • e x := by
    rw [hprod]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hEn, smul_zero, zero_add]
    change mvfderiv model (fun y ↦ Real.exp (-v y)) x (n x) • e x = _
    rw [mvfderiv_exp_neg hvx]
    simp only [f, neg_mul]
  have hAe : cov (f • e) x (e x) = (f x * mvfderiv model v x (n x)) • n x := by
    rw [hprod]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hEe]
    change f x • (mvfderiv model v x (n x) • n x) +
      mvfderiv model (fun y ↦ Real.exp (-v y)) x (e x) • e x = _
    rw [mvfderiv_exp_neg hvx, htrans x hx]
    simp only [mul_zero, zero_smul, add_zero, smul_smul]
  exact skew_of_pair (tangent_finrank x) (n x) (e x) (hnn x hx) (hee x hx) (hne x hx)
    (cov (f • e) x) (f x * mvfderiv model v x (n x)) hAn hAe z w

/-- A nonempty open set carrying the weak smooth frame equations has a nonzero
local Killing field, with no global frame assumption outside that set. -/
theorem hasLocalKillingField_of_frame {U : Set M} (hU : IsOpen U) (hneU : U.Nonempty)
    (n e : ∀ x : M, TangentSpace model x) (v : M → ℝ)
    (hn : ContMDiffOn model model.tangent ∞ (fun x ↦ (n x : TangentBundle model M)) U)
    (he : ContMDiffOn model model.tangent ∞ (fun x ↦ (e x : TangentBundle model M)) U)
    (hv : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ v U)
    (hnn : ∀ x ∈ U, inner ℝ (n x) (n x) = 1)
    (hee : ∀ x ∈ U, inner ℝ (e x) (e x) = 1)
    (hne : ∀ x ∈ U, inner ℝ (n x) (e x) = 0)
    (hgeod : ∀ x ∈ U, CovariantDerivative.leviCivitaConnection model M n x (n x) = 0)
    (hdiv : ∀ x ∈ U, LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M n x).toLinearMap =
        -mvfderiv model v x (n x))
    (htrans : ∀ x ∈ U, mvfderiv model v x (e x) = 0) :
    HasLocalKillingField (M := M) := by
  refine ⟨U, (fun x ↦ Real.exp (-v x) • e x), hU,
    isKillingOn_exp_neg_smul_of_frame hU n e v hn he hv hnn hee hne hgeod hdiv htrans, ?_⟩
  obtain ⟨x, hx⟩ := hneU
  refine ⟨x, hx, smul_ne_zero (Real.exp_ne_zero _) ?_⟩
  intro he0
  have hh := hee x hx
  rw [he0, inner_zero_left] at hh
  exact zero_ne_one hh

end CriticalPoint
