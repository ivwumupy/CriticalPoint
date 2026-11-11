module

public import CriticalPoint.Geometry.RankOneDivergence
import CriticalPoint.Geometry.ProjectionFrame
import CriticalPoint.Geometry.LocalGradientPotential
import CriticalPoint.Geometry.LocalScalarFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Local isoparametric functions from projection balances

On a nonempty open subset of the production smooth surface, let `Q` be a
smooth self-adjoint idempotent tangent endomorphism of trace one and let `v`
be smooth. The actual balances `Q (gradient v) = gradient v` and
`endomorphismDivergence Q = -Q (gradient v)` give, after shrinking, smooth
functions `s` and `V` satisfying
`Q = gradient s ⊗ gradient s`, `v = V ∘ s`, `‖gradient s‖² = 1`, and
`laplacian s = -deriv V ∘ s`. The one-variable function is smooth on an
explicit open interval containing the local range of `s`. All operators use
the caller's original Riemannian metric and smooth-metric instance.

The local projection frame supplies a unit field `n` and its orthogonal
complement. The rank-one divergence formula and metric compatibility give
`∇_n n = 0` and `div n = -dv(n)`. In dimension two, unit length and the
geodesic equation make `∇n` self-adjoint. The local potential theorem then
constructs `s` with `gradient s = n`. Alignment implies `ker ds ⊆ ker dv`,
so the local scalar-factorization theorem constructs `V`. Germ congruence
for the actual connection and the chain rule give the Laplacian identity.

Source: Gu–Yau, `critical-points.pdf`, Proposition 5.5, pp. 19–20. This
constructs the explicit isoparametric representation used in the final
local-Killing-field argument; the preceding weak-to-smooth projection
limit is a separate result.
-/

@[expose] public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

private lemma pair_decomposition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.finrank ℝ E = 2) (n e : E)
    (hn : inner ℝ n n = 1) (he : inner ℝ e e = 1) (hne : inner ℝ n e = 0) (z : E) :
    inner ℝ n z • n + inner ℝ e z • e = z := by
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
  let b := OrthonormalBasis.mk hf hsp
  simpa [b, OrthonormalBasis.coe_mk, Fin.sum_univ_two, f] using b.sum_repr' z

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance isoparametricMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma inner_covariant_unit
    (n W : ∀ y : M, TangentSpace model y) {x : M}
    (hn : MDifferentiableAt model model.tangent (fun y ↦ (n y : TangentBundle model M)) x)
    (hunit : ∀ᶠ y in 𝓝 x, inner ℝ (n y) (n y) = 1) :
    inner ℝ (∇ n x (W x)) (n x) = 0 := by
  have heq : (fun y ↦ inner ℝ (n y) (n y)) =ᶠ[𝓝 x] (fun _ : M ↦ (1 : ℝ)) := hunit
  have hzero : mvfderiv model (fun y ↦ inner ℝ (n y) (n y)) x = 0 := by
    have hmf : mfderiv model 𝓘(ℝ, ℝ) (fun y ↦ inner ℝ (n y) (n y)) x = 0 := by
      simpa [mfderiv_const] using heq.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
    simp [mvfderiv, hmf]
  have hinner :=
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)).mvfderiv_inner_eq
      W hn hn
  have hsum : inner ℝ (∇ n x (W x)) (n x) + inner ℝ (n x) (∇ n x (W x)) = 0 := by
    simpa only [hzero, zero_apply] using hinner.symm
  rw [real_inner_comm (∇ n x (W x)) (n x)] at hsum
  linarith

private lemma symmetric_covariantDerivative_of_unit_geodesic
    {U : Set M} (hU : IsOpen U) (n e : ∀ y : M, TangentSpace model y)
    (hn : ContMDiffOn model model.tangent ∞ (fun y ↦ (n y : TangentBundle model M)) U)
    (hnn : ∀ y ∈ U, inner ℝ (n y) (n y) = 1)
    (hee : ∀ y ∈ U, inner ℝ (e y) (e y) = 1)
    (hne : ∀ y ∈ U, inner ℝ (n y) (e y) = 0)
    (hgeod : ∀ y ∈ U, ∇ n y (n y) = 0)
    {x : M} (hx : x ∈ U) (z w : TangentSpace model x) :
    inner ℝ (∇ n x z) w = inner ℝ z (∇ n x w) := by
  have hnx := (hn.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hunit : ∀ᶠ y in 𝓝 x, inner ℝ (n y) (n y) = 1 :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hnn y hy
  have horth := inner_covariant_unit n e hnx hunit
  have horth' : inner ℝ (n x) (∇ n x (e x)) = 0 := by
    rw [real_inner_comm]
    exact horth
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  have hspan := pair_decomposition hdim (n x) (e x) (hnn x hx) (hee x hx) (hne x hx)
  rw [← hspan z, ← hspan w]
  simp only [map_add, map_smul, hgeod x hx, smul_zero, zero_add,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    horth, horth', mul_zero, zero_add]
  rw [real_inner_comm (∇ n x (e x)) (e x)]

/-- Smooth rank-one projection balances give a local unit-gradient
isoparametric representation, with a smooth scalar profile on an open interval. -/
theorem exists_local_isoparametric_of_projection_balances
    {U : Set M} (hU : IsOpen U) (hneU : U.Nonempty)
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (v : M → ℝ)
    (hQ : ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) U)
    (hv : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ v U)
    (hsym : ∀ y ∈ U, ∀ z w, inner ℝ (Q y z) w = inner ℝ z (Q y w))
    (hidem : ∀ y ∈ U, ∀ z, Q y (Q y z) = Q y z)
    (htrace : ∀ y ∈ U, LinearMap.trace ℝ (TangentSpace model y) (Q y).toLinearMap = 1)
    (halign : ∀ y ∈ U, Q y (gradient v y) = gradient v y)
    (hbalance : ∀ y ∈ U, endomorphismDivergence Q y = -(Q y (gradient v y))) :
    ∃ (W : Set M) (s : M → ℝ) (V : ℝ → ℝ) (a b : ℝ),
      IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ a < b ∧
      ContMDiffOn model 𝓘(ℝ, ℝ) ∞ s W ∧ ContDiffOn ℝ ∞ V (Ioo a b) ∧
      MapsTo s W (Ioo a b) ∧
      (∀ y ∈ W, ∀ z, Q y z = inner ℝ (gradient s y) z • gradient s y) ∧
      (∀ y ∈ W, v y = V (s y)) ∧
      (∀ y ∈ W, ‖gradient s y‖ ^ 2 = 1) ∧
      ∀ y ∈ W, laplacian s y = -deriv V (s y) := by
  obtain ⟨x₀, hx₀⟩ := hneU
  obtain ⟨D, n, e, hD, hxD, hDU, hn, _he, hnn, hee, hne, hrep⟩ :=
    exists_local_orthonormal_frame_of_rankOneProjection hU Q hQ hsym hidem htrace hx₀
  have hweak : ∀ x ∈ D, ∇ n x (n x) = 0 ∧
      LinearMap.trace ℝ (TangentSpace model x) (∇ n x).toLinearMap =
        -mvfderiv model v x (n x) := by
    intro x hx
    have hnx := (hn.contMDiffAt (hD.mem_nhds hx)).mdifferentiableAt (by simp)
    have hQx := (hQ.contMDiffAt (hU.mem_nhds (hDU hx))).mdifferentiableAt (by simp)
    have hrep' : ∀ᶠ y in 𝓝 x, ∀ z, Q y z = inner ℝ (n y) z • n y :=
      Filter.eventually_of_mem (hD.mem_nhds hx) fun y hy ↦ hrep y hy
    have hunit : ∀ᶠ y in 𝓝 x, inner ℝ (n y) (n y) = 1 :=
      Filter.eventually_of_mem (hD.mem_nhds hx) fun y hy ↦ hnn y hy
    have horth := inner_covariant_unit n n hnx hunit
    have hgrad : inner ℝ (n x) (gradient v x) = mvfderiv model v x (n x) := by
      rw [real_inner_comm (gradient v x) (n x)]
      exact InnerProductSpace.toDual_symm_apply
    have hb := hbalance x (hDU hx)
    rw [endomorphismDivergence_rankOne Q n hQx hnx hrep', hrep x hx, hgrad] at hb
    have ht := congrArg (fun z : TangentSpace model x ↦ inner ℝ z (n x)) hb
    simp only [inner_add_left, real_inner_smul_left, inner_neg_left,
      hnn x hx, horth, mul_one, add_zero] at ht
    refine ⟨?_, ht⟩
    rw [ht, neg_smul] at hb
    exact add_left_cancel (hb.trans (add_zero _).symm)
  have hsymn : ∀ y ∈ D, ∀ z w, inner ℝ (∇ n y z) w = inner ℝ z (∇ n y w) :=
    fun _ hy z w ↦ symmetric_covariantDerivative_of_unit_geodesic hD n e hn hnn hee hne
      (fun y hy ↦ (hweak y hy).1) hy z w
  obtain ⟨E, s, hE, hxE, hED, hs, hgrad⟩ :=
    exists_local_gradient_of_symmetric_covariantDerivative hD n hn hsymn hxD
  have hnonzero : mfderiv model 𝓘(ℝ, ℝ) s x₀ ≠ 0 := by
    intro hzero
    have hnzero : n x₀ = 0 := by
      rw [← hgrad x₀ hxE]
      simp only [gradient, hzero]
      exact map_zero _
    have hunit := hnn x₀ (hED hxE)
    simp [hnzero] at hunit
  have hker : ∀ y ∈ E, ∀ z, mfderiv model 𝓘(ℝ, ℝ) s y z = 0 →
      mfderiv model 𝓘(ℝ, ℝ) v y z = 0 := by
    intro y hy z hz
    have horth : inner ℝ (n y) z = 0 := by
      rw [← hgrad y hy]
      exact InnerProductSpace.toDual_symm_apply.trans hz
    have hdual : inner ℝ (gradient v y) z = mfderiv model 𝓘(ℝ, ℝ) v y z :=
      InnerProductSpace.toDual_symm_apply
    rw [← hdual, ← halign y (hDU (hED hy)), hrep y (hED hy),
      real_inner_smul_left, horth, mul_zero]
    rfl
  obtain ⟨W, V, a, b, hW, hxW, hWE, hab, hsrange, hV, hfactor⟩ :=
    exists_local_scalar_factorization_of_ker_le hE s v hs
      (hv.mono (hED.trans hDU)) hker hxE hnonzero
  refine ⟨W, s, V, a, b, hW, ⟨x₀, hxW⟩, hWE.trans (hED.trans hDU), hab,
    hs.mono hWE, hV, hsrange, ?_, hfactor, ?_, ?_⟩
  · intro y hy z
    rw [hgrad y (hWE hy)]
    exact hrep y (hED (hWE hy)) z
  · intro y hy
    rw [hgrad y (hWE hy), ← real_inner_self_eq_norm_sq]
    exact hnn y (hED (hWE hy))
  · intro y hy
    have hny := (hn.contMDiffAt (hD.mem_nhds (hED (hWE hy)))).mdifferentiableAt (by simp)
    have heq : ∀ᶠ z in 𝓝 y, gradient s z = n z :=
      Filter.eventually_of_mem (hE.mem_nhds (hWE hy)) fun z hz ↦ hgrad z hz
    have hgy : MDifferentiableAt model model.tangent
        (fun z ↦ (gradient s z : TangentBundle model M)) y :=
      hny.congr_of_eventuallyEq (heq.mono fun z hz ↦ congrArg (fun t : TangentSpace model z ↦
        (t : TangentBundle model M)) hz)
    have hcov := (∇).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hgy hny
      (by simp) heq
    have hchain : mvfderiv model v y (n y) = deriv V (s y) := by
      have hsy := (hs.contMDiffAt (hE.mem_nhds (hWE hy))).mdifferentiableAt (by simp)
      have hVy := ((hV (s y) (hsrange hy)).contDiffAt
        (isOpen_Ioo.mem_nhds (hsrange hy))).differentiableAt (by simp)
      have hlocal : v =ᶠ[𝓝 y] V ∘ s :=
        Filter.eventually_of_mem (hW.mem_nhds hy) fun z hz ↦ hfactor z hz
      have hmf := hlocal.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
      have hds : mvfderiv model s y (n y) = 1 := by
        have hd : inner ℝ (gradient s y) (n y) = mvfderiv model s y (n y) :=
          InnerProductSpace.toDual_symm_apply
        rw [← hd, hgrad y (hWE hy)]
        exact hnn y (hED (hWE hy))
      change mfderiv model 𝓘(ℝ, ℝ) v y (n y) = _
      rw [hmf]
      change mvfderiv model (V ∘ s) y (n y) = _
      rw [mvfderiv_comp y hVy.mdifferentiableAt hsy]
      simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
      rw [hVy.hasDerivAt.hasFDerivAt.fderiv]
      change mvfderiv model s y (n y) * deriv V (s y) = _
      rw [hds, one_mul]
    change LinearMap.trace ℝ (TangentSpace model y) (∇ (gradient s) y).toLinearMap = _
    rw [hcov, (hweak y (hED (hWE hy))).2, hchain]

end CriticalPoint
