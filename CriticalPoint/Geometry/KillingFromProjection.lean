module

public import CriticalPoint.Geometry.RankOneDivergence
import CriticalPoint.Geometry.ProjectionFrame
import CriticalPoint.Geometry.KillingFromFrame
import Mathlib.Tactic.Linarith

/-!
# A local Killing field from actual projection balances

On a nonempty open set, a smooth self-adjoint idempotent trace-one tangent
endomorphism `Q` and a smooth scalar `v` satisfying `Q (gradient v) = gradient v`
and `endomorphismDivergence Q = -Q (gradient v)` produce a genuine local
Killing field. Smoothness is required only on that open set. No frame or
frame differential equations are supplied as hypotheses, and the ambient
metric, connection, and divergence are unchanged.

The actual projection-frame theorem supplies a smooth orthonormal pair `n,e`
on a smaller nonempty open set with `Q z = inner n z • n`. The rank-one
divergence formula and metric differentiation of `inner n n = 1` give
`trace (∇n) = -dv(n)` and `∇_n n = 0`. Gradient duality and the alignment
balance give `dv(e) = 0`. The existing frame-to-Killing theorem then constructs
`exp(-v)e`, including its smoothness, Killing equation, and nonvanishing.
There is no assumption of a global frame, even on the original open set.

This is the smooth projection-balances-to-local-Killing step in Gu–Yau,
`critical-points.pdf`, §5.3. Obtaining these actual balances from the limiting
eigenfunction sequence, and the final rigidity argument of Theorem 1.1,
remain separate results.
-/

@[expose] public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance killingProjectionMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma inner_leviCivita_unit_self
    (n : ∀ y : M, TangentSpace model y) {x : M}
    (hn : MDifferentiableAt model model.tangent (fun y ↦ (n y : TangentBundle model M)) x)
    (hunit : ∀ᶠ y in 𝓝 x, inner ℝ (n y) (n y) = 1) :
    inner ℝ (∇ n x (n x)) (n x) = 0 := by
  have heq : (fun y ↦ inner ℝ (n y) (n y)) =ᶠ[𝓝 x] (fun _ : M ↦ (1 : ℝ)) := hunit
  have hzero : mvfderiv model (fun y ↦ inner ℝ (n y) (n y)) x = 0 := by
    have hmf : mfderiv model 𝓘(ℝ, ℝ) (fun y ↦ inner ℝ (n y) (n y)) x = 0 := by
      simpa [mfderiv_const] using heq.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
    simp [mvfderiv, hmf]
  have hinner :=
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)).mvfderiv_inner_eq
      n hn hn
  have hsum : inner ℝ (∇ n x (n x)) (n x) + inner ℝ (n x) (∇ n x (n x)) = 0 := by
    simpa only [hzero, zero_apply] using hinner.symm
  rw [real_inner_comm (∇ n x (n x)) (n x)] at hsum
  linarith

/-- Proposition 5.4 at a prescribed regular point. The Killing field is in
the kernel of the limiting projection and has the normalization used for
descent from the Euclidean covering. -/
theorem exists_normalized_killing_of_projection_balances
    {U : Set M} (hU : IsOpen U) {x₀ : M} (hx₀ : x₀ ∈ U)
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
    ∃ (V : Set M) (X : ∀ x : M, TangentSpace model x),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ IsKillingOn X V ∧
        ∀ x ∈ V, Q x (X x) = 0 ∧ ‖X x‖ = Real.exp (-v x) ∧
          mvfderiv model v x (X x) = 0 := by
  obtain ⟨V, n, e, hV, hxV, hVU, hn, he, hnn, hee, hne, hrep⟩ :=
    exists_local_orthonormal_frame_of_rankOneProjection hU Q hQ hsym hidem htrace hx₀
  have hweak : ∀ x ∈ V, ∇ n x (n x) = 0 ∧
      LinearMap.trace ℝ (TangentSpace model x) (∇ n x).toLinearMap =
        -mvfderiv model v x (n x) := by
    intro x hx
    have hnx := (hn.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp)
    have hQx := (hQ.contMDiffAt (hU.mem_nhds (hVU hx))).mdifferentiableAt (by simp)
    have hrep' : ∀ᶠ y in 𝓝 x, ∀ z, Q y z = inner ℝ (n y) z • n y :=
      Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy ↦ hrep y hy
    have hunit : ∀ᶠ y in 𝓝 x, inner ℝ (n y) (n y) = 1 :=
      Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy ↦ hnn y hy
    have horth := inner_leviCivita_unit_self n hnx hunit
    have hgrad : inner ℝ (n x) (gradient v x) = mvfderiv model v x (n x) := by
      rw [real_inner_comm (gradient v x) (n x)]
      exact InnerProductSpace.toDual_symm_apply
    have hb := hbalance x (hVU hx)
    rw [endomorphismDivergence_rankOne Q n hQx hnx hrep', hrep x hx, hgrad] at hb
    have ht := congrArg (fun z : TangentSpace model x ↦ inner ℝ z (n x)) hb
    simp only [inner_add_left, real_inner_smul_left, inner_neg_left,
      hnn x hx, horth, mul_one, add_zero] at ht
    refine ⟨?_, ht⟩
    rw [ht, neg_smul] at hb
    exact add_left_cancel (hb.trans (add_zero _).symm)
  have htrans : ∀ x ∈ V, mvfderiv model v x (e x) = 0 := by
    intro x hx
    have hgrad : inner ℝ (gradient v x) (e x) = mvfderiv model v x (e x) :=
      InnerProductSpace.toDual_symm_apply
    rw [← hgrad, ← halign x (hVU hx), hrep x hx, real_inner_smul_left, hne x hx, mul_zero]
  refine ⟨V, fun x ↦ Real.exp (-v x) • e x, hV, hxV, hVU,
    isKillingOn_exp_neg_smul_of_frame hV n e v hn he (hv.mono hVU) hnn hee hne
      (fun x hx ↦ (hweak x hx).1) (fun x hx ↦ (hweak x hx).2) htrans, ?_⟩
  intro x hx
  have hnorm : ‖e x‖ = 1 := by
    have h := hee x hx
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (e x)]
  simp [hrep x hx, real_inner_smul_right, hne x hx, norm_smul, hnorm, htrans x hx,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- Actual smooth rank-one projection balances force a nonzero local Killing field. -/
theorem hasLocalKillingField_of_projection_balances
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
    HasLocalKillingField (M := M) := by
  obtain ⟨x, hx⟩ := hneU
  obtain ⟨V, X, hV, hxV, _, hX, hnorm⟩ :=
    exists_normalized_killing_of_projection_balances hU hx Q v hQ hv hsym hidem htrace
      halign hbalance
  refine ⟨V, X, hV, hX, x, hxV, ?_⟩
  intro hzero
  exact (Real.exp_ne_zero _) ((hnorm x hxV).2.1.symm.trans (hzero ▸ norm_zero))

end CriticalPoint
