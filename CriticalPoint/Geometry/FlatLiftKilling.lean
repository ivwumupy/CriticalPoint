module

public import CriticalPoint.Geometry.FlatParallelKernel
public import CriticalPoint.RevisedStatements
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Tactic

/-! Normalized local Killing fields in the Euclidean developing cover of §5.4. -/

public noncomputable section
open Bundle Filter Set VectorField
open scoped Topology Manifold ContDiff
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- Euclidean coordinates of the lift of a vector field under a local diffeomorphism. -/
@[expose] def flatLift (p : Plane → M) (X : ∀ y : M, TangentSpace model y) (z : Plane) : Plane :=
  NormedSpace.fromTangentSpace z (mpullback model model p X z)

omit [IsManifold model ∞ M] in
theorem push_flatLift (p : Plane → M) (hp : IsLocalDiffeomorph model model ∞ p)
    (X : ∀ y : M, TangentSpace model y) (z : Plane) :
    mfderiv model model p z ((NormedSpace.fromTangentSpace z).symm (flatLift p X z)) =
      X (p z) := by
  unfold flatLift
  rw [ContinuousLinearEquiv.symm_apply_apply, mpullback_apply]
  let e := (hp z).mfderivToContinuousLinearEquiv (by simp)
  change e ((e : TangentSpace model z →L[ℝ] TangentSpace model (p z)).inverse _) = _
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

private theorem exists_constant_lift {p : Plane → M} (hp : IsLocalDiffeomorph model model ∞ p)
    (z a : Plane) : ∃ Y : ∀ y : M, TangentSpace model y,
      ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) (p z) ∧
      flatLift p Y =ᶠ[𝓝 z] fun _ ↦ a := by
  let q := (hp z).localInverse
  let C (y : Plane) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm a
  let Y := mpullback model model q C
  have hs (w : Plane) : ContMDiffAt model model.tangent ∞ (fun y ↦ (C y : TangentBundle model Plane)) w :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr (show ContDiffAt ℝ ∞ (fun _ : Plane ↦ a) w from contDiffAt_const)
  refine ⟨Y, (hs _).mpullback_vectorField_preimage (hp z).contMDiffAt_localInverse
    ((hp z).localInverse_isLocalDiffeomorphAt.isInvertible_mfderiv (by simp)) (by simp), ?_⟩
  filter_upwards [(hp z).localInverse.open_target.mem_nhds (hp z).localInverse_mem_target,
    (hp.contMDiff.continuous.continuousAt (x := z)).eventually
      ((hp z).localInverse_open_source.mem_nhds (hp z).localInverse_mem_source)]
    with w hw hqp
  have hr : q (p w) = w := (hp z).localInverse_left_inv hw
  have heq : q ∘ p =ᶠ[𝓝 w] id :=
    Filter.eventually_of_mem ((hp z).localInverse.open_target.mem_nhds hw)
      (fun _ hy ↦ (hp z).localInverse_left_inv hy)
  let P := (hp w).mfderivToContinuousLinearEquiv (by simp)
  let Q := (q.isLocalDiffeomorphAt _ _ _ hqp).mfderivToContinuousLinearEquiv (by simp)
  have hcomp := heq.mfderiv_eq (I := model) (I' := model)
  rw [mfderiv_comp _ (q.mdifferentiableAt (by simp) hqp) ((hp w).mdifferentiableAt (by simp)),
    mfderiv_id] at hcomp
  change NormedSpace.fromTangentSpace w (P.toContinuousLinearMap.inverse
    (Q.toContinuousLinearMap.inverse (C (q (p w))))) = a
  rw [ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
  suffices ht : Q (P (C w)) = C (q (p w)) by
    change NormedSpace.fromTangentSpace w (P.symm (Q.symm (C (q (p w))))) = a
    rw [← ht, Q.symm_apply_apply, P.symm_apply_apply]
    exact (NormedSpace.fromTangentSpace w).apply_symm_apply a
  have ht := DFunLike.congr_fun hcomp (C w)
  exact ht.trans (by rw [hr]; rfl)

/-- A normalized Killing field preserving the conformal logarithm lifts to a
constant unit vector on each connected open portion of its inverse image. -/
theorem exists_const_flatLift_of_normalized_killing (g : SmoothMetric M) (v : M → ℝ)
    (p : Plane → M) (hp : IsLocalDiffeomorph model model ∞ p)
    (hg : ∀ z a b : Plane,
      let D := mfderiv model model p z
      let ι := (NormedSpace.fromTangentSpace z).symm
      g.inner (p z) (D (ι a)) (D (ι b)) = Real.exp (-2 * v (p z)) * inner ℝ a b)
    {V : Set M} (hV : IsOpen V) (hv : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ v V)
    (X : ∀ y : M, TangentSpace model y)
    (hX : letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      IsKillingOn X V)
    (hnorm : letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      ∀ x ∈ V, ‖X x‖ = Real.exp (-v x))
    (hinv : ∀ x ∈ V, mvfderiv model v x (X x) = 0)
    {U : Set Plane} (hU : IsOpen U) (hconn : IsPreconnected U) (hsub : U ⊆ p ⁻¹' V) :
    ∃ e : Plane, ∀ z ∈ U, flatLift p X z = e := by
  let _ : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsManifold model (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let D := CovariantDerivative.leviCivitaConnection model M
  have hs (z : Plane) (hz : z ∈ U) :=
    hX.1.contMDiffAt (hV.mem_nhds (hsub hz))
  apply exists_const_of_unit_plane_killing hU hconn
  · intro z hz
    have h := (hs z hz).mpullback_vectorField_preimage (hp z).contMDiffAt
      ((hp z).isInvertible_mfderiv (by simp)) (by simp)
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp h).differentiableAt (by simp) |>.differentiableWithinAt
  · intro z hz
    have h := hg z (flatLift p X z) (flatLift p X z)
    dsimp only at h
    rw [push_flatLift p hp, show g.inner (p z) (X (p z)) (X (p z)) = ‖X (p z)‖ ^ 2 from
      real_inner_self_eq_norm_sq (X (p z)), hnorm _ (hsub hz), real_inner_self_eq_norm_sq] at h
    have he : Real.exp (-2 * v (p z)) = Real.exp (-v (p z)) ^ 2 := by
      rw [show -2 * v (p z) = -v (p z) + -v (p z) by ring, Real.exp_add, pow_two]
    rw [he] at h
    have hsq : 1 = ‖flatLift p X z‖ ^ 2 := mul_left_cancel₀
      (pow_ne_zero 2 (Real.exp_ne_zero _)) ((mul_one _).trans h)
    nlinarith [norm_nonneg (flatLift p X z)]
  · intro z hz
    let L := fderiv ℝ (flatLift p X) z
    have hdiag (a : Plane) : inner ℝ (L a) a = 0 := by
      obtain ⟨Y, hY, hconst⟩ := exists_constant_lift hp z a
      have hdY := hY.mdifferentiableAt (by simp)
      have hdX := (hs z hz).mdifferentiableAt (by simp)
      have htor := (CovariantDerivative.torsion_eq_zero_iff D).mp
        (CovariantDerivative.torsion_leviCivitaConnection_eq_zero model (M := M)) hdY hdX
      have hb := mpullback_mlieBracket hdY hdX (hp z).contMDiffAt (by simp)
      have hbf : flatLift p (mlieBracket model Y X) z = L a := by
        change NormedSpace.fromTangentSpace z (mpullback model model p (mlieBracket model Y X) z) = _
        rw [hb, ← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
        change lieBracketWithin ℝ (flatLift p Y) (flatLift p X) univ z = L a
        rw [lieBracketWithin_univ, lieBracket_eq]
        change L (flatLift p Y z) - fderiv ℝ (flatLift p Y) z (flatLift p X z) = _
        rw [hconst.eq_of_nhds, hconst.fderiv_eq, fderiv_const_apply, zero_apply, sub_zero]
      have hgram : (fun w ↦ g.inner (p w) (Y (p w)) (Y (p w))) =ᶠ[𝓝 z]
          fun w ↦ Real.exp (-2 * v (p w)) * inner ℝ a a := by
        filter_upwards [hconst] with w hw
        have h := hg w (flatLift p Y w) (flatLift p Y w)
        dsimp only at h
        rwa [push_flatLift p hp, hw] at h
      have h₁ := (CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)).mvfderiv_inner_eq X hdY hdY
      have hG : MDifferentiableAt model 𝓘(ℝ, ℝ)
          (fun y ↦ inner ℝ (Y y) (Y y)) (p z) :=
        (hY.inner_bundle hY).mdifferentiableAt (by simp)
      have hvz := (hv.contMDiffAt (hV.mem_nhds (hsub hz))).mdifferentiableAt (by simp)
      let G (y : M) := inner ℝ (Y y) (Y y)
      let H (t : ℝ) := Real.exp (-2 * t) * inner ℝ a a
      have hH : Differentiable ℝ H := by dsimp [H]; fun_prop
      have hfunc : G ∘ p =ᶠ[𝓝 z] H ∘ v ∘ p := hgram
      have hder := hfunc.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
      have hdz := (hp z).mdifferentiableAt (by simp)
      rw [mfderiv_comp z hG hdz, mfderiv_comp z ((hH _).mdifferentiableAt)
        (hvz.comp z hdz), mfderiv_comp z hvz hdz] at hder
      have h := DFunLike.congr_fun hder ((NormedSpace.fromTangentSpace z).symm (flatLift p X z))
      simp only [ContinuousLinearMap.comp_apply, push_flatLift p hp] at h
      have hin : mfderiv model 𝓘(ℝ, ℝ) v (p z) (X (p z)) = 0 := hinv _ (hsub hz)
      rw [hin, map_zero] at h
      have hzero : mvfderiv model G (p z) (X (p z)) = 0 := h
      change mvfderiv model G (p z) (X (p z)) =
        inner ℝ (D Y (p z) (X (p z))) (Y (p z)) + inner ℝ (Y (p z)) (D Y (p z) (X (p z))) at h₁
      rw [hzero, real_inner_comm (D Y (p z) (X (p z))) (Y (p z))] at h₁
      have hk := hX.2 (p z) (hsub hz) (Y (p z)) (Y (p z))
      change inner ℝ (D X (p z) (Y (p z))) (Y (p z)) +
        inner ℝ (Y (p z)) (D X (p z) (Y (p z))) = 0 at hk
      rw [real_inner_comm (D X (p z) (Y (p z))) (Y (p z))] at hk
      have hbr := hg z (flatLift p (mlieBracket model Y X) z) (flatLift p Y z)
      dsimp only at hbr
      rw [push_flatLift p hp, push_flatLift p hp, hbf, hconst.eq_of_nhds, ← htor] at hbr
      change inner ℝ (D X (p z) (Y (p z)) - D Y (p z) (X (p z))) (Y (p z)) = _ at hbr
      rw [inner_sub_left] at hbr
      have hz' : Real.exp (-2 * v (p z)) * inner ℝ (L a) a = 0 := by linarith
      exact (mul_eq_zero.mp hz').resolve_left (Real.exp_ne_zero _)
    intro a b
    have hab := hdiag (a + b)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hdiag, hdiag,
      zero_add, add_zero, real_inner_comm a (L b)] at hab
    exact hab

end CriticalPoint
