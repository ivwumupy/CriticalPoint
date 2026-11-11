module

public import CriticalPoint.RevisedStatements
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! A surface presented by a full lattice of translations has torus topology. -/

@[expose] public section
noncomputable section
open Filter Function Module Set
open scoped Manifold ContDiff Topology

namespace CriticalPoint

private def circleAngle (t : ℝ) (z : Circle) : ℝ :=
  t + Complex.arg ((Circle.exp (-t) * z : Circle) : ℂ)

private theorem exp_circleAngle (t : ℝ) (z : Circle) :
    Circle.exp (circleAngle t z) = z := by
  rw [circleAngle, Circle.exp_add, Circle.exp_arg]
  simp

private theorem smooth_circleAngle (t : ℝ) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (circleAngle t) (Circle.exp t) := by
  let R : Circle → Circle := fun z ↦ Circle.exp (-t) * z
  let : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hR : ContMDiff (𝓡 1) (𝓡 1) ∞ R := contMDiff_const.mul contMDiff_id
  have hZ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (R z : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hR
  have h1 : (R (Circle.exp t) : ℂ) = 1 := by simp [R]
  have hslit : (R (Circle.exp t) : ℂ) ∈ Complex.slitPlane := by rw [h1]; simp
  have hlog : ContDiffAt ℝ ∞ Complex.log (R (Circle.exp t) : ℂ) :=
    (Complex.contDiffAt_log hslit).restrict_scalars ℝ
  have ha : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z : Circle ↦ Complex.arg (R z : ℂ)) (Circle.exp t) := by
    have hi : ContDiffAt ℝ ∞ (Complex.im ∘ Complex.log) (R (Circle.exp t) : ℂ) :=
      Complex.imCLM.contDiff.contDiffAt.comp _ hlog
    simpa only [comp_def, Complex.log_im] using hi.contMDiffAt.comp (Circle.exp t) (hZ _)
  exact contMDiffAt_const.add ha

private theorem mem_lattice_iff_integral_coordinates (Γ : Submodule ℤ Plane)
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] (b : Basis (Fin 2) ℤ Γ) (w : Plane) :
    w ∈ Γ ↔ ∀ i : Fin 2, ∃ m : ℤ, (b.ofZLatticeBasis ℝ).equivFun w i = (m : ℝ) := by
  constructor
  · intro hw i
    exact ⟨b.repr ⟨w, hw⟩ i, b.ofZLatticeBasis_repr_apply ℝ Γ ⟨w, hw⟩ i⟩
  · intro h
    choose m hm using h
    let u : Γ := b.equivFun.symm m
    have he : (u : Plane) = w := by
      apply (b.ofZLatticeBasis ℝ).equivFun.injective
      funext i
      rw [(b.ofZLatticeBasis ℝ).equivFun_apply, b.ofZLatticeBasis_repr_apply ℝ Γ u i, hm i]
      change ((b.equivFun u i : ℤ) : ℝ) = (m i : ℝ)
      rw [LinearEquiv.apply_symm_apply]
    exact he ▸ u.property

/-- A smooth translation quotient of the Euclidean plane by a full lattice is
smoothly diffeomorphic to the product of two unit circles. -/
theorem isTorusSurface_of_translation_lattice {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] (Γ : Submodule ℤ Plane) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {p : Plane → M} (hp : IsLocalDiffeomorph model model ∞ p) (hs : Surjective p)
    (hfiber : ∀ z w, p z = p w ↔ z - w ∈ Γ) : IsTorusSurface M := by
  classical
  let b : Basis (Fin 2) ℤ Γ := (Free.chooseBasis ℤ Γ).reindex
    (Fintype.equivOfCardEq (by
      rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ, finrank_euclideanSpace]))
  let A := (b.ofZLatticeBasis ℝ).equivFun.toContinuousLinearEquiv
  let period := 2 * Real.pi
  have hperiod : period ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  let q (x : Plane) : Circle × Circle :=
    (Circle.exp (period * A x 0), Circle.exp (period * A x 1))
  have hq : ContMDiff model ((𝓡 1).prod (𝓡 1)) ∞ q := by
    have hsmooth (i : Fin 2) : ContMDiff model (𝓡 1) ∞
        (fun x ↦ Circle.exp (period * A x i)) :=
      contMDiff_circleExp.comp (ContDiff.contMDiff (contDiff_const.mul
        ((contDiff_pi.mp A.contDiff) i)))
    exact (hsmooth 0).prodMk (hsmooth 1)
  have hfibre (z w : Plane) : q z = q w ↔ z - w ∈ Γ := by
    rw [mem_lattice_iff_integral_coordinates Γ b]
    have hcoord (i : Fin 2) : Circle.exp (period * A z i) =
        Circle.exp (period * A w i) ↔ ∃ m : ℤ, A (z - w) i = (m : ℝ) := by
      rw [Circle.exp_eq_exp]
      apply exists_congr
      intro m
      change period * A z i = period * A w i + (m : ℝ) * period ↔ _
      rw [map_sub, Pi.sub_apply]
      constructor
      · intro h
        apply mul_left_cancel₀ hperiod
        linear_combination h
      · intro h
        linear_combination period * h
    constructor
    · intro h i
      fin_cases i
      · exact (hcoord 0).mp (congrArg Prod.fst h)
      · exact (hcoord 1).mp (congrArg Prod.snd h)
    · intro h
      exact Prod.ext ((hcoord 0).mpr (h 0)) ((hcoord 1).mpr (h 1))
  let s (x : Plane) (y : Circle × Circle) : Plane :=
    A.symm ((LinearEquiv.finTwoArrow ℝ ℝ).symm
      (circleAngle (period * A x 0) y.1 / period, circleAngle (period * A x 1) y.2 / period))
  have hsq (x : Plane) (y : Circle × Circle) : q (s x y) = y := by
    have h (u v : ℝ) : (LinearEquiv.finTwoArrow ℝ ℝ).symm (u, v) 0 = u ∧
        (LinearEquiv.finTwoArrow ℝ ℝ).symm (u, v) 1 = v := by
      have he := (LinearEquiv.finTwoArrow ℝ ℝ).apply_symm_apply (u, v)
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    obtain ⟨h0, h1⟩ := h (circleAngle (period * A x 0) y.1 / period)
      (circleAngle (period * A x 1) y.2 / period)
    apply Prod.ext
    · change Circle.exp (period * A (s x y) 0) = y.1
      dsimp only [s]
      rw [A.apply_symm_apply, h0, mul_div_cancel₀ _ hperiod, exp_circleAngle]
    · change Circle.exp (period * A (s x y) 1) = y.2
      dsimp only [s]
      rw [A.apply_symm_apply, h1, mul_div_cancel₀ _ hperiod, exp_circleAngle]
  have hss (x : Plane) : ContMDiffAt ((𝓡 1).prod (𝓡 1)) model ∞ (s x) (q x) := by
    let E := (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv
    have hE : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) model ∞
        (fun v : ℝ × ℝ ↦ A.symm (E v)) := by
      have hprod : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
          (id : ℝ × ℝ → ℝ × ℝ) :=
        (contMDiff_prod_module_iff id).mpr ⟨contMDiff_fst, contMDiff_snd⟩
      exact (A.symm.contDiff.comp E.contDiff).contMDiff.comp hprod
    have hfst : ContMDiffAt ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞
        (Prod.fst : Circle × Circle → Circle) (q x) := contMDiffAt_fst
    have hsnd : ContMDiffAt ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞
        (Prod.snd : Circle × Circle → Circle) (q x) := contMDiffAt_snd
    have h0 := (smooth_circleAngle (period * A x 0)).comp (q x) hfst
    have h1 := (smooth_circleAngle (period * A x 1)).comp (q x) hsnd
    have hscale : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ t / period) := by
      apply ContDiff.contMDiff
      apply ContDiff.div contDiff_id contDiff_const
      exact fun _ ↦ hperiod
    exact (hE _).comp (q x) (((hscale _).comp (q x) h0).prodMk
      ((hscale _).comp (q x) h1))
  let F (m : M) : Circle × Circle := q (hs m).choose
  have hF (z : Plane) : F (p z) = q z :=
    (hfibre _ _).mpr ((hfiber _ _).mp (hs (p z)).choose_spec)
  have hinj : Injective F := by
    intro y z h
    obtain ⟨a, rfl⟩ := hs y
    obtain ⟨b', rfl⟩ := hs z
    exact (hfiber a b').mpr ((hfibre a b').mp (by simpa only [hF] using h))
  have hsurj : Surjective F := fun y ↦ ⟨p (s 0 y), (hF _).trans (hsq 0 y)⟩
  let e := Equiv.ofBijective F ⟨hinj, hsurj⟩
  refine ⟨{ toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    apply ((hq _).comp (p x) (hp x).contMDiffAt_localInverse).congr_of_eventuallyEq
    filter_upwards [(hp x).localInverse_eventuallyEq_right] with y hy
    change F y = q ((hp x).localInverse y)
    exact (congrArg F hy.symm).trans (hF _)
  · intro y
    let x := s 0 y
    have hxy : q x = y := hsq 0 y
    have hsmooth := (hp.contMDiff _).comp (q x) (hss x)
    rw [hxy] at hsmooth
    have he : e.symm = p ∘ s x := by
      funext z
      change e.symm z = p (s x z)
      apply e.injective
      rw [e.apply_symm_apply]
      exact ((hF _).trans (hsq x z)).symm
    rwa [he]

end CriticalPoint
