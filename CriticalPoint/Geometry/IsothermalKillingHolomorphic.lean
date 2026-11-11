module

public import CriticalPoint.Geometry.IsothermalCoordinates
public import CriticalPoint.RevisedStatements
import CriticalPoint.Geometry.IsothermalLaplacian
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Tactic

/-! Complex differentiability of the coordinate components of a surface Killing field. -/

public noncomputable section
open Bundle Filter Set VectorField Complex
open scoped Topology Manifold ContDiff ComplexConjugate
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
local notation "ℂm" => 𝓘(ℝ, ℂ)

/-- In an isothermal chart the derivative of a Killing field is complex linear. -/
theorem isothermal_killing_differentiableAt (g : SmoothMetric M) (c : OpenPartialHomeomorph M ℂ)
    (σ : ℂ → ℝ) (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) (hσ : ContDiffOn ℝ ∞ σ c.target)
    (hg : ∀ z ∈ c.target, ∀ a b : ℂ,
      g.inner (c.symm z) (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm a))
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm b)) =
          Real.exp (2 * σ z) * inner ℝ a b)
    (X : ∀ y : M, TangentSpace model y) {V : Set M} (hV : IsOpen V)
    (hX : letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      IsKillingOn X V) {z : ℂ} (hz : z ∈ c.target) (hx : c.symm z ∈ V) :
    DifferentiableAt ℂ (fun w ↦ NormedSpace.fromTangentSpace (c (c.symm w))
      (mfderiv model ℂm c (c.symm w) (X (c.symm w)))) z := by
  let _ : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsManifold model (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let p : PartialDiffeomorph ℂm model ℂ M ∞ :=
    { toPartialEquiv := c.symm.toPartialEquiv, open_source := c.open_target,
      open_target := c.open_source, contMDiffOn_toFun := hci, contMDiffOn_invFun := hc }
  let F (Y : ∀ y : M, TangentSpace model y) (w : ℂ) :=
    NormedSpace.fromTangentSpace w (mpullback ℂm model p Y w)
  have push (Y : ∀ y : M, TangentSpace model y) (w : ℂ) (hw : w ∈ p.source) :
      mfderiv ℂm model p w ((NormedSpace.fromTangentSpace w).symm (F Y w)) = Y (p w) := by
    let e := (p.isLocalDiffeomorphAt ℂm model ∞ hw).mfderivToContinuousLinearEquiv (by simp)
    change e ((NormedSpace.fromTangentSpace w).symm
      (NormedSpace.fromTangentSpace w (e.toContinuousLinearMap.inverse (Y (p w))))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply _
  have chart_cancel (w : ℂ) (hw : w ∈ p.source) :
      (mfderiv model ℂm c (p w)).comp (mfderiv ℂm model p w) =
        ContinuousLinearMap.id ℝ (TangentSpace ℂm w) := by
    have he : c ∘ p =ᶠ[𝓝 w] id :=
      Filter.eventually_of_mem (p.open_source.mem_nhds hw) (fun y hy ↦ c.right_inv hy)
    have hdc : MDifferentiableAt model ℂm c (p w) :=
      (hc.contMDiffAt (c.open_source.mem_nhds (c.map_target hw))).mdifferentiableAt (by simp)
    exact (mfderiv_comp w hdc (p.mdifferentiableAt (by simp) hw)).symm.trans
      (he.mfderiv_eq.trans (mfderiv_id (I := ℂm) (x := w)))
  have hcoord (w : ℂ) (hw : w ∈ p.source) :
      NormedSpace.fromTangentSpace (c (c.symm w)) (mfderiv model ℂm c (p w) (X (p w))) =
      F X w := by
    have hh := DFunLike.congr_fun (chart_cancel w hw) ((NormedSpace.fromTangentSpace w).symm (F X w))
    simp only [ContinuousLinearMap.comp_apply, push X w hw] at hh
    exact hh
  suffices h : DifferentiableAt ℂ (F X) z from h.congr_of_eventuallyEq
    (Filter.eventually_of_mem (p.open_source.mem_nhds hz) hcoord)
  have hp := p.isLocalDiffeomorphAt ℂm model ∞ hz
  have hs := hX.1.contMDiffAt (hV.mem_nhds hx)
  have hsF := hs.mpullback_vectorField_preimage hp.contMDiffAt
    (hp.isInvertible_mfderiv (by simp)) (by simp)
  let ρ := fun w ↦ Real.exp (2 * σ w)
  let L := fderiv ℝ (F X) z
  let D := CovariantDerivative.leviCivitaConnection model M
  have hρ : DifferentiableAt ℝ ρ z :=
    ((contDiffAt_const.mul ((hσ z hz).contDiffAt (c.open_target.mem_nhds hz))).exp).differentiableAt
      (by simp)
  have hdiag (a : ℂ) : 2 * ρ z * inner ℝ (L a) a =
      -(fderiv ℝ ρ z (F X z)) * inner ℝ a a := by
    let C (w : ℂ) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm a
    let Y := mpullback model ℂm c C
    have hconst {w : ℂ} (hw : w ∈ p.source) : F Y w = a := by
      let P := (p.isLocalDiffeomorphAt ℂm model ∞ hw).mfderivToContinuousLinearEquiv (by simp)
      let Q := (p.symm.isLocalDiffeomorphAt model ℂm ∞ (c.map_target hw)).mfderivToContinuousLinearEquiv
        (by simp)
      have ht := DFunLike.congr_fun (chart_cancel w hw) (C w)
      change Q (P (C w)) = C (c (p w)) at ht
      change NormedSpace.fromTangentSpace w (P.toContinuousLinearMap.inverse
        (Q.toContinuousLinearMap.inverse (C (c (p w))))) = a
      rw [ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
      change NormedSpace.fromTangentSpace w (P.symm (Q.symm (C (c (p w))))) = a
      rw [← ht]
      exact congrArg (fun t ↦ NormedSpace.fromTangentSpace w (P.symm t))
        (Q.symm_apply_apply (P (C w))) |>.trans (congrArg (NormedSpace.fromTangentSpace w)
          (P.symm_apply_apply (C w)))
    have hC : ContMDiffAt ℂm (ℂm).tangent ∞ (fun w ↦ (C w : TangentBundle ℂm ℂ)) (c (p z)) :=
      contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
    have hq := p.symm.isLocalDiffeomorphAt model ℂm ∞ (c.map_target hz)
    have hY := hC.mpullback_vectorField_preimage hq.contMDiffAt
      (hq.isInvertible_mfderiv (by simp)) (by simp)
    have hdY := hY.mdifferentiableAt (by simp)
    have hdX := hs.mdifferentiableAt (by simp)
    have htor := (CovariantDerivative.torsion_eq_zero_iff D).mp
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero model (M := M)) hdY hdX
    have hb := mpullback_mlieBracket hdY hdX hp.contMDiffAt (by simp)
    have hbf : F (mlieBracket model Y X) z = L a := by
      change NormedSpace.fromTangentSpace z (mpullback ℂm model p (mlieBracket model Y X) z) = _
      rw [hb, ← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
      change lieBracketWithin ℝ (F Y) (F X) univ z = L a
      rw [lieBracketWithin_univ, lieBracket_eq]
      have heq : F Y =ᶠ[𝓝 z] fun _ ↦ a :=
        Filter.eventually_of_mem (p.open_source.mem_nhds hz) fun _ h ↦ hconst h
      change L (F Y z) - fderiv ℝ (F Y) z (F X z) = _
      rw [heq.eq_of_nhds, heq.fderiv_eq, fderiv_const_apply, zero_apply, sub_zero]
    let G (y : M) := inner ℝ (Y y) (Y y)
    have hgram : G ∘ p =ᶠ[𝓝 z] fun w ↦ ρ w * inner ℝ a a := by
      filter_upwards [p.open_source.mem_nhds hz] with w hw
      have h := hg w hw (F Y w) (F Y w)
      change g.inner (p w) (mfderiv ℂm model p w _) (mfderiv ℂm model p w _) = _ at h
      rwa [push Y w hw, hconst hw] at h
    have hG : MDifferentiableAt model 𝓘(ℝ, ℝ) G (p z) :=
      (hY.inner_bundle hY).mdifferentiableAt (by simp)
    have hder := hgram.mfderiv_eq (I := ℂm) (I' := 𝓘(ℝ, ℝ))
    rw [mfderiv_comp z hG (hp.mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
      (hρ.hasFDerivAt.mul_const (inner ℝ a a)).fderiv] at hder
    have ht := DFunLike.congr_fun hder ((NormedSpace.fromTangentSpace z).symm (F X z))
    simp only [ContinuousLinearMap.comp_apply, push X z hz] at ht
    have h₁ := (CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)).mvfderiv_inner_eq X hdY hdY
    change mvfderiv model G (p z) (X (p z)) =
      inner ℝ (D Y (p z) (X (p z))) (Y (p z)) + inner ℝ (Y (p z)) (D Y (p z) (X (p z))) at h₁
    change mvfderiv model G (p z) (X (p z)) = inner ℝ a a * (fderiv ℝ ρ z (F X z)) at ht
    rw [real_inner_comm (Y (p z))] at h₁
    have hk := hX.2 (p z) hx (Y (p z)) (Y (p z))
    change inner ℝ (D X (p z) (Y (p z))) (Y (p z)) +
      inner ℝ (Y (p z)) (D X (p z) (Y (p z))) = 0 at hk
    rw [real_inner_comm (Y (p z))] at hk
    have hbr := hg z hz (F (mlieBracket model Y X) z) (F Y z)
    change g.inner (p z) (mfderiv ℂm model p z _) (mfderiv ℂm model p z _) = _ at hbr
    rw [push (mlieBracket model Y X) z hz, push Y z hz, hbf, hconst hz, ← htor] at hbr
    change inner ℝ (D X (p z) (Y (p z)) - D Y (p z) (X (p z))) (Y (p z)) = ρ z * inner ℝ (L a) a at hbr
    rw [inner_sub_left] at hbr
    rw [real_inner_comm (Y (p z)) (D X (p z) (Y (p z))),
      real_inner_comm (Y (p z)) (D Y (p z) (X (p z)))] at hbr
    linarith
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨(contMDiffAt_vectorSpace_iff_contDiffAt.mp hsF).differentiableAt (by simp), ?_⟩
  have ha := hdiag 1
  have hb := hdiag I
  have hab := hdiag (1 + I)
  have hip (v w : ℂ) : inner ℝ v w = v.re * w.re + v.im * w.im := by
    change (w * conj v).re = _
    simp [Complex.mul_re]; ring
  simp only [map_add, hip, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, zero_add, add_zero, mul_one, mul_zero] at ha hb hab
  have hpos : 0 < ρ z := Real.exp_pos _
  change L I = I * L 1
  apply Complex.ext <;> simp only [Complex.I_mul_re, Complex.I_mul_im] <;> nlinarith

end CriticalPoint
