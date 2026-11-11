module

public import CriticalPoint.Analysis.PlanarDilationTensorLimit
import CriticalPoint.Analysis.WeightedProjectionLipschitz
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-! Local weak divergence of the weighted complementary projection on the positive energy locus. -/

public noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff NNReal Classical
namespace CriticalPoint

private theorem ae_derivative_zero_on_zeros {F : ℂ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) : ∀ᵐ x ∂volume, F x = 0 → fderiv ℝ F x = 0 := by
  have hN := lipschitzWith_one_norm.comp hF
  filter_upwards [hF.ae_differentiableAt (μ := volume),
    hN.ae_differentiableAt (μ := volume)] with x hd hn hx
  let N := fun y ↦ ‖F y‖
  change DifferentiableAt ℝ N x at hn
  have hmin : IsLocalMin N x := .of_forall fun y ↦ by
    simp [N, hx]
  have hmin' : IsLocalMin (fun y ↦ N y - F y) x := .of_forall fun y ↦ by
    simpa [N, hx] using le_abs_self (F y)
  have h := hmin'.fderiv_eq_zero
  rwa [fderiv_fun_sub hn hd, hmin.fderiv_eq_zero, zero_sub, neg_eq_zero] at h

private theorem localized_entry_ibp {u ψ : ℂ → ℝ} {A : ℂ → ℝ}
    {S : Set ℂ} (ho : IsOpen S) (hA : LocallyLipschitzOn S A)
    (v : ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ S)
    (hformula : ∀ x, fderiv ℝ u x = 0 → A x = 0) :
    let D (x : ℂ) := if fderiv ℝ u x = 0 then 0 else fderiv ℝ A x v
    Integrable (fun x ↦ ψ x * D x) ∧
      (∫ x, A x * fderiv ℝ ψ x v) = -(∫ x, ψ x * D x) := by
  classical
  intro D
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hc ho hs
  obtain ⟨K, hAL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hL
    (hA.mono hLU)
  obtain ⟨F, hF, hAF⟩ := hAL.extend_real
  have he {x : ℂ} (hx : x ∈ tsupport ψ) : A =ᶠ[𝓝 x] F := by
    filter_upwards [mem_interior_iff_mem_nhds.mp (hKL hx)] with y hy
    exact hAF hy
  have hdf : (fun x ↦ lineDeriv ℝ F x v * ψ x) =ᵐ[volume] (fun x ↦ ψ x * D x) := by
    filter_upwards [hF.ae_differentiableAt (μ := volume), ae_derivative_zero_on_zeros hF] with x hd hz
    by_cases hx : x ∈ tsupport ψ
    · rw [hd.lineDeriv_eq_fderiv]
      by_cases hg : fderiv ℝ u x = 0
      · have hxL : x ∈ L := interior_subset (hKL hx)
        have hzero : A x = 0 := hformula x hg
        have hFx : F x = 0 := (hAF hxL).symm.trans hzero
        rw [hz hFx]
        simp [D, hg]
      · simp [D, hg, (he hx).fderiv_eq.symm, mul_comm]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨B, hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
  have hψlp : MemLp ψ 1 volume := hψ.continuous.memLp_of_hasCompactSupport hc
  have hi : Integrable (fun x ↦ lineDeriv ℝ F x v * ψ x) :=
    (hF.memLp_lineDeriv v).integrable_mul hψlp
  have hψlip : LipschitzWith B.toNNReal ψ := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hψ.differentiable (by simp))
    intro x
    exact NNReal.coe_le_coe.mp ((hB x).trans (Real.le_coe_toNNReal _))
  have h := hF.integral_lineDeriv_mul_eq (μ := volume) hψlip hc v
  rw [integral_congr_ae hdf] at h
  have hR : (fun x ↦ lineDeriv ℝ ψ x (-v) * F x) =
      fun x ↦ -(A x * fderiv ℝ ψ x v) := by
    funext x
    rw [((hψ.differentiable (by simp) x).lineDeriv_eq_fderiv), map_neg]
    by_cases hx : x ∈ tsupport ψ
    · have hxL : x ∈ L := interior_subset (hKL hx)
      rw [← hAF hxL]
      ring
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  rw [hR, integral_neg] at h
  exact ⟨hi.congr hdf, by linarith⟩

private theorem axes_inner (i j : Fin 2) :
    inner ℝ (planarCoordinateAxis i) (planarCoordinateAxis j) =
      (if i = j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> simp [planarCoordinateAxis, Complex.inner]

private def entryMap (i j : Fin 2) : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ :=
  (innerSL ℝ (planarCoordinateAxis i)).comp
    (ContinuousLinearMap.apply ℝ ℂ (planarCoordinateAxis j))

private def numerator (v : ℂ) :=
  ‖v‖ • ContinuousLinearMap.id ℝ ℂ - ‖v‖⁻¹ • rankOne ℝ v v

private theorem entry_of_normalized_gradient (u : ℂ → ℝ) (R : ℝ)
    (i j : Fin 2) (z : ℂ) :
    let d := fderiv ℝ u z
    let s := Real.sqrt (R^2 * u z^2 + ‖d‖^2)
    let g := (toDual ℝ ℂ).symm d
    planarWeightedComplementEntry u R i j z = entryMap i j (numerator (s⁻¹ • g)) := by
  intro d s g
  have hn : ‖g‖ = ‖d‖ := (toDual ℝ ℂ).symm.norm_map _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hi (v : ℂ) : inner ℝ g v = d v := toDual_symm_apply
  change _ = inner ℝ (planarCoordinateAxis i) (numerator (s⁻¹ • g) (planarCoordinateAxis j))
  simp only [numerator, sub_apply, smul_apply, ContinuousLinearMap.id_apply, rankOne_apply,
    inner_sub_right, real_inner_smul_right, real_inner_smul_left, axes_inner, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hs), hn, hi]
  rw [real_inner_comm g (planarCoordinateAxis i), hi]
  change ‖d‖ / s * ((if i = j then 1 else 0) - (d (planarCoordinateAxis i) / ‖d‖) *
    (d (planarCoordinateAxis j) / ‖d‖)) = _
  by_cases hg : ‖d‖ = 0
  · simp [hg]
  by_cases hz : s = 0
  · simp [hz]
  field_simp

/-- Each component is locally Lipschitz even at a critical point with positive energy. -/
theorem planarWeightedComplement_locallyLipschitzOn {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (R : ℝ) (i j : Fin 2) :
    LocallyLipschitzOn {x | 0 < R^2 * u x^2 + ‖fderiv ℝ u x‖^2}
      (planarWeightedComplementEntry u R i j) := by
  let G := fun z ↦ (toDual ℝ ℂ).symm (fderiv ℝ u z)
  let E := fun z ↦ R^2 * u z^2 + ‖fderiv ℝ u z‖^2
  have hG : ContDiff ℝ ∞ G := (toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff.comp
    (hu.fderiv_right (by simp))
  have hE : ContDiff ℝ ∞ E := by
    apply (contDiff_const.mul (hu.pow 2)).add
    simpa [G] using hG.norm_sq ℝ
  intro z hz
  change 0 < E z at hz
  have hV : ContDiffAt ℝ 1 (fun y ↦ (Real.sqrt (E y))⁻¹ • G y) z :=
    (((Real.contDiffAt_sqrt hz.ne').comp z (hE.of_le (by simp)).contDiffAt).inv
      (Real.sqrt_pos.mpr hz).ne').smul (hG.of_le (by simp)).contDiffAt
  obtain ⟨K,t,ht,hK⟩ := hV.exists_lipschitzOnWith
  obtain ⟨L, hl⟩ : ∃ L, LipschitzWith L (entryMap i j ∘ numerator) :=
    ⟨_, (entryMap i j).lipschitzWith.comp lipschitzWith_weighted_complementary_projection⟩
  refine ⟨L*K,t,mem_nhdsWithin_of_mem_nhds ht,?_⟩
  have heq : planarWeightedComplementEntry u R i j =
      (entryMap i j ∘ numerator) ∘ fun z ↦ (Real.sqrt (E z))⁻¹ • G z :=
    funext (entry_of_normalized_gradient u R i j)
  rw [heq]
  exact hl.comp_lipschitzOnWith hK

/-- Integration by parts for a tensor row throughout the positive energy locus,
including points where the Helmholtz gradient vanishes. -/
theorem planarWeightedComplement_local_ibp {u ψ : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (R : ℝ) (i : Fin 2) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : ∀ x ∈ tsupport ψ, 0 < R^2 * u x^2 + ‖fderiv ℝ u x‖^2) :
    let D (x : ℂ) := if fderiv ℝ u x = 0 then 0 else
      ∑ j : Fin 2, fderiv ℝ (planarWeightedComplementEntry u R i j) x (planarCoordinateAxis j)
    Integrable (fun x ↦ ψ x * D x) ∧
      (∑ j : Fin 2, ∫ x, planarWeightedComplementEntry u R i j x *
        fderiv ℝ ψ x (planarCoordinateAxis j)) = -(∫ x, ψ x * D x) := by
  intro D
  let S := {x : ℂ | 0 < R^2*u x^2 + ‖fderiv ℝ u x‖^2}
  have ho : IsOpen S := isOpen_lt continuous_const
    ((continuous_const.mul (hu.continuous.pow 2)).add ((hu.continuous_fderiv (by simp)).norm.pow 2))
  let A (j : Fin 2) := planarWeightedComplementEntry u R i j
  let d (j : Fin 2) (x : ℂ) := if fderiv ℝ u x = 0 then (0 : ℝ) else
    fderiv ℝ (A j) x (planarCoordinateAxis j)
  have h (j : Fin 2) := localized_entry_ibp (u := u) ho (planarWeightedComplement_locallyLipschitzOn hu R i j)
    (planarCoordinateAxis j) hψ hc (fun _ hx ↦ hs _ hx)
    (fun z hz ↦ by simp [planarWeightedComplementEntry, hz])
  have eq : (fun x ↦ ψ x * D x) = fun x ↦ ψ x * d 0 x + ψ x * d 1 x := by
    funext x
    by_cases hx : fderiv ℝ u x = 0 <;> simp [D,d,A,hx,Fin.sum_univ_two,mul_add]
  rw [eq, Fin.sum_univ_two, integral_add (h 0).1 (h 1).1, (h 0).2, (h 1).2, neg_add]
  exact ⟨(h 0).1.add (h 1).1, rfl⟩

end CriticalPoint
