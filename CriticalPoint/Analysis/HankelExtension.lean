module

public import CriticalPoint.Analysis.HankelRadialMode
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic

/-! Extension of the Hankel integral in Lemma A.5 to radial `L²`. -/

@[expose] public noncomputable section
open MeasureTheory Set Complex Filter
open scoped ENNReal

namespace CriticalPoint

theorem hankelTransform_eq_integral (k : ℤ) (f : ℝ → ℂ) (r : ℝ) :
    hankelTransform k f r = ∫ ρ, besselJ k (↑(r * ρ)) * f ρ ∂hankelMeasure := by
  rw [hankelMeasure, integral_withDensity_eq_integral_toReal_smul
    ENNReal.continuous_ofReal.measurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with ρ hρ
  rw [ENNReal.toReal_ofReal (le_of_lt hρ), Complex.real_smul, mul_assoc]

theorem hankelTransform_congr_ae (k : ℤ) {f g : ℝ → ℂ} (h : f =ᵐ[hankelMeasure] g) :
    hankelTransform k f = hankelTransform k g := by
  funext r
  simp only [hankelTransform_eq_integral]
  exact integral_congr_ae (h.mono fun ρ hρ ↦ congrArg (besselJ k (↑(r * ρ)) * ·) hρ)

private theorem hankelKernel_mul_integrable {k : ℤ}
    (hB : ∀ r : ℝ, ‖besselJ k (r : ℂ)‖ ≤ 1) {f : ℝ → ℂ}
    (hf : Integrable f hankelMeasure) (r : ℝ) :
    Integrable (fun ρ ↦ besselJ k (↑(r * ρ)) * f ρ) hankelMeasure := by
  have hc : Continuous (fun ρ : ℝ ↦ besselJ k (↑(r * ρ))) :=
    (continuous_iff_continuousAt.mpr fun z ↦ (analyticAt_besselJ_int k z).continuousAt).comp
      (continuous_ofReal.comp (continuous_const.mul continuous_id))
  apply hf.norm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with ρ
  change ‖besselJ k (↑(r * ρ)) * f ρ‖ ≤ ‖f ρ‖
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)).trans_eq (one_mul _)

private def integrableL2Profiles : Submodule ℂ (Lp ℂ 2 hankelMeasure) where
  carrier := {f | Integrable f hankelMeasure}
  zero_mem' := integrable_zero _ _ _ |>.congr (Lp.coeFn_zero ..).symm
  add_mem' {f g} hf hg := (hf.add hg).congr (Lp.coeFn_add f g).symm
  smul_mem' c f hf := (hf.smul c).congr (Lp.coeFn_smul c f).symm

private theorem integrableL2Profiles_dense : DenseRange integrableL2Profiles.subtype := by
  apply (Lp.simpleFunc.denseRange (E := ℂ) (μ := hankelMeasure) (p := 2) (by norm_num)).mono
  rintro _ ⟨s, rfl⟩
  have h₁ := (SimpleFunc.memLp_iff_integrable (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num)).mp (Lp.simpleFunc.memLp s)
  exact ⟨⟨s, h₁.congr (Lp.simpleFunc.toSimpleFunc_eq_toFun s)⟩, rfl⟩

/-- A norm-preserving Hankel integral on integrable square-integrable profiles
determines a unique complex-linear isometry on the full radial `L²` space. -/
theorem existsUnique_hankelLinearIsometry (k : ℤ)
    (hB : ∀ r : ℝ, ‖besselJ k (r : ℂ)‖ ≤ 1)
    (hP : ∀ {f : ℝ → ℂ}, Integrable f hankelMeasure → MemLp f 2 hankelMeasure →
      MemLp (hankelTransform k f) 2 hankelMeasure ∧
        eLpNorm (hankelTransform k f) 2 hankelMeasure = eLpNorm f 2 hankelMeasure) :
    ∃! T : Lp ℂ 2 hankelMeasure →ₗᵢ[ℂ] Lp ℂ 2 hankelMeasure,
      ∀ (f : ℝ → ℂ) (_ : Integrable f hankelMeasure) (h₂ : MemLp f 2 hankelMeasure),
        ⇑(T (h₂.toLp f)) =ᵐ[hankelMeasure] hankelTransform k f := by
  let S := integrableL2Profiles
  let B (x : S) := hankelTransform k (x.val : ℝ → ℂ)
  have hmem (x : S) : MemLp (B x) 2 hankelMeasure :=
    (hP x.property (Lp.memLp x.val)).1
  let L : S →ₗ[ℂ] Lp ℂ 2 hankelMeasure := {
    toFun := fun x ↦ (hmem x).toLp (B x)
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [(hmem (x+y)).coeFn_toLp, (hmem x).coeFn_toLp, (hmem y).coeFn_toLp,
        Lp.coeFn_add ((hmem x).toLp (B x)) ((hmem y).toLp (B y))] with r hr hx hy hadd
      rw [hr, hadd, Pi.add_apply, hx, hy]
      change hankelTransform k (⇑(x.val+y.val)) r = _
      rw [hankelTransform_congr_ae k (Lp.coeFn_add x.val y.val)]
      simp only [B, hankelTransform_eq_integral, Pi.add_apply, mul_add]
      exact integral_add (hankelKernel_mul_integrable hB x.property r)
        (hankelKernel_mul_integrable hB y.property r)
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [(hmem (c • x)).coeFn_toLp, (hmem x).coeFn_toLp,
        Lp.coeFn_smul c ((hmem x).toLp (B x))] with r hr hx hc
      rw [hr, RingHom.id_apply, hc, Pi.smul_apply, hx]
      change hankelTransform k (⇑(c • x.val)) r = _
      rw [hankelTransform_congr_ae k (Lp.coeFn_smul c x.val)]
      simp only [B, hankelTransform_eq_integral, Pi.smul_apply, smul_eq_mul,
        mul_left_comm _ c, integral_const_mul] }
  have hnorm (x : S) : ‖L x‖ = ‖S.subtype x‖ := by
    change ‖(hmem x).toLp (B x)‖ = ‖x.val‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg ENNReal.toReal (hP x.property (Lp.memLp x.val)).2
  let T := L.extendOfIsometry (e := S.subtype) integrableL2Profiles_dense hnorm
  have hTx (x : S) : T x.val = (hmem x).toLp (B x) :=
    L.extendOfIsometry_eq integrableL2Profiles_dense hnorm x
  refine ⟨T, ?_, ?_⟩
  · intro f h₁ h₂
    let x : S := ⟨h₂.toLp f, h₁.congr h₂.coeFn_toLp.symm⟩
    rw [hTx x]
    exact (hmem x).coeFn_toLp.trans (Eventually.of_forall fun r ↦
      congrFun (hankelTransform_congr_ae k h₂.coeFn_toLp) r)
  · intro T' hT'
    apply LinearIsometry.ext
    intro y
    refine integrableL2Profiles_dense.induction_on (p := fun z ↦ T' z = T z) y ?_ ?_
    · exact isClosed_eq T'.continuous T.continuous
    · intro x
      rw [show S.subtype x = x.val from rfl, hTx x]
      apply Lp.ext
      have h := hT' x.val x.property (Lp.memLp x.val)
      rw [Lp.toLp_coeFn x.val] at h
      exact h.trans (hmem x).coeFn_toLp.symm

end CriticalPoint
