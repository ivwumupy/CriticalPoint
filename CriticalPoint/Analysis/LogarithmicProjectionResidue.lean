module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Identification of the logarithmic coefficient at a singularity in §5.4.
In an isothermal chart the two projection components combine to the complex
number `g / conj g`, where `g` is the Euclidean gradient of the unshifted
logarithmic energy. The angular derivative of this number detects the
coefficient even in the presence of a smooth remainder. -/

public section

open Complex Filter
open scoped ComplexConjugate Topology ContDiff

namespace CriticalPoint

private theorem direction_differentiable {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun u : ℂ ↦ u / conj u) z := by
  have h : ContDiffAt ℝ 1 (fun u : ℂ ↦ u * (conj u)⁻¹) z :=
    contDiffAt_id.mul (conjCLE.contDiff.contDiffAt.inv (by simpa using hz))
  simpa only [div_eq_mul_inv] using h.differentiableAt (by simp)

private theorem angular_derivative_direction (r : ℝ) (hr : r ≠ 0) :
    fderiv ℝ (fun z : ℂ ↦ z / conj z) (r : ℂ) (I * r) = 2 * I := by
  let D := fun z : ℂ ↦ z / conj z
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have hD : DifferentiableAt ℝ D (r : ℂ) := direction_differentiable hrc
  have heq : (fun z : ℂ ↦ D z * conjCLE z) =ᶠ[𝓝 (r : ℂ)] id := by
    filter_upwards [isOpen_ne.mem_nhds hrc] with z hz
    simp [D, hz]
  have hd := DFunLike.congr_fun (heq.fderiv_eq (𝕜 := ℝ)) (I * r)
  rw [fderiv_fun_mul hD conjCLE.differentiableAt, fderiv_id] at hd
  have hconj : fderiv ℝ (fun z : ℂ ↦ conjCLE z) (r : ℂ) = conjCLE.toContinuousLinearMap :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [hconj] at hd
  simp [D, hrc] at hd
  apply mul_left_cancel₀ hrc
  linear_combination hd

/-- Compare the angular derivative of the projection with its value from
the limiting system. The two gradient remainders may differ by the smooth
conformal chart correction. -/
theorem logarithmic_coefficient_eq_neg_one
    (α : ℝ) (hα : α ≠ 0) (g k : ℂ → ℂ) (hg : ContDiffAt ℝ 1 g 0)
    (hk : ContinuousAt k 0) (P : ℂ → ℂ)
    (hline : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      P z = (α / conj z + g z) / conj (α / conj z + g z))
    (hequation : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      fderiv ℝ P z (I * z) = -2 * I * P z * ↑(inner ℝ (α / conj z + k z) z)) :
    α = -1 := by
  let B (z : ℂ) := (α : ℂ) + conj z * g z
  let A (z : ℂ) := B z / conj (B z)
  have hB : ContDiffAt ℝ 1 B 0 := by
    exact contDiffAt_const.add (conjCLE.contDiff.contDiffAt.mul hg)
  have hB0 : B 0 ≠ 0 := by simpa [B] using hα
  have hA : ContDiffAt ℝ 1 A 0 := by
    dsimp only [A, div_eq_mul_inv]
    apply hB.mul
    apply ContDiffAt.inv
    · exact conjCLE.contDiff.contDiffAt.comp _ hB
    · simpa using hB0
  have hA0 : A 0 = 1 := by simp [A, B, hα]
  have hfactor : P =ᶠ[𝓝[≠] 0] (fun z : ℂ ↦ z / conj z * A z) := by
    filter_upwards [hline, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hB.continuousAt.eventually_ne hB0)] with z hz hn hb
    change z ≠ 0 at hn
    have he : (α : ℂ) / conj z + g z = B z / conj z := by
      dsimp [B]
      field_simp [hn]
    rw [hz, he, map_div₀, conj_conj]
    dsimp only [A]
    field_simp [hn, hb]
  have hray : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with r hr using ofReal_ne_zero.mpr hr
  have hray0 := hray.mono_right nhdsWithin_le_nhds
  have hlimA : Tendsto (fun r : ℝ ↦ A r) (𝓝[≠] 0) (𝓝 1) := hA0 ▸ hA.continuousAt.tendsto.comp hray0
  have hcD : ContinuousAt (fun z : ℂ ↦ fderiv ℝ A z (I * z)) 0 :=
    (hA.continuousAt_fderiv (by simp)).clm_apply (continuousAt_const.mul continuousAt_id)
  have hlimD := hcD.tendsto.comp hray0
  have hcK : ContinuousAt (fun z : ℂ ↦ inner ℝ (k z) z) 0 := hk.inner continuousAt_id
  have hlimK := hcK.tendsto.comp hray0
  have hfder : ∀ᶠ r : ℝ in 𝓝[≠] 0,
      2 * I * A r + fderiv ℝ A (r : ℂ) (I * r) =
        -2 * I * A r * ((α : ℂ) + ↑(inner ℝ (k r) (r : ℂ))) := by
    have hef := eventually_eventually_nhdsWithin.mpr hfactor
    filter_upwards [hray.eventually hef, hray.eventually hequation,
      hray0.eventually (hA.eventually (by simp)), self_mem_nhdsWithin]
      with r he heq hAr hr
    have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
    have he' : P =ᶠ[𝓝 (r : ℂ)] (fun z : ℂ ↦ z / conj z * A z) := by
      rwa [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hrc)] at he
    have hdir := direction_differentiable hrc
    rw [he'.fderiv_eq, fderiv_fun_mul hdir (hAr.differentiableAt (by simp)),
      he'.eq_of_nhds] at heq
    have hin : inner ℝ ((α : ℂ) / conj (r : ℂ) + k r) (r : ℂ) =
        α + inner ℝ (k r) (r : ℂ) := by
      rw [inner_add_left, Complex.inner]
      simp
      field_simp [show r ≠ 0 from hr]
    rw [hin, ofReal_add] at heq
    simpa [angular_derivative_direction r hr, hrc, mul_comm (A r) (2 * I), add_comm] using heq
  have ha := (tendsto_const_nhds (x := 2 * I)).mul hlimA
  have hb := ((tendsto_const_nhds (x := -2 * I)).mul hlimA).mul
    ((tendsto_const_nhds (x := (α : ℂ))).add (tendsto_ofReal_iff.mpr hlimK))
  have h := tendsto_nhds_unique ((ha.add hlimD).congr' hfder) hb
  have him := congrArg Complex.im h
  simp [Complex.mul_im] at him
  linarith

/-- The real differential of the planar logarithmic fundamental solution,
written with its Euclidean metric dual. -/
theorem hasFDerivAt_log_norm_complex {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun y : ℂ ↦ Real.log ‖y‖)
      (InnerProductSpace.toDual ℝ ℂ ((conj z)⁻¹)) z := by
  have h := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).const_mul (1 / 2 : ℝ))
  have hfun : (fun y : ℂ ↦ (1 / 2 : ℝ) * Real.log (‖y‖ ^ 2)) = fun y ↦ Real.log ‖y‖ := by
    funext y
    rw [Real.log_pow]
    ring
  rw [hfun] at h
  convert h using 1
  ext u
  have he : (conj z)⁻¹ = (‖z‖ ^ 2)⁻¹ • z := by
    apply (mul_left_inj' (show conj z ≠ 0 by simpa using hz)).mp
    rw [inv_mul_cancel₀ (by simpa using hz), smul_mul_assoc, Complex.mul_conj']
    simp [Complex.real_smul, hz]
  rw [he, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  simp [innerSL_apply_apply]
  ring

private theorem angular_projection_equation {a b : ℂ → ℝ} {z G : ℂ}
    (ha : HasFDerivAt a (InnerProductSpace.toDual ℝ ℂ ((2 * b z) • (I * G))) z)
    (hb : HasFDerivAt b (InnerProductSpace.toDual ℝ ℂ (-(2 * a z) • (I * G))) z) :
    fderiv ℝ (fun y ↦ (a y : ℂ) + (b y : ℂ) * I) z (I * z) =
      -2 * I * ((a z : ℂ) + (b z : ℂ) * I) * ↑(inner ℝ G z) := by
  have h := (ofRealCLM.hasFDerivAt.comp z ha).add
    ((ofRealCLM.hasFDerivAt.comp z hb).mul_const I)
  have he := DFunLike.congr_fun h.fderiv (I * z)
  change fderiv ℝ (fun y ↦ ofRealCLM (a y) + ofRealCLM (b y) * I) z (I * z) = _
  refine he.trans ?_
  apply Complex.ext <;>
    simp [InnerProductSpace.toDual_apply_apply, Complex.inner, Complex.mul_re,
      Complex.mul_im, Complex.real_smul] <;> ring

/-- The logarithmic coefficient at a nonremovable singularity, using the
isothermal projection system. Here `w = α log |z| + ψ` is the conformal
logarithm and the projection fixes the Euclidean gradient of `w - σ`. -/
theorem logarithmic_residue_of_projection_system
    (α : ℝ) (hα : α ≠ 0) (ψ σ a b : ℂ → ℝ)
    (hψ : ContDiffAt ℝ 2 ψ 0) (hσ : ContDiffAt ℝ 2 σ 0)
    (w : ℂ → ℝ) (hw : w =ᶠ[𝓝[≠] 0] fun z ↦ α * Real.log ‖z‖ + ψ z)
    (halign : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      let v := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (w - σ) z)
      ((a z : ℂ) + (b z : ℂ) * I) * conj v = v)
    (hsystem : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      let G := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ w z)
      HasFDerivAt a (InnerProductSpace.toDual ℝ ℂ ((2 * b z) • (I * G))) z ∧
      HasFDerivAt b (InnerProductSpace.toDual ℝ ℂ (-(2 * a z) • (I * G))) z) :
    α = -1 := by
  let grad (f : ℂ → ℝ) (z : ℂ) := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ f z)
  let g := grad ψ - grad σ
  let P (z : ℂ) := (a z : ℂ) + (b z : ℂ) * I
  have hgrad {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f 0) : ContDiffAt ℝ 1 (grad f) 0 :=
    (InnerProductSpace.toDual ℝ ℂ).symm.contDiff.contDiffAt.comp 0 (hf.fderiv_right (by norm_num))
  have hg : ContDiffAt ℝ 1 g 0 := (hgrad hψ).sub (hgrad hσ)
  have hgw : ∀ᶠ z in 𝓝[≠] 0, DifferentiableAt ℝ w z ∧
      grad w z = α / conj z + grad ψ z := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr hw,
      mem_nhdsWithin_of_mem_nhds (hψ.eventually (by simp)), self_mem_nhdsWithin]
      with z he hψz hz
    rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hz)] at he
    have hd := (((hasFDerivAt_log_norm_complex hz).const_mul α).add
      (hψz.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he
    refine ⟨hd.differentiableAt, ?_⟩
    dsimp only [grad]
    rw [hd.fderiv, map_add]
    simp [Complex.real_smul, div_eq_mul_inv]
  have hgv : ∀ᶠ z in 𝓝[≠] 0, grad (w - σ) z = α / conj z + g z := by
    filter_upwards [hgw, mem_nhdsWithin_of_mem_nhds (hσ.eventually (by simp))]
      with z hwz hσz
    dsimp only [grad, g, Pi.sub_apply] at *
    rw [fderiv_sub hwz.1 (hσz.differentiableAt (by simp)), map_sub, hwz.2, add_sub_assoc]
  apply logarithmic_coefficient_eq_neg_one α hα g (grad ψ) hg (hgrad hψ).continuousAt P
  · have hcont : ContinuousAt (fun z : ℂ ↦ (α : ℂ) + conj z * g z) 0 :=
      continuousAt_const.add (conjCLE.continuous.continuousAt.mul hg.continuousAt)
    have hne := hcont.eventually_ne (show (α : ℂ) + conj 0 * g 0 ≠ 0 by simpa using hα)
    filter_upwards [halign, hgv, mem_nhdsWithin_of_mem_nhds hne, self_mem_nhdsWithin]
      with z hv hgz hn hz
    have hcz : conj z ≠ 0 := by simpa using (show z ≠ 0 from hz)
    have hn' : (α : ℂ) / conj z + g z ≠ 0 := by
      intro H
      apply hn
      field_simp [hcz] at H
      linear_combination H
    apply (eq_div_iff ((map_ne_zero (starRingEnd ℂ)).mpr hn')).mpr
    change P z * conj (grad (w - σ) z) = grad (w - σ) z at hv
    rwa [hgz] at hv
  · filter_upwards [hgw, hsystem] with z hwz hz
    simpa only [P, ← hwz.2] using angular_projection_equation hz.1 hz.2

/-- Apply the logarithmic residue calculation in coordinates centered at `p`. -/
theorem logarithmic_residue_of_projection_system_at (p : ℂ)
    (α : ℝ) (hα : α ≠ 0) (ψ σ a b : ℂ → ℝ)
    (hψ : ContDiffAt ℝ 2 ψ p) (hσ : ContDiffAt ℝ 2 σ p)
    (w : ℂ → ℝ) (hw : w =ᶠ[𝓝[≠] p] fun z ↦ α * Real.log ‖z - p‖ + ψ z)
    (halign : ∀ᶠ z in 𝓝[≠] p,
      let v := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (w - σ) z)
      ((a z : ℂ) + (b z : ℂ) * I) * conj v = v)
    (hsystem : ∀ᶠ z in 𝓝[≠] p,
      let G := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ w z)
      HasFDerivAt a (InnerProductSpace.toDual ℝ ℂ ((2 * b z) • (I * G))) z ∧
      HasFDerivAt b (InnerProductSpace.toDual ℝ ℂ (-(2 * a z) • (I * G))) z) :
    α = -1 := by
  let T : ℂ → ℂ := fun z ↦ p + z
  have ht : Tendsto T (𝓝[≠] 0) (𝓝[≠] p) := by
    change map (fun z ↦ p + z) (𝓝[≠] 0) ≤ _
    simp
  have hT : ContDiffAt ℝ 2 T 0 := contDiffAt_const.add contDiffAt_id
  have hshift {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 2 (f ∘ T) 0 :=
    (show ContDiffAt ℝ 2 f (T 0) by simpa [T] using hf).comp 0 hT
  apply logarithmic_residue_of_projection_system α hα (ψ ∘ T) (σ ∘ T) (a ∘ T) (b ∘ T)
    (hshift hψ) (hshift hσ) (w ∘ T)
  · filter_upwards [ht.eventually hw] with z hz
    simpa [T] using hz
  · filter_upwards [ht.eventually halign] with z hz
    have hd : fderiv ℝ ((w ∘ T) - σ ∘ T) z = fderiv ℝ (w - σ) (T z) :=
      fderiv_comp_add_left (f := w - σ) p
    simpa only [hd, Function.comp_apply] using hz
  · filter_upwards [ht.eventually hsystem] with z hz
    have hd : fderiv ℝ (w ∘ T) z = fderiv ℝ w (T z) := fderiv_comp_add_left p
    dsimp only
    rw [hd]
    exact ⟨(hasFDerivAt_comp_add_left p).mpr hz.1,
      (hasFDerivAt_comp_add_left p).mpr hz.2⟩

end CriticalPoint
