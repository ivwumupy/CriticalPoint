module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Uniqueness of the smooth radial solution in Lemma A.10. -/

public noncomputable section

open Filter Set
open scoped Topology ContDiff
namespace CriticalPoint

private def besselSystem (m : ℤ) (t : ℝ) : (ℂ × ℂ) →L[ℂ] ℂ × ℂ :=
  let fst := ContinuousLinearMap.fst ℂ ℂ ℂ
  let snd := ContinuousLinearMap.snd ℂ ℂ ℂ
  snd.prod (((m : ℂ) ^ 2 / (t : ℂ) ^ 2 - 1) • fst - (t : ℂ)⁻¹ • snd)

private theorem system_deriv (m : ℤ) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    {r : ℝ} (hr : 0 < r)
    (he : (r : ℂ)^2 * deriv (deriv f) r + r * deriv f r +
      ((r : ℂ)^2 - (m : ℂ)^2) * f r = 0) :
    HasDerivAt (fun t ↦ (f t, deriv f t)) (besselSystem m r (f r, deriv f r)) r := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have h := HasDerivAt.prodMk ((hf.differentiable (by norm_num) r).hasDerivAt)
    ((hd.differentiable (by norm_num) r).hasDerivAt)
  convert h using 1
  apply Prod.ext
  · rfl
  · change ((m : ℂ)^2 / (r : ℂ)^2 - 1) * f r - (r : ℂ)⁻¹ * deriv f r = _
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    linear_combination -he

/-- Smooth modes satisfying the same radial Bessel equation are proportional
on the closed positive half-line when the reference mode is nonzero somewhere. -/
theorem exists_proportional_regular_bessel_solution (m : ℤ) (f J : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hJ : ContDiff ℝ 2 J)
    (ef : ∀ r : ℝ, 0 < r → (r : ℂ)^2 * deriv (deriv f) r + r * deriv f r +
      ((r : ℂ)^2 - (m : ℂ)^2) * f r = 0)
    (ej : ∀ r : ℝ, 0 < r → (r : ℂ)^2 * deriv (deriv J) r + r * deriv J r +
      ((r : ℂ)^2 - (m : ℂ)^2) * J r = 0)
    (hn : ∃ a : ℝ, 0 < a ∧ J a ≠ 0) : ∃ c : ℂ, ∀ r : ℝ, 0 ≤ r → f r = c * J r := by
  obtain ⟨a, ha, hJa⟩ := hn
  have df := hf.differentiable (by norm_num)
  have dJ := hJ.differentiable (by norm_num)
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hJ' : ContDiff ℝ 1 (deriv J) := hJ.deriv'
  let W (s : ℝ) : ℂ := s * (J s * deriv f s - f s * deriv J s)
  have hw (r : ℝ) (hr : 0 < r) : HasDerivAt W 0 r := by
    have h := Complex.ofRealCLM.hasDerivAt.mul
      (((dJ r).hasDerivAt.mul ((hf'.differentiable (by norm_num) r).hasDerivAt)).sub
        ((df r).hasDerivAt.mul ((hJ'.differentiable (by norm_num) r).hasDerivAt)))
    change HasDerivAt W _ r at h
    convert h using 1
    change 0 = (1 : ℂ) * (J r * deriv f r - f r * deriv J r) +
      r * ((deriv J r * deriv f r + J r * deriv (deriv f) r) -
        (deriv f r * deriv J r + f r * deriv (deriv J) r))
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (a := (r : ℂ))
    linear_combination f r * ej r hr - J r * ef r hr
  obtain ⟨d, hd⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr ↦ (hw r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hw r hr).deriv)
  have hcW : Continuous W := Complex.continuous_ofReal.mul
    ((hJ.continuous.mul hf'.continuous).sub (hf.continuous.mul hJ'.continuous))
  have h₀ := (show EqOn W (fun _ ↦ d) (Ioi 0) from hd).closure hcW continuous_const
    (x := 0) (by simp)
  have hwa : J a * deriv f a = f a * deriv J a := by
    have hz : W a = 0 := (hd a ha).trans (by simpa [W] using h₀.symm)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr ha.ne'))
  let c := f a / J a
  refine ⟨c, ?_⟩
  suffices H : EqOn f (fun r ↦ c * J r) (Ioi 0) by
    exact fun r hr ↦ H.closure hf.continuous (continuous_const.mul hJ.continuous) (by simpa using hr)
  intro r hr
  change 0 < r at hr
  let l := min a r / 2
  let u := max a r + 1
  have hl : 0 < l := by dsimp [l]; positivity
  have haI : a ∈ Ioo l u := ⟨by dsimp [l]; linarith [min_le_left a r], by dsimp [u]; linarith [le_max_left a r]⟩
  have hrI : r ∈ Ioo l u := ⟨by dsimp [l]; linarith [min_le_right a r], by dsimp [u]; linarith [le_max_right a r]⟩
  have hcont : ContinuousOn (besselSystem m) (Icc l u) := by
    let A := ContinuousLinearMap.fst ℂ ℂ ℂ
    let B := ContinuousLinearMap.snd ℂ ℂ ℂ
    let e := ContinuousLinearMap.prodₗᵢ (𝕜 := ℂ) (E := ℂ × ℂ) (F := ℂ) (G := ℂ) ℂ
    change ContinuousOn (fun t : ℝ ↦ e (B, ((m : ℂ)^2 / (t : ℂ)^2 - 1) • A - (t : ℂ)⁻¹ • B)) _
    apply e.continuous.comp_continuousOn
    have hn : ∀ t ∈ Icc l u, (t : ℂ) ≠ 0 := fun t ht ↦ Complex.ofReal_ne_zero.mpr (hl.trans_le ht.1).ne'
    have h₁ : ContinuousOn (fun t : ℝ ↦ (m : ℂ)^2 / (t : ℂ)^2 - 1) (Icc l u) :=
      (continuousOn_const.div (Complex.continuous_ofReal.continuousOn.pow 2)
        (fun t ht ↦ pow_ne_zero 2 (hn t ht))).sub continuousOn_const
    exact continuousOn_const.prodMk ((h₁.smul continuousOn_const).sub
      ((Complex.continuous_ofReal.continuousOn.inv₀ hn).smul continuousOn_const))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let F (t : ℝ) := (f t, deriv f t)
  let G (t : ℝ) := c • (J t, deriv J t)
  have heq : F a = G a := by
    apply Prod.ext
    · change f a = c * J a
      exact (div_mul_cancel₀ _ hJa).symm
    · change deriv f a = c * deriv J a
      dsimp [c]
      field_simp
      linear_combination hwa
  have h := ODE_solution_unique_of_mem_Ioo (s := fun _ ↦ univ)
    (v := fun t z ↦ besselSystem m t z) (K := K.toNNReal)
    (fun t ht ↦ ((besselSystem m t).lipschitzWith.weaken (by
      exact_mod_cast (hK t (Ioo_subset_Icc_self ht)).trans (Real.le_coe_toNNReal _))).lipschitzOnWith)
    haI (f := F) (g := G)
    (fun t ht ↦ ⟨system_deriv m f hf (hl.trans ht.1) (ef t (hl.trans ht.1)), trivial⟩)
    (fun t ht ↦ ⟨by
      simpa only [G, map_smul, Pi.smul_def] using
        (system_deriv m J hJ (hl.trans ht.1) (ej t (hl.trans ht.1))).const_smul c, trivial⟩) heq
  exact congrArg Prod.fst (h hrI)

end CriticalPoint
