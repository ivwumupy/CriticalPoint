module

public import CriticalPoint.Analysis.PlanarDilationTensorLimit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The divergence of the weighted complementary projection on the regular set of
a planar Helmholtz solution, as used in Proposition 6.8. -/

@[expose] public noncomputable section
open Laplacian
open scoped ContDiff
namespace CriticalPoint

private abbrev axis := planarCoordinateAxis
private abbrev dir (j : Fin 2) (f : ℂ → ℝ) (z : ℂ) := fderiv ℝ f z (axis j)

private theorem coord_smooth {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (j : Fin 2) :
    ContDiff ℝ ∞ (dir j u) := (hu.fderiv_right (by simp)).clm_apply contDiff_const

private theorem product_dir {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin 2) :
    dir j (fun x ↦ f x * g x) z = f z * dir j g z + g z * dir j f z := by
  simp [dir, fderiv_fun_mul hf hg]

private theorem quotient_dir {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hg' : g z ≠ 0) (j : Fin 2) :
    dir j (fun x ↦ f x / g x) z = (dir j f z * g z - f z * dir j g z) / g z ^ 2 := by
  rw [show (fun x ↦ f x / g x) = fun x ↦ f x * (g x)⁻¹ by funext x; exact div_eq_mul_inv ..,
    product_dir hf (hg.fun_inv hg') j]
  have h := (hasDerivAt_inv hg').comp_hasFDerivAt z hg.hasFDerivAt
  change _ * (fderiv ℝ ((fun t : ℝ ↦ t⁻¹) ∘ g) z (axis j)) + _ = _
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul]
  change _ = (dir j f z * g z - f z * fderiv ℝ g z (axis j)) / g z ^ 2
  field_simp
  ring

private theorem square_dir {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (j : Fin 2) :
    dir j (fun x ↦ f x ^ 2) z = 2 * f z * dir j f z := by
  simp only [pow_two, product_dir hf hf]
  ring

/-- Row divergence on the regular set, extended by zero at a critical point. -/
def planarWeightedComplementDiv (u : ℂ → ℝ) (R : ℝ) (i : Fin 2) (z : ℂ) : ℝ := by
  classical
  exact if fderiv ℝ u z = 0 then 0 else
    ∑ j : Fin 2, fderiv ℝ (planarWeightedComplementEntry u R i j) z (planarCoordinateAxis j)

/-- Corollary 3.2 in the real and imaginary coordinate directions. -/
theorem planarWeightedComplement_div_formula {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (R : ℝ) (he : ∀ x, -Δ u x = R^2 * u x) (i : Fin 2) {z : ℂ} (hz : fderiv ℝ u z ≠ 0) :
    let E := fun x ↦ R^2 * u x^2 + ‖fderiv ℝ u x‖^2
    let V := fun x ↦ Real.log (E x)
    planarWeightedComplementDiv u R i z =
      -(1/2 : ℝ) * (∑ j, planarWeightedComplementEntry u R i j z * fderiv ℝ V z (planarCoordinateAxis j)) +
      (Real.sqrt (E z) / (2 * ‖fderiv ℝ u z‖)) *
        ∑ j, planarGradientProjectionEntry u i j z * fderiv ℝ V z (planarCoordinateAxis j) := by
  intro E V
  let p := fun j ↦ dir j u
  let r := fun x ↦ ‖fderiv ℝ u x‖
  let s := fun x ↦ Real.sqrt (E x)
  let N := fun (i j : Fin 2) (x : ℂ) ↦
    (if i = j then (1:ℝ) else 0) * r x - p i x * p j x / r x
  let T := planarWeightedComplementEntry u R
  have hp (j : Fin 2) : DifferentiableAt ℝ (p j) z := (coord_smooth hu j).differentiable (by simp) z
  have h0 : 0 < r z := norm_pos_iff.mpr hz
  have hpos : 0 < E z := add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_pos h0)
  have hs0 : 0 < s z := Real.sqrt_pos.mpr hpos
  have hS : s z ^ 2 = E z := Real.sq_sqrt hpos.le
  have hrs (x : ℂ) : p 0 x ^ 2 + p 1 x ^ 2 = r x ^ 2 := planar_differential_components_sq _
  have hr' : r = fun x ↦ Real.sqrt (p 0 x ^ 2 + p 1 x ^ 2) := by
    funext x
    rw [hrs, Real.sqrt_sq (norm_nonneg _)]
  have hr : DifferentiableAt ℝ r z := by
    rw [hr']
    exact (((hp 0).pow 2).add ((hp 1).pow 2)).sqrt (by
      change p 0 z ^ 2 + p 1 z ^ 2 ≠ 0
      rw [hrs]; positivity)
  have hE : DifferentiableAt ℝ E z := ((hu.differentiable (by simp) z).pow 2).const_mul _
    |>.add (hr.pow 2)
  have hs : DifferentiableAt ℝ s z := hE.sqrt hpos.ne'
  have hprodq (i j : Fin 2) : DifferentiableAt ℝ (fun x ↦ p i x * p j x / r x) z := by
    simp only [div_eq_mul_inv]
    exact ((hp i).mul (hp j)).mul (hr.fun_inv h0.ne')
  have hN (i j : Fin 2) : DifferentiableAt ℝ (N i j) z :=
    (hr.const_mul _).sub (hprodq i j)
  have hTeq (i j : Fin 2) : T i j = fun x ↦ N i j x / s x := by
    funext x
    change r x / s x * ((if i = j then 1 else 0) - (p i x / r x) * (p j x / r x)) = _
    by_cases hr0 : r x = 0
    · simp [N, hr0]
    dsimp only [N]
    by_cases hs' : s x = 0
    · simp [hs']
    field_simp
  have hvs (j : Fin 2) : dir j V z = dir j E z / E z := by
    have hv := hE.hasFDerivAt.log hpos.ne'
    change fderiv ℝ (fun x ↦ Real.log (E x)) z (axis j) = _
    rw [hv.fderiv]
    simp [dir, div_eq_inv_mul]
  have hds (j : Fin 2) : dir j s z = dir j E z / (2 * s z) := by
    change fderiv ℝ (fun x ↦ Real.sqrt (E x)) z (axis j) = _
    rw [fderiv_sqrt hE hpos.ne']
    simp [dir, s, div_eq_inv_mul]
  have hT (j : Fin 2) : dir j (T i j) z =
      dir j (N i j) z / s z - (1/2 : ℝ) * T i j z * dir j V z := by
    rw [hTeq, quotient_dir (hN ..) hs hs0.ne', hvs, hds, ← hS]
    field_simp
  have hDN (j : Fin 2) : dir j (N i j) z =
      (if i = j then 1 else 0) * dir j r z -
        ((p i z * dir j (p j) z + p j z * dir j (p i) z) * r z -
          p i z * p j z * dir j r z) / r z^2 := by
    have hδ := hr.const_mul (if i = j then (1:ℝ) else 0)
    have hq := hprodq i j
    change fderiv ℝ (fun x ↦ _ - _) z (axis j) = _
    rw [fderiv_fun_sub hδ hq]
    simp only [sub_apply, fderiv_const_mul hr, smul_apply,
      smul_eq_mul]
    change _ - dir j (fun x ↦ p i x * p j x / r x) z = _
    rw [quotient_dir ((hp i).fun_mul (hp j)) hr h0.ne', product_dir (hp i) (hp j)]
  have hdr (i : Fin 2) : r z * dir i r z =
      p 0 z * dir i (p 0) z + p 1 z * dir i (p 1) z := by
    have H := congrArg (fun f : ℂ → ℝ ↦ dir i f z) (funext hrs)
    change dir i (fun x ↦ _ + _) z = dir i (fun x ↦ r x ^ 2) z at H
    rw [square_dir hr] at H
    rw [dir, fderiv_fun_add ((hp 0).fun_pow 2) ((hp 1).fun_pow 2), add_apply] at H
    change dir i (fun x ↦ p 0 x ^ 2) z + dir i (fun x ↦ p 1 x ^ 2) z = _ at H
    rw [square_dir (hp 0), square_dir (hp 1)] at H
    linarith
  have symm (j k : Fin 2) : dir j (p k) z = dir k (p j) z := by
    have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
    unfold p dir
    rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq (axis j) (axis k)
  have htr : dir 0 (p 0) z + dir 1 (p 1) z = -(R^2 * u z) := by
    have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
    have hz' := he z
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at hz'
    simpa [dir, p, axis, planarCoordinateAxis, iteratedFDeriv_two_apply, fderiv_clm_apply hd
      (differentiableAt_const _)] using (neg_eq_iff_eq_neg.mp hz')
  have hde (j : Fin 2) : dir j E z = 2 * (R^2 * u z * p j z + r z * dir j r z) := by
    have hu₂ := (hu.differentiable (by simp) z).fun_pow 2
    change fderiv ℝ (fun x ↦ R^2 * u x^2 + r x^2) z (axis j) = _
    rw [fderiv_fun_add (hu₂.const_mul (R^2)) (hr.fun_pow 2), add_apply,
      fderiv_const_mul hu₂, smul_apply, smul_eq_mul]
    change R^2 * dir j (fun x ↦ u x^2) z + dir j (fun x ↦ r x^2) z = _
    rw [square_dir (hu.differentiable (by simp) z), square_dir hr]
    dsimp only [p]
    ring
  have hsum : dir 0 (N i 0) z + dir 1 (N i 1) z =
      p i z / r z^2 * (R^2 * u z * r z + p 0 z * dir 0 r z + p 1 z * dir 1 r z) := by
    rw [hDN, hDN, symm 0 i, symm 1 i]
    have hδ : (if i = 0 then (1 : ℝ) else 0) * dir 0 r z +
        (if i = 1 then (1 : ℝ) else 0) * dir 1 r z = dir i r z := by
      fin_cases i <;> simp
    field_simp [h0.ne']
    linear_combination (r z)^2 * hδ + r z * hdr i - p i z * r z * htr
  have hlogsum : E z * (p 0 z * dir 0 V z + p 1 z * dir 1 V z) =
      2 * r z * (R^2 * u z * r z + p 0 z * dir 0 r z + p 1 z * dir 1 r z) := by
    rw [hvs, hvs, hde, hde]
    field_simp
    linear_combination R^2 * u z * hrs z
  simp only [planarWeightedComplementDiv, hz, ↓reduceIte]
  change (∑ j : Fin 2, dir j (T i j) z) = _
  simp only [Fin.sum_univ_two, hT]
  change _ = -(1/2 : ℝ) * (T i 0 z * dir 0 V z + T i 1 z * dir 1 V z) + (s z / (2*r z)) *
    ((p i z / r z) * (p 0 z / r z) * dir 0 V z + (p i z / r z) * (p 1 z / r z) * dir 1 V z)
  rw [← hS] at hlogsum
  field_simp [h0.ne'] at hsum
  field_simp [h0.ne', hs0.ne']
  linear_combination 2 * r z * hsum - p i z * hlogsum

theorem planarWeightedComplement_div_bound {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (R : ℝ) (he : ∀ x, -Δ u x = R^2 * u x) (i : Fin 2) (z : ℂ) :
    |planarWeightedComplementDiv u R i z| ≤
      3 * (Real.sqrt (R^2 * u z^2 + ‖fderiv ℝ u z‖^2) / ‖fderiv ℝ u z‖) *
        ‖fderiv ℝ (fun x ↦ Real.log (R^2 * u x^2 + ‖fderiv ℝ u x‖^2)) z‖ := by
  by_cases hz : fderiv ℝ u z = 0
  · simp [planarWeightedComplementDiv, hz]
  let d := fderiv ℝ u z
  let E := fun x ↦ R^2 * u x^2 + ‖fderiv ℝ u x‖^2
  let V := fun x ↦ Real.log (E x)
  let L := fderiv ℝ V z
  let s := Real.sqrt (E z)
  have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hz
  have hs : ‖d‖ ≤ s := by
    calc
      _ = Real.sqrt (‖d‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ s := Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hratio : 1 ≤ s / ‖d‖ := (one_le_div hpos).mpr hs
  have hL (j : Fin 2) : |L (axis j)| ≤ ‖L‖ := by simpa [axis, planarCoordinateAxis_norm] using L.le_opNorm (axis j)
  have hsum (C : ℝ) (a : Fin 2 → ℝ) (ha : ∀ j, |a j| ≤ C) :
      |∑ j, a j * L (axis j)| ≤ 2 * C * ‖L‖ := by
    have hc := (abs_nonneg _).trans (ha 0)
    have h (j : Fin 2) : |a j * L (axis j)| ≤ C * ‖L‖ := by
      rw [abs_mul]
      exact mul_le_mul (ha j) (hL j) (abs_nonneg _) hc
    rw [Fin.sum_univ_two]
    exact (abs_add_le ..).trans (by linarith [h 0, h 1])
  let W := fun j ↦ planarWeightedComplementEntry u R i j z
  let Q := fun j ↦ planarGradientProjectionEntry u i j z
  have hW := hsum 2 W (fun j ↦ planarWeightedComplementEntry_abs_le u R i j z)
  have hQ := hsum 1 Q (fun j ↦ planarGradientProjectionEntry_abs_le u i j z)
  rw [planarWeightedComplement_div_formula hu R he i hz]
  change |-(1/2 : ℝ) * (∑ j, W j * L (axis j)) +
      s / (2 * ‖d‖) * (∑ j, Q j * L (axis j))| ≤ 3 * (s / ‖d‖) * ‖L‖
  calc
    _ ≤ _ := abs_add_le .. 
    _ = (1/2 : ℝ) * |∑ j, W j * L (axis j)| + (s / ‖d‖)/2 * |∑ j, Q j * L (axis j)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (hpos.le.trans hs) (by positivity))]
      norm_num
      ring_nf
      simp
    _ ≤ (1/2 : ℝ) * (2 * 2 * ‖L‖) + (s / ‖d‖)/2 * (2 * 1 * ‖L‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hW (by norm_num))
        (mul_le_mul_of_nonneg_left hQ (by positivity))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hratio (norm_nonneg L)]

/-- The transverse component of the divergence is exactly minus one half of
the weighted complementary projection of the logarithmic gradient. -/
theorem planarWeightedComplement_transverse_div {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (R : ℝ) (he : ∀ x, -Δ u x = R^2 * u x) (i : Fin 2) (z : ℂ) :
    let V := fun x ↦ Real.log (R^2 * u x^2 + ‖fderiv ℝ u x‖^2)
    (∑ j, ((if i = j then 1 else 0) - planarGradientProjectionEntry u i j z) *
      planarWeightedComplementDiv u R j z) =
      -(1/2 : ℝ) * ∑ j, planarWeightedComplementEntry u R i j z *
        fderiv ℝ V z (planarCoordinateAxis j) := by
  intro V
  by_cases hz : fderiv ℝ u z = 0
  · simp [planarWeightedComplementDiv, planarWeightedComplementEntry, hz]
  let r := ‖fderiv ℝ u z‖
  let s := Real.sqrt (R^2 * u z^2 + ‖fderiv ℝ u z‖^2)
  let a := fun k ↦ dir k u z / r
  let Q : Matrix (Fin 2) (Fin 2) ℝ := fun k l ↦ a k * a l
  let P := 1 - Q
  let W := (r / s) • P
  let L : Fin 2 → ℝ := fun k ↦ dir k V z
  let D : Fin 2 → ℝ := fun k ↦ planarWeightedComplementDiv u R k z
  have hnorm : a 0^2 + a 1^2 = 1 := by
    change (fderiv ℝ u z 1 / r)^2 + (fderiv ℝ u z Complex.I / r)^2 = 1
    rw [div_pow, div_pow, ← add_div, planar_differential_components_sq]
    exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  have hQ : Q * Q = Q := by
    ext k l
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    dsimp only [Q]
    linear_combination a k * a l * hnorm
  have hP : P * P = P := by
    simp only [P, mul_sub, sub_mul, one_mul, mul_one, hQ, sub_self, sub_zero]
  have hPQ : P * Q = 0 := by simp [P, sub_mul, hQ]
  have hPW : P * W = W := by rw [show W = (r/s) • P from rfl, Matrix.mul_smul, hP]
  have hD : D = (-(1/2 : ℝ)) • (W.mulVec L) + (s/(2*r)) • (Q.mulVec L) := by
    funext k
    exact planarWeightedComplement_div_formula hu R he k hz
  have h : P.mulVec D = (-(1/2 : ℝ)) • (W.mulVec L) := by
    rw [hD, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hPW, hPQ, Matrix.zero_mulVec, smul_zero, add_zero]
  exact congrFun h i

end CriticalPoint
