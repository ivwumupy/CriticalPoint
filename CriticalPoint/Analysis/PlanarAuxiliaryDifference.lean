module

public import CriticalPoint.Analysis.PlanarDilationAuxiliaryDivergence
public import CriticalPoint.Analysis.PlanarDilationTensorLimit
public import CriticalPoint.Analysis.PlanarDilationTensorLimit
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! The auxiliary tensor and its projection difference in fixed planar coordinates,
as used in Propositions 3.4 and 6.8. -/

@[expose] public noncomputable section
open Laplacian
open scoped ContDiff
namespace CriticalPoint

private theorem difference_entries (l t a b A B : ℝ)
    {s e X Y : ℝ} (hs : s = a^2 + b^2) (he : e = l*t^2 + s)
    (hs0 : s ≠ 0) (he0 : e ≠ 0)
    (hX : X = 2 * (l*t*a + a*A + b*B) / e)
    (hY : Y = 2 * (l*t*b + a*B + b*(-l*t-A)) / e) :
    (a*a - t*A)/e - a*a/s = -(t/(2*s))*(a*X - b*Y) ∧
    (a*b - t*B)/e - a*b/s = -(t/(2*s))*(b*X + a*Y) ∧
    (b*b - t*(-l*t-A))/e - b*b/s = t/(2*s)*(a*X - b*Y) := by
  rw [hX,hY]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hs0, he0] <;> rw [he, hs] <;> ring

/-- Both identities of Proposition 3.4 in the Euclidean coordinates of the
dilations. The second identity gives each row applied to the log-energy gradient. -/
theorem planarAuxiliary_difference {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    {R : ℝ} (he : ∀ x, -Δ u x = R^2 * u x) (x : ℂ) (hx : fderiv ℝ u x ≠ 0) :
    let V := fun y ↦ Real.log (R^2 * u y^2 + ‖fderiv ℝ u y‖^2)
    let D := fun i j ↦ planarRegularizedAuxiliaryEntry u R 0
      (planarCoordinateAxis i) (planarCoordinateAxis j) x - planarGradientProjectionEntry u i j x
    (∑ i, ∑ j, (D i j)^2) = u x^2/(2*‖fderiv ℝ u x‖^2)*‖fderiv ℝ V x‖^2 ∧
      ∀ i, (∑ j, D i j * fderiv ℝ V x (planarCoordinateAxis j)) =
        -(u x * ‖fderiv ℝ V x‖^2/(2*‖fderiv ℝ u x‖^2))*fderiv ℝ u x (planarCoordinateAxis i) := by
  intro V D
  let d (v : ℂ) := fun y ↦ fderiv ℝ u y v
  let H (v w : ℂ) := fderiv ℝ (d v) x w
  let K := ‖fderiv ℝ u x‖^2
  let E := fun y ↦ R^2 * u y^2 + ‖fderiv ℝ u y‖^2
  let X := fderiv ℝ V x 1
  let Y := fderiv ℝ V x Complex.I
  have hs : K = d 1 x^2 + d Complex.I x^2 := (planar_differential_components_sq _).symm
  have hs0 : 0 < K := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have he0 : 0 < E x := add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hs0
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hd' (v : ℂ) : DifferentiableAt ℝ (d v) x := hd.clm_apply (differentiableAt_const v)
  have hsym : H Complex.I 1 = H 1 Complex.I := by
    dsimp only [H,d]
    rw [fderiv_clm_apply hd (differentiableAt_const Complex.I),
      fderiv_clm_apply hd (differentiableAt_const (1 : ℂ))]
    simpa using (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  have htr : H Complex.I Complex.I = -R^2 * u x - H 1 1 := by
    have h := he x
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at h
    simpa [H, d, iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const (1:ℂ)),
      fderiv_clm_apply hd (differentiableAt_const Complex.I)] using
      (show iteratedFDeriv ℝ 2 u x ![Complex.I, Complex.I] =
        -R^2 * u x - iteratedFDeriv ℝ 2 u x ![1, 1] by linarith)
  have hE : E = fun y ↦ R^2 * u y^2 + (d 1 y^2 + d Complex.I y^2) := by
    funext y
    exact congrArg (_ + ·) (planar_differential_components_sq _).symm
  have hlog (v : ℂ) : fderiv ℝ V x v =
      2 * (R^2*u x*d v x + d 1 x*H 1 v + d Complex.I x*H Complex.I v) / E x := by
    have h := (((hu.differentiable (by simp) x).hasFDerivAt.pow 2).const_mul (R^2)).add
      (((hd' 1).hasFDerivAt.pow 2).add ((hd' Complex.I).hasFDerivAt.pow 2))
    change HasFDerivAt (fun y ↦ R^2 * u y^2 + (d 1 y^2 + d Complex.I y^2)) _ x at h
    rw [← hE] at h
    change fderiv ℝ (Real.log ∘ E) x v = _
    rw [((Real.hasDerivAt_log he0.ne').comp_hasFDerivAt x h).fderiv]
    simp [smul_eq_mul, d, H]
    ring
  obtain ⟨hxx,hxy,hyy⟩ := difference_entries (R^2) (u x) (d 1 x) (d Complex.I x)
    (H 1 1) (H 1 Complex.I) hs (e := E x) rfl hs0.ne' he0.ne'
    (X := X) (Y := Y) (by simpa only [X, hsym] using hlog 1)
    (by simpa only [Y, htr] using hlog Complex.I)
  have hem (v w : ℂ) (i j : Fin 2) (hi : planarCoordinateAxis i = v)
      (hj : planarCoordinateAxis j = w) :
      D i j = (d v x * d w x - u x * H v w) / E x - (d v x * d w x)/K := by
    change (0 + E x)⁻¹ * (d (planarCoordinateAxis i) x * d (planarCoordinateAxis j) x -
      u x * H (planarCoordinateAxis i) (planarCoordinateAxis j)) -
      (d (planarCoordinateAxis i) x / ‖fderiv ℝ u x‖) *
        (d (planarCoordinateAxis j) x / ‖fderiv ℝ u x‖) = _
    rw [hi, hj, zero_add, div_mul_div_comm, ← sq, ← div_eq_inv_mul]
  have hi : planarCoordinateAxis 1 = Complex.I := rfl
  have h00 := (hem 1 1 0 0 rfl rfl).trans hxx
  have h01 := (hem 1 Complex.I 0 1 rfl hi).trans hxy
  have h10 := hem Complex.I 1 1 0 hi rfl
  rw [hsym, mul_comm (d Complex.I x) (d 1 x), hxy] at h10
  have h11 := hem Complex.I Complex.I 1 1 hi hi
  rw [htr, hyy] at h11
  have hXY : ‖fderiv ℝ V x‖^2 = X^2 + Y^2 := (planar_differential_components_sq _).symm
  rw [hXY]
  constructor
  · simp only [Fin.sum_univ_two, h00,h01,h10,h11]
    change _ = u x^2/(2*K)*(X^2+Y^2)
    field_simp [hs0.ne']
    rw [hs]
    ring
  · intro i
    fin_cases i <;> rw [Fin.sum_univ_two]
    · change D 0 0 * X + D 0 1 * Y = -(u x*(X^2+Y^2)/(2*K)) * d 1 x
      rw [h00,h01]
      ring
    · change D 1 0 * X + D 1 1 * Y = -(u x*(X^2+Y^2)/(2*K)) * d Complex.I x
      rw [h10,h11]
      ring

end CriticalPoint
