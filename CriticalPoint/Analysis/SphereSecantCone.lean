module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circle secants confined to a transverse cone

Two points on the same circle, in the same imaginary half-plane and close to
its imaginary axis, cannot have a difference close to that axis unless they
coincide. The proof uses the circle equation to compare the coordinate
differences. This is the algebraic ingredient in bounding the number of zeros
of a scalar function with a nonzero first derivative on small circles.
-/

public section
namespace CriticalPoint

private theorem imag_ge_half_radius {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : ‖z‖ = r) (hx : |z.re| ≤ r / 4)
    (hy : 0 ≤ z.im) : r / 2 ≤ z.im := by
  have hs : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
    nlinarith [Complex.normSq_apply z, Complex.normSq_eq_norm_sq z]
  have hx2 : z.re ^ 2 ≤ (r / 4) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg z.re) (by positivity : 0 ≤ r / 4)).mpr hx
  nlinarith [sq_nonneg (z.im - r / 2)]

private theorem complex_eq_of_sphere_secant_cone_nonneg {z w : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : ‖z‖ = r) (hw : ‖w‖ = r)
    (hzx : |z.re| ≤ r / 4) (hwx : |w.re| ≤ r / 4)
    (hzy : 0 ≤ z.im) (hwy : 0 ≤ w.im)
    (hsec : |(z - w).re| ≤ ‖z - w‖ / 4) : z = w := by
  have hzy' := imag_ge_half_radius hr hz hzx hzy
  have hwy' := imag_ge_half_radius hr hw hwx hwy
  have hzsq : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
    nlinarith [Complex.normSq_apply z, Complex.normSq_eq_norm_sq z]
  have hwsq : w.re ^ 2 + w.im ^ 2 = r ^ 2 := by
    nlinarith [Complex.normSq_apply w, Complex.normSq_eq_norm_sq w]
  have hsumy : r ≤ z.im + w.im := by linarith
  have hsumx : |z.re + w.re| ≤ r / 2 := by
    exact (abs_add_le _ _).trans (by linarith)
  have heq : (z.im - w.im) * (z.im + w.im) =
      -((z.re - w.re) * (z.re + w.re)) := by nlinarith
  have habs : |z.im - w.im| * (z.im + w.im) =
      |z.re - w.re| * |z.re + w.re| := by
    simpa only [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ z.im + w.im)] using
      congrArg abs heq
  have hdy : |z.im - w.im| ≤ |z.re - w.re| / 2 := by
    have hlow := mul_le_mul_of_nonneg_left hsumy (abs_nonneg (z.im - w.im))
    have hupp := mul_le_mul_of_nonneg_left hsumx (abs_nonneg (z.re - w.re))
    rw [habs] at hlow
    nlinarith
  have hdy2 : (z.im - w.im) ^ 2 ≤ (z.re - w.re) ^ 2 / 4 := by
    have h := (sq_le_sq₀ (abs_nonneg (z.im - w.im))
      (by positivity : 0 ≤ |z.re - w.re| / 2)).mpr hdy
    nlinarith [sq_abs (z.im - w.im), sq_abs (z.re - w.re)]
  have hsec2 : (z.re - w.re) ^ 2 ≤ ‖z - w‖ ^ 2 / 16 := by
    have h := (sq_le_sq₀ (abs_nonneg (z - w).re)
      (by positivity : 0 ≤ ‖z - w‖ / 4)).mpr hsec
    simp only [Complex.sub_re, sq_abs] at h
    nlinarith
  have hdiff : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have hxzero : z.re = w.re := by nlinarith [sq_nonneg (z.re - w.re)]
  have hyzero : z.im = w.im := by nlinarith [sq_nonneg (z.im - w.im)]
  exact Complex.ext hxzero hyzero

/-- Two circle points in one imaginary half-plane coincide if their positions
and their secant all lie in the indicated narrow cone about the imaginary axis. -/
theorem complex_eq_of_sphere_secant_cone {z w : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : ‖z‖ = r) (hw : ‖w‖ = r)
    (hzx : |z.re| ≤ r / 4) (hwx : |w.re| ≤ r / 4)
    (hsign : 0 ≤ z.im * w.im)
    (hsec : |(z - w).re| ≤ ‖z - w‖ / 4) : z = w := by
  rcases le_total 0 z.im with hzy | hzy
  · have hwy : 0 ≤ w.im := by
      by_contra h
      have hzpos : 0 < z.im := lt_of_lt_of_le (half_pos hr)
        (imag_ge_half_radius hr hz hzx hzy)
      have := mul_neg_of_pos_of_neg hzpos (lt_of_not_ge h)
      linarith
    exact complex_eq_of_sphere_secant_cone_nonneg hr hz hw hzx hwx hzy hwy hsec
  · have hzy' : 0 ≤ (-z).im := by simpa only [Complex.neg_im] using neg_nonneg.mpr hzy
    have hzx' : |(-z).re| ≤ r / 4 := by simpa using hzx
    have hz' : ‖-z‖ = r := by simpa using hz
    have hzneg : z.im < 0 := by
      have := imag_ge_half_radius hr hz' hzx' hzy'
      simp only [Complex.neg_im] at this
      linarith
    have hwy : w.im ≤ 0 := by
      by_contra h
      have := mul_neg_of_neg_of_pos hzneg (lt_of_not_ge h)
      linarith
    have heq : -z = -w := complex_eq_of_sphere_secant_cone_nonneg hr hz'
      (by simpa using hw) hzx' (by simpa using hwx) hzy'
      (by simpa only [Complex.neg_im] using neg_nonneg.mpr hwy)
      (by simpa only [neg_sub_neg, Complex.sub_re, abs_sub_comm, norm_sub_rev] using hsec)
    exact neg_injective heq

end CriticalPoint
