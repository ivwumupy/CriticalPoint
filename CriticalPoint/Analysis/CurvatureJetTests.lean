module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Ring

/-!
# Compact Euclidean tests with prescribed Laplacian jets

On any open neighborhood of the origin in the real Euclidean plane, realized
as `ℂ` over `ℝ`, construct a genuine smooth compactly supported real test whose
value, first derivative, and second derivative vanish at the origin, while
the differentials of its Euclidean Laplacian and bi-Laplacian are arbitrary
prescribed continuous real covectors. Every Laplacian is Mathlib's actual
inner-product-space Laplacian, not an auxiliary differential operator.

For coordinates `x = re z` and `y = im z`, take
`P(z) = a(1)x³/6 + a(I)y³/6 + b(1)x⁵/120 + b(I)y⁵/120`.
Direct Fréchet differentiation and the orthonormal trace formula give
`ΔP = a(1)x + a(I)y + b(1)x³/6 + b(I)y³/6` and `Δ²P = b(z)`.
The lower jets vanish at zero. A genuine compact smooth bump equal to one
near zero localizes `P` inside the prescribed open set. Neighborhood equality
preserves all the required derivatives, including both Laplacian jets.

Source role: the scalar-jet ingredient in the curvature-invariant perturbation
used by Beig–Chruściel–Schoen, *KIDs are non-generic*, Theorem 3.1 and the
opening of §4. This elementary Euclidean result does not identify an actual
metric-curvature transformation, perturb a metric, or prove genericity or the
absence of local Killing fields. Those geometric transfers remain separate.
-/

public section

open Filter Set Metric Laplacian
open scoped Topology ContDiff

namespace CriticalPoint

private theorem cj_hasFDerivAt_poly (a b : ℝ) (l : ℂ →L[ℝ] ℝ) (z : ℂ) :
    HasFDerivAt (fun z ↦ a / 6 * l z ^ 3 + b / 120 * l z ^ 5)
      ((a / 2 * l z ^ 2 + b / 24 * l z ^ 4) • l) z := by
  convert ((l.hasFDerivAt.pow 3).const_mul (a / 6)).add
    ((l.hasFDerivAt.pow 5).const_mul (b / 120)) using 1
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul]
  ring

private theorem cj_hasFDerivAt_dpoly (a b : ℝ) (l : ℂ →L[ℝ] ℝ) (z : ℂ) :
    HasFDerivAt (fun z ↦ a / 2 * l z ^ 2 + b / 24 * l z ^ 4)
      ((a * l z + b / 6 * l z ^ 3) • l) z := by
  convert ((l.hasFDerivAt.pow 2).const_mul (a / 2)).add
    ((l.hasFDerivAt.pow 4).const_mul (b / 24)) using 1
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul]
  ring

private theorem cj_hasFDerivAt_ddpoly (a b : ℝ) (l : ℂ →L[ℝ] ℝ) (z : ℂ) :
    HasFDerivAt (fun z ↦ a * l z + b / 6 * l z ^ 3)
      ((a + b / 2 * l z ^ 2) • l) z := by
  convert (l.hasFDerivAt.const_mul a).add
    ((l.hasFDerivAt.pow 3).const_mul (b / 6)) using 1
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul]
  ring

private theorem cj_hasFDerivAt_dddpoly (a b : ℝ) (l : ℂ →L[ℝ] ℝ) (z : ℂ) :
    HasFDerivAt (fun z ↦ a + b / 2 * l z ^ 2)
      ((b * l z) • l) z := by
  convert ((l.hasFDerivAt.pow 2).const_mul (b / 2)).const_add a using 1
  ext v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
  ring

private noncomputable def cj_poly (a b : ℂ →L[ℝ] ℝ) (z : ℂ) : ℝ :=
  (a 1 / 6 * Complex.reCLM z ^ 3 + b 1 / 120 * Complex.reCLM z ^ 5) +
    (a Complex.I / 6 * Complex.imCLM z ^ 3 +
      b Complex.I / 120 * Complex.imCLM z ^ 5)

private theorem cj_poly_smooth (a b : ℂ →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (cj_poly a b) := by
  unfold cj_poly
  fun_prop

private theorem cj_fderiv_poly (a b : ℂ →L[ℝ] ℝ) (z : ℂ) :
    fderiv ℝ (cj_poly a b) z =
      (a 1 / 2 * Complex.reCLM z ^ 2 + b 1 / 24 * Complex.reCLM z ^ 4) • Complex.reCLM +
      (a Complex.I / 2 * Complex.imCLM z ^ 2 +
        b Complex.I / 24 * Complex.imCLM z ^ 4) • Complex.imCLM :=
  ((cj_hasFDerivAt_poly (a 1) (b 1) Complex.reCLM z).add
    (cj_hasFDerivAt_poly (a Complex.I) (b Complex.I) Complex.imCLM z)).fderiv

private theorem cj_fderiv_fderiv_poly (a b : ℂ →L[ℝ] ℝ) (z : ℂ) :
    fderiv ℝ (fderiv ℝ (cj_poly a b)) z =
      ((a 1 * Complex.reCLM z + b 1 / 6 * Complex.reCLM z ^ 3) •
        Complex.reCLM).smulRight Complex.reCLM +
      ((a Complex.I * Complex.imCLM z + b Complex.I / 6 * Complex.imCLM z ^ 3) •
        Complex.imCLM).smulRight Complex.imCLM := by
  rw [show fderiv ℝ (cj_poly a b) = _ from funext (cj_fderiv_poly a b)]
  exact ((cj_hasFDerivAt_dpoly (a 1) (b 1) Complex.reCLM z).smul_const Complex.reCLM |>.add
    ((cj_hasFDerivAt_dpoly (a Complex.I) (b Complex.I) Complex.imCLM z).smul_const
      Complex.imCLM)).fderiv

private theorem cj_laplacian_poly (a b : ℂ →L[ℝ] ℝ) :
    Δ (cj_poly a b) = fun z ↦
      (a 1 * Complex.reCLM z + b 1 / 6 * Complex.reCLM z ^ 3) +
      (a Complex.I * Complex.imCLM z + b Complex.I / 6 * Complex.imCLM z ^ 3) := by
  ext z
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply, cj_fderiv_fderiv_poly]

private theorem cj_fderiv_laplacian_poly (a b : ℂ →L[ℝ] ℝ) (z : ℂ) :
    fderiv ℝ (Δ (cj_poly a b)) z =
      (a 1 + b 1 / 2 * Complex.reCLM z ^ 2) • Complex.reCLM +
      (a Complex.I + b Complex.I / 2 * Complex.imCLM z ^ 2) • Complex.imCLM := by
  rw [cj_laplacian_poly]
  exact ((cj_hasFDerivAt_ddpoly (a 1) (b 1) Complex.reCLM z).add
    (cj_hasFDerivAt_ddpoly (a Complex.I) (b Complex.I) Complex.imCLM z)).fderiv

private theorem cj_fderiv_fderiv_laplacian_poly (a b : ℂ →L[ℝ] ℝ) (z : ℂ) :
    fderiv ℝ (fderiv ℝ (Δ (cj_poly a b))) z =
      ((b 1 * Complex.reCLM z) • Complex.reCLM).smulRight Complex.reCLM +
      ((b Complex.I * Complex.imCLM z) • Complex.imCLM).smulRight Complex.imCLM := by
  rw [show fderiv ℝ (Δ (cj_poly a b)) = _ from funext (cj_fderiv_laplacian_poly a b)]
  exact ((cj_hasFDerivAt_dddpoly (a 1) (b 1) Complex.reCLM z).smul_const Complex.reCLM |>.add
    ((cj_hasFDerivAt_dddpoly (a Complex.I) (b Complex.I) Complex.imCLM z).smul_const
      Complex.imCLM)).fderiv

private theorem cj_laplacian_laplacian_poly (a b : ℂ →L[ℝ] ℝ) :
    Δ (Δ (cj_poly a b)) = fun z ↦ b 1 * Complex.reCLM z + b Complex.I * Complex.imCLM z := by
  ext z
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply, cj_fderiv_fderiv_laplacian_poly]

private theorem cj_covector_coordinates (a : ℂ →L[ℝ] ℝ) :
    a 1 • Complex.reCLM + a Complex.I • Complex.imCLM = a := by
  ext z
  change a 1 * z.re + a Complex.I * z.im = a z
  calc
    a 1 * z.re + a Complex.I * z.im = a (z.re • (1 : ℂ) + z.im • Complex.I) := by
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    _ = a z := by simp

private theorem cj_poly_jets (a b : ℂ →L[ℝ] ℝ) :
    cj_poly a b 0 = 0 ∧
    fderiv ℝ (cj_poly a b) 0 = 0 ∧
    iteratedFDeriv ℝ 2 (cj_poly a b) 0 = 0 ∧
    fderiv ℝ (Δ (cj_poly a b)) 0 = a ∧
    fderiv ℝ (Δ (Δ (cj_poly a b))) 0 = b := by
  refine ⟨by simp [cj_poly], by simp [cj_fderiv_poly], ?_, ?_, ?_⟩
  · ext v
    simp only [iteratedFDeriv_two_apply, cj_fderiv_fderiv_poly, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    simp
  · simpa [cj_fderiv_laplacian_poly] using cj_covector_coordinates a
  · have heq : Δ (Δ (cj_poly a b)) = (b : ℂ → ℝ) := by
      rw [cj_laplacian_laplacian_poly]
      exact congrArg (fun c : ℂ →L[ℝ] ℝ ↦ (c : ℂ → ℝ)) (cj_covector_coordinates b)
    rw [heq, b.fderiv]

/-- A compact smooth real test on any open neighborhood of the origin realizes
arbitrary first differentials of its Euclidean Laplacian and bi-Laplacian,
while its value and its first two derivatives vanish at the origin. -/
theorem exists_testFunction_prescribed_laplacian_jets
    {U : TopologicalSpace.Opens ℂ} (h0 : (0 : ℂ) ∈ U) (a b : ℂ →L[ℝ] ℝ) :
    ∃ φ : TestFunction U ℝ ⊤,
      φ 0 = 0 ∧
      fderiv ℝ (φ : ℂ → ℝ) 0 = 0 ∧
      iteratedFDeriv ℝ 2 (φ : ℂ → ℝ) 0 = 0 ∧
      fderiv ℝ (Laplacian.laplacian (φ : ℂ → ℝ)) 0 = a ∧
      fderiv ℝ (Laplacian.laplacian (Laplacian.laplacian (φ : ℂ → ℝ))) 0 = b := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds h0)
  let χ : ContDiffBump (0 : ℂ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hsupport : tsupport (fun z ↦ χ z * cj_poly a b z) ⊆ (U : Set ℂ) := by
    apply tsupport_mul_subset_left.trans
    rw [χ.tsupport_eq]
    exact hrU
  let φ : TestFunction U ℝ ⊤ :=
    ⟨fun z ↦ χ z * cj_poly a b z, χ.contDiff.mul (cj_poly_smooth a b),
      χ.hasCompactSupport.mul_right, hsupport⟩
  have heq : (φ : ℂ → ℝ) =ᶠ[𝓝 0] cj_poly a b := by
    filter_upwards [χ.eventuallyEq_one] with z hz
    change χ z * cj_poly a b z = cj_poly a b z
    simpa only [Pi.one_apply, one_mul] using congrArg (fun c : ℝ ↦ c * cj_poly a b z) hz
  obtain ⟨hv, hd, hdd, hΔ, hΔΔ⟩ := cj_poly_jets a b
  refine ⟨φ, heq.eq_of_nhds.trans hv, heq.fderiv_eq.trans hd, ?_, ?_, ?_⟩
  · exact (heq.iteratedFDeriv ℝ 2).eq_of_nhds.trans hdd
  · exact (InnerProductSpace.laplacian_congr_nhds heq).fderiv_eq.trans hΔ
  · exact (InnerProductSpace.laplacian_congr_nhds
      (InnerProductSpace.laplacian_congr_nhds heq)).fderiv_eq.trans hΔΔ

end CriticalPoint
