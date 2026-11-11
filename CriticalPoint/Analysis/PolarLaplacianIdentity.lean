module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Tactic

/-! The pointwise polar Laplacian identity used in Lemma A.10. -/

public section
open Complex
open scoped ContDiff

namespace CriticalPoint

/-- Multiplication by the squared radius clears the denominators in the polar
Laplacian formula. The resulting identity holds at every radius. -/
theorem polar_laplacian_identity (U : ℂ → ℝ) (hU : ContDiff ℝ ∞ U) (r θ : ℝ) :
    r ^ 2 * deriv (deriv (fun s : ℝ ↦ U (circleMap 0 s θ))) r +
      r * deriv (fun s : ℝ ↦ U (circleMap 0 s θ)) r +
      deriv (deriv (fun t : ℝ ↦ U (circleMap 0 r t))) θ =
        r ^ 2 * Laplacian.laplacian U (circleMap 0 r θ) := by
  let e := circleMap 0 1 θ
  let z := circleMap 0 r θ
  let H := fderiv ℝ (fderiv ℝ U) z
  have hU' := (hU.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hray (s : ℝ) : HasDerivAt (fun a : ℝ ↦ circleMap 0 a θ) e s := by
    simpa [e, circleMap] using (ofRealCLM.hasDerivAt (x := s)).mul_const (exp (↑θ * I))
  have hd (s : ℝ) := (hU.differentiable (by simp) (circleMap 0 s θ)).hasFDerivAt.comp_hasDerivAt s (hray s)
  have hrad : deriv (fun s : ℝ ↦ U (circleMap 0 s θ)) =
      fun s ↦ fderiv ℝ U (circleMap 0 s θ) e := funext fun s ↦ (hd s).deriv
  have hrad₂ : deriv (deriv (fun s : ℝ ↦ U (circleMap 0 s θ))) r = H e e := by
    rw [hrad]
    have hdg : HasDerivAt (fun a : ℝ ↦ fderiv ℝ U (circleMap 0 a θ)) (H e) r :=
      (hU' z).hasFDerivAt.comp_hasDerivAt r (hray r)
    have hv : HasDerivAt (fun _ : ℝ ↦ e) (0 : ℂ) r := hasDerivAt_const r e
    simpa only [map_zero, add_zero] using (hdg.clm_apply hv).deriv
  have ht : deriv (fun t : ℝ ↦ U (circleMap 0 r t)) =
      fun t ↦ fderiv ℝ U (circleMap 0 r t) (circleMap 0 r t * I) := funext fun t ↦
    ((hU.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap 0 r t)).deriv
  have ht₂ : deriv (deriv (fun t : ℝ ↦ U (circleMap 0 r t))) θ =
      H (z * I) (z * I) - fderiv ℝ U z z := by
    rw [ht]
    have hdg : HasDerivAt (fun t ↦ fderiv ℝ U (circleMap 0 r t)) (H (z * I)) θ :=
      (hU' z).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap 0 r θ)
    have hv : HasDerivAt (fun t ↦ circleMap 0 r t * I) (-z) θ := by
      simpa [z, mul_assoc] using (hasDerivAt_circleMap 0 r θ).mul_const I
    simpa only [map_neg, sub_eq_add_neg] using (hdg.clm_apply hv).deriv
  let B := orthonormalBasisOneI.map (rotation (Circle.exp θ))
  have hB₀ : B 0 = e := by simp [B, e, rotation_apply, circleMap, Circle.coe_exp]
  have hB₁ : B 1 = e * I := by simp [B, e, rotation_apply, circleMap, Circle.coe_exp]
  have htrace : Laplacian.laplacian U z = H e e + H (e * I) (e * I) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis U B]
    simp [Fin.sum_univ_two, iteratedFDeriv_two_apply, H, hB₀, hB₁]
  have hz : z = r • e := by simp [z, e, circleMap, real_smul]
  have hzi : z * I = r • (e * I) := by rw [hz, smul_mul_assoc]
  rw [hrad₂, hrad, ht₂, htrace, hzi]
  change r ^ 2 * H e e + r * fderiv ℝ U z e +
    (H (r • (e * I)) (r • (e * I)) - fderiv ℝ U z z) = _
  rw [show fderiv ℝ U z z = r * fderiv ℝ U z e by
    calc
      _ = fderiv ℝ U z (r • e) := congrArg (fderiv ℝ U z) hz
      _ = _ := (fderiv ℝ U z).map_smul r e]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

end CriticalPoint
