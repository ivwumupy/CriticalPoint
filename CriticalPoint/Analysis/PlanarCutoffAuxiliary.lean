module

public import CriticalPoint.Analysis.PlanarDilationAuxiliaryDivergence
public import CriticalPoint.Analysis.PlanarDilationTensorLimit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Compactly weighted auxiliary divergence in the plane, equation (4.5). -/

public noncomputable section
open MeasureTheory Laplacian Filter Set
open scoped ContDiff Topology
namespace CriticalPoint

/-- Dividing a compact cutoff of the logarithm by the energy gives a smooth
weight even at energy zero. Totalized division there agrees with the local
zero extension. -/
theorem contDiff_cutoff_log_div {E : ℂ → ℝ} (hE : ContDiff ℝ ∞ E)
    (hE₀ : ∀ x, 0 ≤ E x) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun x ↦ f (Real.log (E x)) / E x) ∧
    ∀ x (w : ℂ), fderiv ℝ (fun z ↦ f (Real.log (E z)) / E z) x w =
      ((deriv f (Real.log (E x)) - f (Real.log (E x))) / E x) *
        fderiv ℝ (fun z ↦ Real.log (E z)) x w := by
  let V := fun x ↦ Real.log (E x)
  let a := fun x ↦ f (V x) / E x
  obtain ⟨b,hb⟩ := hc.bddBelow
  have hoff {x : ℂ} (hx : E x = 0) : a =ᶠ[𝓝 x] 0 := by
    have hsmall : E x < Real.exp b := hx ▸ Real.exp_pos _
    filter_upwards [hE.continuous.continuousAt.eventually_lt_const hsmall] with y hy
    by_cases hz : E y = 0
    · simp [a, hz]
    have hl := (Real.log_lt_iff_lt_exp (lt_of_le_of_ne (hE₀ y) (Ne.symm hz))).mpr hy
    have hzero : f (V y) = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hl.not_ge (hb h))
    simp [a, hzero]
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : E x = 0
    · exact contDiffAt_const.congr_of_eventuallyEq (hoff hx)
    exact (hf.contDiffAt.comp x (hE.contDiffAt.log hx)).div hE.contDiffAt hx
  · intro x w
    change fderiv ℝ a x w = _
    by_cases hx : E x = 0
    · rw [(hoff hx).fderiv_eq, hx]
      simp
    have hD := (hE.differentiable (by simp) x).hasFDerivAt
    have hlog := (Real.hasDerivAt_log hx).comp_hasFDerivAt x hD
    have hF := ((hf.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x hlog
    have hinv := (hasDerivAt_inv hx).comp_hasFDerivAt x hD
    have hA := hF.mul hinv
    change fderiv ℝ (fun y ↦ f (Real.log (E y)) / E y) x w = _
    simp only [div_eq_mul_inv]
    change (fderiv ℝ ((f ∘ Real.log ∘ E) * ((fun y : ℝ ↦ y⁻¹) ∘ E)) x) w =
      _ * (fderiv ℝ (Real.log ∘ E) x) w
    rw [hA.fderiv, hlog.fderiv]
    simp [smul_eq_mul]
    ring

private theorem smooth_energy {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (R : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ R^2 * u x^2 + ‖fderiv ℝ u x‖^2) := by
  let G := fun z : ℂ ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ u z)
  have hG : ContDiff ℝ ∞ G := (InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff.comp
    (hu.fderiv_right (by simp))
  have hn : (fun z ↦ ‖fderiv ℝ u z‖^2) = fun z ↦ inner ℝ (G z) (G z) := by
    funext z
    simp [G]
  exact (contDiff_const.mul (hu.pow 2)).add (hn ▸ hG.inner ℝ hG)

private theorem smooth_direction {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (v : ℂ) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ u x v) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

private theorem smooth_numerator {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (v w : ℂ) :
    ContDiff ℝ ∞ (planarAuxiliaryNumerator u v w) :=
  ((smooth_direction hu v).mul (smooth_direction hu w)).sub
    (hu.mul (smooth_direction (smooth_direction hu v) w))

/-- Each component of both sides of the cutoff identity pairs integrably
with compactly supported tests, including across vanishing energy. -/
theorem integrable_planarCutoffAuxiliary {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (R : ℝ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (i j : Fin 2) :
    let V := fun x ↦ Real.log (R^2 * u x^2 + ‖fderiv ℝ u x‖^2)
    let e := planarCoordinateAxis j
    let P := planarRegularizedAuxiliaryEntry u R 0 (planarCoordinateAxis i) e
    Integrable (fun x ↦ f (V x) * P x * fderiv ℝ ψ x e) ∧
    Integrable (fun x ↦ (f (V x) - deriv f (V x)) * P x * fderiv ℝ V x e * ψ x) := by
  intro V e P
  let E := fun x ↦ R^2 * u x^2 + ‖fderiv ℝ u x‖^2
  let a := fun x ↦ f (V x) / E x
  let N := planarAuxiliaryNumerator u (planarCoordinateAxis i) e
  obtain ⟨ha, hd⟩ := contDiff_cutoff_log_div (smooth_energy hu R)
    (fun x ↦ by positivity) hf hfC
  change ContDiff ℝ ∞ a at ha
  change ∀ x (w : ℂ), fderiv ℝ a x w =
      ((deriv f (V x) - f (V x)) / E x) * fderiv ℝ V x w at hd
  have hn : Continuous N := (smooth_numerator hu _ _).continuous
  have hp (x : ℂ) : P x = (E x)⁻¹ * N x := by simp [P, E, N, planarRegularizedAuxiliaryEntry]
  constructor
  · have hcont := (ha.continuous.mul hn).mul (smooth_direction hψ e).continuous
    have hi := hcont.integrable_of_hasCompactSupport (μ := volume) ((hc.fderiv_apply ℝ e).mul_left)
    convert hi using 1
    ext x
    simp [hp, a, div_eq_mul_inv, mul_assoc]
  · have hcont := ((smooth_direction ha e).continuous.neg.mul hn).mul hψ.continuous
    have hi := hcont.integrable_of_hasCompactSupport (μ := volume) hc.mul_left
    convert hi using 1
    ext x
    change _ = -(fderiv ℝ a x e) * N x * ψ x
    rw [hp, hd]
    ring

/-- The compactly weighted test identity holds for any flat Helmholtz
solution, including functions with nonisolated critical points. -/
theorem planarCutoffAuxiliary_test {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) {R : ℝ}
    (he : ∀ x, -Δ u x = R^2 * u x)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (i : Fin 2) :
    let V := fun x ↦ Real.log (R^2 * u x^2 + ‖fderiv ℝ u x‖^2)
    let P := fun j ↦ planarRegularizedAuxiliaryEntry u R 0 (planarCoordinateAxis i)
      (planarCoordinateAxis j)
    (∫ x, ∑ j : Fin 2, f (V x) * P j x * fderiv ℝ ψ x (planarCoordinateAxis j)) =
      ∫ x, ψ x * (f (V x) - deriv f (V x)) *
        ∑ j : Fin 2, P j x * fderiv ℝ V x (planarCoordinateAxis j) := by
  intro V P
  let E := fun x ↦ R^2 * u x^2 + ‖fderiv ℝ u x‖^2
  have hE : ContDiff ℝ ∞ E := smooth_energy hu R
  let a := fun x ↦ f (V x) / E x
  obtain ⟨ha,hd⟩ := contDiff_cutoff_log_div hE (fun x ↦ by dsimp [E]; positivity) hf hfC
  change ContDiff ℝ ∞ a at ha
  change ∀ x (w : ℂ), fderiv ℝ a x w =
      ((deriv f (V x) - f (V x)) / E x) * fderiv ℝ V x w at hd
  let N := planarAuxiliaryNumerator u (planarCoordinateAxis i)
  have heq := planarAuxiliaryNumerator_weighted_test hu he ha hψ hc (planarCoordinateAxis i)
  have hP (j x) : P j x = (E x)⁻¹ * N (planarCoordinateAxis j) x := by
    simp [P, E, N, planarRegularizedAuxiliaryEntry]
  calc
    _ = ∫ x, a x * N 1 x * fderiv ℝ ψ x 1 +
        a x * N Complex.I x * fderiv ℝ ψ x Complex.I := by
      apply integral_congr_ae
      filter_upwards with x
      simp [Fin.sum_univ_two, hP, planarCoordinateAxis, a, div_eq_mul_inv, mul_assoc]
    _ = _ := heq
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      simp only [Fin.sum_univ_two, hP, hd]
      change -(ψ x * (((deriv f (V x) - f (V x)) / E x * fderiv ℝ V x 1) * N 1 x +
        ((deriv f (V x) - f (V x)) / E x * fderiv ℝ V x Complex.I) * N Complex.I x)) = _
      simp [planarCoordinateAxis, div_eq_mul_inv]
      ring

end CriticalPoint
