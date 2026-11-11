module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

/-! The Euclidean div–curl energy identity for two compactly supported real components. -/

public noncomputable section
open MeasureTheory Complex
open scoped ContDiff
namespace CriticalPoint

private abbrev dir (v : ℂ) (u : ℂ → ℝ) (z : ℂ) := fderiv ℝ u z v

private theorem smooth_dir {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (v : ℂ) :
    ContDiff ℝ ∞ (dir v u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

private theorem mixed_pairing {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) (v w : ℂ) :
    (∫ z, dir v f z * dir w g z) = ∫ z, dir w f z * dir v g z := by
  have h (a b : ℂ) : (∫ z, f z * dir a (dir b g) z) = -(∫ z, dir a f z * dir b g z) := by
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · exact (((smooth_dir hf a).continuous.mul (smooth_dir hg b).continuous).integrable_of_hasCompactSupport
        (hc.fderiv_apply ℝ a).mul_right)
    · exact ((hf.continuous.mul (smooth_dir (smooth_dir hg b) a).continuous).integrable_of_hasCompactSupport
        hc.mul_right)
    · exact ((hf.continuous.mul (smooth_dir hg b).continuous).integrable_of_hasCompactSupport
        hc.mul_right)
    · exact fun z _ ↦ hf.differentiable (by simp) z
    · exact fun z _ ↦ (smooth_dir hg b).differentiable (by simp) z
  have hd (x : ℂ) : dir v (dir w g) x = dir w (dir v g) x := by
    have H := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    unfold dir
    rw [fderiv_clm_apply H (differentiableAt_const _), fderiv_clm_apply H (differentiableAt_const _)]
    simpa using (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
  apply neg_injective
  rw [← h v w, ← h w v]
  simp_rw [hd]

private theorem norm_sq_eq (l : ℂ →L[ℝ] ℝ) :
    ‖l‖ ^ 2 = l 1 ^ 2 + l I ^ 2 := by
  let g := (InnerProductSpace.toDual ℝ ℂ).symm l
  have he (v : ℂ) : inner ℝ g v = l v := InnerProductSpace.toDual_symm_apply
  rw [← he, ← he, ← (InnerProductSpace.toDual ℝ ℂ).symm.norm_map l]
  change ‖g‖^2 = inner ℝ g 1 ^ 2 + inner ℝ g I ^ 2
  simpa [Complex.normSq_apply, pow_two] using (Complex.normSq_eq_norm_sq g).symm

/-- The two row divergences control every directional derivative of both real components. -/
theorem integral_directional_sq_le_wirtinger_energy {f g : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (v : ℂ) :
    let E := (∫ z, (fderiv ℝ f z 1 + fderiv ℝ g z I)^2) +
      ∫ z, (fderiv ℝ g z 1 - fderiv ℝ f z I)^2
    (∫ z, (fderiv ℝ f z v)^2) ≤ ‖v‖^2 * E ∧
      (∫ z, (fderiv ℝ g z v)^2) ≤ ‖v‖^2 * E := by
  intro E
  let A := dir 1 f
  let B := dir I f
  let C := dir 1 g
  let D := dir I g
  have hi {u t : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (ht : ContDiff ℝ ∞ t)
      (hc : HasCompactSupport u) (a b : ℂ) : Integrable (fun z ↦ dir a u z * dir b t z) :=
    ((smooth_dir hu a).continuous.mul (smooth_dir ht b).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ a).mul_right
  have hsq {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (a : ℂ) :
      Integrable (fun z ↦ (dir a u z)^2) := by simpa only [sq] using hi hu hu hc a a
  have hA : Integrable (fun z ↦ A z^2) := hsq hf hfc 1
  have hB : Integrable (fun z ↦ B z^2) := hsq hf hfc I
  have hC : Integrable (fun z ↦ C z^2) := hsq hg hgc 1
  have hD : Integrable (fun z ↦ D z^2) := hsq hg hgc I
  let S := fun z ↦ A z^2 + B z^2 + C z^2 + D z^2
  have hS : Integrable S := ((hA.add hB).add hC).add hD
  have hAD : Integrable (fun z ↦ A z * D z) := hi hf hg hfc 1 I
  have hBC : Integrable (fun z ↦ B z * C z) := hi hf hg hfc I 1
  have hsum : E = ∫ z, S z := by
    have h₁ : (fun z ↦ (A z + D z)^2) = fun z ↦ (A z^2 + D z^2) + 2 * (A z * D z) :=
      funext (fun z ↦ by ring)
    have h₂ : (fun z ↦ (C z - B z)^2) = fun z ↦ (C z^2 + B z^2) - 2 * (B z * C z) :=
      funext (fun z ↦ by ring)
    change (∫ z, (A z + D z)^2) + (∫ z, (C z - B z)^2) = ∫ z, S z
    have h₁' : Integrable (fun z ↦ A z^2 + D z^2) := hA.add hD
    have h₂' : Integrable (fun z ↦ C z^2 + B z^2) := hC.add hB
    rw [h₁, h₂, integral_add h₁' (hAD.const_mul 2),
      integral_sub h₂' (hBC.const_mul 2)]
    have hAB : Integrable (fun z ↦ A z^2 + B z^2) := hA.add hB
    have hABC : Integrable (fun z ↦ A z^2 + B z^2 + C z^2) := hAB.add hC
    simp only [S, integral_const_mul, integral_add hA hB, integral_add hAB hC,
      integral_add hABC hD, integral_add hA hD, integral_add hC hB]
    have hm : (∫ z, A z * D z) = ∫ z, B z * C z := mixed_pairing hf hg hfc 1 I
    linarith
  have bound {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
      (hm : ∀ z, dir 1 u z ^ 2 + dir I u z ^ 2 ≤ S z) :
      (∫ z, (dir v u z)^2) ≤ ‖v‖^2 * E := by
    rw [hsum, ← integral_const_mul]
    apply integral_mono (hsq hu hc v) (hS.const_mul _)
    intro z
    calc
      _ = ‖fderiv ℝ u z v‖ ^ 2 := (sq_abs _).symm
      _ ≤ (‖fderiv ℝ u z‖ * ‖v‖)^2 := by gcongr; exact (fderiv ℝ u z).le_opNorm _
      _ = ‖v‖^2 * (dir 1 u z ^ 2 + dir I u z ^ 2) := by rw [mul_pow, norm_sq_eq, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm z) (sq_nonneg _)
  constructor
  · apply bound hf hfc
    intro z
    dsimp only [S, A, B, C, D]
    linarith [sq_nonneg (dir 1 g z), sq_nonneg (dir I g z)]
  · apply bound hg hgc
    intro z
    dsimp only [S, A, B, C, D]
    linarith [sq_nonneg (dir 1 f z), sq_nonneg (dir I f z)]

end CriticalPoint
