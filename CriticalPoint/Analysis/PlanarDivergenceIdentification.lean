module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import CriticalPoint.Analysis.SmoothL2WeakJet
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic

/-! Identification of the divergence of the limiting complementary tensor in §4.3. -/

public section
open MeasureTheory Set
open scoped ENNReal ContDiff Topology
namespace CriticalPoint

/-- The weak first balance identifies the row divergences of the scaled complement. -/
theorem planar_complement_divergence_identification
    {Ω : TopologicalSpace.Opens ℂ} [IsFiniteMeasure (volume.restrict (Ω : Set ℂ))]
    (e : Fin 2 → ℂ) {c : ℝ} {Q W : Fin 2 → Fin 2 → ℂ → ℝ}
    {D : Fin 2 → ℂ → ℝ} {G : ℂ → ℂ}
    (hG : MemLp G (3/2) (volume.restrict (Ω : Set ℂ)))
    (hQ : ∀ i j, MemLp (Q i j) ⊤ (volume.restrict (Ω : Set ℂ)))
    (hD : ∀ i, MemLp (D i) (3/2) (volume.restrict (Ω : Set ℂ)))
    (hW : ∀ i j, ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      W i j z = c * ((if i = j then 1 else 0) - Q i j z))
    (hdivW : ∀ i (ψ : TestFunction Ω ℝ ⊤),
      (∑ j, ∫ z in (Ω : Set ℂ), W i j z * fderiv ℝ (ψ : ℂ → ℝ) z (e j)) =
        -(∫ z in (Ω : Set ℂ), D i z * ψ z))
    (hdivQ : ∀ i (ψ : TestFunction Ω ℝ ⊤),
      (∑ j, ∫ z in (Ω : Set ℂ), Q i j z * fderiv ℝ (ψ : ℂ → ℝ) z (e j)) =
        ∫ z in (Ω : Set ℂ), ψ z * ∑ j, Q i j z * inner ℝ (G z) (e j)) :
    ∀ i, ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      D i z = c * ∑ j, Q i j z * inner ℝ (G z) (e j) := by
  let μ := volume.restrict (Ω : Set ℂ)
  have hp : (1 : ℝ≥0∞) ≤ 3/2 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num
  intro i
  let F (z : ℂ) := ∑ j, Q i j z * inner ℝ (G z) (e j)
  have hA (j : Fin 2) : IntegrableOn (fun z ↦ Q i j z * inner ℝ (G z) (e j)) (Ω : Set ℂ) :=
    ((hG.integrable hp).inner_const (𝕜 := ℝ) (e j)).mul_of_top_right (hQ i j)
  have hF : IntegrableOn F (Ω : Set ℂ) := integrable_finsetSum _ (fun j _ ↦ hA j)
  let f (z : ℂ) := D i z - c * F z
  have hf : IntegrableOn f (Ω : Set ℂ) := ((hD i).integrable hp).sub (hF.const_mul _)
  have hz : ∀ᵐ z ∂μ, f z = 0 := by
    apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrableOn
    intro η hη hc hs
    let ψ : TestFunction Ω ℝ ⊤ := ⟨η, hη, hc, hs⟩
    change (∫ z, η z * f z) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set ℂ))
      (fun z hz ↦ show η z * f z = 0 from by rw [show η z = 0 from ψ.zero_on_compl hz, zero_mul])]
    let L (j : Fin 2) (z : ℂ) := fderiv ℝ (ψ : ℂ → ℝ) z (e j)
    have hL (j : Fin 2) : IntegrableOn (L j) (Ω : Set ℂ) := by
      exact (((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (ψ.hasCompactSupport.fderiv_apply ℝ (e j))).integrableOn
    have hzL (j : Fin 2) : (∫ z, L j z ∂μ) = 0 := by
      simpa [L,μ] using integral_mul_fderiv_test_on_open
          (f := fun _ ↦ (1 : ℝ)) contDiffOn_const ψ (e j)
    have hw (j : Fin 2) : (∫ z, W i j z * L j z ∂μ) =
        -(c * ∫ z, Q i j z * L j z ∂μ) := by
      let a : ℝ := if i = j then 1 else 0
      have hh := integral_congr_ae (μ := μ) ((hW i j).mono (fun z hz ↦
        show W i j z * L j z = c * (a * L j z - Q i j z * L j z) by rw [hz]; dsimp [a]; ring))
      have hQL : Integrable (fun z ↦ Q i j z * L j z) μ := (hL j).mul_of_top_right (hQ i j)
      have haL : Integrable (fun z ↦ a * L j z) μ := (hL j).const_mul a
      rw [hh, integral_const_mul, integral_sub haL hQL,
        integral_const_mul, hzL]
      ring
    have H := hdivW i ψ
    change (∑ j, ∫ z, W i j z * L j z ∂μ) = -(∫ z, D i z * ψ z ∂μ) at H
    simp_rw [hw] at H
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_inj] at H
    have K := hdivQ i ψ
    change (∑ j, ∫ z, Q i j z * L j z ∂μ) = ∫ z, ψ z * F z ∂μ at K
    rw [K] at H
    change (∫ z, ψ z * (D i z - c * F z) ∂μ) = 0
    simp_rw [mul_comm (ψ _), sub_mul, mul_assoc c]
    have hDψ : Integrable (fun z ↦ D i z * ψ z) μ := ((hD i).integrable hp).mul_of_top_left ψ.memLp_top
    have hFψ : Integrable (fun z ↦ F z * ψ z) μ := hF.mul_of_top_left ψ.memLp_top
    rw [integral_sub hDψ (hFψ.const_mul c), integral_const_mul, ← H]
    simp only [mul_comm (ψ _),sub_self]
  filter_upwards [hz] with z h
  exact sub_eq_zero.mp h

end CriticalPoint
