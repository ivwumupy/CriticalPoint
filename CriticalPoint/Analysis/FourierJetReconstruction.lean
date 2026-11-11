module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Fourier reconstruction at angle zero for vector-valued spatial derivatives in Lemma A.10. -/

public noncomputable section
open MeasureTheory Filter Set
open scoped Real Topology
namespace CriticalPoint

theorem hasSum_fourierCoeffOn_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E} (hf : Continuous f)
    (hp : f 0 = f (2 * π)) (hs : Summable (fourierCoeffOn Real.two_pi_pos f)) :
    HasSum (fourierCoeffOn Real.two_pi_pos f) (f 0) := by
  let : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let c := fourierCoeffOn Real.two_pi_pos f
  let u := ∑' m, c m
  suffices hu : u = f 0 by exact hu ▸ hs.hasSum
  obtain ⟨L, _, hnorm⟩ := exists_dual_vector'' ℂ (u - f 0)
  have hm (n : ℤ) :
      fourierCoeffOn Real.two_pi_pos (L ∘ f) n = L (c n) := by
    simp only [c, fourierCoeffOn_eq_integral, sub_zero]
    let w := fun t : ℝ ↦ fourier (-n) (t : AddCircle (2*π))
    have hi : IntervalIntegrable (fun t ↦ w t • f t) volume 0 (2*π) :=
      (((fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).smul hf).intervalIntegrable _ _
    rw [L.map_smul_of_tower]
    congr 1
    simpa only [w, fourier_coe_apply, sub_zero, Function.comp_apply] using
      (show (∫ t in (0:ℝ)..2*π, w t • L (f t)) =
        ∫ t in (0:ℝ)..2*π, L (w t • f t) by simp).trans (L.intervalIntegral_comp_comm hi)
  let g := AddCircle.liftIco (2 * π) 0 (L ∘ f)
  let G : C(AddCircle (2*π), ℂ) := ⟨g, AddCircle.liftIco_zero_continuous (congrArg L hp)
    (L.continuous.comp hf).continuousOn⟩
  have hG (n : ℤ) : fourierCoeff G n = L (c n) := by
    simpa only [G,g,ContinuousMap.coe_mk, fourierCoeff_liftIco_eq,zero_add] using hm n
  have hsL : HasSum (fun n ↦ L (c n)) (L u) := L.hasSum hs.hasSum
  have hsG : Summable (fourierCoeff G) := hsL.summable.congr (fun n ↦ (hG n).symm)
  have hg₀ : G 0 = L (f 0) := AddCircle.liftIco_zero_coe_apply
    (x := 0) (p := 2*π) (f := L ∘ f) ⟨le_rfl, Real.two_pi_pos⟩
  have hrec := has_pointwise_sum_fourier_series_of_summable hsG (0 : AddCircle (2*π))
  simp only [hG, fourier_eval_zero, smul_eq_mul, mul_one, hg₀] at hrec
  have hLu : L u = L (f 0) := hsL.unique hrec
  rw [map_sub, hLu, sub_self] at hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hnorm.symm))

end CriticalPoint
