module

public import CriticalPoint.Analysis.PlanarAuxiliaryDifference
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-! The auxiliary-to-projection errors in (4.5) on fixed dilation disks. -/

public noncomputable section
open Filter MeasureTheory Set Laplacian
open scoped Topology ContDiff
namespace CriticalPoint

private theorem tested_difference_bounds {R d d' s b B f C v Y : ℝ}
    (hR : 0 < R) (hY : 0 ≤ Y) (hd : (R*d)^2 ≤ Y) (hd' : d'^2 ≤ Y)
    (hy : Y = (1 + v^2)*s) (hf : |f| * (1 + v^2) ≤ C) (hb : |b| ≤ B) :
    |f*d*b| ≤ (C*B/R)*(1+s) ∧ |f*d*d'*b| ≤ (C*B/R)*(1+s) := by
  have hs : 0 ≤ s := (nonneg_of_mul_nonneg_right (hy ▸ hY) (by positivity : 0 < 1+v^2))
  have hB := (abs_nonneg b).trans hb
  have h1 : |R*d| ≤ 1 + Y := by nlinarith [sq_abs (R*d), sq_nonneg (|R*d| - 1)]
  have h2 : |R*d| * |d'| ≤ Y := by
    nlinarith [sq_abs (R*d), sq_abs d', sq_nonneg (|R*d| - |d'|)]
  have hdom : 1 + Y ≤ (1+v^2)*(1+s) := by rw [hy]; nlinarith [sq_nonneg v]
  have h (x : ℝ) (hx : |R*x| ≤ 1+Y) : |f*x*b| ≤ C*B/R*(1+s) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    calc
      _ = |f| * |R*x| * |b| := by simp only [abs_mul, abs_of_pos hR]; ring
      _ ≤ |f| * ((1+v^2)*(1+s)) * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hx.trans hdom) (abs_nonneg _)) hb (abs_nonneg _) (by positivity)
      _ ≤ (C*B)*(1+s) := by
        calc
          _ = (|f| *(1+v^2))*(B*(1+s)) := by ring
          _ ≤ C*(B*(1+s)) := mul_le_mul_of_nonneg_right hf (by positivity)
          _ = _ := by ring
  refine ⟨h d h1, ?_⟩
  have := h (d*d') (by rw [← mul_assoc, abs_mul]; linarith)
  simpa only [mul_assoc] using this

private theorem integral_vanishes_of_dilation_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {H F : ℕ → α → ℝ} {K c : ℝ}
    (hc : 0 ≤ c) (hH : ∀ n, Integrable (H n) μ ∧ ∫ x, H n x ∂μ ≤ K)
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hTop : Tendsto R atTop atTop)
    (hF : ∀ n, Measurable (F n)) (h : ∀ n, ∀ᵐ x ∂μ, |F n x| ≤ c / R n * (1+H n x)) :
    (∀ n, Integrable (F n) μ) ∧ Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 0) := by
  have hi n : Integrable (fun x ↦ c / R n * (1+H n x)) μ :=
    ((integrable_const 1).add (hH n).1).const_mul _
  refine ⟨fun n ↦ (hi n).mono' (hF n).aestronglyMeasurable (h n), ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (g := fun n ↦ c / R n * (μ.real univ + K)) (fun _ ↦ norm_nonneg _)
  · intro n
    apply (norm_integral_le_of_norm_le (hi n) (h n)).trans
    rw [integral_const_mul, integral_add (integrable_const 1) (hH n).1, integral_const, smul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (hH n).2 _) (div_nonneg hc (hR n).le)
  · simpa only [div_eq_mul_inv, mul_zero, zero_mul, Function.comp_apply] using
      ((((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hTop).const_mul c).mul_const (μ.real univ + K))

/-- For a compact scalar weight, both the weighted auxiliary tensor error and
its contraction with a logarithmic derivative vanish against bounded disk tests. -/
theorem planarAuxiliary_pairing_errors
    (μ : Measure ℂ) [IsFiniteMeasure μ] (u : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hR : ∀ n, 0 < R n) (hTop : Tendsto R atTop atTop)
    (he : ∀ n z, -Δ (u n) z = (R n)^2 * u n z)
    (hreg : ∀ n, ∀ᵐ z ∂μ, fderiv ℝ (u n) z ≠ 0)
    (hbudget : ∃ K : ℝ, ∀ n,
      let E := fun z ↦ (R n)^2 * u n z^2 + ‖fderiv ℝ (u n) z‖^2
      let V := fun z ↦ Real.log (E z)
      let H := fun z ↦ E z / ‖fderiv ℝ (u n) z‖^2 * ‖fderiv ℝ V z‖^2 / (1 + V z^2)
      Integrable H μ ∧ (∫ z, H z ∂μ) ≤ K)
    (f : ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (p : ℂ → ℝ) (hp : Measurable p) {B : ℝ} (hb : ∀ x, |p x| ≤ B) (i j : Fin 2) :
    let V := fun n z ↦ Real.log ((R n)^2 * u n z^2 + ‖fderiv ℝ (u n) z‖^2)
    let D := fun n z ↦ planarRegularizedAuxiliaryEntry (u n) (R n) 0
      (planarCoordinateAxis i) (planarCoordinateAxis j) z - planarGradientProjectionEntry (u n) i j z
    let F := fun n z ↦ f (V n z) * D n z * p z
    let G := fun n z ↦ f (V n z) * D n z * fderiv ℝ (V n) z (planarCoordinateAxis j) * p z
    ((∀ n, Integrable (F n) μ) ∧ Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 0)) ∧
    ((∀ n, Integrable (G n) μ) ∧ Tendsto (fun n ↦ ∫ x, G n x ∂μ) atTop (𝓝 0)) := by
  intro V D F G
  let E := fun n z ↦ (R n)^2 * u n z^2 + ‖fderiv ℝ (u n) z‖^2
  let Y := fun n z ↦ E n z / ‖fderiv ℝ (u n) z‖^2 * ‖fderiv ℝ (V n) z‖^2
  let H := fun n z ↦ Y n z / (1 + V n z^2)
  obtain ⟨K,hK⟩ := hbudget
  change ∀ n, Integrable (H n) μ ∧ (∫ z, H n z ∂μ) ≤ K at hK
  have hfc' : HasCompactSupport (fun v ↦ f v * (1 + v^2)) :=
    hfc.mul_right (f' := fun v ↦ 1 + v^2)
  obtain ⟨C,hC⟩ := hfc'.exists_bound_of_continuous (hf.mul (continuous_const.add (continuous_id.pow 2)))
  have ht (v : ℝ) : |f v| * (1+v^2) ≤ C := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ 1+v^2 by positivity)] using hC v
  have hCB : 0 ≤ C*B := mul_nonneg ((mul_nonneg (abs_nonneg _) (by positivity)).trans (ht 0))
    ((abs_nonneg _).trans (hb 0))
  have hmE n : Measurable (E n) := (measurable_const.mul ((hu n).continuous.measurable.pow_const 2)).add
    ((measurable_fderiv ℝ (u n)).norm.pow_const 2)
  have hmV n : Measurable (V n) := (hmE n).log
  have hmD n : Measurable (D n) := by
    let v := planarCoordinateAxis i
    let w := planarCoordinateAxis j
    let d := fderiv ℝ (u n)
    have hm (a : ℂ) : Measurable (fun z ↦ d z a) := measurable_fderiv_apply_const .. 
    have hdn := (measurable_fderiv ℝ (u n)).norm
    exact (((measurable_const.add (hmE n)).inv).mul (((hm v).mul (hm w)).sub
      ((hu n).continuous.measurable.mul (measurable_fderiv_apply_const ℝ (fun z ↦ d z v) w)))).sub
      (((hm v).div hdn).mul ((hm w).div hdn))
  have hTest n : ∀ᵐ z ∂μ, |F n z| ≤ (C*B/R n)*(1+H n z) ∧ |G n z| ≤ (C*B/R n)*(1+H n z) := by
    filter_upwards [hreg n] with z hz
    let d := fderiv ℝ (u n) z
    let L := fderiv ℝ (V n) z
    have hg : 0 < ‖d‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hEL : ‖d‖^2 ≤ E n z := le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hEU : (R n)^2 * (u n z)^2 ≤ E n z := le_add_of_nonneg_right (sq_nonneg _)
    have hYL : ‖L‖^2 ≤ Y n z := le_mul_of_one_le_left (sq_nonneg _) ((one_le_div hg).mpr hEL)
    let T (k l : Fin 2) := planarRegularizedAuxiliaryEntry (u n) (R n) 0
      (planarCoordinateAxis k) (planarCoordinateAxis l) z - planarGradientProjectionEntry (u n) k l z
    have hDsq : D n z^2 ≤ u n z^2/(2*‖d‖^2) * ‖L‖^2 := by
      calc
        _ ≤ ∑ l, T i l^2 := Finset.single_le_sum (fun l _ ↦ sq_nonneg (T i l)) (Finset.mem_univ j)
        _ ≤ ∑ k, ∑ l, T k l^2 := Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg
          (fun l _ ↦ sq_nonneg (T k l))) (Finset.mem_univ i)
        _ = _ := (planarAuxiliary_difference (hu n) (he n) z hz).1
    have hscaled : (R n * D n z)^2 ≤ Y n z := by
      rw [mul_pow]
      apply (mul_le_mul_of_nonneg_left hDsq (sq_nonneg _)).trans
      calc
        _ = ((R n)^2*u n z^2/(2*‖d‖^2))*‖L‖^2 := by ring
        _ ≤ (E n z / ‖d‖^2) * ‖L‖^2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          rw [div_le_div_iff₀ (by positivity) hg]
          nlinarith [mul_le_mul_of_nonneg_right hEU hg.le, mul_nonneg (hEL.trans' hg.le) hg.le]
    have hcoord : |L (planarCoordinateAxis j)| ≤ ‖L‖ := by
      have ha : ‖planarCoordinateAxis j‖ = 1 := by unfold planarCoordinateAxis; split <;> simp
      simpa only [ha, mul_one, Real.norm_eq_abs] using L.le_opNorm (planarCoordinateAxis j)
    have hcoord' : (L (planarCoordinateAxis j))^2 ≤ ‖L‖^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hcoord
    exact tested_difference_bounds (hR n) ((sq_nonneg _).trans hYL) hscaled
      (hcoord'.trans hYL)
      (by dsimp only [H]; field_simp) (ht (V n z)) (hb z)
  refine ⟨integral_vanishes_of_dilation_bound μ hCB hK hR hTop (fun n ↦ ?_) (fun n ↦ (hTest n).mono
    fun _ h ↦ h.1), integral_vanishes_of_dilation_bound μ hCB hK hR hTop (fun n ↦ ?_) (fun n ↦ (hTest n).mono
    fun _ h ↦ h.2)⟩
  · exact (((hf.measurable.comp (hmV n)).mul (hmD n)).mul hp)
  · exact ((((hf.measurable.comp (hmV n)).mul (hmD n)).mul (measurable_fderiv_apply_const ..)).mul hp)

end CriticalPoint
