module

public import CriticalPoint.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-! Smooth truncation of the energy primitive in Gu–Yau, Proposition 7.3. -/

public section
open Filter MeasureTheory Set Real
open scoped Topology ContDiff

namespace CriticalPoint

private theorem exists_sublevel_primitive {b d : ℝ} (hb : 0 < b) (hbd : b < d) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ F 0 = 0 ∧
      (∀ t ≥ 0, 0 ≤ F t ∧ F t ≤ d ^ 2 / 2 ∧ 0 ≤ deriv F t) ∧
      ∀ t ∈ Icc 0 b, deriv F t = t := by
  let χ : ContDiffBump (0 : ℝ) := ⟨b, d, hb, hbd⟩
  let f := fun t : ℝ ↦ t * χ t
  let F := fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, f r
  have hf : ContDiff ℝ ∞ f := contDiff_id.mul χ.contDiff
  have hd (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 t)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have hF' : deriv F = f := funext (fun t ↦ (hd t).deriv)
  have hF : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr
    ⟨fun t ↦ (hd t).differentiableAt, hF' ▸ hf⟩
  have hfi (a c : ℝ) := hf.continuous.intervalIntegrable (μ := volume) a c
  have hupper (t : ℝ) (ht : 0 ≤ t) (htd : t ≤ d) : F t ≤ d ^ 2 / 2 := by
    have h := intervalIntegral.integral_mono_on ht (hfi 0 t)
      (continuous_id.intervalIntegrable 0 t) (fun r hr ↦ show f r ≤ r from
        (mul_le_mul_of_nonneg_left χ.le_one hr.1).trans_eq (mul_one r))
    simp only [id_eq, integral_id] at h
    dsimp [F]
    nlinarith [sq_le_sq' (by linarith : -d ≤ t) htd]
  refine ⟨F, hF, by simp [F], ?_, ?_⟩
  · intro t ht
    refine ⟨intervalIntegral.integral_nonneg ht (fun r hr ↦ mul_nonneg hr.1 χ.nonneg), ?_,
      hF' ▸ mul_nonneg ht χ.nonneg⟩
    by_cases htd : t ≤ d
    · exact hupper t ht htd
    have he : (∫ r in d..t, f r) = 0 := by
      rw [← intervalIntegral.integral_zero (a := d) (b := t) (μ := volume) (E := ℝ)]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le (le_of_not_ge htd)] at hr
      have hz := χ.zero_of_le_dist (x := r) (show χ.rOut ≤ dist r 0 by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb.le.trans (hbd.le.trans hr.1))]
        exact hr.1)
      simp [f, hz]
    have heq := intervalIntegral.integral_add_adjacent_intervals (hfi 0 d) (hfi d t)
    rw [he, add_zero] at heq
    change F d = F t at heq
    exact heq ▸ hupper d (hb.le.trans hbd.le) le_rfl
  · intro t ht
    have hc : χ t = 1 := χ.one_of_mem_closedBall
      (show dist t 0 ≤ χ.rIn by simpa [Real.dist_eq, abs_of_nonneg ht.1, χ] using ht.2)
    simp [hF', f, hc]

/-- Energy-variable version of (7.1). The hypothesis is the bounded primitive
estimate in (6.4), and the sublevel is allowed to contain energy zeros. -/
theorem integral_sublevel_le_of_weighted_energy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (E A G : X → ℝ) (hE : Measurable E) (hG : Measurable G)
    (hA : ∀ x, 0 ≤ A x) (hAE : ∀ x, A x ≤ E x)
    (hG₀ : ∀ x, 0 ≤ G x) (hzero : ∀ x, A x = 0 → G x = 0) {K : ℝ}
    (hw : ∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F → F 0 = 0 →
      ∀ c : ℝ, 0 ≤ c → (∀ t ≥ 0, 0 ≤ F t ∧ F t ≤ c ∧ 0 ≤ deriv F t) →
        Integrable (fun x ↦ deriv F (E x) * (G x / A x)) μ ∧
          (∫ x, deriv F (E x) * (G x / A x) ∂μ) ≤ K * c)
    {b : ℝ} (hb : 0 < b) :
    IntegrableOn G {x | E x ≤ b} μ ∧ (∫ x in {x | E x ≤ b}, G x ∂μ) ≤ K * (b ^ 2 / 2) := by
  let S := {x | E x ≤ b}
  have hS : MeasurableSet S := measurableSet_le hE measurable_const
  have hbound (d : ℝ) (hd : b < d) : IntegrableOn G S μ ∧
      (∫ x in S, G x ∂μ) ≤ K * (d ^ 2 / 2) := by
    obtain ⟨F, hF, hF₀, hc, hder⟩ := exists_sublevel_primitive hb hd
    obtain ⟨hi, hI⟩ := hw F hF hF₀ _ (by positivity) hc
    have hnon (x : X) : 0 ≤ deriv F (E x) * (G x / A x) :=
      mul_nonneg (hc _ ((hA x).trans (hAE x))).2.2 (div_nonneg (hG₀ x) (hA x))
    have hle : ∀ᵐ x ∂μ.restrict S, G x ≤ deriv F (E x) * (G x / A x) := by
      filter_upwards [ae_restrict_mem hS] with x hx
      rw [hder _ ⟨(hA x).trans (hAE x), hx⟩]
      by_cases h : A x = 0
      · simp [hzero x h]
      · calc G x = A x * (G x / A x) := by field_simp
             _ ≤ _ := mul_le_mul_of_nonneg_right (hAE x) (div_nonneg (hG₀ x) (hA x))
    have hGi : IntegrableOn G S μ := hi.integrableOn.mono' hG.aestronglyMeasurable
      (hle.mono fun x hx ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hG₀ x)] using hx)
    exact ⟨hGi, (integral_mono_ae hGi hi.integrableOn hle).trans
      ((setIntegral_le_integral hi (Eventually.of_forall hnon)).trans hI)⟩
  refine ⟨(hbound (b+1) (by linarith)).1, ?_⟩
  have hlim : Tendsto (fun d : ℝ ↦ K * (d ^ 2 / 2)) (𝓝[>] b) (𝓝 (K * (b ^ 2 / 2))) :=
    (show Continuous (fun d : ℝ ↦ K * (d ^ 2 / 2)) by fun_prop).continuousAt.continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (s := Ioi b)] with d hd
  exact (hbound d hd).2

/-- The energy sublevel inequality (7.1) for the planar limit.
All the derivatives use the Euclidean metric. -/
theorem planar_energy_sublevel_gradient_bound (u : Plane → ℝ) (hu : ContDiff ℝ ∞ u)
    {K b : ℝ} (hb : 0 < b) :
    let E := fun x ↦ u x ^ 2 + ‖fderiv ℝ u x‖ ^ 2
    (∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F → F 0 = 0 →
      ∀ c : ℝ, 0 ≤ c → (∀ t ≥ 0, 0 ≤ F t ∧ F t ≤ c ∧ 0 ≤ deriv F t) →
        let h := fun x ↦ deriv F (E x) * (‖fderiv ℝ E x‖ ^ 2 / ‖fderiv ℝ u x‖ ^ 2)
        Integrable h volume ∧ (∫ x, h x) ≤ K * c) →
      IntegrableOn (fun x ↦ ‖fderiv ℝ E x‖ ^ 2) {x | E x ≤ b} ∧
      (∫ x in {x | E x ≤ b}, ‖fderiv ℝ E x‖ ^ 2) ≤ K * (b ^ 2 / 2) := by
  intro E hw
  let L := (InnerProductSpace.toDual ℝ Plane).symm
  let g := fun x ↦ L (fderiv ℝ u x)
  have hg : ContDiff ℝ ∞ g := L.toContinuousLinearEquiv.contDiff.comp (hu.fderiv_right (by simp))
  have he : E = fun x ↦ u x ^ 2 + ‖g x‖ ^ 2 := by
    funext x
    simp only [E, g, LinearIsometryEquiv.norm_map]
  have hs : ContDiff ℝ ∞ E := by
    rw [he]
    exact (hu.pow 2).add (hg.norm_sq (𝕜 := ℝ))
  apply integral_sublevel_le_of_weighted_energy volume E (fun x ↦ ‖fderiv ℝ u x‖ ^ 2)
    (fun x ↦ ‖fderiv ℝ E x‖ ^ 2) hs.continuous.measurable
    (((hs.continuous_fderiv (by simp)).norm.pow 2).measurable) (fun _ ↦ sq_nonneg _)
    (fun x ↦ le_add_of_nonneg_left (sq_nonneg (u x))) (fun _ ↦ sq_nonneg _) _ hw hb
  intro x hx
  have hx' : fderiv ℝ u x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have h₁ := (hu.differentiable (by simp) x).hasFDerivAt
  have h₂ := (hg.differentiable (by simp) x).hasFDerivAt
  have hz : g x = 0 := by simp [g, hx']
  rw [he]
  change ‖fderiv ℝ ((fun x ↦ u x ^ 2) + (fun x ↦ ‖g x‖ ^ 2)) x‖ ^ 2 = 0
  rw [((h₁.pow 2).add h₂.norm_sq).fderiv]
  simp [hx', hz]

end CriticalPoint
