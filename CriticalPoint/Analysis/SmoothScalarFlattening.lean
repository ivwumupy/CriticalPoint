module

public import CriticalPoint.Analysis.SmoothBallCutoff
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-!
# Flattening smooth scalar weights near one value

A smooth real weight can be changed to a constant near a prescribed value,
while retaining a uniform derivative bound on a fixed compact interval.
The flattened weights converge pointwise to the original weight and uniformly
on the chosen interval, with error bounded by a constant times the radius.

The construction uses `exists_smooth_ball_cutoff` with inner radius `δ / 2`
and outer radius `δ`: if `χδ` is this cutoff, set
`Gδ(x) = F(a) + (1 - χδ(x)) * (F(x) - F(a))`.
The mean value theorem supplies the factor `δ` that cancels the cutoff
derivative's inverse-radius factor. No derivative or convergence property of
the flattened family is assumed.

This standard scalar approximation is used when transferring weighted flux
residues at degenerate critical points. Constancy near the critical energy
removes the local singularity from the weighted correction field; the uniform
derivative bound controls its divergence independently of the radius.
-/

@[expose] public section

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section
namespace CriticalPoint

private theorem flatten_deriv_bound (F χ : ℝ → ℝ) (a A B L K δ : ℝ)
    (hF : ContDiff ℝ ∞ F) (hχ : ContDiff ℝ ∞ χ)
    (ha : a ∈ Icc A B) (hL : 0 ≤ L) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hFD : ∀ x ∈ Icc A B, ‖deriv F x‖ ≤ L)
    (hχsupp : tsupport χ ⊆ closedBall a δ)
    (hχrange : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχD : ∀ x, ‖fderiv ℝ χ x‖ ≤ K / (δ - δ / 2)) :
    ∀ x ∈ Icc A B,
      ‖deriv (fun y ↦ F a + (1 - χ y) * (F y - F a)) x‖ ≤ (1 + 2 * K) * L := by
  intro x hx
  have hFd := hF.differentiable (by simp) x
  have hχd := hχ.differentiable (by simp) x
  have hderiv : deriv (fun y ↦ F a + (1 - χ y) * (F y - F a)) x =
      -deriv χ x * (F x - F a) + (1 - χ x) * deriv F x := by
    convert (((hχd.hasDerivAt.const_sub 1).mul (hFd.hasDerivAt.sub_const (F a))).const_add (F a)).deriv using 1
  have hdiff : ‖F x - F a‖ ≤ L * ‖x - a‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hF.differentiable (by simp) y)
      hFD (convex_Icc A B) ha hx
  have hcoeff : ‖1 - χ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hχrange x).2)]
    linarith [(hχrange x).1]
  have hprod : ‖deriv χ x‖ * ‖F x - F a‖ ≤ 2 * K * L := by
    by_cases hxs : x ∈ tsupport χ
    · have hr : ‖x - a‖ ≤ δ := by
        simpa only [mem_closedBall, dist_eq_norm] using hχsupp hxs
      have hdχ : ‖deriv χ x‖ ≤ 2 * K / δ := by
        rw [norm_deriv_eq_norm_fderiv]
        convert hχD x using 1
        field_simp
        ring
      calc
        ‖deriv χ x‖ * ‖F x - F a‖ ≤ (2 * K / δ) * (L * δ) := by
          exact mul_le_mul hdχ (hdiff.trans (mul_le_mul_of_nonneg_left hr hL))
            (norm_nonneg _) (by positivity)
        _ = 2 * K * L := by field_simp
    · rw [norm_deriv_eq_norm_fderiv, fderiv_of_notMem_tsupport ℝ hxs, norm_zero, zero_mul]
      positivity
  rw [hderiv]
  calc
    _ ≤ ‖-deriv χ x * (F x - F a)‖ + ‖(1 - χ x) * deriv F x‖ := norm_add_le _ _
    _ = ‖deriv χ x‖ * ‖F x - F a‖ + ‖1 - χ x‖ * ‖deriv F x‖ := by simp only [norm_mul, norm_neg]
    _ ≤ 2 * K * L + 1 * L := add_le_add hprod (mul_le_mul hcoeff (hFD x hx) (norm_nonneg _) zero_le_one)
    _ = (1 + 2 * K) * L := by ring

/-- Smooth scalar flattening near a chosen value, with a derivative bound
uniform in the flattening radius on any fixed compact interval. -/
theorem exists_smooth_scalar_flattening (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (a A B : ℝ) (ha : a ∈ Icc A B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ G : ℝ → ℝ → ℝ,
      (∀ δ : ℝ, 0 < δ →
        ContDiff ℝ ∞ (G δ) ∧
        G δ =ᶠ[𝓝 a] (fun _ ↦ F a) ∧
        (∀ x ∈ Icc A B, ‖deriv (G δ) x‖ ≤ C) ∧
        (∀ x, ‖G δ x - F a‖ ≤ ‖F x - F a‖) ∧
        (∀ x ∈ Icc A B, ‖G δ x - F x‖ ≤ C * δ) ∧
        (∀ x, δ < ‖x - a‖ → G δ x = F x)) ∧
      ∀ x : ℝ, Tendsto (fun δ ↦ G δ x) (𝓝[>] 0) (𝓝 (F x)) := by
  obtain ⟨K, hK, hcutoff⟩ := exists_smooth_ball_cutoff (E := ℝ)
  have hc : Continuous (deriv F) := hF.continuous_deriv (by simp)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc A B) hc.continuousOn
  have hLD : ∀ x ∈ Icc A B, ‖deriv F x‖ ≤ max 0 L :=
    fun x hx ↦ (hL x hx).trans (le_max_right _ _)
  have hex : ∀ δ : ℝ, ∃ χ : ℝ → ℝ, 0 < δ →
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ closedBall a δ ∧
      (∀ x ∈ closedBall a (δ / 2), χ x = 1) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ x, ‖fderiv ℝ χ x‖ ≤ K / (δ - δ / 2) := by
    intro δ
    by_cases hδ : 0 < δ
    · obtain ⟨χ, hs, _, hsupp, h1, hrange, hD⟩ :=
        hcutoff a (δ / 2) δ (by linarith) (by linarith)
      exact ⟨χ, fun _ ↦ ⟨hs, hsupp, h1, hrange, hD⟩⟩
    · exact ⟨fun _ ↦ 0, fun hd ↦ False.elim (hδ hd)⟩
  choose χ hχ using hex
  let G : ℝ → ℝ → ℝ := fun δ x ↦ F a + (1 - χ δ x) * (F x - F a)
  have hGF : ∀ δ, 0 < δ → ∀ x, δ < ‖x - a‖ → G δ x = F x := by
    intro δ hδ x hx
    have hxs : x ∉ tsupport (χ δ) := by
      intro h
      have hb := (hχ δ hδ).2.1 h
      rw [mem_closedBall, dist_eq_norm] at hb
      exact (not_le_of_gt hx) hb
    simp only [G, image_eq_zero_of_notMem_tsupport hxs, sub_zero, one_mul]
    ring
  refine ⟨(1 + 2 * K) * max 0 L, by positivity, G, ?_, ?_⟩
  · intro δ hδ
    rcases hχ δ hδ with ⟨hs, hsupp, h1, hrange, hD⟩
    refine ⟨contDiff_const.add ((contDiff_const.sub hs).mul (hF.sub contDiff_const)), ?_,
      flatten_deriv_bound F (χ δ) a A B (max 0 L) K δ hF hs ha
        (le_max_left _ _) hK.le hδ hLD hsupp hrange hD, ?_, ?_, hGF δ hδ⟩
    · filter_upwards [ball_mem_nhds a (half_pos hδ)] with x hx
      have he := h1 x (ball_subset_closedBall hx)
      simp only [G, he, sub_self, zero_mul, add_zero]
    · intro x
      have hcoeff : ‖1 - χ δ x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hrange x).2)]
        linarith [(hrange x).1]
      have he : G δ x - F a = (1 - χ δ x) * (F x - F a) := by dsimp only [G]; ring
      rw [he, norm_mul]
      exact (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)).trans_eq (one_mul _)
    · intro x hx
      by_cases hball : x ∈ closedBall a δ
      · have hdist : ‖x - a‖ ≤ δ := by
          simpa only [mem_closedBall, dist_eq_norm] using hball
        have hdiff : ‖F x - F a‖ ≤ max 0 L * ‖x - a‖ :=
          Convex.norm_image_sub_le_of_norm_deriv_le
            (fun y _ ↦ hF.differentiable (by simp) y) hLD (convex_Icc A B) ha hx
        have hcoeff : ‖χ δ x‖ ≤ 1 := by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (hrange x).1] using (hrange x).2
        have he : G δ x - F x = -(χ δ x * (F x - F a)) := by dsimp only [G]; ring
        rw [he, norm_neg, norm_mul]
        calc
          _ ≤ 1 * (max 0 L * δ) :=
            mul_le_mul hcoeff (hdiff.trans (mul_le_mul_of_nonneg_left hdist (le_max_left _ _)))
              (norm_nonneg _) zero_le_one
          _ ≤ (1 + 2 * K) * max 0 L * δ := by
            nlinarith [mul_nonneg hK.le (mul_nonneg (le_max_left 0 L) hδ.le)]
      · have hdist : δ < ‖x - a‖ := by
          simpa only [mem_closedBall, dist_eq_norm, not_le] using hball
        rw [hGF δ hδ x hdist, sub_self, norm_zero]
        positivity
  · intro x
    by_cases hx : x = a
    · subst x
      have he : (fun δ ↦ G δ a) = fun _ ↦ F a := by funext δ; simp [G]
      rw [he]
      exact tendsto_const_nhds
    · have hd : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      have he : (fun δ : ℝ ↦ F x) =ᶠ[𝓝[>] 0] (fun δ ↦ G δ x) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hd)] with δ hδ hdx
        exact (hGF δ hδ x hdx).symm
      exact tendsto_const_nhds.congr' he

end CriticalPoint
