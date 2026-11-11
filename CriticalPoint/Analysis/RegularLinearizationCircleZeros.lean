module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import CriticalPoint.Analysis.SphereSecantCone
import Mathlib.Tactic.Linarith

/-!
# Zeros of a regular scalar level on small circles

Strict differentiability with derivative a nonzero multiple of the real
coordinate puts nearby level-set secants in a narrow cone about the imaginary
axis. The circle-secant lemma then gives at most one zero in each imaginary
half-plane, hence at most two zeros on every sufficiently small centered circle.

The final angular statement gives two possible zero parameters on a closed
period and a nonzero basepoint, as needed by the rotation-integral estimate.
-/

open Filter Set Metric
open scoped Topology

public section

namespace CriticalPoint

private theorem exists_zero_secant_cone {f : ℂ → ℝ} {a : ℝ}
    (ha : a ≠ 0) (hf : HasStrictFDerivAt f (a • Complex.reCLM) 0) :
    ∃ δ > 0, ∀ z w : ℂ, ‖z‖ < δ → ‖w‖ < δ → f z = f w →
      |(z-w).re| ≤ ‖z-w‖ / 4 := by
  have ha' : 0 < |a| := abs_pos.mpr ha
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp
    (hf.isLittleO.bound (show 0 < |a| / 4 by positivity))
  refine ⟨δ, hδ, fun z w hz hw heq ↦ ?_⟩
  have hb := hbound (show dist (z, w) ((0 : ℂ), (0 : ℂ)) < δ by
    simpa only [Prod.dist_eq, dist_zero_right, max_lt_iff] using And.intro hz hw)
  simp only [heq, sub_self, zero_sub, norm_neg, smul_apply,
    Complex.reCLM_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul] at hb
  apply (mul_le_mul_iff_right₀ ha').mp
  nlinarith

/-- A regular scalar level meets each sufficiently small centered circle in at
most two points, provided the derivative is aligned with the real coordinate. -/
theorem exists_circle_zero_count_le_two_of_hasStrictFDerivAt {f : ℂ → ℝ} {a : ℝ}
    (ha : a ≠ 0) (hf : HasStrictFDerivAt f (a • Complex.reCLM) 0) (hf0 : f 0 = 0) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      ({z : ℂ | ‖z‖ = r ∧ f z = 0} : Set ℂ).encard ≤ 2 := by
  obtain ⟨δ, hδ, hsec⟩ := exists_zero_secant_cone ha hf
  refine ⟨δ, hδ, fun r hr hrδ ↦ ?_⟩
  let s : Set ℂ := {z : ℂ | ‖z‖ = r ∧ f z = 0}
  have hcone : ∀ z ∈ s, |z.re| ≤ r / 4 := by
    intro z hz
    have hb := hsec z 0 (by simpa only [hz.1] using hrδ)
      (by simpa using hδ) (hz.2.trans hf0.symm)
    simpa only [sub_zero, hz.1] using hb
  have hplus : (s ∩ {z : ℂ | 0 ≤ z.im}).Subsingleton := by
    intro z hz w hw
    exact complex_eq_of_sphere_secant_cone hr hz.1.1 hw.1.1 (hcone z hz.1)
      (hcone w hw.1) (mul_nonneg hz.2 hw.2)
      (hsec z w (by simpa only [hz.1.1] using hrδ)
        (by simpa only [hw.1.1] using hrδ) (hz.1.2.trans hw.1.2.symm))
  have hminus : (s ∩ {z : ℂ | z.im ≤ 0}).Subsingleton := by
    intro z hz w hw
    exact complex_eq_of_sphere_secant_cone hr hz.1.1 hw.1.1 (hcone z hz.1)
      (hcone w hw.1) (mul_nonneg_of_nonpos_of_nonpos hz.2 hw.2)
      (hsec z w (by simpa only [hz.1.1] using hrδ)
        (by simpa only [hw.1.1] using hrδ) (hz.1.2.trans hw.1.2.symm))
  have hsplit : s = (s ∩ {z : ℂ | 0 ≤ z.im}) ∪ (s ∩ {z : ℂ | z.im ≤ 0}) := by
    ext z
    constructor
    · intro hz
      rcases le_total 0 z.im with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    · rintro (hz | hz) <;> exact hz.1
  change s.encard ≤ 2
  calc
    s.encard = ((s ∩ {z : ℂ | 0 ≤ z.im}) ∪ (s ∩ {z : ℂ | z.im ≤ 0})).encard :=
      congrArg Set.encard hsplit
    _ ≤ (s ∩ {z : ℂ | 0 ≤ z.im}).encard + (s ∩ {z : ℂ | z.im ≤ 0}).encard :=
      Set.encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add (Set.encard_le_one_iff_subsingleton.mpr hplus)
      (Set.encard_le_one_iff_subsingleton.mpr hminus)
    _ = 2 := by norm_num

/-- The small-circle zero bound in neighborhood-filter form. -/
theorem eventually_circle_zero_count_le_two_of_hasStrictFDerivAt {f : ℂ → ℝ} {a : ℝ}
    (ha : a ≠ 0) (hf : HasStrictFDerivAt f (a • Complex.reCLM) 0) (hf0 : f 0 = 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ({z : ℂ | ‖z‖ = r ∧ f z = 0} : Set ℂ).encard ≤ 2 := by
  obtain ⟨δ, hδ, hb⟩ := exists_circle_zero_count_le_two_of_hasStrictFDerivAt ha hf hf0
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with r hr hrδ
  exact hb r hr hrδ

/-- A C1 scalar function with nonzero derivative aligned with the real axis
has at most two zeros on each sufficiently small circle around its zero. -/
theorem eventually_circle_zero_count_le_two {f : ℂ → ℝ} {a : ℝ}
    (ha : a ≠ 0) (hf : ContDiffAt ℝ 1 f 0)
    (hdf : HasFDerivAt f (a • Complex.reCLM) 0) (hf0 : f 0 = 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ({z : ℂ | ‖z‖ = r ∧ f z = 0} : Set ℂ).encard ≤ 2 :=
  eventually_circle_zero_count_le_two_of_hasStrictFDerivAt ha
    (hf.hasStrictFDerivAt' hdf (by norm_num)) hf0

/-- The positive real basepoint of a small circle lies off the regular level. -/
theorem eventually_circle_basepoint_ne_zero_of_hasStrictFDerivAt {f : ℂ → ℝ} {a : ℝ}
    (ha : a ≠ 0) (hf : HasStrictFDerivAt f (a • Complex.reCLM) 0) (hf0 : f 0 = 0) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), f (r : ℂ) ≠ 0 := by
  obtain ⟨δ, hδ, hsec⟩ := exists_zero_secant_cone ha hf
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with r hr hrδ
  change 0 < r at hr
  change r < δ at hrδ
  intro hz
  have hnorm : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  have hb := hsec (r : ℂ) 0 (by simpa only [hnorm] using hrδ)
    (by simpa using hδ) (hz.trans hf0.symm)
  simp only [sub_zero, Complex.ofReal_re, hnorm, abs_of_pos hr] at hb
  linarith

/-- Counting angular zeros on one half-open period reduces to counting points
on the corresponding circle. -/
theorem circle_param_zero_count_le_two {f : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ({z : ℂ | ‖z‖ = r ∧ f z = 0} : Set ℂ).encard ≤ 2) :
    ({t : ℝ | t ∈ Ico 0 (2 * Real.pi) ∧
      f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) = 0} : Set ℝ).encard ≤ 2 := by
  let p : ℝ → ℂ := fun t ↦ (r : ℂ) * (Circle.exp t : ℂ)
  have hmap : MapsTo p
      {t : ℝ | t ∈ Ico 0 (2 * Real.pi) ∧
        f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) = 0}
      {z : ℂ | ‖z‖ = r ∧ f z = 0} := by
    intro t ht
    refine ⟨?_, ?_⟩
    · simp [p, abs_of_pos hr]
    · simpa only [p, Circle.coe_exp] using ht.2
  have hinj : InjOn p
      {t : ℝ | t ∈ Ico 0 (2 * Real.pi) ∧
        f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) = 0} := by
    intro x hx y hy hxy
    apply Circle.exp_injOn_Ico (by simp) hx.1 hy.1
    apply Subtype.ext
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') hxy
  exact (Set.encard_le_encard_of_injOn hmap hinj).trans hc

private theorem exists_pair_of_encard_le_two {s : Set ℝ} (hs : s.encard ≤ 2) :
    ∃ x y : ℝ, ∀ z ∈ s, z = x ∨ z = y := by
  rcases lt_or_eq_of_le hs with hlt | heq
  · have hle : s.encard ≤ 1 := by simpa using hlt
    rcases Set.encard_le_one_iff_eq.mp hle with he | ⟨x, hx⟩
    · exact ⟨0, 0, by simp [he]⟩
    · exact ⟨x, x, by simp [hx]⟩
  · obtain ⟨x, y, _, hxy⟩ := Set.encard_eq_two.mp heq
    exact ⟨x, y, by simp [hxy]⟩

/-- The angular version on a closed full period, with a nonzero basepoint.
This form supplies the zero-count hypothesis in the rotation-integral bound. -/
theorem eventually_circle_param_zeros_subset_pair_of_hasStrictFDerivAt
    {f : ℂ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hf : HasStrictFDerivAt f (a • Complex.reCLM) 0) (hf0 : f 0 = 0) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), f (r : ℂ) ≠ 0 ∧
      ∃ s t : ℝ, ∀ θ ∈ Icc 0 (2 * Real.pi),
        f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 → θ = s ∨ θ = t := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_circle_zero_count_le_two_of_hasStrictFDerivAt ha hf hf0,
    eventually_circle_basepoint_ne_zero_of_hasStrictFDerivAt ha hf hf0] with r hr hc hb
  change 0 < r at hr
  obtain ⟨s, t, hst⟩ := exists_pair_of_encard_le_two (circle_param_zero_count_le_two hr hc)
  refine ⟨hb, s, t, fun θ hθ hz ↦ hst θ ⟨⟨hθ.1, ?_⟩, hz⟩⟩
  by_contra! hnot
  have he : θ = 2 * Real.pi := le_antisymm hθ.2 hnot
  subst θ
  apply hb
  simpa [← Circle.coe_exp] using hz

/-- C1 version of the angular zero-count bound for the small-circle loop. -/
theorem eventually_circle_param_zeros_subset_pair {f : ℂ → ℝ} {a : ℝ}
    (ha : a ≠ 0) (hf : ContDiffAt ℝ 1 f 0)
    (hdf : HasFDerivAt f (a • Complex.reCLM) 0) (hf0 : f 0 = 0) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), f (r : ℂ) ≠ 0 ∧
      ∃ s t : ℝ, ∀ θ ∈ Icc 0 (2 * Real.pi),
        f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 → θ = s ∨ θ = t :=
  eventually_circle_param_zeros_subset_pair_of_hasStrictFDerivAt ha
    (hf.hasStrictFDerivAt' hdf (by norm_num)) hf0

end CriticalPoint
