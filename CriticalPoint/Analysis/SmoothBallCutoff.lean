module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-!
# Smooth ball cutoffs with a universal gradient bound

In a finite-dimensional real Hilbert space there is one positive constant `K`
such that, for every center `a` and positive radii `r < R`, an actual smooth
compact scalar cutoff is one on the closed inner ball, has topological support
inside the closed outer ball, takes values in `[0,1]`, and has Frechet differential
norm at most `K / (R-r)` everywhere. The constant is chosen before the center and
radii; no cutoff or derivative estimate is supplied as a hypothesis.

The construction is the native smooth transition applied to
`(R² - ‖x-a‖²) / (R²-r²)`. The transition has continuous differential, hence a
fixed bound `B` on `[0,1]`; outside that interval it is locally constant, so its
differential is zero. The squared-norm chain rule gives the radial map's true
differential norm `2 ‖x-a‖ / (R²-r²)`. On the outer ball this is at most
`2 R / (R²-r²) ≤ 2 / (R-r)`, and outside the closed outer ball the cutoff itself
vanishes in a neighbourhood. Thus `K = 2B` works uniformly. Closed outer support
is compact by finite dimension, and the native transition identities give the
inner value and the pointwise range.

This is the standard quantitative cutoff used to turn the interior elliptic H2
estimate into an automatic estimate on nested balls, with constants depending
on the radial gap. It is analytic groundwork for the geometric elliptic
realization behind Gu–Yau, `critical-points.pdf`, Theorem 1.2, and for the
quantitative chart regularity estimates. The proof uses the supplied Hilbert
structure throughout and assumes no regularity theorem or measure-theoretic
replacement of the cutoff.
-/

@[expose] public section

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section
namespace CriticalPoint

private theorem exists_transition_fderiv_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, ‖fderiv ℝ Real.smoothTransition x‖ ≤ B := by
  have hc : Continuous (fderiv ℝ Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hB x hx).trans (le_max_right _ _)
  · have hd : fderiv ℝ Real.smoothTransition x = 0 := by
      rcases not_and_or.mp hx with hlow | hhigh
      · have hl : x < 0 := lt_of_not_ge hlow
        have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          eventually_of_mem (Iio_mem_nhds hl) fun y hy ↦ Real.smoothTransition.zero_of_nonpos hy.le
        simpa using he.fderiv_eq (𝕜 := ℝ)
      · have hh : 1 < x := lt_of_not_ge hhigh
        have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
          eventually_of_mem (Ioi_mem_nhds hh) fun y hy ↦ Real.smoothTransition.one_of_one_le hy.le
        simpa using he.fderiv_eq (𝕜 := ℝ)
    rw [hd, norm_zero]
    exact le_trans zero_le_one (le_max_left _ _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def radialCutoff (a : E) (r R : ℝ) (x : E) : ℝ :=
  Real.smoothTransition ((R ^ 2 - ‖x - a‖ ^ 2) / (R ^ 2 - r ^ 2))

private theorem radialCutoff_smooth (a : E) (r R : ℝ) :
    ContDiff ℝ ∞ (radialCutoff a r R) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)

omit [InnerProductSpace ℝ E] in
private theorem radialCutoff_support (a : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    tsupport (radialCutoff a r R) ⊆ closedBall a R := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have hD : 0 < R ^ 2 - r ^ 2 := by nlinarith
  have hp : 0 < (R ^ 2 - ‖x - a‖ ^ 2) / (R ^ 2 - r ^ 2) :=
    lt_of_not_ge (fun h ↦ hx (Real.smoothTransition.zero_of_nonpos h))
  have hn : 0 < R ^ 2 - ‖x - a‖ ^ 2 := (div_pos_iff.mp hp).elim
    (fun h ↦ h.1) (fun h ↦ False.elim ((not_lt_of_ge hD.le) h.2))
  rw [mem_closedBall, dist_eq_norm]
  nlinarith [norm_nonneg (x - a)]

omit [InnerProductSpace ℝ E] in
private theorem radialCutoff_one (a : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {x : E} (hx : x ∈ closedBall a r) : radialCutoff a r R x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hD : 0 < R ^ 2 - r ^ 2 := by nlinarith
  apply (le_div_iff₀ hD).mpr
  have hn : ‖x - a‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hx
  nlinarith [norm_nonneg (x - a)]

private theorem squared_radius_fderiv_norm (a x : E) {r R : ℝ}
    (hD : 0 < R ^ 2 - r ^ 2) :
    ‖fderiv ℝ (fun y : E ↦ (R ^ 2 - ‖y - a‖ ^ 2) / (R ^ 2 - r ^ 2)) x‖ =
      2 * ‖x - a‖ / (R ^ 2 - r ^ 2) := by
  have hs : HasFDerivAt (fun y : E ↦ y - a) (ContinuousLinearMap.id ℝ E) x := by
    simpa only [id_eq] using (hasFDerivAt_id x).sub_const a
  have hn : HasFDerivAt (fun y : E ↦ ‖y - a‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - a)) x := by
    simpa only [ContinuousLinearMap.comp_id, two_smul] using hs.norm_sq
  have hq : HasFDerivAt (fun y : E ↦ (R ^ 2 - ‖y - a‖ ^ 2) / (R ^ 2 - r ^ 2))
      ((R ^ 2 - r ^ 2)⁻¹ • (-((2 : ℝ) • innerSL ℝ (x - a)))) x := by
    convert (hn.const_sub (R ^ 2)).const_smul (R ^ 2 - r ^ 2)⁻¹ using 1
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    exact mul_comm _ _
  rw [hq.fderiv]
  simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hD, norm_neg,
    innerSL_apply_norm, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

private theorem radialCutoff_fderiv_bound {B : ℝ} (hB : 0 < B)
    (hderiv : ∀ z : ℝ, ‖fderiv ℝ Real.smoothTransition z‖ ≤ B)
    (a : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) (x : E) :
    ‖fderiv ℝ (radialCutoff a r R) x‖ ≤ (2 * B) / (R - r) := by
  have hD : 0 < R ^ 2 - r ^ 2 := by nlinarith
  by_cases hx : x ∈ closedBall a R
  · let q : E → ℝ := fun y ↦ (R ^ 2 - ‖y - a‖ ^ 2) / (R ^ 2 - r ^ 2)
    have hq : ContDiff ℝ ∞ q :=
      (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _
    have hd : fderiv ℝ (radialCutoff a r R) x =
        (fderiv ℝ Real.smoothTransition (q x)).comp (fderiv ℝ q x) :=
      fderiv_comp x ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _)
        (hq.differentiable (by simp) x)
    have hn : ‖x - a‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hx
    calc
      _ ≤ ‖fderiv ℝ Real.smoothTransition (q x)‖ * ‖fderiv ℝ q x‖ := by
        rw [hd]
        exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B * (2 * ‖x - a‖ / (R ^ 2 - r ^ 2)) := by
        rw [squared_radius_fderiv_norm a x hD]
        exact mul_le_mul_of_nonneg_right (hderiv _) (by positivity)
      _ ≤ B * (2 * R / (R ^ 2 - r ^ 2)) := by gcongr
      _ ≤ (2 * B) / (R - r) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hD (sub_pos.mpr hrR)]
        nlinarith [mul_nonneg hB.le (mul_nonneg hr.le (sub_pos.mpr hrR).le)]
  · have hn : x ∉ tsupport (radialCutoff a r R) := fun h ↦ hx (radialCutoff_support a hr hrR h)
    rw [fderiv_of_notMem_tsupport ℝ hn, norm_zero]
    positivity

/-- A single positive constant supplies smooth compact cutoffs for every pair
of concentric balls in a finite-dimensional real Hilbert space, with the actual
Frechet derivative bounded by that constant divided by the radial gap. -/
theorem exists_smooth_ball_cutoff [FiniteDimensional ℝ E] :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : E) (r R : ℝ), 0 < r → r < R →
      ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ closedBall a R ∧
        (∀ x ∈ closedBall a r, χ x = 1) ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        ∀ x, ‖fderiv ℝ χ x‖ ≤ K / (R - r) := by
  obtain ⟨B, hB, hderiv⟩ := exists_transition_fderiv_bound
  refine ⟨2 * B, by positivity, fun a r R hr hrR ↦ ?_⟩
  refine ⟨radialCutoff a r R, radialCutoff_smooth a r R,
    (isCompact_closedBall a R).of_isClosed_subset (isClosed_tsupport _) (radialCutoff_support a hr hrR),
    radialCutoff_support a hr hrR, fun _ hx ↦ radialCutoff_one a hr hrR hx, ?_,
    radialCutoff_fderiv_bound hB hderiv a hr hrR⟩
  exact fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

end CriticalPoint
