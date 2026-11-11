module

public import CriticalPoint.Analysis.SmoothBallCutoff
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic

/-!
Local smooth Hilbert-valued L3 control from native L2 first-derivative data in
real dimension two. This is the local Sobolev step in Gu–Yau,
`critical-points.pdf`, Theorem 3.6, p. 11, used by the scalar W1,3 estimate.

Choose a smooth cutoff whose compact support lies strictly inside the outer
ball and which is one on the inner ball. Its product with the locally smooth
function is globally smooth: off the cutoff support it is locally zero. The
actual product rule bounds the localized derivative in L2 by the two outer
norms. Finite volume lowers its exponent to 6/5, and Mathlib's native
Gagliardo–Nirenberg–Sobolev inequality gives L3. Restrict to the inner ball and
convert finite extended norms to real norms. Every constant precedes the
function, and the supplied Hilbert structures and native volume are retained.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal NNReal Topology

namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem smooth_cutoff_product {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ U) {v : E → F} (hv : ContDiffOn ℝ ∞ v U) :
    ContDiff ℝ ∞ (fun x ↦ χ x • v x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul ((hv x (hs hx)).contDiffAt (hU.mem_nhds (hs hx)))
  · have hzero : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have heq : (fun y ↦ χ y • v y) =ᶠ[𝓝 x] (fun _ ↦ (0 : F)) :=
      hzero.mono fun y hy ↦ by simp only [hy, Pi.zero_apply, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq heq

private theorem compact_sobolev_three {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (hdim : Module.finrank ℝ E = 2)
    {w : E → F} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    eLpNorm w 3 volume ≤
      eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E) (6 / 5) *
        eLpNorm (fderiv ℝ w) (6 / 5) volume := by
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure E)
    (hw.of_le (by simp)) hwc (p := (6 / 5 : ℝ≥0)) (p' := (3 : ℝ≥0))
    (by exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))
    (by simp [hdim]) (by norm_num [hdim])
  simpa only [ENNReal.coe_ofNat, ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0),
    NNReal.coe_ofNat, NNReal.coe_div] using h

/-- On nested balls in real dimension two, local smoothness and L2 control of
both a Hilbert-valued function and its actual Frechet derivative give L3 on the
inner ball, with a positive constant chosen before the function. -/
theorem local_smooth_L3_bound_of_L2_fderiv
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = 2)
    {a : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : E → F},
      ContDiffOn ℝ ∞ v (Metric.ball a R) →
      MemLp v 2 (volume.restrict (Metric.ball a R)) →
      MemLp (fderiv ℝ v) 2 (volume.restrict (Metric.ball a R)) →
      MemLp v 3 (volume.restrict (Metric.ball a r)) ∧
        (eLpNorm v 3 (volume.restrict (Metric.ball a r))).toReal ≤
          C * ((eLpNorm v 2 (volume.restrict (Metric.ball a R))).toReal +
            (eLpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball a R))).toReal) := by
  let ρ : ℝ := (r + R) / 2
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [ρ]; linarith
  obtain ⟨K, hK, hcut⟩ := exists_smooth_ball_cutoff (E := E)
  obtain ⟨χ, hχ, hχc, hχs, hχone, hχrange, hχd⟩ := hcut a r ρ hr hrρ
  have hχU : tsupport χ ⊆ Metric.ball a R :=
    hχs.trans (Metric.closedBall_subset_ball hρR)
  let B : ℝ := 1 + K / (ρ - r)
  have hB : 0 < B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (div_nonneg hK.le (sub_pos.mpr hrρ).le)
  have hdB : K / (ρ - r) ≤ B := by dsimp [B]; linarith
  let V : ℝ≥0∞ := volume (Metric.ball a R)
  have hV : V ≠ (∞ : ℝ≥0∞) := measure_ball_lt_top.ne
  let S : ℝ≥0∞ := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E) (6 / 5)
  have hS : S ≠ (∞ : ℝ≥0∞) := ENNReal.coe_ne_top
  let D : ℝ≥0∞ := S * V ^ (1 / 3 : ℝ) * ENNReal.ofReal B
  have hD : D ≠ (∞ : ℝ≥0∞) := by dsimp [D]; finiteness
  refine ⟨1 + D.toReal, by positivity, ?_⟩
  intro v hv hv₂ hdv₂
  let w : E → F := fun x ↦ χ x • v x
  have hw : ContDiff ℝ ∞ w := smooth_cutoff_product Metric.isOpen_ball hχ hχU hv
  have hws : tsupport w ⊆ tsupport χ := tsupport_smul_subset_left χ v
  have hwc : HasCompactSupport w := hχc.smul_right
  have hwd : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by simp)
  have hwdU : Function.support (fderiv ℝ w) ⊆ Metric.ball a R :=
    (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans (hws.trans hχU))
  have hnorm (p : ℝ≥0∞) :
      eLpNorm (fderiv ℝ w) p volume =
        eLpNorm (fderiv ℝ w) p (volume.restrict (Metric.ball a R)) :=
    (eLpNorm_restrict_eq_of_support_subset hwd.aestronglyMeasurable hwdU).symm
  have hpoint (x : E) (hx : x ∈ Metric.ball a R) :
      ‖fderiv ℝ w x‖ ≤ B * (‖v x‖ + ‖fderiv ℝ v x‖) := by
    have hdv : DifferentiableAt ℝ v x :=
      ((hv x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    have hχnorm : ‖χ x‖ ≤ B := by
      rw [Real.norm_of_nonneg (hχrange x).1]
      exact (hχrange x).2.trans hB1
    calc
      _ = ‖χ x • fderiv ℝ v x + (fderiv ℝ χ x).smulRight (v x)‖ := by
        dsimp only [w]
        rw [fderiv_fun_smul (hχ.differentiable (by simp) x) hdv]
      _ ≤ ‖χ x • fderiv ℝ v x‖ + ‖(fderiv ℝ χ x).smulRight (v x)‖ := norm_add_le _ _
      _ = ‖χ x‖ * ‖fderiv ℝ v x‖ + ‖fderiv ℝ χ x‖ * ‖v x‖ := by
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ B * ‖fderiv ℝ v x‖ + B * ‖v x‖ := by
        gcongr
        exact (hχd x).trans hdB
      _ = _ := by ring
  have hL2 : eLpNorm (fderiv ℝ w) 2 (volume.restrict (Metric.ball a R)) ≤
      ENNReal.ofReal B * (eLpNorm v 2 (volume.restrict (Metric.ball a R)) +
        eLpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball a R))) := by
    have hmul := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (μ := volume.restrict (Metric.ball a R)) hwd.aestronglyMeasurable
      (g := fun x ↦ ‖v x‖ + ‖fderiv ℝ v x‖) (c := B)
      (by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
        simpa only [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          using hpoint x hx) 2
    have hsum : eLpNorm (fun x ↦ ‖v x‖ + ‖fderiv ℝ v x‖) 2
        (volume.restrict (Metric.ball a R)) ≤
        eLpNorm v 2 (volume.restrict (Metric.ball a R)) +
          eLpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball a R)) := by
      calc
        _ ≤ eLpNorm (fun x ↦ ‖v x‖) 2 (volume.restrict (Metric.ball a R)) +
            eLpNorm (fun x ↦ ‖fderiv ℝ v x‖) 2 (volume.restrict (Metric.ball a R)) :=
          eLpNorm_add_le (by norm_num)
        _ = _ := by
          rw [eLpNorm_norm v hv₂.aestronglyMeasurable,
            eLpNorm_norm (fderiv ℝ v) hdv₂.aestronglyMeasurable]
    exact hmul.trans (by gcongr)
  have hcompare : eLpNorm (fderiv ℝ w) (6 / 5) (volume.restrict (Metric.ball a R)) ≤
      eLpNorm (fderiv ℝ w) 2 (volume.restrict (Metric.ball a R)) * V ^ (1 / 3 : ℝ) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (f := fderiv ℝ w) (μ := volume.restrict (Metric.ball a R))
      (p := (6 / 5 : ℝ≥0∞)) (q := 2)
      (by rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num) (by norm_num)
    norm_num [ENNReal.toReal_div, Measure.restrict_apply_univ, V] at h ⊢
    exact h
  have heq : w =ᵐ[volume.restrict (Metric.ball a r)] v := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    simp only [w, hχone x (Metric.ball_subset_closedBall hx), one_smul]
  have hv₃ : MemLp v 3 (volume.restrict (Metric.ball a r)) :=
    (memLp_congr_ae heq).mp ((hw.continuous.memLp_of_hasCompactSupport hwc).restrict _)
  have hmain : eLpNorm v 3 (volume.restrict (Metric.ball a r)) ≤
      D * (eLpNorm v 2 (volume.restrict (Metric.ball a R)) +
        eLpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball a R))) := by
    calc
      _ = eLpNorm w 3 (volume.restrict (Metric.ball a r)) := (eLpNorm_congr_ae heq).symm
      _ ≤ eLpNorm w 3 volume := eLpNorm_restrict_le _ _ _ _
      _ ≤ S * eLpNorm (fderiv ℝ w) (6 / 5) volume := compact_sobolev_three hdim hw hwc
      _ = S * eLpNorm (fderiv ℝ w) (6 / 5) (volume.restrict (Metric.ball a R)) := by rw [hnorm]
      _ ≤ S * (eLpNorm (fderiv ℝ w) 2 (volume.restrict (Metric.ball a R)) *
          V ^ (1 / 3 : ℝ)) := by gcongr
      _ ≤ S * ((ENNReal.ofReal B * (eLpNorm v 2 (volume.restrict (Metric.ball a R)) +
          eLpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball a R)))) * V ^ (1 / 3 : ℝ)) := by
        gcongr
      _ = _ := by dsimp [D]; ring
  refine ⟨hv₃, ?_⟩
  have hfinite : D * (eLpNorm v 2 (volume.restrict (Metric.ball a R)) +
      eLpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball a R))) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top hD (ENNReal.add_ne_top.mpr ⟨hv₂.eLpNorm_ne_top, hdv₂.eLpNorm_ne_top⟩)
  have hreal := ENNReal.toReal_mono hfinite hmain
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hv₂.eLpNorm_ne_top hdv₂.eLpNorm_ne_top] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_right (by linarith)
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))

end CriticalPoint
