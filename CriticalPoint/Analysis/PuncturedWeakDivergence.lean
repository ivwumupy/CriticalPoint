module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! An integrable planar vector field with divergence supported at a point
has only a point mass there. A test vanishing at the point cancels the inverse
radius in the gradient of a shrinking cutoff. -/

public section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
namespace CriticalPoint

private theorem pairing_measurable {μ : Measure ℂ} {G : ℂ → ℂ}
    (hg : AEStronglyMeasurable G μ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    AEStronglyMeasurable (fun z ↦ fderiv ℝ f z (G z)) μ := by
  have hc : Continuous (fun t : (ℂ →L[ℝ] ℝ) × ℂ ↦ t.1 t.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.comp_aestronglyMeasurable
    ((hf.continuous_fderiv (by simp)).aestronglyMeasurable.prodMk hg)

private theorem pairing_integrable {Ω : TopologicalSpace.Opens ℂ} {G : ℂ → ℂ}
    (hG : IntegrableOn G (Ω : Set ℂ) volume) (f : TestFunction Ω ℝ ⊤) :
    IntegrableOn (fun z ↦ fderiv ℝ (f : ℂ → ℝ) z (G z)) (Ω : Set ℂ) volume := by
  obtain ⟨C, hC⟩ := (f.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (f.contDiff.continuous_fderiv (by simp))
  apply (hG.norm.const_mul C).mono' (pairing_measurable hG.aestronglyMeasurable f.contDiff)
  exact Eventually.of_forall fun z ↦ ((fderiv ℝ (f : ℂ → ℝ) z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))

private theorem pairing_zero_of_vanishing_value {Ω : TopologicalSpace.Opens ℂ} {p : ℂ}
    {G : ℂ → ℂ} (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (hoff : ∀ f : TestFunction Ω ℝ ⊤, p ∉ tsupport (f : ℂ → ℝ) →
      (∫ z in (Ω : Set ℂ), fderiv ℝ (f : ℂ → ℝ) z (G z)) = 0)
    (f : TestFunction Ω ℝ ⊤) (hf : f p = 0) :
    (∫ z in (Ω : Set ℂ), fderiv ℝ (f : ℂ → ℝ) z (G z)) = 0 := by
  let η : ContDiffBump (0 : ℂ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let t (n : ℕ) : ℝ := n + 1
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  let χ (n : ℕ) (z : ℂ) := η (t n • (z - p))
  have hs n : ContDiff ℝ ∞ (χ n) := η.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)
  let F (n : ℕ) : TestFunction Ω ℝ ⊤ :=
    ⟨fun z ↦ (1 - χ n z) * f z, (contDiff_const.sub (hs n)).mul f.contDiff,
     f.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans f.tsupport_subset⟩
  have hoffF (n : ℕ) : p ∉ tsupport (F n : ℂ → ℝ) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have hc : Tendsto (fun z : ℂ ↦ t n • (z - p)) (𝓝 p) (𝓝 0) := by
      have h : Continuous (fun z : ℂ ↦ t n • (z - p)) := by fun_prop
      simpa only [sub_self, smul_zero] using h.tendsto p
    filter_upwards [hc.eventually η.eventuallyEq_one] with z hz
    change (1 - η (t n • (z - p))) * f z = 0
    change η (t n • (z - p)) = 1 at hz
    rw [hz, sub_self, zero_mul]
  obtain ⟨B, hB⟩ := (η.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((show ContDiff ℝ ∞ (η : ℂ → ℝ) from η.contDiff).continuous_fderiv (by simp))
  obtain ⟨L, hL⟩ := (f.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (f.contDiff.continuous_fderiv (by simp))
  have hL0 := (norm_nonneg _).trans (hL p)
  have hB0 := (norm_nonneg _).trans (hB 0)
  have hval (z : ℂ) : ‖f z‖ ≤ L * ‖z - p‖ := by
    simpa [hf] using (convex_univ (𝕜 := ℝ) (E := ℂ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ f.contDiff.differentiable (by simp) x) (fun x _ ↦ hL x)
      (mem_univ p) (mem_univ z)
  have hvan n {z : ℂ} (hz : 1 < ‖t n • (z - p)‖) : χ n =ᶠ[𝓝 z] 0 := by
    have hc : Continuous (fun y : ℂ ↦ ‖t n • (y - p)‖) := by fun_prop
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hz] with y hy
    apply η.zero_of_le_dist
    simpa [η, dist_zero_right] using hy.le
  have hbound (n : ℕ) (z : ℂ) :
      ‖fderiv ℝ (F n : ℂ → ℝ) z (G z)‖ ≤ (L + L * B) * ‖G z‖ := by
    have hD := (((hasFDerivAt_const (1 : ℝ) z).sub ((hs n).differentiable (by simp) z).hasFDerivAt).mul
      (f.contDiff.differentiable (by simp) z).hasFDerivAt).fderiv
    change fderiv ℝ (F n : ℂ → ℝ) z = _ at hD
    have hχ : ‖1 - χ n z‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [η.le_one (x := t n • (z - p))],
        by linarith [η.nonneg (x := t n • (z - p))]⟩
    have hprod : ‖f z‖ * ‖fderiv ℝ (χ n) z‖ ≤ L * B := by
      by_cases hz : 1 < ‖t n • (z - p)‖
      · rw [(hvan n hz).fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero, mul_zero]
        positivity
      have hscale : t n * ‖z - p‖ ≤ 1 := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_pos (ht n)] using le_of_not_gt hz
      have he := (((show ContDiff ℝ ∞ (η : ℂ → ℝ) from η.contDiff).differentiable (by simp) _).hasFDerivAt.comp z
        (((hasFDerivAt_id z).sub_const p).const_smul (t n))).fderiv
      change fderiv ℝ (χ n) z = _ at he
      rw [he]
      simp only [comp_smul, comp_id, norm_smul, Real.norm_eq_abs, abs_of_pos (ht n)]
      calc _ ≤ (L * ‖z - p‖) * (t n * B) := by gcongr; exact hval _; exact hB _
           _ = (L * B) * (t n * ‖z - p‖) := by ring
           _ ≤ L * B := by simpa using mul_le_mul_of_nonneg_left hscale (mul_nonneg hL0 hB0)
    apply ((fderiv ℝ (F n : ℂ → ℝ) z).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [hD]
    apply (norm_add_le ..).trans
    simp only [norm_smul, zero_sub, norm_neg]
    exact add_le_add (by simpa using mul_le_mul hχ (hL z) (norm_nonneg _) zero_le_one) hprod
  have hne : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ), z ≠ p := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton p
  have hlim : Tendsto (fun n ↦ ∫ z in (Ω : Set ℂ), fderiv ℝ (F n : ℂ → ℝ) z (G z)) atTop
      (𝓝 (∫ z in (Ω : Set ℂ), fderiv ℝ (f : ℂ → ℝ) z (G z))) := by
    apply tendsto_integral_of_dominated_convergence (fun z ↦ (L + L * B) * ‖G z‖)
    · exact fun n ↦ pairing_measurable hG.aestronglyMeasurable (F n).contDiff
    · exact hG.norm.const_mul _
    · exact fun n ↦ Eventually.of_forall (hbound n)
    · filter_upwards [hne] with z hz
      have hg : ∀ᶠ n in atTop, 1 < t n * ‖z - p‖ := by
        have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 / ‖z - p‖))]
          with n hn
        have hh := (div_lt_iff₀ hd).mp hn
        dsimp [t]
        nlinarith
      apply tendsto_const_nhds.congr'
      filter_upwards [hg] with n hn
      have hzero := hvan n (z := z) (by simpa [norm_smul, Real.norm_eq_abs, abs_of_pos (ht n)] using hn)
      have heq : (F n : ℂ → ℝ) =ᶠ[𝓝 z] f := by
        filter_upwards [hzero] with y hy
        change (1 - χ n y) * f y = f y
        simp [hy]
      rw [heq.fderiv_eq]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hoff _ (hoffF n)).symm))

/-- The distributional pairing of an L¹ vector field whose divergence vanishes
on a punctured open set depends only on evaluation of the test at the puncture. -/
theorem exists_point_mass_of_punctured_weak_divergence
    {Ω : TopologicalSpace.Opens ℂ} {p : ℂ} (hp : p ∈ Ω)
    {G : ℂ → ℂ} (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (hoff : ∀ f : TestFunction Ω ℝ ⊤, p ∉ tsupport (f : ℂ → ℝ) →
      (∫ z in (Ω : Set ℂ), fderiv ℝ (f : ℂ → ℝ) z (G z)) = 0) :
    ∃ c : ℝ, ∀ f : TestFunction Ω ℝ ⊤,
      (∫ z in (Ω : Set ℂ), fderiv ℝ (f : ℂ → ℝ) z (G z)) = c * f p := by
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hp)
  let η : ContDiffBump p := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let b : TestFunction Ω ℝ ⊤ := ⟨η, η.contDiff, η.hasCompactSupport, η.tsupport_eq ▸ hball⟩
  refine ⟨∫ z in (Ω : Set ℂ), fderiv ℝ (b : ℂ → ℝ) z (G z), ?_⟩
  intro f
  let g : TestFunction Ω ℝ ⊤ := f - f p • b
  have hg : g p = 0 := by
    change f p - f p • η p = 0
    rw [η.eventuallyEq_one.eq_of_nhds]
    simp
  have hzero := pairing_zero_of_vanishing_value hG hoff g hg
  have he z : fderiv ℝ (g : ℂ → ℝ) z = fderiv ℝ (f : ℂ → ℝ) z - f p • fderiv ℝ (b : ℂ → ℝ) z :=
    ((f.contDiff.differentiable (by simp) z).hasFDerivAt.sub
      ((b.contDiff.differentiable (by simp) z).hasFDerivAt.const_smul (f p))).fderiv
  simp_rw [he, sub_apply, smul_apply, smul_eq_mul] at hzero
  rw [integral_sub (pairing_integrable hG f) ((pairing_integrable hG b).const_mul _),
    integral_const_mul] at hzero
  linarith

end CriticalPoint
