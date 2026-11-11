module

public import CriticalPoint.Analysis.PlanarDilationDeterminant
import CriticalPoint.Analysis.CompensatedDeterminantLimit
import CriticalPoint.Analysis.UniformCutoffTranslation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic

/-! Disk localization of the determinant pairing in Proposition 6.8. -/

public noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff
namespace CriticalPoint

private theorem nested_disk_test (n : ℕ) (ψ : TestFunction (dilationDiskOpen n) ℝ ⊤) :
    ∃ χ : TestFunction (dilationDiskOpen n) ℝ ⊤, ∀ x, ψ x * χ x = ψ x := by
  obtain ⟨r, hr, hs⟩ := exists_pos_lt_subset_ball (x := (0 : ℂ))
    (r := (n : ℝ) + 1) (by positivity) (isClosed_tsupport _) ψ.tsupport_subset
  obtain ⟨t, hrt, htn⟩ := exists_between hr.2
  let β : ContDiffBump (0 : ℂ) := ⟨r,t,hr.1,hrt⟩
  refine ⟨⟨β, β.contDiff, β.hasCompactSupport, β.tsupport_eq.le.trans (closedBall_subset_ball htn)⟩, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport (ψ : ℂ → ℝ)
  · change ψ x * β x = _
    rw [β.one_of_mem_closedBall (ball_subset_closedBall (hs hx)), mul_one]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem cutoff_test_memLp {Ω : TopologicalSpace.Opens ℂ} (χ : TestFunction Ω ℝ ⊤)
    {f : ℂ → ℝ} {p : ℝ≥0∞} (hf : MemLp f p (volume.restrict (Ω : Set ℂ))) :
    MemLp (fun x ↦ χ x * f x) p volume := by
  have he : (fun x ↦ χ x * f x) = fun x ↦ χ x * (Ω : Set ℂ).indicator f x := by
    funext x
    by_cases hx : x ∈ (Ω : Set ℂ)
    · simp [hx]
    · simp [hx, χ.zero_on_compl hx]
  rw [he]
  exact (χ.memLp_top (μ := volume)).mul (r := p)
    ((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hf)

private theorem cutoff_pair_weak {Ω : TopologicalSpace.Opens ℂ}
    (χ : TestFunction Ω ℝ ⊤) (f : ℕ → ℂ → ℝ) (a : Lp ℝ 2 (volume.restrict (Ω : Set ℂ)))
    (h : ∀ ξ : Lp ℝ 2 (volume.restrict (Ω : Set ℂ)),
      Tendsto (fun j ↦ ∫ x in (Ω : Set ℂ), f j x * ξ x) atTop
        (𝓝 (∫ x in (Ω : Set ℂ), a x * ξ x))) {g : ℂ → ℝ} (hg : Continuous g) :
    Tendsto (fun j ↦ ∫ x, (χ x * f j x) * g x) atTop (𝓝 (∫ x, (χ x * a x) * g x)) := by
  let v (x : ℂ) := χ x * g x
  have hv : MemLp v 2 (volume.restrict (Ω : Set ℂ)) :=
    (χ.continuous.mul hg).memLp_of_hasCompactSupport χ.hasCompactSupport.mul_right
  have heq (F : ℂ → ℝ) : (∫ x in (Ω : Set ℂ), F x * hv.toLp v x) = ∫ x, (χ x * F x) * g x := by
    calc
      _ = ∫ x in (Ω : Set ℂ), (χ x * F x) * g x := by
        apply integral_congr_ae
        filter_upwards [hv.coeFn_toLp] with x hx
        rw [hx]
        dsimp only [v]
        ring
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by simp [χ.zero_on_compl hx])
  simpa only [heq] using h (hv.toLp v)

private theorem det_zero_of_cutoff_translations (n : ℕ)
    (T : Fin 2 → Fin 2 → ℕ → ℂ → ℝ) (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n))
    (hTm : ∀ i j k, Measurable (T i j k)) (hTb : ∀ i j k x, |T i j k x| ≤ 2)
    (hA : ∀ i j (ξ : Lp ℝ 2 (dilationDiskMeasure n)),
      Tendsto (fun k ↦ ∫ x, T i j k x * ξ x ∂dilationDiskMeasure n) atTop
        (𝓝 (∫ x, A i j x * ξ x ∂dilationDiskMeasure n)))
    (hzero : ∀ k x, Matrix.det (fun i j ↦ T i j k x) = 0)
    (hshift : ∀ χ : Fin 2 → TestFunction (dilationDiskOpen n) ℝ ⊤,
      let F := fun i j k x ↦ χ i x * T i j k x
      ∃ C ≥ (0 : ℝ), ∀ k h, |(∫ x, F 0 0 k x * F 1 1 k (x+h) - F 0 1 k x * F 1 0 k (x+h)) -
        (∫ x, F 0 0 k x * F 1 1 k x - F 0 1 k x * F 1 0 k x)| ≤ C * ‖h‖) :
    ∀ᵐ z ∂dilationDiskMeasure n, Matrix.det (fun i j ↦ A i j z) = 0 := by
  let Ω := dilationDiskOpen n
  let μ := dilationDiskMeasure n
  let : IsFiniteMeasure μ := ⟨by simpa only [μ,dilationDiskMeasure,Measure.restrict_apply_univ] using
    (measure_ball_lt_top (μ := (volume : Measure ℂ)) (x := 0) (r := (n : ℝ) + 1))⟩
  have hTm₂ (i j k) : MemLp (T i j k) 2 μ :=
    MemLp.of_bound (hTm i j k).aestronglyMeasurable 2 (.of_forall (hTb i j k))
  let D := fun x ↦ Matrix.det (fun i j ↦ A i j x)
  have hi : IntegrableOn D (Ω : Set ℂ) := by
    change Integrable D μ
    have eq : D = fun x ↦ A 0 0 x * A 1 1 x - A 0 1 x * A 1 0 x :=
      funext (fun x ↦ Matrix.det_fin_two (fun i j ↦ A i j x))
    rw [eq]
    exact ((Lp.memLp (A 0 0)).integrable_mul (Lp.memLp (A 1 1))).sub
      ((Lp.memLp (A 0 1)).integrable_mul (Lp.memLp (A 1 0)))
  apply (ae_restrict_iff' measurableSet_ball).mpr
  apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
  intro φ hφ hc hs
  let ψ : TestFunction Ω ℝ ⊤ := ⟨φ,hφ,hc,hs⟩
  obtain ⟨θ,hθ⟩ := nested_disk_test n ψ
  let χ (i : Fin 2) := if i = 0 then ψ else θ
  let F (i j : Fin 2) (k : ℕ) (x : ℂ) := χ i x * T i j k x
  let Y (i j : Fin 2) (x : ℂ) := χ i x * A i j x
  let W := fun x ↦ 2 * (|ψ x| + |θ x|)
  have hW : Integrable W := (((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).abs.add
    (θ.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport).abs).const_mul 2)
  have hdom (i j : Fin 2) (k : ℕ) : ∀ᵐ x ∂volume, |F i j k x| ≤ W x := by
    apply Eventually.of_forall
    intro x
    rw [show |F i j k x| = |χ i x| * |T i j k x| from abs_mul ..]
    have hb := mul_le_mul_of_nonneg_left (hTb i j k x) (abs_nonneg (χ i x))
    apply hb.trans
    dsimp only [W,χ]
    split <;> linarith [abs_nonneg (θ x), abs_nonneg (ψ x)]
  have hY (i j) : MemLp (Y i j) 2 volume ∧ Integrable (Y i j) := by
    exact ⟨cutoff_test_memLp (χ i) (Lp.memLp (A i j)), memLp_one_iff_integrable.mp
      (cutoff_test_memLp (χ i) (memLp_one_iff_integrable.mpr
        ((Lp.memLp (A i j)).integrable (by norm_num))))⟩
  obtain ⟨C,hC,htr⟩ := hshift χ
  have H := tendsto_integral_det_of_translation_bound F Y hW
    (fun i j k ↦ cutoff_test_memLp (χ i) (hTm₂ i j k)) hY hdom
    (fun i j g hg _ ↦ cutoff_pair_weak (χ i) (T i j) (A i j) (hA i j) hg) hC htr
  have factor (f : Matrix (Fin 2) (Fin 2) ℝ) (x : ℂ) :
      (χ 0 x * f 0 0) * (χ 1 x * f 1 1) - (χ 0 x * f 0 1) * (χ 1 x * f 1 0) =
        ψ x * Matrix.det f := by
    calc
      _ = (χ 0 x * χ 1 x) * Matrix.det f := by rw [Matrix.det_fin_two]; ring
      _ = _ := by simp [χ, hθ]
  have hpre (k : ℕ) : (∫ x, F 0 0 k x * F 1 1 k x - F 0 1 k x * F 1 0 k x) = 0 := by
    apply integral_eq_zero_of_ae
    exact .of_forall fun x ↦ (factor (fun i j ↦ T i j k x) x).trans (by rw [hzero, mul_zero]; rfl)
  simp only [hpre] at H
  change (∫ x, φ x * D x) = 0
  exact (integral_congr_ae (.of_forall (fun x ↦ (factor (fun i j ↦ A i j x) x).symm))).trans
    (tendsto_nhds_unique H tendsto_const_nhds)

/-- The locally bounded divergence of the weighted complementary tensors preserves
vanishing of their determinant under diskwise weak `L²` convergence. -/
theorem planarDilation_det_ae_of_divergence_bound (n : ℕ) (u : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hu : ∀ k, ContDiff ℝ ∞ (u k))
    (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n))
    (hA : ∀ i j (ξ : Lp ℝ 2 (dilationDiskMeasure n)), Tendsto (fun k ↦
      ∫ x, planarWeightedComplementEntry (u k) (R k) i j x * ξ x ∂dilationDiskMeasure n) atTop
      (𝓝 (∫ x, A i j x * ξ x ∂dilationDiskMeasure n)))
    (d : Fin 2 → ℕ → ℂ → ℝ) (hd : ∀ i k, Integrable (d i k) (dilationDiskMeasure n))
    {B : ℝ} (hdB : ∀ i k, (∫ x, |d i k x| ∂dilationDiskMeasure n) ≤ B)
    (hrow : ∀ i k (ψ : TestFunction (dilationDiskOpen n) ℝ ⊤),
      (∫ x, planarWeightedComplementEntry (u k) (R k) i 0 x * fderiv ℝ (ψ : ℂ → ℝ) x 1 +
        planarWeightedComplementEntry (u k) (R k) i 1 x * fderiv ℝ (ψ : ℂ → ℝ) x Complex.I
          ∂dilationDiskMeasure n) = -(∫ x, d i k x * ψ x ∂dilationDiskMeasure n)) :
    ∀ᵐ z ∂dilationDiskMeasure n, Matrix.det (fun i j ↦ A i j z) = 0 := by
  let T (i j : Fin 2) (k : ℕ) := planarWeightedComplementEntry (u k) (R k) i j
  have hm (i j k) : Measurable (T i j k) := planarWeightedComplementEntry_measurable (hu k) ..
  have hb (i j k x) : |T i j k x| ≤ 2 := planarWeightedComplementEntry_abs_le ..
  exact det_zero_of_cutoff_translations n T A hm hb hA
    (fun k x ↦ (planarWeightedComplementEntry_trace_det (u k) (R k) x).2)
    (fun χ ↦ exists_uniform_cutoff_translation_bound (Ω := dilationDiskOpen n)
      measure_ball_ne_top χ T d hm hb hd hdB hrow)

end CriticalPoint
