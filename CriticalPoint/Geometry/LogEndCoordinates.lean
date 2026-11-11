module

public import CriticalPoint.Geometry.HarmonicFlatChart
public import CriticalPoint.Geometry.LogEndCylinder
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Holomorphic normalization of the logarithmic end in Proposition 5.5. -/

public section
open Complex Metric Set InnerProductSpace
open scoped Topology
namespace CriticalPoint

/-- Near the puncture the logarithmic conformal metric is the pullback of
the cylindrical metric by a holomorphic coordinate fixing the puncture. -/
theorem exists_log_end_coordinate {ψ : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hψ : HarmonicOnNhd ψ (ball 0 r)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, 0 ∈ e.source ∧ e 0 = 0 ∧ e.source ⊆ ball 0 r ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      (∀ z ∈ e.source, deriv e z ≠ 0) ∧
      ∀ z ∈ e.source, z ≠ 0 →
        -Real.log ‖z‖ + ψ z = ψ 0 + Real.log ‖deriv e z‖ - Real.log ‖e z‖ := by
  obtain ⟨F, hF, hRe⟩ := hψ.exists_analyticOnNhd_ball_re_eq
  let B (z : ℂ) := exp (F z - F 0)
  have hB : DifferentiableOn ℂ B (ball 0 r) :=
    fun z hz ↦ (((hF z hz).differentiableAt.sub_const (F 0)).cexp).differentiableWithinAt
  have hG := (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hr))).mpr hB
  obtain ⟨H, hH0, hH⟩ := hG.isExactOn_ball.with_val_at 0 0
  let f (z : ℂ) := z * exp (H z)
  have hB0 : B 0 = 1 := by simp [B]
  have hf (z : ℂ) (hz : z ∈ ball 0 r) : HasDerivAt f (exp (H z) * B z) z := by
    have hdiv : z * dslope B 0 z = B z - 1 := by
      simpa [hB0] using sub_smul_dslope B 0 z
    convert (hasDerivAt_id z).mul (hH z hz).cexp using 1
    · rfl
    change exp (H z) * B z = 1 * exp (H z) + z * (exp (H z) * dslope B 0 z)
    linear_combination exp (H z) * (-hdiv)
  have haf : AnalyticOnNhd ℂ f (ball 0 r) := DifferentiableOn.analyticOnNhd
    (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt) isOpen_ball
  have hder (z : ℂ) (hz : z ∈ ball 0 r) : deriv f z ≠ 0 := by
    rw [(hf z hz).deriv]
    exact mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
  have hz0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  let h := (haf 0 hz0).hasStrictDerivAt.hasStrictFDerivAt_equiv (hder 0 hz0)
  let e := (h.toOpenPartialHomeomorph f).restrOpen (ball 0 r) isOpen_ball
  have he : (e : ℂ → ℂ) = f := rfl
  have hdom : e.source ⊆ ball 0 r := inter_subset_right
  refine ⟨e, ⟨h.mem_toOpenPartialHomeomorph_source, hz0⟩, by simp [he, f],
    hdom, he ▸ haf.mono hdom, ?_, fun z hz ↦ hder z (hdom hz), ?_⟩
  · intro y hy
    let z := e.symm y
    have hz := hdom (e.map_target hy)
    have ha := (haf z hz).analyticAt_localInverse (hder z hz)
    have hl := (haf z hz).hasStrictDerivAt.eventually_left_inverse (hder z hz)
    have hfy : f z = y := e.right_inv hy
    rw [hfy] at ha
    apply ha.congr
    filter_upwards [(e.continuousAt_symm hy).tendsto.eventually hl, e.open_target.mem_nhds hy]
      with t ht hty
    change _ = e.symm t
    have heq : f (e.symm t) = t := e.right_inv hty
    simpa only [heq] using ht
  · intro z hz hn
    rw [he, (hf z (hdom hz)).deriv]
    simp only [f, B, norm_mul, norm_exp, Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),
      Real.log_mul (norm_ne_zero_iff.mpr hn) (Real.exp_ne_zero _), Real.log_exp, sub_re,
      hRe (hdom hz), hRe hz0]
    ring

/-- A whole punctured neighborhood has flat charts of a common positive
radius, with the prescribed conformal logarithm on every chart source. -/
theorem exists_uniform_log_end_charts {ψ : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hψ : HarmonicOnNhd ψ (ball 0 r)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ ball (0 : ℂ) δ, a ≠ 0 →
      ∃ c : OpenPartialHomeomorph ℂ ℂ, a ∈ c.source ∧ c a = 0 ∧
        c.target = ball 0 (Real.exp (ψ 0) / 2) ∧ c.source ⊆ ball 0 r \ {0} ∧
        AnalyticOnNhd ℂ c c.source ∧ AnalyticOnNhd ℂ c.symm c.target ∧
        ∀ z ∈ c.source, ‖deriv c z‖ = Real.exp (-Real.log ‖z‖ + ψ z) := by
  obtain ⟨e, he0, he, hdom, ha, hai, hder, hlog⟩ := exists_log_end_coordinate hr hψ
  obtain ⟨t, ht, hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (he ▸ e.map_source he0))
  have htend : Filter.Tendsto e (𝓝 0) (𝓝 0) := by
    simpa only [he] using (e.continuousAt he0).tendsto
  have hsmall : ∀ᶠ a in 𝓝 (0 : ℂ), e a ∈ ball 0 (t / Real.exp (1/2)) :=
    htend.eventually (ball_mem_nhds 0 (div_pos ht (Real.exp_pos _)))
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (e.open_source.mem_nhds he0) hsmall)
  refine ⟨δ, hδ, fun a hδa hna ↦ ?_⟩
  obtain ⟨hsa, hta⟩ := hnear hδa
  have hne : e a ≠ 0 := fun h ↦ hna (e.injOn hsa he0 (h.trans he.symm))
  obtain ⟨d, hd, hd0, htarget, hdsub, hda, hdai, hdder⟩ :=
    exists_cylinder_end_chart (Real.exp_pos (ψ 0)) hne
      ((lt_div_iff₀ (Real.exp_pos _)).mp (mem_ball_zero_iff.mp hta)).le
  refine ⟨e.trans d, ⟨hsa, hd⟩, hd0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_target, inter_eq_left.mpr, htarget]
    exact fun y hy ↦ hsub (hdsub (d.map_target hy)).1
  · intro z hz
    refine ⟨hdom hz.1, fun h ↦ (hdsub hz.2).2 ?_⟩
    change e z = 0
    exact (congrArg (fun w ↦ e w) (show z = 0 from h)).trans he
  · intro z hz
    exact (hda _ hz.2).comp (ha _ hz.1)
  · intro y hy
    exact (hai _ hy.2).comp (hdai _ hy.1)
  · intro z hz
    have hn : z ≠ 0 := by
      intro heq
      exact (hdsub hz.2).2 (heq ▸ he)
    have henz : e z ≠ 0 := (hdsub hz.2).2
    change ‖deriv (d ∘ e) z‖ = _
    have hchain := (hdder (e z) hz.2).comp z (ha z hz.1).differentiableAt.hasDerivAt
    rw [hchain.deriv, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), hlog z hz.1 hn, Real.exp_sub, Real.exp_add,
      Real.exp_log (norm_pos_iff.mpr (hder z hz.1)), Real.exp_log (norm_pos_iff.mpr henz)]
    ring

end CriticalPoint
