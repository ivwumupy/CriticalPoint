module

public import CriticalPoint.Analysis.LogarithmicProjectionResidue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Length at a logarithmic end (Proposition 5.5).
The line element exp(ψ(z)) |dz| / |z-p| controls the oscillation of
log |z-p|, uniformly in the shape of the curve. -/

public section
open Filter Set MeasureTheory Complex
open scoped Topology ContDiff ComplexConjugate
namespace CriticalPoint

/-- On a compact parameter interval the length in a logarithmic end bounds
the absolute change of log radius, multiplied by the lower conformal factor. -/
theorem log_radius_change_le_conformal_length
    (γ : ℝ → ℂ) (p : ℂ) (ψ : ℂ → ℝ) {a b m : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 γ t)
    (hne : ∀ t ∈ Icc a b, γ t ≠ p)
    (hψ : ContinuousOn (ψ ∘ γ) (Icc a b))
    (hm : ∀ t ∈ Icc a b, m ≤ ψ (γ t)) :
    Real.exp m * |Real.log ‖γ b - p‖ - Real.log ‖γ a - p‖| ≤
      ∫ t in a..b, Real.exp (ψ (γ t)) * ‖deriv γ t‖ / ‖γ t - p‖ := by
  let D (t : ℝ) := inner ℝ ((conj (γ t - p))⁻¹) (deriv γ t)
  have hder (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun t ↦ Real.log ‖γ t - p‖) (D t) t := by
    exact (hasFDerivAt_log_norm_complex (sub_ne_zero.mpr (hne t ht))).comp_hasDerivAt t
      (((hγ t ht).differentiableAt (by simp)).hasDerivAt.sub_const p)
  have hc : ContinuousOn γ (Icc a b) := fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn (deriv γ) (Icc a b) := by
    intro t ht
    simpa only [fderiv_apply_one_eq_deriv] using
      ((hγ t ht).continuousAt_fderiv (by simp)).clm_apply
        (continuousAt_const (y := (1 : ℝ))) |>.continuousWithinAt
  have hn (t : ℝ) (ht : t ∈ Icc a b) : ‖γ t - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne t ht))
  have hDc : ContinuousOn D (Icc a b) := by
    apply ContinuousOn.inner
    · apply ContinuousOn.inv₀
      · exact conjCLE.continuous.comp_continuousOn (hc.sub continuousOn_const)
      · intro t ht
        exact (map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr (hne t ht))
    · exact hv
  have hlen : ContinuousOn (fun t ↦ Real.exp (ψ (γ t)) * ‖deriv γ t‖ / ‖γ t - p‖) (Icc a b) :=
    (hψ.rexp.mul hv.norm).div (hc.sub continuousOn_const).norm hn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (by simpa only [uIcc_of_le hab] using hder)
    ((hDc.mono (by rw [uIcc_of_le hab])).intervalIntegrable)
  rw [← hFTC]
  calc
    _ ≤ Real.exp m * (∫ t in a..b, |D t|) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hab) (Real.exp_pos _).le
    _ = ∫ t in a..b, Real.exp m * |D t| := (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab
        (((continuousOn_const.mul hDc.abs).mono (by rw [uIcc_of_le hab])).intervalIntegrable)
        ((hlen.mono (by rw [uIcc_of_le hab])).intervalIntegrable)
      intro t ht
      have h := abs_real_inner_le_norm ((conj (γ t - p))⁻¹) (deriv γ t)
      simp only [norm_inv, Complex.norm_conj] at h
      change Real.exp m * |inner ℝ _ _| ≤ _
      calc
        _ ≤ Real.exp (ψ (γ t)) * (‖γ t - p‖⁻¹ * ‖deriv γ t‖) := by
          gcongr
          exact hm t ht
        _ = _ := by ring

/-- A C¹ path tending to the puncture has infinite length for the line
element exp(ψ)|dz|/|z-p|. The regularity assumptions are confined to the
portion of the end traversed by the path. -/
theorem tendsto_conformal_length_at_logarithmic_end
    (γ : ℝ → ℂ) (p : ℂ) (ψ : ℂ → ℝ) {a b m : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Ico a b, ContDiffAt ℝ 1 γ t)
    (hne : ∀ t ∈ Ico a b, γ t ≠ p)
    (hψ : ContinuousOn (ψ ∘ γ) (Ico a b))
    (hm : ∀ t ∈ Ico a b, m ≤ ψ (γ t)) (hp : Tendsto γ (𝓝[<] b) (𝓝 p)) :
    Tendsto (fun t ↦ ∫ s in a..t, Real.exp (ψ (γ s)) * ‖deriv γ s‖ / ‖γ s - p‖)
      (𝓝[<] b) atTop := by
  have hI : ∀ᶠ t in 𝓝[<] b, t ∈ Ico a b := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hab), self_mem_nhdsWithin]
      with t ht ht' using ⟨ht.le, ht'⟩
  have hn : Tendsto (fun t ↦ ‖γ t - p‖) (𝓝[<] b) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hI.mono fun t ht ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hne t ht))⟩
    simpa using (hp.sub (tendsto_const_nhds (x := p))).norm
  have hlog := Real.tendsto_log_nhdsGT_zero.comp hn
  apply tendsto_atTop.2
  intro B
  filter_upwards [hI, hlog.eventually (eventually_le_atBot (Real.log ‖γ a - p‖ - B / Real.exp m))]
    with t ht hsmall
  have hs : Icc a t ⊆ Ico a b := fun s hx ↦ ⟨hx.1, hx.2.trans_lt ht.2⟩
  have hl := log_radius_change_le_conformal_length γ p ψ ht.1
    (fun s hx ↦ hγ s (hs hx)) (fun s hx ↦ hne s (hs hx)) (hψ.mono hs) (fun s hx ↦ hm s (hs hx))
  apply le_trans _ hl
  rw [← div_le_iff₀' (Real.exp_pos m)]
  exact le_trans (by dsimp at hsmall; linarith) (neg_le_abs _)

/-- For the logarithm in Proposition 5.5, the metric speed is
exp(w(γ(t))) times the Euclidean speed. Continuity of the remainder on
the closed path image gives the lower bound, including at the endpoint. -/
theorem tendsto_length_of_logarithmic_expansion
    (γ : ℝ → ℂ) (p : ℂ) (w ψ : ℂ → ℝ) {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Ico a b, ContDiffAt ℝ 1 γ t)
    (hc : ContinuousOn γ (Icc a b)) (hp : γ b = p)
    (hne : ∀ t ∈ Ico a b, γ t ≠ p)
    (hψ : ContinuousOn ψ (γ '' Icc a b))
    (hw : ∀ t ∈ Ico a b, w (γ t) = -Real.log ‖γ t - p‖ + ψ (γ t)) :
    Tendsto (fun t ↦ ∫ s in a..t, Real.exp (w (γ s)) * ‖deriv γ s‖)
      (𝓝[<] b) atTop := by
  have hpc := hψ.comp hc (mapsTo_image γ _)
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hpc
  have hlim : Tendsto γ (𝓝[<] b) (𝓝 p) := by
    rw [← hp]
    apply (hc b (right_mem_Icc.mpr hab.le)).tendsto.mono_left
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hab), self_mem_nhdsWithin]
      with t ht ht' using ⟨ht.le, le_of_lt ht'⟩
  apply (tendsto_conformal_length_at_logarithmic_end γ p ψ hab hγ hne
    (hpc.mono Ico_subset_Icc_self) (fun t ht ↦ isMinOn_iff.mp hs t (Ico_subset_Icc_self ht))
    hlim).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hab), self_mem_nhdsWithin] with t ht htb
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le ht.le] at hy
  have hy' : y ∈ Ico a b := ⟨hy.1, hy.2.trans_lt htb⟩
  change Real.exp (ψ (γ y)) * ‖deriv γ y‖ / ‖γ y - p‖ = Real.exp (w (γ y)) * ‖deriv γ y‖
  rw [hw y hy', Real.exp_add, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr (hne y hy')))]
  ring

end CriticalPoint
