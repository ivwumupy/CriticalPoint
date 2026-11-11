module

public import CriticalPoint.Analysis.SmoothWeakJetGluing
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

/-! Weak compactness of uniformly bounded local Sobolev jets and smoothness of their limits. -/

public section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal ContDiff
noncomputable section

namespace CriticalPoint

private instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

section Measure
variable {E : Type*} [MeasurableSpace E]

private theorem weakLp_subseq {μ : Measure E} [IsSeparable μ]
    (w : ℕ → Lp ℝ 2 μ) (C : ℝ) (hb : ∀ j, ‖w j‖ ≤ C) :
    ∃ (d : Lp ℝ 2 μ) (φ : ℕ → ℕ), ‖d‖ ≤ C ∧ StrictMono φ ∧
      ∀ t : Lp ℝ 2 μ, Tendsto (fun j ↦ inner ℝ (w (φ j)) t) atTop (𝓝 (inner ℝ d t)) := by
  let D := InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)
  let f (j : ℕ) := StrongDual.toWeakDual (D (w j))
  have hball (j : ℕ) : f j ∈ WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual ℝ (Lp ℝ 2 μ)) C := by
    change dist (D (w j)) 0 ≤ C
    simpa [D] using hb j
  obtain ⟨L, hL, φ, hφ, hlim⟩ := (WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 μ) 0 C)
    |>.subseq_of_frequently_in (Eventually.of_forall hball).frequently
  let d := D.symm (WeakDual.toStrongDual L)
  refine ⟨d, φ, ?_, hφ, fun t ↦ ?_⟩
  · change dist (WeakDual.toStrongDual L) 0 ≤ C at hL
    simpa [d] using hL
  · have hid : inner ℝ d t = L t := InnerProductSpace.toDual_symm_apply
    rw [hid]
    exact ((WeakDual.eval_continuous t).tendsto _).comp hlim

private theorem inner_toLp {μ : Measure E} (f h : E → ℝ)
    (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    inner ℝ (hf.toLp f) (hh.toLp h) = ∫ y, f y * h y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with y hy hz
  simp [hy, hz, mul_comm, RCLike.inner_apply]

end Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1200000 in
private theorem exists_weakJet_subseq (U : TopologicalSpace.Opens E) (n : ℕ)
    {f : ℕ → E → ℝ} {C : ℝ} (hj : ∀ j, HasL2WeakJet U n (f j) C) :
    ∃ (u : E → ℝ) (φ : ℕ → ℕ) (h : HasL2WeakJet U n u C), StrictMono φ ∧
      ∀ t : Lp ℝ 2 ((volume : Measure E).restrict (U : Set E)), Tendsto
        (fun j ↦ inner ℝ ((hj (φ j)).memLp.toLp (f (φ j))) t) atTop
          (𝓝 (inner ℝ (h.memLp.toLp u) t)) := by
  let μ := (volume : Measure E).restrict U
  have hC := (hj 0).nonneg
  let w (j : ℕ) : Lp ℝ 2 μ := (hj j).memLp.toLp (f j)
  obtain ⟨d, φ, hd, hφ, hlim⟩ := weakLp_subseq w C (fun j ↦ by
    rw [Lp.norm_toLp]
    simpa [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hj j).norm_le)
  have hnorm : eLpNorm (d : E → ℝ) 2 μ ≤ ENNReal.ofReal C := by
    simpa only [ofReal_norm, Lp.enorm_def] using ENNReal.ofReal_le_ofReal hd
  suffices hh : HasL2WeakJet U n (d : E → ℝ) C by
    exact ⟨d, φ, hh, hφ, by simpa using hlim⟩
  cases n with
  | zero => exact ⟨hC, Lp.memLp d, hnorm⟩
  | succ n =>
    choose D hD hweak using fun j ↦ (hj j).2.2.2
    have hsub (i : Fin (Module.finrank ℝ E)) := exists_weakJet_subseq U n
      (fun j ↦ hD (φ j) i)
    choose v m hv hm hvlim using hsub
    refine ⟨hC, Lp.memLp d, hnorm, v, hv, ?_⟩
    intro i ψ
    let a := stdOrthonormalBasis ℝ E i
    let η (x : E) := fderiv ℝ (ψ : E → ℝ) x a
    have hη : MemLp η 2 μ := ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := a))).memLp_of_hasCompactSupport
        ((ψ.hasCompactSupport.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℝ ↦ A a) (by simp))
    have hψ : MemLp (ψ : E → ℝ) 2 μ := ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
    have hleft := (hlim (hη.toLp η)).comp (hm i).tendsto_atTop
    have hright := (hvlim i (hψ.toLp ψ)).neg
    have hdint : inner ℝ d (hη.toLp η) = ∫ x in U, d x * η x := by
      simpa using inner_toLp _ _ (Lp.memLp d) hη
    rw [hdint] at hleft
    rw [inner_toLp _ _ (hv i).memLp hψ] at hright
    apply tendsto_nhds_unique hleft
    apply hright.congr'
    filter_upwards [] with j
    change -(inner ℝ ((hD (φ (m i j)) i).memLp.toLp _) (hψ.toLp ψ)) =
      inner ℝ ((hj (φ (m i j))).memLp.toLp _) (hη.toLp η)
    rw [inner_toLp, inner_toLp]
    exact (hweak (φ (m i j)) i ψ).symm
termination_by n

/-- An eventual common bound on the weak jets of a sequence passes to its
strong (L²) limit with the same constant. -/
theorem hasL2WeakJet_of_tendsto_eLpNorm (U : TopologicalSpace.Opens E) (n : ℕ)
    {f : ℕ → E → ℝ} {u : E → ℝ} {C : ℝ}
    (hu : MemLp u 2 (volume.restrict U))
    (hj : ∀ᶠ j in atTop, HasL2WeakJet U n (f j) C)
    (hlim : Tendsto (fun j ↦ eLpNorm (f j - u) 2 (volume.restrict U)) atTop (𝓝 0)) :
    HasL2WeakJet U n u C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hj
  let m (j : ℕ) := j + N
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat N
  have h (j : ℕ) : HasL2WeakJet U n (f (m j)) C := hN _ (Nat.le_add_left ..)
  obtain ⟨v, φ, hv, hφ, hweak⟩ := exists_weakJet_subseq U n h
  let μ := (volume : Measure E).restrict (U : Set E)
  let w (j : ℕ) : Lp ℝ 2 μ := (h (φ j)).memLp.toLp (f (m (φ j)))
  have hw : Tendsto w atTop (𝓝 (hu.toLp u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have he := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp
      (hlim.comp (hm.comp hφ.tendsto_atTop))
    convert he using 1
    · funext j
      change ‖(h (φ j)).memLp.toLp _ - hu.toLp u‖ = _
      rw [← MemLp.toLp_sub, Lp.norm_toLp]
      rfl
    · simp
  have heq : hu.toLp u = hv.memLp.toLp v := by
    apply ext_inner_right ℝ
    intro t
    exact tendsto_nhds_unique (hw.inner (𝕜 := ℝ) (tendsto_const_nhds (x := t))) (hweak t)
  apply hv.congr
  exact hv.memLp.coeFn_toLp.symm.trans (heq ▸ hu.coeFn_toLp)

/-- A continuous function with local weak jets of all orders agrees pointwise
with its smooth Sobolev representative. -/
theorem contDiffOn_of_continuousOn_of_all_weakJets (U : TopologicalSpace.Opens E)
    {u : E → ℝ} (hc : ContinuousOn u U)
    (hjets : ∀ n : ℕ, ∃ C : ℝ, HasL2WeakJet U n u C) :
    ContDiffOn ℝ ∞ u (U : Set E) := by
  obtain ⟨v, hv, he⟩ := exists_smoothOn_ae_eq_of_all_order_weak_jets hjets
  exact hv.congr (volume.eqOn_open_of_ae_eq he.symm U.isOpen hc hv.continuousOn)

end CriticalPoint
