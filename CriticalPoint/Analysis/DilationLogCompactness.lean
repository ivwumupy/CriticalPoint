module

public import CriticalPoint.Analysis.WeakGradientDiskCompactness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! Local L¹ compactness on the expanding disks in Proposition 6.8. -/

public section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace CriticalPoint

private theorem compact_closure_of_subsequence {Y : Type*} [MetricSpace Y] (v : ℕ → Y)
    (h : ∀ q : ℕ → ℕ, ∃ (a : Y) (k : ℕ → ℕ), StrictMono k ∧
      Tendsto (v ∘ q ∘ k) atTop (𝓝 a)) : IsCompact (closure (range v)) := by
  classical
  apply isCompact_iff_isSeqCompact.mpr
  intro b hb
  have happ (n : ℕ) : ∃ i, dist (v i) (b n) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hb n) _ (by positivity :
      0 < 1 / ((n : ℝ) + 1))
    exact ⟨i, by simpa only [dist_comm] using hi⟩
  choose q hq using happ
  obtain ⟨a, k, hk, hlim⟩ := h q
  refine ⟨a, isClosed_closure.mem_of_tendsto hlim
    (Eventually.of_forall fun n ↦ subset_closure (mem_range_self _)), k, hk, ?_⟩
  apply hlim.congr_dist
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hq (k n)).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop)

/-- Compactness on each disk, applied to each subsequence, gives one subsequence
converging to the same locally integrable representative on every disk. -/
theorem exists_local_L1_limit_of_disk_extractions (f : ℕ → ℂ → ℝ)
    (hf : ∀ n j : ℕ, IntegrableOn (f j) (ball 0 (n + 1 : ℝ)) volume)
    (hcompact : ∀ (n : ℕ) (q : ℕ → ℕ), ∃ (u : ℂ → ℝ) (k : ℕ → ℕ),
      StrictMono k ∧ IntegrableOn u (ball 0 (n + 1 : ℝ)) volume ∧
        Tendsto (fun i ↦ eLpNorm (f (q (k i)) - u) 1
          (volume.restrict (ball 0 (n + 1 : ℝ)))) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (w : ℂ → ℝ), StrictMono k ∧ ∀ r : ℝ, 0 < r →
      IntegrableOn w (ball 0 r) volume ∧
        Tendsto (fun i ↦ eLpNorm (f (k i) - w) 1 (volume.restrict (ball 0 r))) atTop (𝓝 0) := by
  classical
  let D (n : ℕ) := ball (0 : ℂ) (n + 1 : ℝ)
  let μ (n : ℕ) := volume.restrict (D n)
  let F (n j : ℕ) : ℂ →₁[μ n] ℝ := (hf n j).toL1 (f j)
  have he (n j : ℕ) (u : ℂ →₁[μ n] ℝ) :
      edist (F n j) u = eLpNorm (f j - (u : ℂ → ℝ)) 1 (μ n) := by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hf n j).coeFn_toL1.sub EventuallyEq.rfl)
  let S (n : ℕ) := closure (range (F n))
  have hc (n : ℕ) : IsCompact (S n) := by
    apply compact_closure_of_subsequence
    intro q
    obtain ⟨u, k, hk, hui, hlim⟩ := hcompact n q
    refine ⟨hui.toL1 u, k, hk, ?_⟩
    rw [EMetric.tendsto_nhds]
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj
    change edist (F n (q (k j))) (hui.toL1 u) < ε
    rwa [he, eLpNorm_congr_ae (EventuallyEq.rfl.sub hui.coeFn_toL1)]
  let (n : ℕ) : CompactSpace (S n) := isCompact_iff_compactSpace.mp (hc n)
  let a (j n : ℕ) : S n := ⟨F n j, subset_closure (mem_range_self _)⟩
  obtain ⟨l, k, hk, hl⟩ := CompactSpace.tendsto_subseq a
  let W (n : ℕ) : ℂ → ℝ := ((l n).val : ℂ → ℝ)
  have hlim (n : ℕ) : Tendsto (fun i ↦ eLpNorm (f (k i) - W n) 1 (μ n)) atTop (𝓝 0) := by
    have hn : Tendsto (fun i ↦ F n (k i)) atTop (𝓝 (l n).val) :=
      (continuous_subtype_val.tendsto _).comp (((continuous_apply n).tendsto _).comp hl)
    simpa only [edist_self, he] using hn.edist
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (l n).val) atTop (𝓝 (l n).val))
  have hD {n m : ℕ} (h : n ≤ m) : D n ⊆ D m :=
    ball_subset_ball (show (n : ℝ) + 1 ≤ m + 1 by exact_mod_cast Nat.succ_le_succ h)
  have hsmall {r : ℝ} {n : ℕ} (hs : ball (0 : ℂ) r ⊆ D n) :
      Tendsto (fun i ↦ eLpNorm (f (k i) - W n) 1 (volume.restrict (ball 0 r))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim n) (fun _ ↦ bot_le)
      (fun _ ↦ eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl))
  have hcompat (m n : ℕ) : ∀ᵐ x ∂volume, x ∈ D n → x ∈ D m → W n x = W m x := by
    let z := min n m
    have heq : W n =ᵐ[μ z] W m := tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hsmall (hD (min_le_left n m))))
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hsmall (hD (min_le_right n m))))
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp heq] with x hx hn hm
    apply hx
    change x ∈ D (min n m)
    rcases le_total n m with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hcover (x : ℂ) : ∃ n : ℕ, x ∈ D n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine ⟨n, ?_⟩
    simpa only [D, mem_ball, dist_zero_right] using (hn.trans (lt_add_one (n : ℝ)))
  let w (x : ℂ) := W (hcover x).choose x
  have hW (n : ℕ) : w =ᵐ[μ n] W n := by
    apply (ae_restrict_iff' measurableSet_ball).mpr
    filter_upwards [ae_all_iff.mpr (fun m ↦ hcompat m n)] with x hx hn
    exact (hx _ hn (hcover x).choose_spec).symm
  refine ⟨k, w, hk, fun r _ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have hs : ball (0 : ℂ) r ⊆ D n := ball_subset_ball (hn.trans (le_add_of_nonneg_right zero_le_one))
  have hw : w =ᵐ[volume.restrict (ball 0 r)] W n :=
    ae_restrict_of_ae_restrict_of_subset hs (hW n)
  refine ⟨((L1.integrable_coeFn (l n).val).mono_measure
    (Measure.restrict_mono hs le_rfl)).congr hw.symm, ?_⟩
  exact (hsmall hs).congr (fun _ ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub hw.symm))

/-- Local uniform integral bounds on the functions and their distributional gradients
give strong subsequential convergence in L¹ on every disk (Proposition 6.8). -/
theorem exists_local_L1_limit_of_weak_gradient (f : ℕ → ℂ → ℝ) (G : ℕ → ℂ → ℂ)
    (hloc : ∀ R : ℝ, 0 < R → ∃ A B : ℝ, ∀ j : ℕ,
      IntegrableOn (f j) (ball 0 R) volume ∧ IntegrableOn (G j) (ball 0 R) volume ∧
      (∫ x in ball 0 R, ‖f j x‖) ≤ A ∧ (∫ x in ball 0 R, ‖G j x‖) ≤ B ∧
      ∀ (v : ℂ) (ψ : TestFunction (⟨ball 0 R, isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤),
        (∫ x in ball 0 R, f j x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
          -(∫ x in ball 0 R, inner ℝ (G j x) v * ψ x)) :
    ∃ (k : ℕ → ℕ) (w : ℂ → ℝ), StrictMono k ∧ ∀ r : ℝ, 0 < r →
      IntegrableOn w (ball 0 r) volume ∧
        Tendsto (fun i ↦ eLpNorm (f (k i) - w) 1 (volume.restrict (ball 0 r))) atTop (𝓝 0) := by
  apply exists_local_L1_limit_of_disk_extractions
  · intro n j
    obtain ⟨_, _, h⟩ := hloc (n + 1) (by positivity)
    exact (h j).1
  · intro n q
    obtain ⟨A, B, h⟩ := hloc (n + 2) (by positivity)
    obtain ⟨k, u, hk, hu, hlim⟩ := exists_subseq_tendsto_L1_on_inner_disk (f ∘ q) (G ∘ q)
      (r := n + 1) (R := n + 2) (by positivity) (by linarith)
      (fun j ↦ (h (q j)).1) (fun j ↦ (h (q j)).2.1) (fun j ↦ (h (q j)).2.2.2.2)
      (A := A) (B := B) (fun j ↦ (h (q j)).2.2.1) (fun j ↦ (h (q j)).2.2.2.1)
    exact ⟨u, k, hk, hu, hlim⟩

end CriticalPoint
