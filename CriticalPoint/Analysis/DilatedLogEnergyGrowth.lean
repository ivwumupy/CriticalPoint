module

public import CriticalPoint.Analysis.PlanarProjectionRepresentatives
public import CriticalPoint.Analysis.LogarithmicMeanGrowth

/-! Passage from the local projection limits of §6.2 to the growth bound (6.8). -/

public section
open Filter Metric Set MeasureTheory InnerProductSpace
open scoped Topology
namespace CriticalPoint

/-- A single containing disk suffices to compare the two means in (6.7).
The tensor fields in its weak projection balance may therefore be chosen
separately for each sequence of radii. -/
theorem diskMean_growth_of_two_disk_dilation_balances {v : ℂ → ℝ}
    (hv : ∀ r > 0, IntegrableOn v (ball 0 r) volume)
    (hseq : ∀ R : ℕ → ℝ, (∀ j, 1 ≤ R j) → Tendsto R atTop atTop →
      ∃ (k : ℕ → ℕ) (w a b : ℂ → ℝ) (G : ℂ → ℂ), StrictMono k ∧
        (∀ r ∈ Ioc (0 : ℝ) 2, IntegrableOn w (ball 0 r) volume ∧ Tendsto (fun i ↦ eLpNorm
          ((fun z : ℂ ↦ v (R (k i) • z) - diskMean v (R (k i))) - w) 1
          (volume.restrict (ball 0 r))) atTop (𝓝 0)) ∧
        WeakLogEndSystem ⟨ball 0 3, isOpen_ball⟩ w a b G 0 ∧
        ∃ C : ℝ, ∀ m : ℕ, 0 < m →
          IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball 0 3 ∩ {x | |w x| < (m : ℝ)}) ∧
          (∫ x in ball 0 3 ∩ {x | |w x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ)) :
    (∀ δ > 0, ∀ᶠ r in atTop, diskMean v (2 * r) - diskMean v r ≤ δ) ∧
    ∀ ε > 0, ∃ C : ℝ, ∀ r ≥ 1, diskMean v r ≤ C + ε * Real.log r := by
  apply diskMean_growth_of_two_disk_log_pole_limits hv
  intro R hR
  let R' (j : ℕ) := max (R j) 1
  have heq : R =ᶠ[atTop] R' :=
    (hR.eventually (eventually_ge_atTop 1)).mono fun j hj ↦ (max_eq_left hj).symm
  obtain ⟨k, w, a, b, G, hk, hlim, d, C, hC⟩ :=
    hseq R' (fun j ↦ le_max_right ..) (hR.congr' heq)
  obtain ⟨W, D, hW, hD, hhar, hp⟩ := exists_log_pole_representative_on_two_disk d hC
  refine ⟨k, W, D, hk, ?_, hD.inter_of_left _, hhar, hp⟩
  intro r hr
  have he : W =ᵐ[volume.restrict (ball 0 r)] w := ae_restrict_of_ae hW
  refine ⟨(hlim r hr).1.congr he.symm, (hlim r hr).2.congr' ?_⟩
  filter_upwards [hk.tendsto_atTop.eventually heq] with j hj
  rw [hj]
  exact eLpNorm_congr_ae (EventuallyEq.rfl.sub he.symm)

/-- The weak projection balances on every disk determine the sign and multiplicity of
the logarithmic poles. Their smooth representative can be used in the same L¹ limit. -/
theorem diskMean_growth_of_dilation_balances {v : ℂ → ℝ}
    (hv : ∀ r > 0, IntegrableOn v (ball 0 r) volume)
    (hseq : ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
      ∃ (k : ℕ → ℕ) (w a b : ℂ → ℝ) (G : ℂ → ℂ), StrictMono k ∧
        (∀ r > 0, IntegrableOn w (ball 0 r) volume ∧ Tendsto (fun i ↦ eLpNorm
          ((fun z : ℂ ↦ v (R (k i) • z) - diskMean v (R (k i))) - w) 1
          (volume.restrict (ball 0 r))) atTop (𝓝 0)) ∧
        (∀ r > 0, WeakLogEndSystem ⟨ball 0 r, isOpen_ball⟩ w a b G 0) ∧
        ∀ r > 0, ∃ C : ℝ, ∀ m : ℕ, 0 < m →
          IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball 0 r ∩ {x | |w x| < (m : ℝ)}) ∧
          (∫ x in ball 0 r ∩ {x | |w x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ)) :
    (∀ δ > 0, ∀ᶠ r in atTop, diskMean v (2 * r) - diskMean v r ≤ δ) ∧
    ∀ ε > 0, ∃ C : ℝ, ∀ r ≥ 1, diskMean v r ≤ C + ε * Real.log r := by
  apply diskMean_growth_of_two_disk_dilation_balances hv
  intro R _ hR
  obtain ⟨k, w, a, b, G, hk, hlim, d, hE⟩ := hseq R hR
  exact ⟨k, w, a, b, G, hk, fun r hr ↦ hlim r hr.1, d 3 (by norm_num), hE 3 (by norm_num)⟩

end CriticalPoint
