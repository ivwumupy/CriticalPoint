module

public import CriticalPoint.Analysis.PlanarDilationDeterminant
import Mathlib.Tactic

/-! Small-speed sets in the planar Helmholtz moment argument of Proposition 6.8. -/

public section
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff

namespace CriticalPoint

private noncomputable abbrev sineMoment (k : ℕ) :=
  ∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1))

private theorem sineMoment_tendsto_zero : Tendsto sineMoment atTop (𝓝 0) := by
  have hb (k : ℕ) : sineMoment k ^ 2 * ((k : ℝ) + 1) ≤ 1 := by
    induction k with
    | zero => norm_num [sineMoment]
    | succ k ih =>
      have h := mul_le_mul_of_nonneg_right ih (sq_nonneg (2 * ((k : ℝ) + 1)))
      have hc : (2*(k : ℝ)+1)^2 * ((k : ℝ)+2) ≤ ((k : ℝ)+1)*(2*((k : ℝ)+1))^2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h' := mul_le_mul_of_nonneg_left hc (sq_nonneg (sineMoment k))
      simp only [sineMoment, Finset.prod_range_succ, Nat.cast_succ, mul_pow, div_pow]
      change sineMoment k ^ 2 * (_ / _) * _ ≤ _
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [h',h]
  apply squeeze_zero (f := sineMoment) (g := fun k : ℕ ↦ Real.sqrt (1/((k:ℝ)+1))) (fun k ↦ Finset.prod_nonneg (fun _ _ ↦ by positivity))
    (fun k ↦ Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity : 0 < (k : ℝ)+1)).mpr (hb k)))
  simpa only [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- On each fixed disk the normalized speed ratio spends arbitrarily little
area below a sufficiently small positive threshold. A cutoff equal to one on
the disk allows the power moment tests to control the whole disk. -/
theorem planarHelmholtz_small_speed (n : ℕ) (u : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hu : ∀ l, ContDiff ℝ ∞ (u l)) (hR : ∀ l, 0 < R l) (hTop : Tendsto R atTop atTop)
    (hEq : ∀ l x, -Laplacian.laplacian (u l) x = (R l)^2 * u l x)
    (hpos : ∀ l, ∀ᵐ x ∂volume, 0 < (R l)^2 * (u l x)^2 + ‖fderiv ℝ (u l) x‖^2)
    (hlog : ∀ ψ : TestFunction (dilationDiskOpen (n+1)) ℝ ⊤, ∃ C : ℝ, ∀ l,
      let E (x : ℂ) := (R l)^2 * (u l x)^2 + ‖fderiv ℝ (u l) x‖^2
      let L (x : ℂ) := |ψ x| * ‖fderiv ℝ (fun y ↦ Real.log (E y)) x‖
      Integrable L ∧ (∫ x, L x) ≤ C) :
    ∀ η > 0, ∃ δ > 0, ∀ᶠ l in atTop, (dilationDiskMeasure n).real
      {z | ‖fderiv ℝ (u l) z‖ / Real.sqrt ((R l)^2 * (u l z)^2 + ‖fderiv ℝ (u l) z‖^2) < δ} < η := by
  let β : ContDiffBump (0 : ℂ) := ⟨(n:ℝ)+1, (n:ℝ)+3/2, by positivity, by linarith⟩
  let ψ : TestFunction (dilationDiskOpen (n+1)) ℝ ⊤ :=
    ⟨β, β.contDiff, β.hasCompactSupport, by
      rw [β.tsupport_eq]
      apply closedBall_subset_ball
      change (n:ℝ)+3/2 < ((n+1:ℕ):ℝ)+1
      push_cast
      linarith⟩
  obtain ⟨C,hC⟩ := hlog ψ
  let P (l : ℕ) (z : ℂ) := (R l)^2 * (u l z)^2
  let K (l : ℕ) (z : ℂ) := ‖fderiv ℝ (u l) z‖^2
  let E (l : ℕ) (z : ℂ) := P l z + K l z
  let t (l : ℕ) (z : ℂ) := P l z / E l z
  let w (l : ℕ) (z : ℂ) := ‖fderiv ℝ (u l) z‖ / Real.sqrt (E l z)
  have hcP (l) : Continuous (P l) := continuous_const.mul ((hu l).continuous.pow 2)
  have hcE (l) : Continuous (E l) := (hcP l).add (((hu l).continuous_fderiv (by simp)).norm.pow 2)
  have ht (l) : Measurable (t l) := (hcP l).measurable.div (hcE l).measurable
  have hw (l) : Measurable (w l) := ((hu l).continuous_fderiv (by simp)).norm.measurable.div
    (Real.continuous_sqrt.comp (hcE l)).measurable
  have ht0 (l z) : 0 ≤ t l z := by dsimp [t,E,P,K]; positivity
  have ht1 (l z) : t l z ≤ 1 := by
    by_cases hz : E l z = 0
    · simp [t,hz]
    · have hpos' : 0 < E l z := lt_of_le_of_ne (by dsimp [E,P,K]; positivity) (Ne.symm hz)
      exact (div_le_one hpos').mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hm (k : ℕ) : Tendsto (fun l ↦ ∫ z, β z * (t l z)^k) atTop
      (𝓝 (sineMoment k * ∫ z, β z)) :=
    tendsto_planar_helmholtz_moments u R hu hR hTop hEq hpos ψ ψ.contDiff ψ.hasCompactSupport C hC k
  intro η hη
  have htarget : Tendsto (fun k ↦ sineMoment k * ∫ z, β z) atTop (𝓝 0) := by
    simpa using sineMoment_tendsto_zero.mul_const (∫ z, β z)
  obtain ⟨k,hk⟩ := (htarget.eventually (gt_mem_nhds (half_pos hη))).exists
  have hd : Tendsto (fun d : ℝ ↦ (1-d^2)^k) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun d : ℝ ↦ (1-d^2)^k) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  have hd1 : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨δ,hδ,hδ1,hcut⟩ := (eventually_mem_nhdsWithin.and (hd1.and (hd.eventually
    (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))))).exists
  have hδ' : 0 < δ := hδ
  refine ⟨δ,hδ', ?_⟩
  filter_upwards [(hm k).eventually (gt_mem_nhds hk)] with l hl
  let S := {z | w l z < δ}
  let D := ball (0:ℂ) ((n:ℝ)+1)
  have hS : MeasurableSet S := measurableSet_lt (hw l) measurable_const
  have hI : Integrable (fun z ↦ β z * (t l z)^k) := by
    apply (β.continuous.integrable_of_hasCompactSupport β.hasCompactSupport).mul_bdd
      ((ht l).pow_const k).aestronglyMeasurable
    exact .of_forall fun z ↦ (abs_of_nonneg (pow_nonneg (ht0 l z) _)).le.trans
      (pow_le_one₀ (ht0 l z) (ht1 l z))
  have hs : ∀ᵐ z ∂volume.restrict (S ∩ D), (1/2:ℝ) ≤ β z * (t l z)^k := by
    filter_upwards [ae_restrict_mem (hS.inter measurableSet_ball), ae_restrict_of_ae (hpos l)]
      with z hz hEz
    have hβ : β z = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hz.2)
    have hwt : (w l z)^2 + t l z = 1 := by
      change 0 < E l z at hEz
      dsimp only [w,t]; rw [div_pow, Real.sq_sqrt hEz.le, ← add_div]
      rw [show ‖fderiv ℝ (u l) z‖^2 + P l z = E l z from add_comm .., div_self hEz.ne']
    have hw0 : 0 ≤ w l z := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    have hcomp : 1-δ^2 ≤ t l z := by nlinarith [sq_le_sq' (by linarith : -δ ≤ w l z) hz.1.le]
    rw [hβ, one_mul]
    exact hcut.le.trans (pow_le_pow_left₀ (by nlinarith [mul_self_le_mul_self hδ'.le hδ1.le] : 0 ≤ 1-δ^2) hcomp _)
  have hle := integral_mono_ae (integrableOn_const (μ := volume) (s := S ∩ D)
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne) hI.integrableOn hs
  rw [setIntegral_const, smul_eq_mul] at hle
  have htot := setIntegral_le_integral (s := S ∩ D) hI (.of_forall fun z ↦
    mul_nonneg β.nonneg (pow_nonneg (ht0 l z) k))
  change (dilationDiskMeasure n).real S < η
  rw [Measure.real, Measure.restrict_apply hS]
  change volume.real (S ∩ D) < η
  linarith

end CriticalPoint
