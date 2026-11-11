module

public import CriticalPoint.Defs
public import CriticalPoint.Analysis.AELimitIntegrableL1
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Fatou transfer of the weighted wavelength estimate (6.4). -/

public section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace CriticalPoint

/-- The weighted energy integral of the planar limit satisfies the same bound as the
integrals over the expanding wavelength disks. The quotient is zero at critical points. -/
theorem planar_weighted_energy_fatou {E U : Plane → ℝ} {Ej Uj ρ : ℕ → Plane → ℝ}
    {w : ℝ → ℝ} (hw : Continuous w) (hwpos : ∀ x, 0 ≤ w x)
    (hE : ContDiff ℝ 1 E) (hU : ContDiff ℝ 1 U)
    (he : ∀ x, Tendsto (fun n ↦ Ej n x) atTop (𝓝 (E x)))
    (hde : ∀ x, Tendsto (fun n ↦ fderiv ℝ (Ej n) x) atTop (𝓝 (fderiv ℝ E x)))
    (hdu : ∀ x, Tendsto (fun n ↦ fderiv ℝ (Uj n) x) atTop (𝓝 (fderiv ℝ U x)))
    (hρ : ∀ x, Tendsto (fun n ↦ ρ n x) atTop (𝓝 1)) (hρpos : ∀ n x, 0 ≤ ρ n x)
    {C : ℝ}
    (hbound : ∀ R : ℕ, ∀ᶠ n in atTop,
      let g := fun x ↦ ρ n x * w (Ej n x) * ‖fderiv ℝ (Ej n) x‖ ^ 2 / ‖fderiv ℝ (Uj n) x‖ ^ 2
      IntegrableOn g (ball (0 : Plane) R) ∧ (∫ x in ball (0 : Plane) R, g x) ≤ C) :
    let G := fun x ↦ w (E x) * ‖fderiv ℝ E x‖ ^ 2 / ‖fderiv ℝ U x‖ ^ 2
    Integrable G ∧ (∫ x, G x) ≤ C := by
  classical
  let G := fun x ↦ w (E x) * ‖fderiv ℝ E x‖ ^ 2 / ‖fderiv ℝ U x‖ ^ 2
  let g (n : ℕ) := fun x ↦ ρ n x * w (Ej n x) * ‖fderiv ℝ (Ej n) x‖ ^ 2 /
    ‖fderiv ℝ (Uj n) x‖ ^ 2
  let D (n : ℕ) := ball (0 : Plane) n
  let S := {x : Plane | fderiv ℝ U x ≠ 0}
  have hS : MeasurableSet S :=
    (isOpen_ne_fun (hU.continuous_fderiv (by simp)) continuous_const).measurableSet
  have hGmeas : Measurable G := (((hw.comp hE.continuous).measurable).mul
    ((hE.continuous_fderiv (by simp)).norm.pow 2).measurable).div
      ((hU.continuous_fderiv (by simp)).norm.pow 2).measurable
  have hGpos (x) : 0 ≤ G x := div_nonneg (mul_nonneg (hwpos _) (sq_nonneg _)) (sq_nonneg _)
  have hgpos (n x) : 0 ≤ g n x :=
    div_nonneg (mul_nonneg (mul_nonneg (hρpos ..) (hwpos _)) (sq_nonneg _)) (sq_nonneg _)
  have hnorm (x) : ‖G x‖ = G x := Real.norm_of_nonneg (hGpos x)
  have hdisk (R : ℕ) : IntegrableOn G (D R) ∧ (∫ x in D R, G x) ≤ C := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hbound R)
    let a (n : ℕ) := S.indicator (g (n + k))
    have hgood (n : ℕ) := hk (n + k) (by omega)
    have hi (n : ℕ) : IntegrableOn (a n) (D R) := (hgood n).1.indicator hS
    have hle (n : ℕ) (x : Plane) : ‖a n x‖ ≤ g (n + k) x := by
      by_cases hx : x ∈ S
      · simp [a, indicator_of_mem hx, Real.norm_of_nonneg (hgpos _ _)]
      · simpa only [a, indicator_of_notMem hx, norm_zero] using hgpos (n+k) x
    have ha : ∀ x, Tendsto (fun n ↦ a n x) atTop (𝓝 (G x)) := by
      intro x
      by_cases hx : x ∈ S
      · have hlim := (((hρ x).mul ((hw.tendsto _).comp (he x))).mul ((hde x).norm.pow 2)).div
          ((hdu x).norm.pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
        simpa only [a, g, G, indicator_of_mem hx, one_mul, Function.comp_def, Pi.div_apply] using
          hlim.comp (tendsto_add_atTop_nat k)
      · have hz : fderiv ℝ U x = 0 := not_not.mp hx
        simp [a, indicator_of_notMem hx, G, hz]
    have hh := integrable_of_ae_tendsto_uniform_integral_norm_bound hi
      (fun n ↦ (integral_mono (hi n).norm (hgood n).1 (hle n)).trans (hgood n).2)
      (Eventually.of_forall ha) hGmeas.aestronglyMeasurable
    exact ⟨hh.1, by simpa only [hnorm] using hh.2⟩
  have hi (n : ℕ) : Integrable ((D n).indicator G) := (hdisk n).1.integrable_indicator measurableSet_ball
  have hnormI (n : ℕ) (x : Plane) : ‖(D n).indicator G x‖ = (D n).indicator G x :=
    Real.norm_of_nonneg (indicator_nonneg (fun y _ ↦ hGpos y) _)
  have hlim (x : Plane) : Tendsto (fun n ↦ (D n).indicator G x) atTop (𝓝 (G x)) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (dist x 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (indicator_of_mem (show x ∈ D n from hk.trans_le (by exact_mod_cast hn)) G).symm
  have hboundI (n : ℕ) : (∫ x, ‖(D n).indicator G x‖) ≤ C := by
    simp_rw [hnormI]
    rw [integral_indicator (show MeasurableSet (D n) from measurableSet_ball)]
    exact (hdisk n).2
  have hh := integrable_of_ae_tendsto_uniform_integral_norm_bound hi hboundI
    (Eventually.of_forall hlim) hGmeas.aestronglyMeasurable
  simpa only [hnorm] using hh

end CriticalPoint
