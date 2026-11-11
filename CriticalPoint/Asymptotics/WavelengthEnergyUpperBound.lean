module

public import CriticalPoint.Asymptotics.WavelengthLogEnergyBound
public import CriticalPoint.Analysis.LaplacianDiskSubmean
import Mathlib.Tactic

/-! Local upper bounds for the normalized energy in Proposition 6.4. -/

@[expose] public noncomputable section
open Bundle Filter Metric Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {g : SmoothMetric M} (s : SphereWavelengthSequence g)

def rescaledEnergy (j : ℕ) (x : Plane) : ℝ :=
  s.rescaled j x ^ 2 + ‖fderiv ℝ (s.rescaled j) x‖ ^ 2 / s.ρ j x

theorem rescaledEnergy_nonneg (j : ℕ) (x : Plane) : 0 ≤ s.rescaledEnergy j x :=
  add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (s.factor_pos j x).le)

/-- The scalar energy is smooth on the wavelength chart, including the critical set. -/
theorem eventually_rescaledEnergy_smooth :
    ∀ᶠ j in atTop, ContDiffOn ℝ ∞ (s.rescaledEnergy j) (s.chart j).source := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  filter_upwards [s.eventually_rescaled_energy] with j hj
  exact (contDiffOn_const.mul (((energy_contMDiff _ (s.eigen j).1 (s.lam j)).comp_contMDiffOn
    (s.chart j).contMDiffOn).contDiffOn)).congr hj

/-- The normalized unit-disk integral bounds the mean of the positive regularization
`log(1 + E)`, independently of the wavelength. -/
theorem eventually_integral_unit_logEnergy_le :
    ∀ᶠ j in atTop, (∫ x in ball (0 : Plane) 1, Real.log (s.rescaledEnergy j x + 1)) ≤ 2 := by
  filter_upwards [s.normalization, s.domains 1, s.eventually_rescaledEnergy_smooth,
    Metric.tendstoUniformlyOn_iff.mp (s.factor_limit 1) (1/2) (by norm_num)] with j hn hd hs hρ
  let K := closedBall (0 : Plane) 1
  let E := s.rescaledEnergy j
  have hρhalf (x : Plane) (hx : x ∈ K) : 1/2 ≤ s.ρ j x := by
    have h := hρ x hx
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.2]
  have hc := hs.continuousOn.mono hd
  have hρc := (s.factor_smooth j).continuousOn.mono hd
  have hlog : ContinuousOn (fun x ↦ Real.log (E x + 1)) K :=
    (hc.add continuousOn_const).log (fun x _ ↦ (by linarith [s.rescaledEnergy_nonneg j x] : 0 < E x + 1).ne')
  have hEc : ContinuousOn (fun x ↦ s.ρ j x * E x) K := hρc.mul hc
  have hEi : IntegrableOn (fun x ↦ s.ρ j x * E x) (ball 0 1) volume :=
    (hEc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hid (x : Plane) : s.ρ j x * E x =
      s.ρ j x * s.rescaled j x ^ 2 + ‖fderiv ℝ (s.rescaled j) x‖ ^ 2 := by
    dsimp only [E, rescaledEnergy]
    field_simp [(s.factor_pos j x).ne']
  have he : (∫ x in ball (0 : Plane) 1, s.ρ j x * E x) = 1 := by
    simp_rw [hid]
    exact hn
  calc
    _ ≤ ∫ x in ball (0 : Plane) 1, 2 * (s.ρ j x * E x) := by
      apply setIntegral_mono_on ((hlog.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall) (hEi.const_mul 2) measurableSet_ball
      intro x hx
      have hnn := s.rescaledEnergy_nonneg j x
      have hl := Real.log_le_sub_one_of_pos (show 0 < E x + 1 by linarith)
      nlinarith only [hl, mul_le_mul_of_nonneg_right (hρhalf x (ball_subset_closedBall hx)) hnn]
    _ = 2 := by rw [integral_const_mul, he, mul_one]

variable [CompactSpace M] [T2Space M]

/-- The normalization and (6.2) alone bound the energy on the half-unit disk. -/
theorem eventually_rescaledEnergy_le_half_disk :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ x ∈ closedBall (0 : Plane) (1/2), s.rescaledEnergy j x ≤ C := by
  let r : ℝ := 1/2
  have hr : 0 < r := by norm_num [r]
  refine ⟨Real.exp (2 / (Real.pi * r ^ 2) + 2 * r ^ 2 / 8), ?_⟩
  filter_upwards [s.eventually_laplacian_log_rescaledEnergy_ge 1 1 zero_lt_one,
    s.eventually_integral_unit_logEnergy_le, s.eventually_rescaledEnergy_smooth, s.domains 1]
    with j hΔ hint hs hd
  let f := fun x ↦ Real.log (s.rescaledEnergy j x + 1)
  have hpos (x : Plane) : 0 < s.rescaledEnergy j x + 1 := by linarith [s.rescaledEnergy_nonneg j x]
  have hf : ContDiffOn ℝ ∞ f (s.chart j).source :=
    (hs.add contDiffOn_const).log (fun x _ ↦ (hpos x).ne')
  intro x hx
  have hsub : closedBall x r ⊆ closedBall 0 1 := by
    intro y hy
    exact (dist_triangle y x 0).trans ((add_le_add (show dist y x ≤ r from hy)
      (show dist x 0 ≤ 1/2 from hx)).trans_eq (by norm_num [r]))
  have hsub' : ball x r ⊆ ball 0 1 := by
    intro y hy
    exact (dist_triangle y x 0).trans_lt ((add_lt_add_of_lt_of_le (show dist y x < r from hy)
      (show dist x 0 ≤ 1/2 from hx)).trans_eq (by norm_num [r]))
  have hm := plane_disk_submean_of_laplacian_ge hr (s.chart j).open_source (hsub.trans hd) hf
    (C := 2) (fun y hy ↦ by
      have hb := hΔ 1 zero_lt_one y (hsub (ball_subset_closedBall hy))
      change -(1 + 1) ≤ Laplacian.laplacian f y at hb
      linarith)
  have hi : IntegrableOn f (ball 0 1) volume :=
    ((hf.continuousOn.mono hd).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hle := setIntegral_mono_set hi
    (Eventually.of_forall fun z ↦ Real.log_nonneg (by linarith [s.rescaledEnergy_nonneg j z] :
      1 ≤ s.rescaledEnergy j z + 1)) (Eventually.of_forall hsub')
  have he := Real.exp_le_exp.mpr (hm.trans (add_le_add_left
    (div_le_div_of_nonneg_right (hle.trans hint) (by positivity : 0 ≤ Real.pi * r ^ 2)) _))
  change Real.exp (Real.log (s.rescaledEnergy j x + 1)) ≤ _ at he
  rw [Real.exp_log (hpos x)] at he
  linarith

/-- The unit-disk normalization controls the additive constant left by a centered
oscillation estimate on a larger disk. -/
private theorem integral_le_of_anchored_oscillation {f : Plane → ℝ} {R m A : ℝ}
    (hR : 1 ≤ R) (hf : IntegrableOn f (ball 0 R)) (hunit : (∫ x in ball 0 1, f x) ≤ 2)
    (hosc : (∫ x in ball 0 R, |f x - m|) ≤ A) :
    (∫ x in ball 0 R, f x) ≤ A + volume.real (ball (0 : Plane) R) *
      ((2 + A) / volume.real (ball (0 : Plane) 1)) := by
  let D := ball (0 : Plane) R
  let B := ball (0 : Plane) 1
  have hBD : B ⊆ D := ball_subset_ball hR
  have hc : IntegrableOn (fun _ : Plane ↦ m) D := integrableOn_const measure_ball_ne_top
  have hoscInt : IntegrableOn (fun x ↦ |f x - m|) D volume := (hf.sub hc).abs
  have hloc : (∫ x in B, |f x - m|) ≤ A :=
    (setIntegral_mono_set hoscInt (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall hBD)).trans hosc
  have harea : 0 < volume.real B :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_ne_top
  have hm : m ≤ (2 + A) / volume.real B := by
    have hh := integral_mono (hc.mono_set hBD)
      ((hf.mono_set hBD).add (hoscInt.mono_set hBD))
      (fun x ↦ show m ≤ f x + |f x - m| by linarith [neg_abs_le (f x - m)])
    simp only [Pi.add_apply] at hh
    rw [show (∫ _ in B, m) = volume.real B * m by simp [smul_eq_mul],
      integral_add (hf.mono_set hBD) (hoscInt.mono_set hBD)] at hh
    apply (le_div_iff₀ harea).mpr
    linarith [mul_comm m (volume.real B)]
  have hh := integral_mono hf (hoscInt.add hc)
    (fun x ↦ show f x ≤ |f x - m| + m by linarith [le_abs_self (f x - m)])
  simp only [Pi.add_apply] at hh
  rw [integral_add hoscInt hc] at hh
  exact hh.trans (add_le_add hosc (by
    simpa [setIntegral_const, smul_eq_mul] using
      (mul_le_mul_of_nonneg_left hm (show 0 ≤ volume.real D from ENNReal.toReal_nonneg))))

/-- Proposition 6.4 from the centered disk estimates of Proposition 6.3. Only the
positive regularization `log(E+1)` is needed to obtain the upper bound for E. -/
theorem eventually_rescaledEnergy_le_of_oscillation
    (hosc : ∀ R : ℝ, 1 ≤ R → ∃ A : ℝ, ∀ᶠ j in atTop, ∃ m : ℝ,
      (∫ y in ball (0 : Plane) R, |Real.log (s.rescaledEnergy j y + 1) - m|) ≤ A)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ x ∈ closedBall (0 : Plane) R, s.rescaledEnergy j x ≤ C := by
  let T := R + 1
  let D := ball (0 : Plane) T
  have hT : 1 ≤ T := by dsimp [T]; linarith
  obtain ⟨A, ha⟩ := hosc T hT
  let C := A + volume.real D * ((2 + A) / volume.real (ball (0 : Plane) 1))
  refine ⟨Real.exp (C / Real.pi + 2 / 8), ?_⟩
  filter_upwards [s.eventually_laplacian_log_rescaledEnergy_ge T 1 zero_lt_one, ha,
    s.eventually_integral_unit_logEnergy_le, s.eventually_rescaledEnergy_smooth, s.domains T]
    with j hΔ ⟨m, hm⟩ hunit hs hd
  let f := fun y ↦ Real.log (s.rescaledEnergy j y + 1)
  have hpos (y : Plane) : 0 < s.rescaledEnergy j y + 1 := by linarith [s.rescaledEnergy_nonneg j y]
  have hf : ContDiffOn ℝ ∞ f (s.chart j).source :=
    (hs.add contDiffOn_const).log fun y _ ↦ (hpos y).ne'
  have hi : IntegrableOn f D :=
    ((hf.continuousOn.mono hd).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have htotal := integral_le_of_anchored_oscillation hT hi hunit hm
  intro x hx
  have hclosed : closedBall x 1 ⊆ closedBall 0 T := fun y hy ↦
    (dist_triangle y x 0).trans ((add_le_add (show dist y x ≤ 1 from hy)
      (show dist x 0 ≤ R from hx)).trans_eq (add_comm 1 R))
  have hopen : ball x 1 ⊆ D := fun y hy ↦
    (dist_triangle y x 0).trans_lt ((add_lt_add_of_lt_of_le (show dist y x < 1 from hy)
      (show dist x 0 ≤ R from hx)).trans_eq (add_comm 1 R))
  have hmean := plane_disk_submean_of_laplacian_ge zero_lt_one (s.chart j).open_source
    (hclosed.trans hd) hf (C := 2) (fun y hy ↦ by
      have h := hΔ 1 zero_lt_one y (hclosed (ball_subset_closedBall hy))
      change -(1 + 1) ≤ Laplacian.laplacian f y at h
      linarith)
  have hle := setIntegral_mono_set hi (Eventually.of_forall fun z ↦ Real.log_nonneg
    (by linarith [s.rescaledEnergy_nonneg j z] : 1 ≤ s.rescaledEnergy j z + 1))
    (Eventually.of_forall hopen)
  simp only [one_pow, mul_one] at hmean
  have h := Real.exp_le_exp.mpr (hmean.trans (add_le_add_left
    (div_le_div_of_nonneg_right (hle.trans htotal) Real.pi_pos.le) _))
  change Real.exp (Real.log (s.rescaledEnergy j x + 1)) ≤ Real.exp (C / Real.pi + 2 / 8) at h
  rw [Real.exp_log (hpos x)] at h
  linarith

end CriticalPoint.SphereWavelengthSequence
