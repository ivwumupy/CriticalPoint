module

public import CriticalPoint.Asymptotics.WavelengthEnergyIdentity
public import CriticalPoint.Geometry.WavelengthVolume
public import CriticalPoint.Geometry.FiniteCriticalLorentzianBound
import Mathlib.Tactic

/-! The localized Lorentzian estimate used in Propositions 6.2 and 6.3. -/

public section

open Bundle Filter Set MeasureTheory Metric
open scoped Manifold ContDiff

namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- On every fixed wavelength disk the Lorentzian bound is uniform in the index,
the regularization, the center of the weight, and the disk radius. -/
theorem exists_uniform_disk_lorentzian_bound :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, ∀ᶠ j in atTop, ∀ ε > 0, ∀ m : ℝ, ∀ H > 0,
      let v := regularizedLogEnergy (s.u j) (s.lam j) ε ∘ s.chart j
      (∫ x in ball 0 R, ‖fderiv ℝ v x‖ ^ 2 / (H ^ 2 + (v x - m) ^ 2)) ≤
        K * Real.pi / H := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolume g
  let K := 4 * Real.pi * (s.N : ℝ) + 2 * ∫ x : M, |gaussianCurvature x| ∂μ
  have hK : 0 ≤ K := add_nonneg (by positivity)
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _))
  refine ⟨K + 1, by linarith, fun R ↦ ?_⟩
  filter_upwards [s.eventually_norm_fderiv_pullback_sq, s.eventually_integral_wavelength_disk R,
    s.eigenvalue_limit.eventually_gt_atTop 0, s.domains R] with j hder hvol hlam hdom
  intro ε hε m H hH
  let f := regularizedLogEnergy (s.u j) (s.lam j) ε
  let W := regularizedLogEnergyGradient (s.u j) (s.lam j) ε
  let d (x : M) := H ^ 2 + (f x - m) ^ 2
  let F (x : M) := W x ^ 2 / d x
  have hf := regularizedLogEnergy_contMDiff _ (s.eigen j).1 _ _ hlam.le hε
  have hd : Continuous d := continuous_const.add ((hf.continuous.sub continuous_const).pow 2)
  have hden (x : M) : 0 < d x := by dsimp [d]; positivity
  have hw : MemLp W 2 μ := memLp_regularizedLogEnergyGradient g _ (s.eigen j).1 _ _
    hlam.le hε 2
  have hFs : AEStronglyMeasurable F μ :=
    ((hw.aestronglyMeasurable.aemeasurable.pow_const 2).div hd.measurable.aemeasurable).aestronglyMeasurable
  have hWint := (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hw
  have hFin : Integrable F μ := by
    apply (hWint.div_const (H ^ 2)).mono' hFs
    filter_upwards [] with x
    change |W x ^ 2 / d x| ≤ W x ^ 2 / H ^ 2
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hden x).le)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hH)
      (le_add_of_nonneg_right (sq_nonneg _))
  have hFi := (hvol F hFin.integrableOn.aestronglyMeasurable).2.mp hFin.integrableOn
  have hv := hvol F hFin.integrableOn.aestronglyMeasurable
  have hsurface : (∫ x, F x ∂μ) ≤ K * Real.pi / H :=
    integral_regularizedLogEnergyGradient_shifted_le_of_energy_estimate g (s.u j) (s.lam j)
      (s.eigen j) hlam.le K (fun G hG hG₀ c hc hGc ↦
        integral_weighted_energy_le_of_finite_criticalSet g _ _ (s.eigen j) s.N (s.count j)
          G hG hG₀ c hc hGc) ε hε H hH m
  change (∫ x in ball 0 R, ‖fderiv ℝ (f ∘ s.chart j) x‖ ^ 2 / d (s.chart j x)) ≤ _
  have hcmp : ∀ᵐ x ∂volume.restrict (ball (0 : Plane) R),
      ‖fderiv ℝ (f ∘ s.chart j) x‖ ^ 2 / d (s.chart j x) ≤
        (s.ρ j x / s.lam j) * F (s.chart j x) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with x hx
    rw [hder f hf x (hdom (ball_subset_closedBall hx))]
    dsimp only [F]
    rw [mul_div_assoc]
    gcongr
    · exact div_nonneg (s.factor_pos j x).le hlam.le
    · exact norm_gradient_regularizedLogEnergy_le _ (s.eigen j).1 _ _ hlam.le hε _
  have hi : IntegrableOn (fun x ↦ ‖fderiv ℝ (f ∘ s.chart j) x‖ ^ 2 / d (s.chart j x))
      (ball 0 R) := by
    refine hFi.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_ball) ?_
    · intro x hx
      have hx' := hdom (ball_subset_closedBall hx)
      have hs := (((hf.comp_contMDiffOn (s.chart j).contMDiffOn).contDiffOn x hx').contDiffAt
        ((s.chart j).open_source.mem_nhds hx'))
      exact (hs.continuousAt_fderiv (by simp)).norm.continuousWithinAt.pow 2 |>.div
        (hd.continuousAt.comp ((s.chart j).contMDiffOn.continuousOn.continuousAt
          ((s.chart j).open_source.mem_nhds hx'))).continuousWithinAt (hden _).ne'
    · filter_upwards [hcmp] with x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hden _).le)] using hx
  calc
    _ ≤ ∫ x in ball 0 R, (s.ρ j x / s.lam j) * F (s.chart j x) := integral_mono_ae hi hFi hcmp
    _ = _ := hv.1.symm
    _ ≤ ∫ x, F x ∂μ := setIntegral_le_integral hFin
      (Eventually.of_forall fun x ↦ div_nonneg (sq_nonneg _) (hden x).le)
    _ ≤ _ := hsurface.trans (by gcongr; linarith)

end CriticalPoint.SphereWavelengthSequence
