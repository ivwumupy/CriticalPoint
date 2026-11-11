module

public import CriticalPoint.Asymptotics.WavelengthGoodCircles
public import CriticalPoint.Analysis.WeakLogEndSystem
import CriticalPoint.Analysis.SmoothL2WeakJet
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! The distributional derivative of the logarithm on the dilation disks of §6.2. -/

public section
open MeasureTheory Metric Filter Set Real
open scoped Topology ContDiff Manifold

namespace CriticalPoint

/-- Smooth positive regularizations recover both sides of the weak derivative
identity for an almost everywhere positive energy with integrable log and log gradient. -/
theorem weakGradient_log_energy_disk {E : ℂ → ℝ} (hE : ContDiff ℝ ∞ E)
    (h0 : ∀ z, 0 ≤ E z) {r : ℝ} (m : ℝ)
    (hp : ∀ᵐ z ∂volume.restrict (ball 0 r), 0 < E z)
    (hv : IntegrableOn (fun z ↦ log (E z)) (ball 0 r))
    (hg : IntegrableOn (fderiv ℝ (fun z ↦ log (E z))) (ball 0 r)) :
    let w := fun z ↦ log (E z) - m
    HasLogEndWeakGradient ⟨ball 0 r, isOpen_ball⟩ w
      (fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ w z)) := by
  intro w v ψ
  let μ : Measure ℂ := volume.restrict (ball 0 r)
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he' (n : ℕ) : e n ≤ 1 := by
    exact (one_div_le_one_div_of_le one_pos (by linarith [Nat.cast_nonneg (α := ℝ) n] :
      1 ≤ (n:ℝ)+1)).trans_eq (by norm_num)
  let f (n : ℕ) := fun z ↦ log (E z + e n) - m
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) := ((hE.add contDiff_const).log
    (fun z ↦ (add_pos_of_nonneg_of_pos (h0 z) (he n)).ne')).sub contDiff_const
  have hsum (z : ℂ) : Tendsto (fun n ↦ E z + e n) atTop (𝓝 (E z)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := E z)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  let d := fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z v
  have hd : Continuous d := (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B,hB⟩ := (ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v).exists_bound_of_continuous hd
  obtain ⟨A,hA⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  let f₁ := fun z ↦ log (E z + 1)
  have hf₁ : Continuous f₁ := (hE.continuous.add continuous_const).log (fun z ↦ by
    change E z + 1 ≠ 0
    linarith [h0 z])
  have hI₁ : Integrable f₁ μ :=
    (hf₁.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set
      ball_subset_closedBall
  have hm : Integrable (fun _ : ℂ ↦ |m|) μ := integrableOn_const measure_ball_ne_top
  have hleft : Tendsto (fun n ↦ ∫ z, f n z * d z ∂μ) atTop (𝓝 (∫ z, w z * d z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z ↦
      (|log (E z)| + |f₁ z| + |m|) * B)
    · exact fun n ↦ ((hf n).continuous.mul hd).aestronglyMeasurable
    · exact ((hv.abs.add hI₁.abs).add hm).mul_const B
    · intro n
      filter_upwards [hp] with z hz
      have hl := log_le_log hz (le_add_of_nonneg_right (he n).le)
      have hu := log_le_log (add_pos hz (he n)) (add_le_add_right (he' n) (E z))
      have hab : |log (E z + e n)| ≤ |log (E z)| + |f₁ z| := by
        apply abs_le.mpr
        exact ⟨by linarith [neg_abs_le (log (E z)), abs_nonneg (f₁ z)],
          by dsimp [f₁]; linarith [le_abs_self (log (E z+1)), abs_nonneg (log (E z))]⟩
      rw [norm_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add_left hab _)) (hB z) (norm_nonneg _)
        (by positivity)
    · filter_upwards [hp] with z hz
      exact (((hsum z).log hz.ne').sub_const m).mul_const _
  let g := fderiv ℝ (fun z ↦ log (E z))
  have hder (n : ℕ) (z : ℂ) :
      fderiv ℝ (f n) z = (E z + e n)⁻¹ • fderiv ℝ E z := by
    change fderiv ℝ (fun z ↦ log (E z + e n) - m) z = _
    rw [fderiv_sub_const, fderiv.log ((hE.differentiable (by simp) z).add_const _)
      (add_pos_of_nonneg_of_pos (h0 z) (he n)).ne', fderiv_add_const]
  have hgw (z : ℂ) : fderiv ℝ w z = g z := fderiv_sub_const _
  have hg' (z : ℂ) (hz : 0 < E z) : g z = (E z)⁻¹ • fderiv ℝ E z :=
    fderiv.log (hE.differentiable (by simp) z) hz.ne'
  have hright : Tendsto (fun n ↦ ∫ z, fderiv ℝ (f n) z v * ψ z ∂μ) atTop
      (𝓝 (∫ z, g z v * ψ z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z ↦ ‖g z‖ * ‖v‖ * A)
    · exact fun n ↦ (((hf n).continuous_fderiv (by simp)).clm_apply continuous_const
        |>.mul ψ.continuous).aestronglyMeasurable
    · exact (hg.norm.mul_const ‖v‖).mul_const A
    · intro n
      filter_upwards [hp] with z hz
      have hnorm : ‖fderiv ℝ (f n) z‖ ≤ ‖g z‖ := by
        rw [hder, hg' z hz, norm_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (add_pos hz (he n)).le),
          Real.norm_of_nonneg (inv_nonneg.mpr hz.le)]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hz (le_add_of_nonneg_right (he n).le))
          (norm_nonneg _)
      rw [norm_mul]
      exact mul_le_mul (((fderiv ℝ (f n) z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))) (hA z) (norm_nonneg _) (by positivity)
    · filter_upwards [hp] with z hz
      simp only [hder, hg' z hz, smul_apply, smul_eq_mul]
      exact (((hsum z).inv₀ hz.ne').mul_const _).mul_const _
  simp only [InnerProductSpace.toDual_symm_apply, hgw]
  exact tendsto_nhds_unique hleft (hright.neg.congr (fun n ↦
    (integral_mul_fderiv_test_on_open (hf n).contDiffOn ψ v).symm))

private theorem integrableOn_dilated_disk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {a r : ℝ} (ha : 0 < a) (hf : IntegrableOn f (ball 0 (a*r))) :
    IntegrableOn (fun z : ℂ ↦ f (a • z)) (ball 0 r) := by
  have hi := (hf.integrable_indicator measurableSet_ball).comp_smul ha.ne'
  apply (integrable_indicator_iff measurableSet_ball).mp
  convert hi using 1
  funext z
  have he : a • z ∈ ball (0 : ℂ) (a*r) ↔ z ∈ ball 0 r := by
    simp [mem_ball, abs_of_pos ha, ha]
  by_cases hz : z ∈ ball (0 : ℂ) r
  · rw [indicator_of_mem hz, indicator_of_mem (he.mpr hz)]
  · rw [indicator_of_notMem hz, indicator_of_notMem (mt he.mp hz)]

namespace SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- Each centered dilation of the true logarithmic energy has its classical
differential as its distributional derivative on every disk. -/
theorem planar_dilation_weak_derivative {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (J : ℂ ≃ₗᵢ[ℝ] Plane)
    (hp : ∀ᵐ z ∂volume, 0 < helmholtzEnergy (U ∘ J) z)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (m : ℝ) :
    let w := fun z ↦ log (helmholtzEnergy (U ∘ J) (a • z)) - m
    IntegrableOn w (ball 0 r) ∧ IntegrableOn (fderiv ℝ w) (ball 0 r) ∧
      HasLogEndWeakGradient ⟨ball 0 r, isOpen_ball⟩ w
        (fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ w z)) := by
  intro w
  let E := helmholtzEnergy (U ∘ J)
  let v := fun z ↦ log (E z)
  have hV := hU.comp J.toContinuousLinearEquiv.contDiff
  have hE : ContDiff ℝ ∞ E := by
    have hg := ((InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff.comp
      (hV.fderiv_right (m := ∞) (by simp))).norm_sq ℝ
    apply (hV.pow 2).add
    simpa only [Function.comp_def, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hg
  have hn (z : ℂ) : 0 ≤ E z := by dsimp [E, helmholtzEnergy]; positivity
  obtain ⟨C,hb⟩ := s.wavelength_log_disk_bounds hφ hU hu hd hdd J (fun _ _ ↦ ae_restrict_of_ae hp)
  let t := a*r/2
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨hv, hF, _⟩ := hb t ht
  change IntegrableOn v (ball 0 (2*t)) at hv
  change IntegrableOn (fun z ↦ |v z - diskMean v (2*t)| + t*‖fderiv ℝ v z‖)
    (ball 0 (2*t)) at hF
  rw [show 2*t = a*r by dsimp [t]; ring] at hv hF
  have hmeas : AEStronglyMeasurable (fderiv ℝ v) (volume.restrict (ball 0 (a*r))) := by
    have hme : Measurable (fun z ↦ (E z)⁻¹ • fderiv ℝ E z) :=
      hE.continuous.measurable.inv.smul (hE.continuous_fderiv (by simp)).measurable
    apply hme.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_of_ae hp] with z hz
    exact (fderiv.log (hE.differentiable (by simp) z) hz.ne').symm
  have hg : IntegrableOn (fderiv ℝ v) (ball 0 (a*r)) := by
    apply (hF.const_mul t⁻¹).mono' hmeas
    filter_upwards with z
    calc
      ‖fderiv ℝ v z‖ = t⁻¹ * (t * ‖fderiv ℝ v z‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (inv_nonneg.mpr ht.le)
  have hW := integrableOn_dilated_disk ha hv
  have hD (z : ℂ) : fderiv ℝ w z = a • fderiv ℝ v (a • z) := by
    change fderiv ℝ (fun z ↦ v (a • z) - m) z = _
    rw [fderiv_sub_const, fderiv_comp_smul]
  have hgw : IntegrableOn (fderiv ℝ w) (ball 0 r) := by
    rw [funext hD]
    exact (integrableOn_dilated_disk ha hg).smul a
  refine ⟨hW.sub (integrableOn_const measure_ball_ne_top), hgw, ?_⟩
  apply weakGradient_log_energy_disk (hE.comp (contDiff_id.const_smul a))
    (fun z ↦ hn (a • z)) m (ae_restrict_of_ae ((Measure.quasiMeasurePreserving_smul
      (volume : Measure ℂ) ha.ne').ae hp)) hW
  change IntegrableOn (fderiv ℝ (fun z : ℂ ↦ v (a • z))) (ball 0 r)
  have heq : fderiv ℝ w = fderiv ℝ (fun z : ℂ ↦ v (a • z)) := funext
    (fun z ↦ fderiv_sub_const (𝕜 := ℝ) (x := z) m)
  rwa [← heq]

end SphereWavelengthSequence
end CriticalPoint
