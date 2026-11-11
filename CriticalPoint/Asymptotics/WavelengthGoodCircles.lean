module

public import CriticalPoint.Asymptotics.PlanarDilationTruncatedEnergy
public import CriticalPoint.Analysis.AnnularEnergyCircle
public import CriticalPoint.Analysis.RegularizedLogMean
public import CriticalPoint.Analysis.HelmholtzEnergyDilation
import Mathlib.Tactic

/-! The logarithmic disk bounds of Proposition 6.7 and the good circles of Lemma 7.1. -/

public section
open MeasureTheory Metric Filter Set Real
open scoped Topology ContDiff Manifold Pointwise ENNReal

namespace CriticalPoint

private theorem average_eq_diskMean (v : ℂ → ℝ) {r : ℝ} (hr : 0 < r) :
    (⨍ z in ball (0 : ℂ) r, v z) = diskMean v r := by
  rw [setAverage_eq, diskMean_eq_integral, smul_eq_mul, ← div_eq_inv_mul]
  congr 1
  simp [Measure.real, ENNReal.toReal_ofReal hr.le, mul_comm]

private theorem regularized_mean_converges {E : ℂ → ℝ} (hE : Continuous E)
    (h0 : ∀ z, 0 ≤ E z) {r : ℝ} (hr : 0 < r)
    (hp : ∀ᵐ z ∂volume.restrict (ball 0 r), 0 < E z) {C : ℝ}
    (hb : ∀ ε > 0, let v := fun z ↦ log (E z + ε)
      (∫ z in ball 0 r, |v z - diskMean v r|) ≤ C) :
    IntegrableOn (fun z ↦ log (E z)) (ball 0 r) ∧
      Tendsto (fun n : ℕ ↦ diskMean (fun z ↦ log (E z + 1 / ((n : ℝ) + 1))) r)
        atTop (𝓝 (diskMean (fun z ↦ log (E z)) r)) := by
  let D := ball (0 : ℂ) r
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hE.continuousOn
  let A := fun z ↦ min (E z) B
  have heq (z : ℂ) (hz : z ∈ D) : A z = E z := min_eq_left
    ((le_abs_self (E z)).trans (hB z (ball_subset_closedBall hz)))
  have hae : A =ᵐ[μ] E := (ae_restrict_mem measurableSet_ball).mono heq
  obtain ⟨y, hy, hpy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0 : ℂ) hr).ne' hp
  have hB₀ := (h0 y).trans ((le_abs_self (E y)).trans (hB y (ball_subset_closedBall hy)))
  let S := D ∩ {z | E y / 2 < E z}
  have hs : IsOpen S := isOpen_ball.inter (isOpen_lt continuous_const hE)
  have hsp : 0 < μ.real S := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [show μ S = volume S by
      rw [Measure.restrict_apply hs.measurableSet, inter_eq_left.mpr inter_subset_left]]
    exact hs.measure_ne_zero volume ⟨y, hy, half_lt_self hpy⟩
  let e (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he' (n : ℕ) : e n ≤ 1 := by
    dsimp [e]
    exact one_div_le_one_div_of_le one_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) |>.trans_eq (by norm_num)
  have hmean (ε : ℝ) : (⨍ z, log (A z + ε) ∂μ) = diskMean (fun z ↦ log (E z + ε)) r :=
    (average_congr (hae.mono fun z h ↦ congrArg (fun t ↦ log (t + ε)) h)).trans
      (average_eq_diskMean _ hr)
  obtain ⟨hi, ht⟩ := integrable_log_of_uniform_centered_regularizations μ
    (E := A) (hE.measurable.min measurable_const) (fun z ↦ le_min (h0 z) hB₀)
    (by filter_upwards [hae, hp] with z hz hz'; simpa only [hz] using hz') (fun _ ↦ min_le_right ..) hs.measurableSet hsp
    (half_pos hpy) (fun z hz ↦ by rw [heq z hz.1]; exact hz.2.le)
    he he' tendsto_one_div_add_atTop_nhds_zero_nat (C := C) (fun n ↦ by
      rw [hmean, integral_congr_ae (hae.mono (fun z h ↦ congrArg
        (fun t ↦ |log (t + e n) - diskMean (fun w ↦ log (E w + e n)) r|) h))]
      exact hb _ (he n))
  have hlog := hae.mono fun z h ↦ congrArg log h
  refine ⟨hi.congr hlog, ?_⟩
  simpa only [hmean, average_congr hlog, average_eq_diskMean _ hr, e, μ, D] using ht

private theorem integral_dilated (v : ℂ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ z in ball (0 : ℂ) 1, v (a • z)) = (a^2)⁻¹ * ∫ z in ball (0 : ℂ) a, v z := by
  rw [Measure.setIntegral_comp_smul_of_pos volume v _ ha, Complex.finrank_real_complex,
    _root_.smul_ball ha.ne', smul_zero, Real.norm_eq_abs, abs_of_pos ha, mul_one, smul_eq_mul]

theorem unit_average_dilated_eq_diskMean (v : ℂ → ℝ) {a : ℝ} (ha : 0 < a) :
    (⨍ z in ball (0 : ℂ) 1, v (a • z)) = diskMean v a := by
  rw [setAverage_eq, show volume.real (ball (0 : ℂ) 1) = π by simp [Measure.real],
    smul_eq_mul, integral_dilated _ ha, diskMean_eq_integral]
  field_simp

namespace SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

private theorem regularized_disk_bound {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (J : ℂ ≃ₗᵢ[ℝ] Plane) :
    ∃ B : ℝ, ∀ a > (0 : ℝ), ∀ ε > 0, let f := fun z ↦ log (helmholtzEnergy (U ∘ J) z + ε)
      (∫ z in ball 0 a, |f z - diskMean f a|) ≤ B * a^2 ∧
      (∫ z in ball 0 a, ‖fderiv ℝ f z‖) ≤ B * a := by
  obtain ⟨B, hb⟩ := s.planar_regularized_dilation_local_bounds hφ hU hu hd hdd 1 le_rfl
  refine ⟨B, fun a ha ε hε ↦ ?_⟩
  let f := fun z ↦ log (helmholtzEnergy (U ∘ J) z + ε)
  let V := fun x : Plane ↦ log (U (a • x)^2 + ‖fderiv ℝ U (a • x)‖^2 + ε)
  have hV : V ∘ J = fun z : ℂ ↦ f (a • z) := by
    funext z
    have hder : fderiv ℝ (U ∘ J) (a • z) =
        (fderiv ℝ U (J (a • z))).comp (J : ℂ →L[ℝ] Plane) :=
      J.toContinuousLinearEquiv.comp_right_fderiv
    simp only [V, f, helmholtzEnergy, Function.comp_apply, hder,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, J.map_smul]
  have hpre : J ⁻¹' ball (0 : Plane) 1 = ball (0 : ℂ) 1 := by ext; simp [mem_ball]
  have hmp : MeasurePreserving J (volume.restrict (ball (0 : ℂ) 1))
      (volume.restrict (ball (0 : Plane) 1)) := by
    rw [← hpre]
    exact J.measurePreserving.restrict_preimage measurableSet_ball
  have hmass : volume.real (ball (0 : ℂ) 1) = volume.real (ball (0 : Plane) 1) := by
    unfold Measure.real
    rw [← hpre]
    congr 1
    exact J.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet
  have hm : (⨍ x in ball (0 : Plane) 1, V x) = diskMean f a := by
    rw [← unit_average_dilated_eq_diskMean _ ha, ← hV]
    simp only [setAverage_eq, hmass, Function.comp_apply, hmp.integral_comp
      J.toMeasurableEquiv.measurableEmbedding V]
  obtain ⟨hs, hg⟩ := hb ε hε a ha
  change (∫ x in ball (0 : Plane) 1, |V x - ⨍ y in ball (0 : Plane) 1, V y|) ≤ B at hs
  change (∫ x in ball (0 : Plane) 1, ‖fderiv ℝ V x‖) ≤ B at hg
  rw [hm, ← hmp.integral_comp J.toMeasurableEquiv.measurableEmbedding
    (fun x ↦ |V x - diskMean f a|)] at hs
  have hval (z : ℂ) : V (J z) = f (a • z) := congrFun hV z
  simp only [hval] at hs
  rw [integral_dilated (fun z ↦ |f z - diskMean f a|) ha, inv_mul_eq_div] at hs
  rw [← hmp.integral_comp J.toMeasurableEquiv.measurableEmbedding (fun x ↦ ‖fderiv ℝ V x‖)] at hg
  have hder (z : ℂ) : ‖fderiv ℝ V (J z)‖ = a * ‖fderiv ℝ f (a • z)‖ := by
    calc
      _ = ‖fderiv ℝ (V ∘ J) z‖ := by
        rw [show fderiv ℝ (V ∘ J) z = (fderiv ℝ V (J z)).comp (J : ℂ →L[ℝ] Plane)
          from J.toContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
      _ = _ := by rw [hV, fderiv_comp_smul, norm_smul, Real.norm_of_nonneg ha.le]
  simp only [hder] at hg
  rw [integral_const_mul, integral_dilated (fun z ↦ ‖fderiv ℝ f z‖) ha] at hg
  rw [← mul_assoc, show a * (a^2)⁻¹ = a⁻¹ by field_simp, inv_mul_eq_div] at hg
  exact ⟨(div_le_iff₀ (sq_pos_of_pos ha)).mp hs, (div_le_iff₀ ha).mp hg⟩

private theorem energy_smooth {V : ℂ → ℝ} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (helmholtzEnergy V) := by
  have hg := ((InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff.comp
    (hV.fderiv_right (m := ∞) (by simp))).norm_sq ℝ
  apply (hV.pow 2).add
  simpa only [Function.comp_def, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hg

/-- The area mean of the positive regularizations tends to the area mean of
the singular logarithm on each disk. -/
theorem wavelength_regularized_log_mean_tendsto {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (J : ℂ ≃ₗᵢ[ℝ] Plane) {r : ℝ} (hr : 0 < r)
    (hp : ∀ᵐ z ∂volume.restrict (ball 0 r), 0 < helmholtzEnergy (U ∘ J) z) :
    let E := helmholtzEnergy (U ∘ J)
    IntegrableOn (fun z ↦ log (E z)) (ball 0 r) ∧ Tendsto
      (fun n : ℕ ↦ diskMean (fun z ↦ log (E z + 1 / ((n : ℝ) + 1))) r)
      atTop (𝓝 (diskMean (fun z ↦ log (E z)) r)) := by
  let E := helmholtzEnergy (U ∘ J)
  have hE := energy_smooth (hU.comp J.toContinuousLinearEquiv.contDiff)
  obtain ⟨B,hB⟩ := s.regularized_disk_bound hφ hU hu hd hdd J
  exact regularized_mean_converges hE.continuous (fun z ↦ by unfold helmholtzEnergy; positivity)
    hr hp (fun ε hε ↦ (hB r hr ε hε).1)

/-- Proposition 6.7 on every disk of radius (2R), including the local integrability
of the singular logarithm. The positivity assumption is only almost everywhere. -/
theorem wavelength_log_disk_bounds {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (J : ℂ ≃ₗᵢ[ℝ] Plane)
    (hp : ∀ R > (0 : ℝ), ∀ᵐ z ∂volume.restrict (ball 0 (2*R)), 0 < helmholtzEnergy (U ∘ J) z) :
    let v := fun z ↦ log (helmholtzEnergy (U ∘ J) z)
    ∃ C : ℝ, ∀ R > (0 : ℝ), let D := ball (0 : ℂ) (2*R)
      let F := fun z ↦ |v z - diskMean v (2*R)| + R * ‖fderiv ℝ v z‖
      IntegrableOn v D ∧ IntegrableOn F D ∧ (∫ z in D, F z) ≤ C*R^2 := by
  intro v
  let E := helmholtzEnergy (U ∘ J)
  have hE : ContDiff ℝ ∞ E := energy_smooth (hU.comp J.toContinuousLinearEquiv.contDiff)
  have h0 (z : ℂ) : 0 ≤ E z := by dsimp [E, helmholtzEnergy]; positivity
  obtain ⟨B,hB⟩ := s.regularized_disk_bound hφ hU hu hd hdd J
  refine ⟨6*B, fun R hR ↦ ?_⟩
  let a := 2*R
  let D := ball (0 : ℂ) a
  have ha : 0 < a := by dsimp [a]; positivity
  let e (n : ℕ) := 1 / ((n:ℝ)+1)
  let F (n : ℕ) := fun z ↦ log (E z + e n)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hF (n : ℕ) : ContDiff ℝ ∞ (F n) := (hE.add contDiff_const).log
    fun z ↦ (add_pos_of_nonneg_of_pos (h0 z) (he n)).ne'
  have hm {Y : Type} [NormedAddCommGroup Y] {f : ℂ → Y} (hf : Continuous f) :
      IntegrableOn f D := (hf.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) a)).mono_set ball_subset_closedBall
  obtain ⟨hi, ht⟩ := regularized_mean_converges hE.continuous h0 ha (hp R hR)
    (fun ε hε ↦ (hB a ha ε hε).1)
  have hlim (z : ℂ) : Tendsto (fun n ↦ E z + e n) atTop (𝓝 (E z)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := E z)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hclim : ∀ᵐ z ∂volume.restrict D, Tendsto (fun n ↦ F n z - diskMean (F n) a)
      atTop (𝓝 (v z - diskMean v a)) := (hp R hR).mono fun z hz ↦
        ((hlim z).log hz.ne').sub ht
  obtain ⟨hic, hbc⟩ := integrable_of_ae_tendsto_uniform_integral_norm_bound
    (μ := volume.restrict D)
    (f := fun n z ↦ F n z - diskMean (F n) a) (F := fun z ↦ v z - diskMean v a)
    (fun n ↦ hm ((hF n).continuous.sub continuous_const))
    (fun n ↦ (hB a ha (e n) (he n)).1) hclim
    (hi.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have hglim : ∀ᵐ z ∂volume.restrict D, Tendsto (fun n ↦ fderiv ℝ (F n) z)
      atTop (𝓝 (fderiv ℝ v z)) := by
    filter_upwards [hp R hR] with z hz
    have hDz := hE.differentiable (by simp) z
    have hf (n : ℕ) : fderiv ℝ (F n) z = (E z + e n)⁻¹ • fderiv ℝ E z := by
      rw [show F n = _ from rfl, fderiv.log (hDz.add_const _) (add_pos hz (he n)).ne',
        fderiv_add_const]
    change Tendsto _ _ (𝓝 (fderiv ℝ (fun y ↦ log (E y)) z))
    simp only [hf, fderiv.log hDz hz.ne']
    exact ((hlim z).inv₀ hz.ne').smul_const _
  have hgc (n : ℕ) := (hF n).continuous_fderiv (by simp)
  obtain ⟨hig, hbg⟩ := integrable_of_ae_tendsto_uniform_integral_norm_bound
    (μ := volume.restrict D)
    (f := fun n ↦ fderiv ℝ (F n)) (F := fderiv ℝ v)
    (fun n ↦ hm (hgc n)) (fun n ↦ (hB a ha (e n) (he n)).2) hglim
    (aestronglyMeasurable_of_tendsto_ae (u := atTop) (fun n ↦ (hgc n).aestronglyMeasurable) hglim)
  refine ⟨hi, hic.abs.add (hig.norm.const_mul R), ?_⟩
  change (∫ z in D, |v z - diskMean v a| + R * ‖fderiv ℝ v z‖) ≤ _
  rw [integral_add hic.abs (hig.norm.const_mul R), integral_const_mul]
  exact (add_le_add hbc (mul_le_mul_of_nonneg_left hbg hR.le)).trans_eq (by dsimp [a]; ring)

/-- Lemma 7.1 for the wavelength limit in Bessel coordinates. Every dyadic
annulus contains a circle on which the disk energy controls every point. -/
theorem wavelength_good_circles {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (J : ℂ ≃ₗᵢ[ℝ] Plane) :
    let E := helmholtzEnergy (U ∘ J)
    ∃ A : ℝ, 0 ≤ A ∧ ∀ R > (0 : ℝ), ∃ r ∈ Ioo R (2*R), ∀ z : ℂ, ‖z‖ = r →
      E z ≤ A * (∫ w in ball 0 (2*R), E w) / R^2 := by
  intro E
  have hE : ContDiff ℝ ∞ E := energy_smooth (hU.comp J.toContinuousLinearEquiv.contDiff)
  have h0 (z : ℂ) : 0 ≤ E z := by dsimp [E, helmholtzEnergy]; positivity
  obtain ⟨B,hB⟩ := s.regularized_disk_bound hφ hU hu hd hdd J
  let L := exp ((1+4*π)*(6*B))
  refine ⟨L/(2*π), div_nonneg (exp_pos _).le two_pi_pos.le, fun R hR ↦ ?_⟩
  let a := 2*R
  have ha : 0 < a := by dsimp [a]; positivity
  let D := ball (0 : ℂ) a
  have hi {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f D :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall ..)).mono_set ball_subset_closedBall
  let M := ∫ z in D, E z
  by_cases hnone : ∀ z ∈ D, E z = 0
  · refine ⟨3*R/2, ⟨by linarith, by linarith⟩, fun z hz ↦ ?_⟩
    have hzD : z ∈ D := by change dist z 0 < 2*R; rw [dist_zero_right,hz]; linarith
    rw [hnone z hzD]
    exact div_nonneg (mul_nonneg (div_nonneg (exp_pos _).le two_pi_pos.le)
      (integral_nonneg h0)) (sq_nonneg _)
  push Not at hnone
  obtain ⟨y, hy, hny⟩ := hnone
  have hM : 0 < M := (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall h0)
    (hi hE.continuous)).mpr (((isOpen_ne_fun hE.continuous continuous_const).inter isOpen_ball
      |>.measure_pos volume ⟨y, hny, hy⟩) : 0 < volume (Function.support E ∩ D))
  let ε := M/(π*a^2)
  have hε : 0 < ε := div_pos hM (by positivity)
  let f := fun z ↦ log (E z + ε)
  have hf : ContDiff ℝ ∞ f := (hE.add contDiff_const).log
    (fun z ↦ (add_pos_of_nonneg_of_pos (h0 z) hε).ne')
  have hdI := hi (hf.continuous_fderiv (by simp)).norm
  have hfI : IntegrableOn (fun z ↦ |f z - diskMean f a|) D :=
    hi ((hf.continuous.sub continuous_const).abs)
  obtain ⟨hb, hd'⟩ := hB a ha ε hε
  have hb' : (∫ z in D, |f z - diskMean f a| + R*‖fderiv ℝ f z‖) ≤ (6*B)*R^2 := by
    rw [integral_add hfI (hdI.const_mul R), integral_const_mul]
    exact (add_le_add hb (mul_le_mul_of_nonneg_left hd' hR.le)).trans_eq (by dsimp [a]; ring)
  obtain ⟨r, hr, _, hcir, hmean⟩ := exists_annular_log_energy_circle
    (v := f) (E := fun z ↦ E z + ε) (D := ∅) hR (by simp)
    (fun _ _ ↦ hf.contDiffAt.of_le (by simp))
    (fun z _ ↦ exp_log (add_pos_of_nonneg_of_pos (h0 z) hε))
    (hi hf.continuous) (hi (hE.continuous.add continuous_const))
    (hfI.add (hdI.const_mul R)) hb'
  have hmass : volume.real D = π*a^2 := by
    simp [D, Measure.real, ENNReal.toReal_ofReal ha.le, mul_comm]
  have hmean' : exp (diskMean f a) ≤ (2*M)/(π*a^2) := by
    apply hmean.trans_eq
    change (∫ z in D, E z + ε) / (π*a^2) = _
    rw [integral_add (hi hE.continuous) (hi continuous_const), setIntegral_const,
      hmass, smul_eq_mul]
    change (M + π*a^2*ε)/(π*a^2) = _
    dsimp [ε]
    field_simp
    ring
  refine ⟨r,hr, fun z hz ↦ ?_⟩
  calc
    E z ≤ E z + ε := le_add_of_nonneg_right hε.le
    _ ≤ L * exp (diskMean f a) := hcir z (by simpa using hz)
    _ ≤ L * ((2*M)/(π*a^2)) := mul_le_mul_of_nonneg_left hmean' (exp_pos _).le
    _ = _ := by change L * ((2*M)/(π*(2*R)^2)) = L/(2*π)*M/R^2; ring

end SphereWavelengthSequence
end CriticalPoint
