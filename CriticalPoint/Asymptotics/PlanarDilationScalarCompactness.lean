module

public import CriticalPoint.Asymptotics.PlanarDilationTruncatedEnergy
public import CriticalPoint.Analysis.DilationLogCompactness
public import CriticalPoint.Analysis.HelmholtzEnergyDilation
import CriticalPoint.Analysis.SmoothL2WeakJet
import Mathlib.Tactic

/-! Compactness of centered logarithmic energies under planar dilations. -/

public section
open MeasureTheory Filter Set Metric Real
open scoped Topology ContDiff Manifold ENNReal
namespace CriticalPoint

private noncomputable abbrev unitMean (f : ℂ → ℝ) := ⨍ z in ball (0 : ℂ) 1, f z

private noncomputable abbrev centered (f : ℂ → ℝ) := fun z ↦ f z - unitMean f

private theorem smooth_disk_compact (f : ℕ → ℂ → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hb : ∀ r ≥ 1, ∃ B : ℝ, ∀ j, (∫ z in ball (0 : ℂ) r, |f j z|) ≤ B ∧
      (∫ z in ball (0 : ℂ) r, ‖fderiv ℝ (f j) z‖) ≤ B) :
    ∃ (k : ℕ → ℕ) (w : ℂ → ℝ), StrictMono k ∧ ∀ r > 0,
      IntegrableOn w (ball 0 r) ∧ Tendsto (fun i ↦ eLpNorm (f (k i) - w) 1
        (volume.restrict (ball 0 r))) atTop (𝓝 0) := by
  let G (j : ℕ) := fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (f j) z)
  apply exists_local_L1_limit_of_weak_gradient f G
  intro r hr
  obtain ⟨B, hB⟩ := hb (max r 1) (le_max_right ..)
  refine ⟨B, B, fun j ↦ ?_⟩
  have hi {Y : Type} [NormedAddCommGroup Y] {a : ℂ → Y} (ha : Continuous a) (t : ℝ) :
      IntegrableOn a (ball 0 t) :=
    (ha.continuousOn.integrableOn_compact (isCompact_closedBall ..)).mono_set ball_subset_closedBall
  have hGc : Continuous (G j) := (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
    ((hf j).continuous_fderiv (by simp))
  have hle {a : ℂ → ℝ} (ha : Continuous a) (h0 : ∀ z, 0 ≤ a z) :
      (∫ z in ball 0 r, a z) ≤ ∫ z in ball 0 (max r 1), a z :=
    setIntegral_mono_set (hi ha _) (.of_forall h0)
      (Filter.Eventually.of_forall (fun _ hx ↦ ball_subset_ball (le_max_left r 1) hx))
  refine ⟨hi (hf j).continuous _, hi hGc _, ?_, ?_, ?_⟩
  · exact (hle (hf j).continuous.norm (fun _ ↦ norm_nonneg _)).trans (hB j).1
  · apply (hle hGc.norm (fun _ ↦ norm_nonneg _)).trans
    simpa [G] using (hB j).2
  · intro v ψ
    simp only [G, InnerProductSpace.toDual_symm_apply]
    exact integral_mul_fderiv_test_on_open (hf j).contDiffOn ψ v

private theorem approximate_centered_log {E : ℂ → ℝ} (hE : Continuous E)
    (h0 : ∀ z, 0 ≤ E z) (t : ℝ) (ht : 1 ≤ t)
    (hc : ∀ n : ℕ, Continuous (fun z ↦ log (E z + 1 / ((n : ℝ) + 1))))
    (hcompact :
      let F := fun (n : ℕ) (z : ℂ) ↦ log (E z + 1 / ((n : ℝ) + 1))
      ∃ (k : ℕ → ℕ) (w : ℂ → ℝ), StrictMono k ∧ ∀ r > 0,
        IntegrableOn w (ball 0 r) ∧ Tendsto (fun i ↦ eLpNorm (centered (F (k i)) - w) 1
          (volume.restrict (ball 0 r))) atTop (𝓝 0))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), eLpNorm (centered (fun z ↦ log (E z + ε)) -
      centered (fun z ↦ log (E z))) 1 (volume.restrict (ball 0 t)) < δ := by
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hem : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F (n : ℕ) := fun z ↦ log (E z + e n)
  let D := ball (0 : ℂ) t
  let μ := volume.restrict D
  have hsub : ball (0 : ℂ) 1 ⊆ D := ball_subset_ball ht
  by_cases hz : ∀ z ∈ D, E z = 0
  · have hz' : ∀ᵐ z ∂μ, E z = 0 := (ae_restrict_mem measurableSet_ball).mono hz
    have hz1 := ae_restrict_of_ae_restrict_of_subset hsub hz'
    refine ⟨1, one_pos, ?_⟩
    have h1 : unitMean (fun z ↦ log (E z + 1)) = 0 := by
      rw [unitMean, average_congr (g := (fun _ ↦ (0 : ℝ))) (hz1.mono fun x hx ↦ by simp [hx])]
      simp
    have h2 : unitMean (fun z ↦ log (E z)) = 0 := by
      rw [unitMean, average_congr (g := (fun _ ↦ (0 : ℝ))) (hz1.mono fun x hx ↦ by simp [hx])]
      simp
    rw [eLpNorm_congr_ae (g := 0) (hz'.mono fun z h ↦ by simp [centered, h, h1, h2]),
      eLpNorm_zero]
    exact hδ
  push Not at hz
  obtain ⟨a, ha, hEa⟩ := hz
  obtain ⟨k, w, hk, hw⟩ := hcompact
  have ht' := zero_lt_one.trans_le ht
  have hLp : Tendsto (fun i ↦ eLpNorm (centered (F (k i)) - w) 1 μ) atTop (𝓝 0) := (hw t ht').2
  obtain ⟨q,hq,hqae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hLp).exists_seq_tendsto_ae
  let S := D ∩ {z | 0 < E z}
  have hs : IsOpen S := isOpen_ball.inter (isOpen_lt continuous_const hE)
  obtain ⟨y, hy, hyq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hs.measure_ne_zero volume ⟨a, ha, lt_of_le_of_ne (h0 a) hEa.symm⟩)
    (ae_restrict_of_ae_restrict_of_subset (show S ⊆ D from inter_subset_left) hqae)
  let m := log (E y) - w y
  have hsum (z : ℂ) : Tendsto (fun i ↦ E z + e (k (q i))) atTop (𝓝 (E z)) := by
    simpa using (tendsto_const_nhds (x := E z)).add ((hem.comp hk.tendsto_atTop).comp hq.tendsto_atTop)
  have hm : Tendsto (fun i ↦ unitMean (F (k (q i)))) atTop (𝓝 m) := by
    simpa [centered, F, m] using ((hsum y).log hy.2.ne').sub hyq
  have hid : w =ᵐ[μ] fun z ↦ log (E z) - m := by
    filter_upwards [hqae] with z hz
    have hlog : Tendsto (fun i ↦ F (k (q i)) z) atTop (𝓝 (w z + m)) := by
      simpa [centered] using hz.add hm
    have hex := (Real.continuous_exp.tendsto _).comp hlog
    have hval : exp (w z + m) = E z := tendsto_nhds_unique
      (hex.congr fun i ↦ exp_log (add_pos_of_nonneg_of_pos (h0 z) (he _))) (hsum z)
    rw [← hval, log_exp, add_sub_cancel_right]
  have hid1 := ae_restrict_of_ae_restrict_of_subset hsub hid
  have hiw := (hw 1 one_pos).1
  have hInt := tendsto_integral_of_L1' w (F := fun i ↦ centered (F (k i)))
    (Eventually.of_forall fun i ↦ ((((hc (k i)).sub continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)) (hw 1 one_pos).2
  have hzero : (∫ z in ball (0 : ℂ) 1, w z) = 0 := by
    apply tendsto_nhds_unique hInt
    exact tendsto_const_nhds.congr (fun i ↦
      (setAverage_sub_setAverage measure_ball_ne_top (F (k i))).symm)
  have hlogInt : IntegrableOn (fun z ↦ log (E z)) (ball 0 1) :=
    (hiw.add (integrableOn_const measure_ball_ne_top (C := m))).congr
      (hid1.mono fun z hz ↦ by simp [hz])
  have hmean : unitMean (fun z ↦ log (E z)) = m := by
    have hv : volume.real (ball (0 : ℂ) 1) = π := by simp [Measure.real]
    rw [integral_congr_ae hid1, integral_sub hlogInt (integrableOn_const measure_ball_ne_top),
      setIntegral_const, hv, smul_eq_mul] at hzero
    rw [unitMean, setAverage_eq, hv, smul_eq_mul]
    field_simp
    linarith
  obtain ⟨i, hi⟩ := (hLp.eventually (gt_mem_nhds hδ)).exists
  refine ⟨e (k i), he _, ?_⟩
  exact (eLpNorm_congr_ae (EventuallyEq.rfl.sub (hid.trans (.of_forall fun z ↦ by
    simp only [centered, hmean])))).ge.trans_lt hi

namespace SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

set_option maxHeartbeats 1200000 in
/-- The centered logarithmic energy of a wavelength limit converges strongly
on every disk along a single subsequence of any diverging sequence of radii. -/
theorem planar_dilation_scalar_compactness {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (J : ℂ ≃ₗᵢ[ℝ] Plane)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    let v := fun z ↦ log (helmholtzEnergy (U ∘ J) z)
    ∃ (k : ℕ → ℕ) (w : ℂ → ℝ), StrictMono k ∧ ∀ r > 0,
      IntegrableOn w (ball 0 r) ∧ Tendsto (fun i ↦ eLpNorm
        ((fun z : ℂ ↦ v (R (k i) • z) - diskMean v (R (k i))) - w) 1
          (volume.restrict (ball 0 r))) atTop (𝓝 0) := by
  intro v
  let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
  let F (a ε : ℝ) := fun x : Plane ↦ log (E (a • x) + ε)
  let V (a ε : ℝ) := F a ε ∘ J
  have hE : ContDiff ℝ ∞ E := by
    have h := ((InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.contDiff.comp
      (hU.fderiv_right (m := ∞) (by simp))).norm_sq ℝ
    apply (hU.pow 2).add
    simpa only [Function.comp_def, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h
  have hE0 (x : Plane) : 0 ≤ E x := by dsimp [E]; positivity
  have hV (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (V a ε) := by
    have hs : ContDiff ℝ ∞ (fun x : Plane ↦ a • x) := contDiff_id.const_smul a
    have hp : ContDiff ℝ ∞ (F a ε) := ((hE.comp hs).add contDiff_const).log
      (fun x ↦ (add_pos_of_nonneg_of_pos (hE0 (a • x)) hε).ne')
    exact hp.comp J.contDiff
  have hpre (t : ℝ) : J ⁻¹' ball (0 : Plane) t = ball (0 : ℂ) t := by
    ext z
    simp [mem_ball]
  have hmp (t : ℝ) : MeasurePreserving J (volume.restrict (ball (0 : ℂ) t))
      (volume.restrict (ball (0 : Plane) t)) := by
    rw [← hpre]
    exact J.measurePreserving.restrict_preimage measurableSet_ball
  have hmass : volume.real (ball (0 : ℂ) 1) = volume.real (ball (0 : Plane) 1) := by
    unfold Measure.real
    rw [← hpre]
    congr 1
    exact J.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet
  have hm (a ε : ℝ) : unitMean (V a ε) = ⨍ x in ball (0 : Plane) 1, F a ε x := by
    simp only [unitMean, setAverage_eq, hmass, V, Function.comp_apply]
    rw [(hmp 1).integral_comp J.toMeasurableEquiv.measurableEmbedding (F a ε)]
  have hfamily (a ε : ℕ → ℝ) (ha : ∀ j, 0 < a j) (he : ∀ j, 0 < ε j) :
      ∃ (k : ℕ → ℕ) (w : ℂ → ℝ), StrictMono k ∧ ∀ r > 0, IntegrableOn w (ball 0 r) ∧
        Tendsto (fun i ↦ eLpNorm (centered (V (a (k i)) (ε (k i))) - w) 1
          (volume.restrict (ball 0 r))) atTop (𝓝 0) := by
    apply smooth_disk_compact (fun j ↦ centered (V (a j) (ε j)))
      (fun j ↦ (hV (a j) (he j)).sub contDiff_const)
    intro t ht
    obtain ⟨B, hB⟩ := s.planar_regularized_dilation_local_bounds hφ hU hu hd hdd t ht
    refine ⟨B, fun j ↦ ?_⟩
    obtain ⟨hs, hg⟩ := hB (ε j) (he j) (a j) (ha j)
    change (∫ x in ball (0 : Plane) t, ‖fderiv ℝ (F (a j) (ε j)) x‖) ≤ B at hg
    constructor
    · simp only [centered, hm]
      exact ((hmp t).integral_comp J.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ |F (a j) (ε j) x - ⨍ y in ball (0 : Plane) 1, F (a j) (ε j) y|)).le.trans hs
    · have hder (z : ℂ) : ‖fderiv ℝ (centered (V (a j) (ε j))) z‖ =
          ‖fderiv ℝ (F (a j) (ε j)) (J z)‖ := by
        change ‖fderiv ℝ (fun z ↦ (V (a j) (ε j)) z - unitMean (V (a j) (ε j))) z‖ = _
        rw [fderiv_sub_const]
        change ‖fderiv ℝ (F (a j) (ε j) ∘ J.toContinuousLinearEquiv) z‖ = _
        rw [J.toContinuousLinearEquiv.comp_right_fderiv]
        exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ J
      simp_rw [hder]
      exact ((hmp t).integral_comp J.toMeasurableEquiv.measurableEmbedding _).le.trans hg
  let A (n : ℕ) := max (R n) 1
  have hA (n : ℕ) : 0 < A n := zero_lt_one.trans_le (le_max_right ..)
  let f (n : ℕ) := centered (V (A n) 0)
  let δ (n : ℕ) := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have happ (n : ℕ) : ∃ ε > (0 : ℝ), eLpNorm (centered (V (A n) ε) - f n) 1
      (volume.restrict (ball 0 ((n : ℝ) + 1))) < δ n := by
    let H := fun z : ℂ ↦ E (A n • J z)
    let e (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
    have he' (j : ℕ) : 0 < e j := by dsimp [e]; positivity
    have hc' := hfamily (fun _ ↦ A n) e (fun _ ↦ hA n) he'
    have hH : Continuous H := hE.continuous.comp (J.continuous.const_smul (A n))
    have hc'' (j : ℕ) : Continuous (fun z ↦ log (H z + e j)) := (hV (A n) (he' j)).continuous
    have h := approximate_centered_log (E := H)
      hH (fun z ↦ hE0 _) ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hc''
      hc' (δ := δ n) (ENNReal.ofReal_pos.mpr (he' n))
    simpa only [f, V, F, Function.comp_def, add_zero, H] using h
  choose ε he herr using happ
  obtain ⟨k,w,hk,hw⟩ := hfamily A ε hA he
  have hv (z : ℂ) : v z = log (E (J z)) := by
    dsimp only [v, helmholtzEnergy, E, Function.comp_apply]
    have hder : fderiv ℝ (U ∘ J) z = (fderiv ℝ U (J z)).comp (J : ℂ →L[ℝ] Plane) :=
      J.toContinuousLinearEquiv.comp_right_fderiv
    rw [hder, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  have hmean (a : ℝ) (ha : 0 < a) : unitMean (fun z ↦ v (a • z)) = diskMean v a := by
    have hmass1 : volume.real (ball (0 : ℂ) 1) = π := by simp [Measure.real]
    rw [unitMean, setAverage_eq, hmass1, Measure.setIntegral_comp_smul_of_pos volume v _ ha,
      Complex.finrank_real_complex, _root_.smul_ball ha.ne', smul_zero, Real.norm_eq_abs,
      abs_of_pos ha]
    simp only [mul_one, smul_eq_mul, diskMean_eq_integral]
    field_simp
  have heq (n : ℕ) : f n = fun z ↦ v (A n • z) - diskMean v (A n) := by
    have hV0 : V (A n) 0 = fun z ↦ v (A n • z) := by
      funext z
      simp only [V, F, Function.comp_apply, hv, J.map_smul, add_zero]
    funext z
    change V (A n) 0 z - unitMean (V (A n) 0) = _
    rw [hV0, hmean _ (hA n)]
  refine ⟨k,w,hk,fun r hr ↦ ⟨(hw r hr).1, ?_⟩⟩
  let μ := volume.restrict (ball (0 : ℂ) r)
  have happ' : Tendsto (fun i ↦ eLpNorm (centered (V (A (k i)) (ε (k i))) - f (k i)) 1 μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hδ.comp hk.tendsto_atTop)
      (Eventually.of_forall fun _ ↦ bot_le)
    obtain ⟨N,hN⟩ := exists_nat_ge r
    filter_upwards [hk.tendsto_atTop.eventually_ge_atTop N] with i hi
    apply le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball
      (hN.trans ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right zero_le_one)))) le_rfl))
    exact (herr (k i)).le
  have hlim : Tendsto (fun i ↦ eLpNorm (f (k i) - w) 1 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add, bot_eq_zero] using (show Tendsto (fun i ↦
        eLpNorm (centered (V (A (k i)) (ε (k i))) - f (k i)) 1 μ +
        eLpNorm (centered (V (A (k i)) (ε (k i))) - w) 1 μ) atTop (𝓝 (0+0)) from
        happ'.add (hw r hr).2)) (fun _ ↦ bot_le)
    intro i
    let b := centered (V (A (k i)) (ε (k i)))
    change eLpNorm (f (k i) - w) 1 μ ≤ eLpNorm (b - f (k i)) 1 μ + eLpNorm (b - w) 1 μ
    rw [eLpNorm_sub_comm b (f (k i))]
    conv_lhs => rw [← sub_add_sub_cancel (f (k i)) b w]
    exact eLpNorm_add_le le_rfl
  apply hlim.congr'
  filter_upwards [(hR.comp hk.tendsto_atTop).eventually_ge_atTop 1] with i hi
  change 1 ≤ R (k i) at hi
  simp only [heq, A, max_eq_left hi, μ]

end SphereWavelengthSequence
end CriticalPoint
