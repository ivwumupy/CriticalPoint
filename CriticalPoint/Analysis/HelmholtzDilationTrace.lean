module

public import CriticalPoint.Analysis.PlanarDilationDeterminant
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! The trace of the limiting projection for the normalized dilations in Proposition 6.8. -/

public section
open Filter MeasureTheory Metric Set Real
open scoped Topology ContDiff
namespace CriticalPoint

/-- Under the disk estimate of Proposition 6.7 the logarithmic differential of the
normalized dilation has uniformly bounded mass on each fixed disk. -/
theorem helmholtzDilation_log_gradient_bound {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hp : ∀ᵐ z ∂volume, 0 < helmholtzEnergy U z)
    {C : ℝ} (hC : ∀ t > (0 : ℝ), let v := fun z ↦ log (helmholtzEnergy U z)
      let D := ball (0 : ℂ) (2*t)
      let F := fun z ↦ |v z - diskMean v (2*t)| + t * ‖fderiv ℝ v z‖
      IntegrableOn v D ∧ IntegrableOn F D ∧ (∫ z in D, F z) ≤ C*t^2)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    let E := fun x ↦ R^2 * helmholtzDilation U R x ^ 2 + ‖fderiv ℝ (helmholtzDilation U R) x‖^2
    let L := fun x ↦ ‖fderiv ℝ (fun y ↦ log (E y)) x‖
    IntegrableOn L (ball 0 r) ∧ (∫ x in ball 0 r, L x) ≤ C*r/2 := by
  intro E L
  let v := fun z ↦ log (helmholtzEnergy U z)
  let d := fun z ↦ ‖fderiv ℝ v z‖
  let t := R*r/2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : 2*t = R*r := by dsimp [t]; ring
  let F := fun z ↦ |v z - diskMean v (R*r)| + t * d z
  have hob := hC t ht
  simp only [ht'] at hob
  have hF : IntegrableOn F (ball 0 (R*r)) := hob.2.1
  have hle (z : ℂ) : t*d z ≤ F z := le_add_of_nonneg_left (abs_nonneg _)
  have hdt : IntegrableOn (fun z ↦ t*d z) (ball 0 (R*r)) :=
    hF.mono' (measurable_const.mul (measurable_fderiv ℝ v).norm).aestronglyMeasurable
      (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (mul_nonneg ht.le (norm_nonneg _))]; exact hle z)
  have hd : IntegrableOn d (ball 0 (R*r)) := by
    change Integrable (fun z ↦ ‖fderiv ℝ v z‖) (volume.restrict (ball 0 (R*r)))
    simpa only [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul, d] using hdt.const_mul t⁻¹
  have hdB : (∫ z in ball 0 (R*r), d z) ≤ C*t := by
    have := (integral_mono hdt hF hle).trans hob.2.2
    rw [integral_const_mul] at this
    nlinarith only [this, ht]
  have hscaled : IntegrableOn (fun z ↦ d (R • z)) (ball 0 r) := by
    apply (integrable_indicator_iff measurableSet_ball).mp
    convert (hd.integrable_indicator measurableSet_ball).comp_smul hR.ne' using 1
    ext z
    have hz : R • z ∈ ball (0 : ℂ) (R*r) ↔ z ∈ ball 0 r := by
      simp [mem_ball, abs_of_pos hR, hR]
    by_cases h : z ∈ ball (0 : ℂ) r
    · rw [indicator_of_mem h, indicator_of_mem (hz.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hz.mp h)]
  have hec : Continuous (helmholtzEnergy U) :=
    (hU.continuous.pow 2).add (((hU.continuous_fderiv (by simp)).norm).pow 2)
  have hEq : L =ᵐ[volume] fun z ↦ R * d (R • z) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℂ) hR.ne').ae hp]
      with x hx
    have hpos : ∀ᶠ z in 𝓝 x, 0 < helmholtzEnergy U (R • z) :=
      (hec.comp (continuous_const_smul R)).continuousAt.eventually (lt_mem_nhds hx)
    have hloc : (fun y ↦ log (E y)) =ᶠ[𝓝 x] fun y ↦ v (R • y) - diskMean v R :=
      hpos.mono fun y hy ↦ log_helmholtzDilation_energy U (hU.differentiable (by simp)) hR hy.ne'
    change ‖fderiv ℝ (fun y ↦ log (E y)) x‖ = R * ‖fderiv ℝ v (R • x)‖
    rw [hloc.fderiv_eq, fderiv_sub_const, fderiv_comp_smul, norm_smul, Real.norm_of_nonneg hR.le]
  refine ⟨(hscaled.const_mul R).congr (ae_restrict_of_ae hEq.symm), ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae hEq), integral_const_mul,
    Measure.setIntegral_comp_smul_of_pos volume d _ hR, Complex.finrank_real_complex,
    _root_.smul_ball hR.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hR, smul_eq_mul]
  calc
    _ ≤ R * ((R^2)⁻¹ * (C*t)) := by gcongr
    _ = _ := by dsimp [t]; field_simp

/-- The moment tests have uniformly bounded logarithmic-gradient errors
along every sequence of positive dilations. -/
theorem helmholtzDilation_test_log_gradient {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hp : ∀ᵐ z ∂volume, 0 < helmholtzEnergy U z)
    {C : ℝ} (hC : ∀ t > (0 : ℝ), let v := fun z ↦ log (helmholtzEnergy U z)
      let D := ball (0 : ℂ) (2*t)
      let F := fun z ↦ |v z - diskMean v (2*t)| + t * ‖fderiv ℝ v z‖
      IntegrableOn v D ∧ IntegrableOn F D ∧ (∫ z in D, F z) ≤ C*t^2)
    (R : ℕ → ℝ) (hR : ∀ l, 0 < R l)
    (n : ℕ) (ψ : TestFunction (dilationDiskOpen n) ℝ ⊤) :
    ∃ B : ℝ, ∀ l,
      let E := fun x ↦ (R l)^2 * helmholtzDilation U (R l) x ^2 +
        ‖fderiv ℝ (helmholtzDilation U (R l)) x‖^2
      let F := fun x ↦ |ψ x| * ‖fderiv ℝ (fun y ↦ log (E y)) x‖
      Integrable F ∧ (∫ x, F x) ≤ B := by
  let r : ℝ := n+1
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨B,hB⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨B*(C*r/2), fun l ↦ ?_⟩
  let E := fun x ↦ (R l)^2 * helmholtzDilation U (R l) x ^2 +
    ‖fderiv ℝ (helmholtzDilation U (R l)) x‖^2
  let d := fun x ↦ ‖fderiv ℝ (fun y ↦ log (E y)) x‖
  let F := fun x ↦ |ψ x| * d x
  obtain ⟨hi,hb⟩ := helmholtzDilation_log_gradient_bound hU hp hC (hR l) hr
  change IntegrableOn d (ball 0 r) at hi
  have hle (x) : F x ≤ B*d x := mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  have hFi : IntegrableOn F (ball 0 r) := (hi.const_mul B).mono'
    (ψ.continuous.abs.measurable.mul (measurable_fderiv ℝ _).norm).aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]; exact hle x)
  have hzero (x) (hx : x ∉ ball (0 : ℂ) r) : F x = 0 := by
    simp [F, ψ.zero_on_compl (show x ∉ (dilationDiskOpen n : Set ℂ) from hx)]
  change Integrable F ∧ (∫ x, F x) ≤ _
  refine ⟨?_, ?_⟩
  · exact (hFi.integrable_indicator measurableSet_ball).congr
      (.of_forall fun x ↦ by by_cases h : x ∈ ball (0 : ℂ) r <;> simp [h, hzero])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact (integral_mono hFi (hi.const_mul B) hle).trans
    ((integral_const_mul ..).le.trans (mul_le_mul_of_nonneg_left hb hB0))

/-- The trace of every diskwise weak limit of the actual dilations is the
mean speed ratio `2/π`. -/
theorem helmholtzDilation_trace_ae {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (he : ∀ x, -Laplacian.laplacian U x = U x)
    (hp : ∀ᵐ z ∂volume, 0 < helmholtzEnergy U z)
    {C : ℝ} (hC : ∀ t > (0 : ℝ), let v := fun z ↦ log (helmholtzEnergy U z)
      let D := ball (0 : ℂ) (2*t)
      let F := fun z ↦ |v z - diskMean v (2*t)| + t * ‖fderiv ℝ v z‖
      IntegrableOn v D ∧ IntegrableOn F D ∧ (∫ z in D, F z) ≤ C*t^2)
    (R : ℕ → ℝ) (hR : ∀ l, 0 < R l) (hTop : Tendsto R atTop atTop)
    (n : ℕ) (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n))
    (hA : ∀ i j (ψ : Lp ℝ 2 (dilationDiskMeasure n)),
      Tendsto (fun l ↦ ∫ z, planarWeightedComplementEntry (helmholtzDilation U (R l)) (R l) i j z *
        ψ z ∂dilationDiskMeasure n) atTop (𝓝 (∫ z, A i j z * ψ z ∂dilationDiskMeasure n))) :
    ∀ᵐ z ∂dilationDiskMeasure n, Matrix.trace (fun i j ↦ A i j z) = 2/π := by
  apply planarHelmholtzTensor_trace_ae n (fun l ↦ helmholtzDilation U (R l)) R
    (fun l ↦ contDiff_const.mul (hU.comp (contDiff_id.const_smul (R l))))
    hR hTop (fun l ↦ helmholtzDilation_equation U hU he (R l)) _ _ A hA
  · intro l
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℂ) (hR l).ne').ae hp]
      with x hx
    rw [helmholtzDilation_energy U (hU.differentiable (by simp)) (hR l)]
    exact mul_pos (exp_pos _) hx
  exact helmholtzDilation_test_log_gradient hU hp hC R hR n

end CriticalPoint
