module

public import CriticalPoint.Asymptotics.SingularTensorCorrection
public import CriticalPoint.Analysis.MeasurableTensorChartBound
import CriticalPoint.Analysis.TracefreeFieldDifference

/-!
# Coordinate correction of finite-critical eigenfunction sequences

A uniform Lorentzian energy estimate supplies one uniformly bounded native H1
correction for each eigenfunction. Its actual mass representative identifies the
completed chart field on every cutoff plateau. The intrinsic subcritical error
bound therefore gives vanishing raw coordinate errors as the eigenvalues diverge.
Neither smoothness of the auxiliary tensor at the critical set nor regularity
of the zero level is required.
-/

public section

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance finiteCriticalCorrectionEndNormed :
    NormedAddCommGroup (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance finiteCriticalCorrectionEndSpace :
    NormedSpace ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace

open TracefreeCorrectionLpReview

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- A finite-critical eigenfunction sequence with uniform Lorentzian energy
control has uniformly bounded H1 corrections whose raw chart errors vanish. -/
theorem exists_finite_critical_tensor_correction_sequence
    (g : SmoothMetric M) (D : ℝ) (hD : 0 ≤ D) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
      Tendsto lam atTop atTop →
      (∀ n, IsEigenfunction (u n) (lam n)) →
      (∀ n, 1 ≤ lam n) →
      (∀ n, (criticalSet (u n)).Finite) →
      (∀ n, Integrable (fun x ↦ weightedLogEnergyGradient (u n) (lam n) x ^ 2 /
        (1 + Real.log (energy (lam n) (u n x) (gradient (u n) x)) ^ 2))
          (riemannianVolume g)) →
      (∀ n, (∫ x, weightedLogEnergyGradient (u n) (lam n) x ^ 2 /
        (1 + Real.log (energy (lam n) (u n x) (gradient (u n) x)) ^ 2)
          ∂riemannianVolume g) ≤ D) →
      ∃ (B : ℕ → TracefreeH1 g) (H : ℝ), 0 < H ∧ (∀ n, ‖B n‖ ≤ H) ∧
        ∀ (p : M) (χ : C^∞⟮model, M; ℝ⟯)
          (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
          (Ω : TopologicalSpace.Opens Plane),
          IsCompact (closure (Ω : Set Plane)) →
          closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
          (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
          Tendsto (fun n ↦ eLpNorm
            (endomorphismCoordinate p (weightedAuxiliaryTensor (u n) (lam n)) -
              (tracefreeMassChart g p χ hs (tracefreeH1Mass g (B n)) :
                Plane → Plane →L[ℝ] Plane))
            (3 / 2) (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  classical
  intro u lam hlam hu hpos hfinite hLint hLbound
  obtain ⟨H, hH, Cp, _hCp, hsolve⟩ := exists_singular_weightedAuxiliary_correction g D hD
  choose B T hT _hvar hB herr using fun n ↦
    hsolve (u n) (lam n) (hu n) (hpos n) (hfinite n) (hLint n) (hLbound n)
  refine ⟨B, H, hH, hB, ?_⟩
  intro p χ hs Ω _hcompact htarget hplateau
  have hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target := subset_closure.trans htarget
  have hp : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨C, _hC, hchart⟩ := exists_measurable_tensor_chart_lp_bound g p χ χ.contMDiff hs
    (Ω : Set Plane) Ω.isOpen.measurableSet hΩ hplateau (3 / 2) hp
    (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hcoord (n : ℕ) :
      eLpNorm (endomorphismCoordinate p (weightedAuxiliaryTensor (u n) (lam n)) -
        (tracefreeMassChart g p χ hs (tracefreeH1Mass g (B n)) : Plane → Plane →L[ℝ] Plane))
        (3 / 2) (volume.restrict (Ω : Set Plane)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (Cp (3 / 2) / Real.sqrt (lam n)) := by
    have hA := (sectionChartMeasurable_auxiliary_fields_of_finite_criticalSet
      (u n) (lam n) (hu n).1 (zero_lt_one.trans_le (hpos n)) (hfinite n)).1
    have hdiff := sectionChartMeasurable_endomorphism_sub
      (weightedAuxiliaryTensor (u n) (lam n)) (T n) hA (hT n).1
    have hSTF := IsTracefreeAE.sub g (weightedAuxiliaryTensor (u n) (lam n)) (T n)
      (weightedAuxiliaryTensor_symmetric_tracefree_ae g (u n) (lam n) (hu n)
        (zero_lt_one.trans_le (hpos n)) (hfinite n)) (hT n).2.2.1
    have hnorm := tracefreeFieldMassNorm_aestronglyMeasurable_of_isTracefreeAE
      g (fun x ↦ weightedAuxiliaryTensor (u n) (lam n) x - T n x) hdiff hSTF
    have heq :
        endomorphismCoordinate p (weightedAuxiliaryTensor (u n) (lam n)) -
          (tracefreeMassChart g p χ hs (tracefreeH1Mass g (B n)) : Plane → Plane →L[ℝ] Plane)
        =ᵐ[volume.restrict (Ω : Set Plane)]
          endomorphismCoordinate p (fun x ↦ weightedAuxiliaryTensor (u n) (lam n) x - T n x) := by
      have hrep : ∀ᵐ z ∂(volume : Measure Plane),
          tracefreeMassChart g p χ hs (tracefreeH1Mass g (B n)) z =
            if z ∈ (extChartAt model p).target then
              χ ((extChartAt model p).symm z) • endomorphismCoordinate p (T n) z else 0 :=
        (hT n).2.2.2.2.2 p χ hs
      filter_upwards [hrep.filter_mono ae_restrict_le,
        ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
      simp only [Pi.sub_apply, hz, ite_eq_left (hΩ hzΩ), hplateau z hzΩ, one_smul]
      apply ContinuousLinearMap.ext
      intro w
      simp only [endomorphismCoordinate_apply, sub_apply, map_sub]
    rw [eLpNorm_congr_ae heq]
    apply (hchart _ hdiff hnorm).2.trans
    apply mul_le_mul_right
    have herror := herr n (3 / 2) (by norm_num) (by norm_num)
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat] using herror
  have hreal : Tendsto (fun n ↦ Cp (3 / 2) / Real.sqrt (lam n)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, Pi.inv_apply, mul_zero] using
      (Real.tendsto_sqrt_atTop.comp hlam).inv_tendsto_atTop.const_mul (Cp (3 / 2))
  have he : Tendsto (fun n ↦ ENNReal.ofReal (Cp (3 / 2) / Real.sqrt (lam n)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hupper := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) he
    (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hupper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ bot_le) hcoord

end CriticalPoint
