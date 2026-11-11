module

public import CriticalPoint.Analysis.HankelExtension
public import CriticalPoint.Analysis.HankelFourierFormula
import CriticalPoint.Analysis.HankelRadialScaling
import CriticalPoint.Analysis.IntegralFourierPlancherel
import CriticalPoint.Analysis.BesselTurningPointBound
import Mathlib.Tactic

/-! The integer-order Hankel isometry, Gu–Yau, Lemma A.5. -/

public noncomputable section
open MeasureTheory Set Complex FourierTransform Filter
open scoped ENNReal
namespace CriticalPoint

private theorem measurable_hankelTransform (k : ℤ) {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (hankelTransform k f) := by
  have hb : Continuous (besselJ (k : ℂ)) :=
    continuous_iff_continuousAt.mpr fun z ↦ (analyticAt_besselJ_int k z).continuousAt
  have h : Measurable (fun p : ℝ × ℝ ↦ (p.2 : ℂ) * besselJ k (↑(p.1 * p.2)) * f p.2) :=
    ((measurable_ofReal.comp measurable_snd).mul
      (hb.measurable.comp (measurable_ofReal.comp (measurable_fst.mul measurable_snd)))).mul
      (hf.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

private theorem measurable_radialLift (k : ℤ) {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (radialLift k f) := by
  unfold radialLift
  fun_prop

private theorem memLp_radialLift (k : ℤ) {f : ℝ → ℂ} (hf : Measurable f)
    {p : ℝ≥0∞} (h : MemLp f p hankelMeasure) : MemLp (radialLift k f) p := by
  have h' : MemLp (f ∘ (norm : ℂ → ℝ)) p := by
    apply MemLp.comp_of_map _ measurable_norm.aemeasurable
    rw [map_norm_hankelMeasure]
    exact h.smul_measure ENNReal.ofReal_ne_top
  exact h'.mono (measurable_radialLift k hf).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ (norm_radialLift k f z).le)

/-- The norm identity on integrable, square-integrable radial profiles. -/
theorem hankelTransform_plancherel (k : ℤ) {f : ℝ → ℂ}
    (h₁ : Integrable f hankelMeasure) (h₂ : MemLp f 2 hankelMeasure) :
    MemLp (hankelTransform k f) 2 hankelMeasure ∧
      eLpNorm (hankelTransform k f) 2 hankelMeasure = eLpNorm f 2 hankelMeasure := by
  wlog hf : Measurable f generalizing f
  · let g := h₁.aestronglyMeasurable.mk f
    have hg := h₁.aestronglyMeasurable.ae_eq_mk
    rw [hankelTransform_congr_ae k hg, eLpNorm_congr_ae hg]
    exact this (h₁.congr hg) (h₂.ae_eq hg) h₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let a := 2 * Real.pi
  have ha : 0 < a := mul_pos zero_lt_two Real.pi_pos
  let c := ENNReal.ofReal a
  let g := hankelTransform k f
  have hg : Measurable g := measurable_hankelTransform k hf
  let u := radialLift k f
  have hu := measurable_radialLift k hf
  have hu₁ : Integrable u := memLp_one_iff_integrable.mp
    (memLp_radialLift k hf (memLp_one_iff_integrable.mpr h₁))
  have hu₂ : MemLp u 2 := memLp_radialLift k hf h₂
  have hF := integral_fourier_ae_eq_L2 hu₁ hu₂
  have hnorm : eLpNorm (𝓕 u) 2 volume = eLpNorm u 2 volume := by
    rw [eLpNorm_congr_ae hF, ← Lp.enorm_def, ← Lp.enorm_toLp hu₂,
      ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  have normF (z : ℂ) : ‖𝓕 u z‖ = ‖(a : ℂ) * g (a * ‖z‖)‖ := by
    rw [fourier_radialLift _ _ hu₁, norm_mul (↑a : ℂ)]
    simp [norm_zpow, Complex.norm_exp, g, a, abs_of_pos Real.pi_pos]
  have hchange (F : ℝ → ℂ) (h : Measurable F) :
      eLpNorm (F ∘ (norm : ℂ → ℝ)) 2 volume =
        c ^ (1/2 : ℝ) * eLpNorm F 2 hankelMeasure := by
    rw [← eLpNorm_map_measure h.aestronglyMeasurable measurable_norm.aemeasurable,
      map_norm_hankelMeasure, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
    norm_num [c, a, smul_eq_mul]
  let v (r : ℝ) := g (a*r)
  have hv : Measurable v := hg.comp (measurable_const_mul a)
  have hvnorm : eLpNorm v 2 hankelMeasure =
      ENNReal.ofReal ((a^2)⁻¹) ^ (1/2 : ℝ) * eLpNorm g 2 hankelMeasure := by
    change eLpNorm (g ∘ (a * ·)) 2 hankelMeasure = _
    rw [← eLpNorm_map_measure hg.aestronglyMeasurable (measurable_const_mul a).aemeasurable,
      map_hankelMeasure_mul_left ha, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
    norm_num [smul_eq_mul]
  have hfu := eLpNorm_congr_norm_ae (p := (2:ℝ≥0∞))
    ((Lp.aestronglyMeasurable (𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure ℂ))).congr hF.symm)
    (((measurable_const.mul hv).comp measurable_norm).aestronglyMeasurable)
    (Eventually.of_forall normF)
  have huu := eLpNorm_congr_norm_ae (p := (2:ℝ≥0∞)) (μ := volume) hu.aestronglyMeasurable
    (hf.comp measurable_norm).aestronglyMeasurable (Eventually.of_forall (norm_radialLift k f))
  rw [hfu, huu, hchange _ hf] at hnorm
  change eLpNorm ((fun r ↦ (a : ℂ) * v r) ∘ (norm : ℂ → ℝ)) 2 volume = _ at hnorm
  rw [hchange (fun r ↦ (a : ℂ) * v r) (measurable_const.mul hv)] at hnorm
  have hc : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ha
  have hc' : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcancel := (ENNReal.mul_right_inj
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc) hc').ne'
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)) hc').ne).mp hnorm
  change eLpNorm ((a : ℂ) • v) 2 hankelMeasure = _ at hcancel
  rw [eLpNorm_const_smul, hvnorm] at hcancel
  have hconst : ‖(a : ℂ)‖ₑ * ENNReal.ofReal ((a^2)⁻¹) ^ (1/2 : ℝ) = 1 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul ha.le,
      Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num [ha.ne']
  rw [← mul_assoc, hconst, one_mul] at hcancel
  exact ⟨hcancel.trans_lt h₂.eLpNorm_lt_top, hcancel⟩

/-- The unique Hankel isometry of Lemma A.5, agreeing with the integral for all
integrable square-integrable profiles. -/
theorem existsUnique_hankel_isometry (k : ℤ) :
    ∃! T : Lp ℂ 2 hankelMeasure →ₗᵢ[ℂ] Lp ℂ 2 hankelMeasure,
      ∀ (f : ℝ → ℂ) (_ : Integrable f hankelMeasure) (h₂ : MemLp f 2 hankelMeasure),
        ⇑(T (h₂.toLp f)) =ᵐ[hankelMeasure] hankelTransform k f :=
  existsUnique_hankelLinearIsometry k (norm_besselJ_int_le_one k)
    (fun h₁ h₂ ↦ hankelTransform_plancherel k h₁ h₂)

end CriticalPoint
