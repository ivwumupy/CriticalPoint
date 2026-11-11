module

public import CriticalPoint.Analysis.SurfaceSobolev
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import CriticalPoint.Analysis.SurfacePoincare
import CriticalPoint.Analysis.L1L12Interpolation
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mean-zero Sobolev–Poincare on the actual surface

For a compact connected Hausdorff smooth Borel real surface and its original
smooth metric, one positive constant bounds the native L12 seminorm of every
smooth function with zero actual Riemannian-volume integral by the native
L12/7 seminorm of its actual metric gradient. A real `lpNorm` wrapper supplies
the same estimate for the weighted-gradient absorption theorem. The metric
bundle, gradient norm, and volume all use the exact given metric; no analytic
estimate is assumed.

Combine the proved inhomogeneous surface Sobolev estimate with actual L1
mean-zero Poincare. Finite-volume Holder controls the gradient L1 norm by
its L12/7 norm. Epsilon interpolation of the function's L12/7 norm between
L1 and L12, with epsilon equal to the reciprocal of twice the Sobolev
constant, absorbs half the L12 norm. Smoothness and compactness give every
finite-seminorm guard before any conversion to a real norm.

Source: Gu–Yau, `critical-points.pdf`, Eq. (2.10), at p=12/7. This module
assembles the separately proved Sobolev, Poincare, and interpolation results;
it supplies the homogeneous estimate used in Proposition 2.4.
-/

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- A uniform homogeneous Sobolev–Poincare estimate for smooth functions with
zero integral against the actual metric's Riemannian volume. -/
theorem surface_meanZero_sobolev_twelve (g : SmoothMetric M) :
    letI _sobolevPoincareMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ u →
      (∫ x, u x ∂riemannianVolume g) = 0 →
        eLpNorm u 12 (riemannianVolume g) ≤ ENNReal.ofReal C *
          eLpNorm (fun x ↦ ‖gradient u x‖) (12 / 7) (riemannianVolume g) := by
  let _sobolevPoincareMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨S, hS, hSob⟩ := surface_sobolev_twelve g
  obtain ⟨P, hP, hPoi⟩ := integral_abs_sub_mean_le_gradient g
  let μ := riemannianVolume g
  let ε : ℝ := 1 / (2 * S)
  let B : ℝ := ε ^ (-(5 / 6) : ℝ)
  let V : ℝ := μ.real univ ^ (5 / 12 : ℝ)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hB : 0 < B := Real.rpow_pos_of_pos hε _
  have hV : 0 ≤ V := Real.rpow_nonneg measureReal_nonneg _
  have hC : 0 < 2 * S * (B * P * V + 1) := by positivity
  refine ⟨2 * S * (B * P * V + 1), hC, ?_⟩
  intro u hu hmean
  let G : M → ℝ := fun x ↦ ‖gradient u x‖
  have hG : Continuous G := by
    have h := gradient_contMDiff u hu
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
      (h.inner_bundle h).continuous.sqrt
  have huLp (p : ℝ≥0∞) : MemLp u p μ :=
    hu.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
  have hGLp (p : ℝ≥0∞) : MemLp G p μ :=
    hG.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace G)
  have hum : AEStronglyMeasurable u μ := (huLp 1).aestronglyMeasurable
  have hGm : AEStronglyMeasurable G μ := (hGLp 1).aestronglyMeasurable
  have hsumfin : eLpNorm u (12 / 7) μ + eLpNorm G (12 / 7) μ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨(huLp _).ne, (hGLp _).ne⟩
  have hSobR : lpNorm u 12 μ ≤ S * (lpNorm u (12 / 7) μ + lpNorm G (12 / 7) μ) := by
    simpa only [ENNReal.toReal_mul,
      ENNReal.toReal_add (huLp (12 / 7)).ne (hGLp (12 / 7)).ne,
      ENNReal.toReal_ofReal hS.le, toReal_eLpNorm] using
      (ENNReal.toReal_le_toReal (huLp 12).ne
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsumfin)).mpr (hSob u hu)
  have hIfin : ENNReal.ofReal ε * eLpNorm u 12 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (huLp _).ne
  have hJfin : ENNReal.ofReal B * eLpNorm u 1 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (huLp _).ne
  have hInterp : lpNorm u (12 / 7) μ ≤ ε * lpNorm u 12 μ + B * lpNorm u 1 μ := by
    simpa only [ENNReal.toReal_add hIfin hJfin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal hB.le, toReal_eLpNorm] using
      (ENNReal.toReal_le_toReal (huLp (12 / 7)).ne (ENNReal.add_ne_top.mpr ⟨hIfin, hJfin⟩)).mpr
        (eLpNorm_twelveSevenths_le_epsilon_twelve_add_one u hum hε)
  have hL1 : lpNorm u 1 μ ≤ P * lpNorm G 1 μ := by
    rw [lpNorm_one_eq_integral_norm hum, lpNorm_one_eq_integral_norm hGm]
    simpa only [G, μ, hmean, zero_div, sub_zero, Real.norm_eq_abs, abs_norm] using hPoi u hu
  have hpq : (1 : ℝ≥0∞) ≤ 12 / 7 := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
    norm_num
  have hVolume := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hGm
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (12 / 7 : ℝ≥0∞).toReal = (5 / 12 : ℝ) := by
    norm_num
  rw [hexp] at hVolume
  have hvfin : μ univ ^ (5 / 12 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  have hVolumeR : lpNorm G 1 μ ≤ lpNorm G (12 / 7) μ * V := by
    have h := (ENNReal.toReal_le_toReal (hGLp 1).ne
      (ENNReal.mul_ne_top (hGLp (12 / 7)).ne hvfin)).mpr hVolume
    simpa only [V, Measure.real, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eLpNorm] using h
  have hL1' : lpNorm u 1 μ ≤ (P * V) * lpNorm G (12 / 7) μ := by
    calc
      lpNorm u 1 μ ≤ P * lpNorm G 1 μ := hL1
      _ ≤ P * (lpNorm G (12 / 7) μ * V) := mul_le_mul_of_nonneg_left hVolumeR hP.le
      _ = (P * V) * lpNorm G (12 / 7) μ := by ring
  have hchain : lpNorm u 12 μ ≤ S *
      (ε * lpNorm u 12 μ + B * ((P * V) * lpNorm G (12 / 7) μ) +
        lpNorm G (12 / 7) μ) := by
    apply hSobR.trans
    apply mul_le_mul_of_nonneg_left _ hS.le
    exact add_le_add
      (hInterp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL1' hB.le))) le_rfl
  have hSe : S * ε = 1 / 2 := by
    dsimp [ε]
    field_simp
  have hhalf : lpNorm u 12 μ ≤ (1 / 2) * lpNorm u 12 μ +
      S * (B * P * V + 1) * lpNorm G (12 / 7) μ := by
    calc
      lpNorm u 12 μ ≤ S *
          (ε * lpNorm u 12 μ + B * ((P * V) * lpNorm G (12 / 7) μ) +
            lpNorm G (12 / 7) μ) := hchain
      _ = (S * ε) * lpNorm u 12 μ + S * (B * P * V + 1) * lpNorm G (12 / 7) μ := by ring
      _ = (1 / 2) * lpNorm u 12 μ + S * (B * P * V + 1) * lpNorm G (12 / 7) μ := by rw [hSe]
  have hfinal : lpNorm u 12 μ ≤ (2 * S * (B * P * V + 1)) * lpNorm G (12 / 7) μ := by
    nlinarith only [hhalf]
  apply (ENNReal.toReal_le_toReal (huLp 12).ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hGLp (12 / 7)).ne)).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, toReal_eLpNorm] using hfinal

/-- The real-norm form of the actual mean-zero Sobolev–Poincare estimate,
ready for `weighted_gradient_absorption_twelve`. Both seminorms are proved
finite from compact smoothness before taking real values. -/
theorem surface_meanZero_sobolev_twelve_lpNorm (g : SmoothMetric M) :
    letI _sobolevPoincareMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ u →
      (∫ x, u x ∂riemannianVolume g) = 0 →
        lpNorm u 12 (riemannianVolume g) ≤ C *
          lpNorm (fun x ↦ ‖gradient u x‖) (12 / 7) (riemannianVolume g) := by
  let _sobolevPoincareMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨C, hC, hbound⟩ := surface_meanZero_sobolev_twelve g
  refine ⟨C, hC, ?_⟩
  intro u hu hmean
  have huLp : MemLp u 12 (riemannianVolume g) :=
    hu.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
  have hG : Continuous (fun x ↦ ‖gradient u x‖) := by
    have h := gradient_contMDiff u hu
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
      (h.inner_bundle h).continuous.sqrt
  have hGLp : MemLp (fun x ↦ ‖gradient u x‖) (12 / 7) (riemannianVolume g) :=
    hG.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, toReal_eLpNorm] using
    (ENNReal.toReal_le_toReal huLp.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGLp.ne)).mpr
      (hbound u hu hmean)

end CriticalPoint
