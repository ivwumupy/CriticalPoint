module

public import CriticalPoint.Analysis.SurfaceSobolevLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import CriticalPoint.Analysis.SurfacePoincare
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sobolev–Poincare for every subcritical exponent on the actual surface

For a compact connected Hausdorff smooth Borel real surface with its given
smooth metric and every real 1 ≤ p < 2, a positive constant bounds the native
L^(2p/(2-p)) norm of each smooth mean-zero scalar by the L^p norm of its metric
gradient. The constant is chosen before the scalar. All norms and the zero-mean
condition use the given metric's Riemannian volume, and the gradient uses
exactly the bundle induced by that metric. The endpoint p = 1 is included.

Apply the proved inhomogeneous surface Sobolev inequality at p = 1 and the
connected-surface L1 Poincare theorem to bound the mean-zero L2 norm by the
gradient L1 norm. Finite-volume Holder bounds the scalar Lp norm by its L2
norm and the gradient L1 norm by its Lp norm. Substituting these bounds into
the inhomogeneous Sobolev inequality at p removes its lower-order term.
Compact smoothness supplies every finite-norm guard before real conversion.

Source: Gu–Yau, `critical-points.pdf`, p. 5, Eq. (2.10). This is the homogeneous
all-exponent estimate used in the normalized log-energy bounds of Proposition
2.4; no analytic estimate is assumed in its public statement.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace CriticalPoint

private theorem lpNorm_ofReal_le_volume_mul
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hfp : MemLp f (ENNReal.ofReal p) μ) (hfq : MemLp f (ENNReal.ofReal q) μ) :
    lpNorm f (ENNReal.ofReal p) μ ≤ lpNorm f (ENNReal.ofReal q) μ *
      μ.real univ ^ (1 / p - 1 / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have hExp : 0 ≤ 1 / p - 1 / q :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hp hpq)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (ENNReal.ofReal_le_ofReal hpq) hfp.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le] at h
  have hvfin : μ univ ^ (1 / p - 1 / q) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hExp (measure_ne_top μ univ)
  have hr := (ENNReal.toReal_le_toReal hfp.ne (ENNReal.mul_ne_top hfq.ne hvfin)).mpr h
  simpa only [Measure.real, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    toReal_eLpNorm] using hr

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- Every real `1 ≤ p < 2` has a positive Sobolev–Poincare constant uniform
in smooth scalars with zero integral against the original Riemannian volume.
The original metric gradient is used, and compact smoothness makes both
native norms finite before passing to real values. -/
public theorem surface_meanZero_sobolev_lpNorm (g : SmoothMetric M)
    (p : ℝ) (hp : 1 ≤ p) (hp2 : p < 2) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ S : ℝ, 0 < S ∧ ∀ (v : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ v →
      (∫ x, v x ∂riemannianVolume g) = 0 →
      lpNorm v (ENNReal.ofReal (2 * p / (2 - p))) (riemannianVolume g) ≤
        S * lpNorm (fun x ↦ ‖gradient v x‖) (ENNReal.ofReal p) (riemannianVolume g) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA, hSob⟩ := surface_sobolev_lp g p hp hp2
  obtain ⟨D, hD, hSob1⟩ := surface_sobolev_lp g 1 le_rfl (by norm_num)
  norm_num only [mul_one, sub_self, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num,
    div_one, ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hSob1
  obtain ⟨P, hP, hPoi⟩ := integral_abs_sub_mean_le_gradient g
  let μ := riemannianVolume g
  let U : ℝ := μ.real univ ^ (1 / p - 1 / 2)
  let V : ℝ := μ.real univ ^ (1 - 1 / p)
  let B : ℝ := U * D * (P + 1) * V
  have hU : 0 ≤ U := Real.rpow_nonneg measureReal_nonneg _
  have hV : 0 ≤ V := Real.rpow_nonneg measureReal_nonneg _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨A * (B + 1), mul_pos hA (by positivity), ?_⟩
  intro v hv hmean
  let G : M → ℝ := fun x ↦ ‖gradient v x‖
  have hG : Continuous G := by
    have h := gradient_contMDiff v hv
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
      (h.inner_bundle h).continuous.sqrt
  have hvLp (r : ℝ≥0∞) : MemLp v r μ :=
    hv.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  have hGLp (r : ℝ≥0∞) : MemLp G r μ :=
    hG.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace G)
  have hL1 : lpNorm v 1 μ ≤ P * lpNorm G 1 μ := by
    rw [lpNorm_one_eq_integral_norm (hvLp 1).aestronglyMeasurable,
      lpNorm_one_eq_integral_norm (hGLp 1).aestronglyMeasurable]
    simpa only [G, μ, hmean, zero_div, sub_zero, Real.norm_eq_abs, abs_norm] using hPoi v hv
  have hSob1R : lpNorm v 2 μ ≤ D * (lpNorm v 1 μ + lpNorm G 1 μ) := by
    have hfin := ENNReal.add_ne_top.mpr ⟨(hvLp 1).ne, (hGLp 1).ne⟩
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_add (hvLp 1).ne (hGLp 1).ne,
      ENNReal.toReal_ofReal hD.le, toReal_eLpNorm] using
      (ENNReal.toReal_le_toReal (hvLp 2).ne
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).mpr (hSob1 v hv)
  have hL2 : lpNorm v 2 μ ≤ D * (P + 1) * lpNorm G 1 μ := by
    calc
      _ ≤ D * (lpNorm v 1 μ + lpNorm G 1 μ) := hSob1R
      _ ≤ D * (P * lpNorm G 1 μ + lpNorm G 1 μ) :=
        mul_le_mul_of_nonneg_left (add_le_add hL1 le_rfl) hD.le
      _ = _ := by ring
  have hvVolume : lpNorm v (ENNReal.ofReal p) μ ≤ lpNorm v 2 μ * U := by
    simpa only [ENNReal.ofReal_ofNat, U] using
      lpNorm_ofReal_le_volume_mul (lt_of_lt_of_le zero_lt_one hp) hp2.le
        (hvLp (ENNReal.ofReal p)) (hvLp (ENNReal.ofReal 2))
  have hGVolume : lpNorm G 1 μ ≤ lpNorm G (ENNReal.ofReal p) μ * V := by
    simpa only [ENNReal.ofReal_one, div_one, V] using
      lpNorm_ofReal_le_volume_mul zero_lt_one hp
        (hGLp (ENNReal.ofReal 1)) (hGLp (ENNReal.ofReal p))
  have hLp : lpNorm v (ENNReal.ofReal p) μ ≤ B * lpNorm G (ENNReal.ofReal p) μ := by
    calc
      _ ≤ lpNorm v 2 μ * U := hvVolume
      _ ≤ (D * (P + 1) * lpNorm G 1 μ) * U := mul_le_mul_of_nonneg_right hL2 hU
      _ ≤ (D * (P + 1) * (lpNorm G (ENNReal.ofReal p) μ * V)) * U := by
        gcongr
      _ = _ := by dsimp only [B]; ring
  have hSobR : lpNorm v (ENNReal.ofReal (2 * p / (2 - p))) μ ≤
      A * (lpNorm v (ENNReal.ofReal p) μ + lpNorm G (ENNReal.ofReal p) μ) := by
    have hfin := ENNReal.add_ne_top.mpr
      ⟨(hvLp (ENNReal.ofReal p)).ne, (hGLp (ENNReal.ofReal p)).ne⟩
    simpa only [ENNReal.toReal_mul,
      ENNReal.toReal_add (hvLp (ENNReal.ofReal p)).ne (hGLp (ENNReal.ofReal p)).ne,
      ENNReal.toReal_ofReal hA.le, toReal_eLpNorm] using
      (ENNReal.toReal_le_toReal (hvLp _).ne
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).mpr (hSob v hv)
  calc
    _ ≤ A * (lpNorm v (ENNReal.ofReal p) μ + lpNorm G (ENNReal.ofReal p) μ) := hSobR
    _ ≤ A * (B * lpNorm G (ENNReal.ofReal p) μ + lpNorm G (ENNReal.ofReal p) μ) :=
      mul_le_mul_of_nonneg_left (add_le_add hLp le_rfl) hA.le
    _ = _ := by ring

end CriticalPoint
