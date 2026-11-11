module

public import CriticalPoint.Geometry.EnergyRatioMoment
import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative error in the actual energy-ratio moment recurrence

On a compact Hausdorff smooth Borel surface, let `u` be an actual smooth
nonzero eigenfunction with positive eigenvalue and regular zero. For its
energy `E`, logarithmic energy `v = log E` and ratio `t = lam*u²/E`, this
module bounds the absolute error in the exact moment recurrence against a
smooth test `φ` by
`(∫ ‖grad φ‖ + (k+1)*B*∫ ‖grad v‖) / (2*sqrt lam)` whenever `B ≥ 0` bounds
`|φ|` pointwise. Every quantity and integral uses the same original explicit
smooth metric and its Riemannian volume.

The proved recurrence reduces the estimate to its actual error integrand.
The energy identity gives `0 ≤ t ≤ 1`; completing a square, through the
existing mixed-term energy inequality, gives
`|u|*‖grad u‖/E ≤ 1/(2*sqrt lam)`. Cauchy–Schwarz and the norm triangle
inequality then dominate the integrand. Smoothness of the positive-energy
factors and gradient pairings, together with finite metric volume, supplies
all integrability facts before integral comparison and linearity.

Source: Gu–Yau, `critical-points.pdf`, Theorem 2.5 proof, p. 6, immediately
after the exact moment recurrence. The natural index is shifted by one from
the paper. This estimate needs no Morse, critical-count, normalization,
connectedness, or nonemptiness assumption; uniform convergence is separate.
-/

open Bundle MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

private lemma moment_error_pointwise {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (lam a b B : ℝ) (w p q : V)
    (hlam : 0 < lam) (hE : 0 < energy lam a w)
    (_hB : 0 ≤ B) (hb : |b| ≤ B) (k : ℕ) :
    |(lam * a ^ 2 / energy lam a w) ^ k * (a / energy lam a w) *
        inner ℝ w (p - (((k : ℝ) + 1) * b) • q)| ≤
      (‖p‖ + ((k : ℝ) + 1) * B * ‖q‖) / (2 * Real.sqrt lam) := by
  let E := energy lam a w
  let t := lam * a ^ 2 / E
  let c : ℝ := (k : ℝ) + 1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hlam.le (sq_nonneg a)) hE.le
  have ht1 : t ≤ 1 := (div_le_one hE).mpr (le_add_of_nonneg_left (sq_nonneg ‖w‖))
  have htk0 : 0 ≤ t ^ k := pow_nonneg ht0 k
  have htk1 : t ^ k ≤ 1 := pow_le_one₀ ht0 ht1
  have hden : 0 < 2 * Real.sqrt lam := by positivity
  have hFactor : |a| * ‖w‖ / E ≤ 1 / (2 * Real.sqrt lam) := by
    apply (div_le_div_iff₀ hE hden).mpr
    simpa only [one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using
      mixed_term_le_energy hlam.le a w
  have hFactor' : |a / E| * ‖w‖ ≤ 1 / (2 * Real.sqrt lam) := by
    simpa only [abs_div, abs_of_pos (show 0 < E from hE), div_mul_eq_mul_div] using hFactor
  have hNorm : ‖p - (c * b) • q‖ ≤ ‖p‖ + c * B * ‖q‖ := by
    calc
      _ ≤ ‖p‖ + ‖(c * b) • q‖ := norm_sub_le _ _
      _ = ‖p‖ + c * |b| * ‖q‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
      _ ≤ _ := add_le_add_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hc) (norm_nonneg q)) _
  change |t ^ k * (a / E) * inner ℝ w (p - (c * b) • q)| ≤ _
  calc
    _ = t ^ k * |a / E| * |inner ℝ w (p - (c * b) • q)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg htk0]
    _ ≤ t ^ k * |a / E| * (‖w‖ * ‖p - (c * b) • q‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (mul_nonneg htk0 (abs_nonneg _))
    _ = t ^ k * (|a / E| * ‖w‖) * ‖p - (c * b) • q‖ := by ring
    _ ≤ 1 * (1 / (2 * Real.sqrt lam)) * (‖p‖ + c * B * ‖q‖) := by
      exact mul_le_mul (mul_le_mul htk1 hFactor' (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (by norm_num)) hNorm (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [c]; ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The exact quantitative moment error bound on the original smooth surface,
with `B` any nonnegative pointwise bound for the smooth real test function. -/
public theorem abs_integral_energyRatio_moment_error_le
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI _energyRatioMomentErrorMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsEigenfunction u lam)
    (hlam : 0 < lam) (hreg : ZeroIsRegular u)
    (φ : M → ℝ) (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ)
    (B : ℝ) (hB : 0 ≤ B) (hφB : ∀ x, |φ x| ≤ B) (k : ℕ) :
    letI _energyRatioMomentErrorMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    let v : M → ℝ := fun x ↦ Real.log (E x)
    let t : M → ℝ := fun x ↦ lam * u x ^ 2 / E x
    |2 * ((k : ℝ) + 1) * (∫ x, φ x * t x ^ (k + 1) ∂riemannianVolume g) -
        (2 * (k : ℝ) + 1) * (∫ x, φ x * t x ^ k ∂riemannianVolume g)| ≤
      ((∫ x, ‖gradient φ x‖ ∂riemannianVolume g) +
        ((k : ℝ) + 1) * B * (∫ x, ‖gradient v x‖ ∂riemannianVolume g)) /
        (2 * Real.sqrt lam) := by
  let _energyRatioMomentErrorMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let v : M → ℝ := fun x ↦ Real.log (E x)
  let t : M → ℝ := fun x ↦ lam * u x ^ 2 / E x
  let R : M → ℝ := fun x ↦ t x ^ k * (u x / E x) *
    inner ℝ (gradient u x) (gradient φ x - (((k : ℝ) + 1) * φ x) • gradient v x)
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu.1 lam
  have hE0 : ∀ x, E x ≠ 0 := fun x ↦ (energy_pos_on_surface hlam hreg x).ne'
  have hi := hE.inv₀ hE0
  have ht : ContMDiff model 𝓘(ℝ, ℝ) ∞ t :=
    (contMDiff_const.mul (hu.1.pow 2)).mul hi
  have hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v := log_energy_contMDiff u hu.1 hlam hreg
  have hR : Integrable R (riemannianVolume g) := by
    have hgu := gradient_contMDiff u hu.1
    have hgφ := gradient_contMDiff φ hφ
    have hgv := gradient_contMDiff v hv
    have hs : ContMDiff model 𝓘(ℝ, ℝ) ∞ R :=
      ((ht.pow k).mul (hu.1.mul hi)).mul
        (hgu.inner_bundle (hgφ.sub_section
          (((contMDiff_const (c := (k : ℝ) + 1)).mul hφ).smul_section hgv)))
    exact hs.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNorm (f : M → ℝ) (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f) :
      Integrable (fun x ↦ ‖gradient f x‖) (riemannianVolume g) := by
    have hg := gradient_contMDiff f hf
    have hc : Continuous (fun x ↦ ‖gradient f x‖) := by
      simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
        (hg.inner_bundle hg).continuous.sqrt
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBound : Integrable (fun x ↦
      (‖gradient φ x‖ + ((k : ℝ) + 1) * B * ‖gradient v x‖) / (2 * Real.sqrt lam))
      (riemannianVolume g) :=
    ((hNorm φ hφ).add ((hNorm v hv).const_mul (((k : ℝ) + 1) * B))).div_const _
  have hPointwise (x : M) : |R x| ≤
      (‖gradient φ x‖ + ((k : ℝ) + 1) * B * ‖gradient v x‖) / (2 * Real.sqrt lam) :=
    moment_error_pointwise lam (u x) (φ x) B (gradient u x) (gradient φ x) (gradient v x)
      hlam (energy_pos_on_surface hlam hreg x) hB (hφB x) k
  change |2 * ((k : ℝ) + 1) * (∫ x, φ x * t x ^ (k + 1) ∂riemannianVolume g) -
      (2 * (k : ℝ) + 1) * (∫ x, φ x * t x ^ k ∂riemannianVolume g)| ≤ _
  rw [integral_energyRatio_moment_recurrence g u lam hu hlam hreg φ hφ k]
  change |∫ x, R x ∂riemannianVolume g| ≤ _
  calc
    _ ≤ ∫ x, |R x| ∂riemannianVolume g := abs_integral_le_integral_abs
    _ ≤ ∫ x, (‖gradient φ x‖ + ((k : ℝ) + 1) * B * ‖gradient v x‖) /
          (2 * Real.sqrt lam) ∂riemannianVolume g := integral_mono hR.abs hBound hPointwise
    _ = _ := by
      rw [integral_div, integral_add (hNorm φ hφ) ((hNorm v hv).const_mul _), integral_const_mul]

end CriticalPoint
