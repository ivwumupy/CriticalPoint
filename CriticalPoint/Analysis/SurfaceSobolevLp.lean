module

public import CriticalPoint.Geometry.Gradient
public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import CriticalPoint.Analysis.ChartLocalizationLp
import CriticalPoint.Geometry.ChartPartitionOfUnity
import CriticalPoint.Geometry.SurfaceCutoffLocalizationLp
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Inhomogeneous surface Sobolev inequality for every subcritical exponent

For a compact Hausdorff smooth Borel real surface with its given smooth metric,
and every real 1 ≤ p < 2, a positive constant bounds the L^(2p/(2-p)) seminorm
of every smooth scalar by the sum of its L^p seminorm and its metric-gradient
L^p seminorm. All surface seminorms use the given metric's Riemannian volume,
and the gradient uses exactly the bundle induced by that metric. The constant
depends on the surface, metric and exponent and is chosen before the scalar.
The endpoint p = 1 is included; connectedness and mean zero are unnecessary.

Choose a finite smooth partition subordinate to the original charts. The chart
image of each cutoff's support is a fixed compact set in the chart target.
Metric-density comparison transfers the localized scalar's Sobolev seminorm
back to the surface. Euclidean Gagliardo–Nirenberg–Sobolev applies with the
real exponent identity (2p/(2-p))⁻¹ = p⁻¹ - 2⁻¹. The proved cutoff-localization
Lp estimate bounds the chart derivative by the original scalar and metric
gradient. That estimate uses the genuine chart gradient bound, the gradient
product rule, and compact bounds on the fixed cutoff and its gradient.
Finally the finite-sum triangle inequality and partition identity assemble
the global bound. Only finite localization constants are converted to reals.

Source: the inhomogeneous localization ingredient for Gu–Yau,
`critical-points.pdf`, p. 5, Eq. (2.10), and Mathlib's Euclidean Sobolev theorem.
The homogeneous mean-zero Sobolev–Poincare estimate is a separate assembly.
-/

public section

open Bundle MeasureTheory Set Function
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section
namespace CriticalPoint
namespace SurfaceSobolevLp

private theorem euclidean_sobolev (p : ℝ) (hp : 1 ≤ p) (hp2 : p < 2)
    {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    eLpNorm u (ENNReal.ofReal (2 * p / (2 - p))) volume ≤
      eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Plane) p *
        eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hden : 0 < 2 - p := sub_pos.mpr hp2
  have hq0 : 0 < 2 * p / (2 - p) := div_pos (mul_pos (by norm_num) hp0) hden
  have hpn : (1 : ℝ≥0) ≤ p.toNNReal :=
    (Real.le_toNNReal_iff_coe_le hp0.le).mpr hp
  have hrel : ((2 * p / (2 - p)).toNNReal : ℝ)⁻¹ =
      (p.toNNReal : ℝ)⁻¹ - (Module.finrank ℝ Plane : ℝ)⁻¹ := by
    rw [Real.coe_toNNReal _ hq0.le, Real.coe_toNNReal _ hp0.le]
    norm_num [Plane]
    field_simp
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure Plane)
    (hu.of_le (by simp)) hc hpn (by simp [Plane]) hrel
  simpa only [Real.coe_toNNReal _ hp0.le, ENNReal.ofReal] using h

end SurfaceSobolevLp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- For every real `1 ≤ p < 2`, one positive constant controls the Sobolev
conjugate seminorm of every smooth scalar by its scalar and gradient `L^p`
seminorms, using the original smooth metric and its Riemannian volume. -/
theorem surface_sobolev_lp (g : SmoothMetric M) (p : ℝ) (hp : 1 ≤ p) (hp2 : p < 2) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ v : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ v →
      eLpNorm v (ENNReal.ofReal (2 * p / (2 - p))) (riemannianVolume g) ≤
        ENNReal.ofReal C *
          (eLpNorm v (ENNReal.ofReal p) (riemannianVolume g) +
            eLpNorm (fun x ↦ ‖gradient v x‖) (ENNReal.ofReal p) (riemannianVolume g)) := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let q : ℝ := 2 * p / (2 - p)
  have hq : 1 ≤ q := (le_div_iff₀ (sub_pos.mpr hp2)).mpr (by linarith)
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hqE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hq0 : ENNReal.ofReal q ≠ 0 := ne_of_gt (zero_lt_one.trans_le hqE)
  obtain ⟨n, a, χ, hχ, _, hc, hs, hsum⟩ := exists_finite_chart_partition (M := M)
  have hlocal : ∀ i : Fin n, ∃ C : ℝ, 0 < C ∧ ∀ v : M → ℝ,
      ContMDiff model 𝓘(ℝ, ℝ) ∞ v →
      eLpNorm (fun x ↦ χ i x * v x) (ENNReal.ofReal q) (riemannianVolume g) ≤
        ENNReal.ofReal C *
          (eLpNorm v (ENNReal.ofReal p) (riemannianVolume g) +
            eLpNorm (fun x ↦ ‖gradient v x‖) (ENNReal.ofReal p) (riemannianVolume g)) := by
    intro i
    let K : Set Plane := (extChartAt model (a i)) '' tsupport (χ i)
    have hK := chartScalarLocalization_fixedSupport (a i) (χ i) (hc i) (hs i)
    obtain ⟨A, _, hcompare⟩ := eLpNorm_chartScalarLocalization_compare g (a i) K hK.1 hK.2.1
      (ENNReal.ofReal q) hq0 ENNReal.ofReal_ne_top
    obtain ⟨B, _, _, hgrad⟩ := exists_surface_cutoff_localization_lp_bounds g (a i)
      (χ i) (hχ i) (hs i) (ENNReal.ofReal p) hpE ENNReal.ofReal_ne_top
    let E : ℝ≥0 := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Plane) p
    let R : ℝ≥0∞ := ENNReal.ofReal A * E * ENNReal.ofReal B
    have hR : R ≠ ⊤ := by dsimp only [R]; finiteness
    refine ⟨1 + R.toReal, by positivity, ?_⟩
    intro v hv
    let u : M → ℝ := fun x ↦ χ i x * v x
    have hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u := (hχ i).mul hv
    have huSupp : tsupport u ⊆ tsupport (χ i) := tsupport_mul_subset_left
    have huSource : tsupport u ⊆ (extChartAt model (a i)).source := huSupp.trans (hs i)
    have huLoc := contDiff_hasCompactSupport_chartScalarLocalization (a i) u hu
      (HasCompactSupport.of_compactSpace u) huSource
    have hfinal : eLpNorm u (ENNReal.ofReal q) (riemannianVolume g) ≤ R *
        (eLpNorm v (ENNReal.ofReal p) (riemannianVolume g) +
          eLpNorm (fun x ↦ ‖gradient v x‖) (ENNReal.ofReal p) (riemannianVolume g)) := by
      calc
        _ ≤ ENNReal.ofReal A *
            eLpNorm (chartScalarLocalization (a i) u) (ENNReal.ofReal q) volume :=
          (hcompare u hu.continuous huSource (Set.image_mono huSupp)).1
        _ ≤ ENNReal.ofReal A * (E *
            eLpNorm (fderiv ℝ (chartScalarLocalization (a i) u)) (ENNReal.ofReal p) volume) := by
          gcongr
          exact SurfaceSobolevLp.euclidean_sobolev p hp hp2 huLoc.1 huLoc.2.1
        _ ≤ ENNReal.ofReal A * (E * (ENNReal.ofReal B *
            (eLpNorm v (ENNReal.ofReal p) (riemannianVolume g) +
              eLpNorm (fun x ↦ ‖gradient v x‖) (ENNReal.ofReal p) (riemannianVolume g)))) := by
          gcongr
          exact hgrad v hv
        _ = _ := by simp only [R, mul_assoc]
    have hconstant : R ≤ ENNReal.ofReal (1 + R.toReal) := by
      calc
        R = ENNReal.ofReal R.toReal := (ENNReal.ofReal_toReal hR).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
    exact hfinal.trans (mul_le_mul_left hconstant _)
  choose C hC hlocal using hlocal
  have hsumC : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ ↦ (hC i).le
  refine ⟨1 + ∑ i, C i, by positivity, ?_⟩
  intro v hv
  have hdecomp : v = ∑ i, (fun x ↦ χ i x * v x) := by
    funext x
    simp only [Finset.sum_apply, ← Finset.sum_mul, hsum, one_mul]
  calc
    eLpNorm v (ENNReal.ofReal q) (riemannianVolume g) =
        eLpNorm (∑ i, (fun x ↦ χ i x * v x)) (ENNReal.ofReal q) (riemannianVolume g) := by
      rw [← hdecomp]
    _ ≤ ∑ i, eLpNorm (fun x ↦ χ i x * v x) (ENNReal.ofReal q) (riemannianVolume g) :=
      eLpNorm_sum_le hqE
    _ ≤ ∑ i, ENNReal.ofReal (C i) *
        (eLpNorm v (ENNReal.ofReal p) (riemannianVolume g) +
          eLpNorm (fun x ↦ ‖gradient v x‖) (ENNReal.ofReal p) (riemannianVolume g)) :=
      Finset.sum_le_sum fun i _ ↦ hlocal i v hv
    _ = ENNReal.ofReal (∑ i, C i) *
        (eLpNorm v (ENNReal.ofReal p) (riemannianVolume g) +
          eLpNorm (fun x ↦ ‖gradient v x‖) (ENNReal.ofReal p) (riemannianVolume g)) := by
      rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hC i).le)]
    _ ≤ _ := by gcongr; linarith

end CriticalPoint
