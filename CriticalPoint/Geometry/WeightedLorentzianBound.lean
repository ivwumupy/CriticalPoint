module

public import CriticalPoint.Geometry.WeightedEnergyIdentity
public import CriticalPoint.Geometry.WeightedLogEnergyGradient
import CriticalPoint.Analysis.LogLorentzianWeight
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A critical-count-uniform Lorentzian weighted energy bound

For an actual Morse eigenfunction with positive eigenvalue and regular zero on
an original compact Hausdorff smooth Borel surface, write `E = ‖grad u‖² + lam*u²`,
`v = log E`, and `A = weightedLogEnergyGradient u lam`. If its actual critical set
has cardinality at most `N`, then for every `R > 0`,

`∫ A² / (R² + v²) ≤ (4*pi*N + 2*∫ |K|) * pi/R`.

The normalized weighted length `B = A / sqrt(R² + v²)` also belongs to `L²`, so
the estimate supplies the finite-norm guard required by weighted absorption.
All gradients, norms, Hessians, curvature and volume use the same explicit metric.
No connectedness, nonemptiness, normalization, or assumed integral identity is needed.

Positive actual energy makes `logLorentzianWeight R` smooth at every energy value.
Its exact derivative and the actual square law for `A` specialize the proved
weighted energy identity, retaining totalized division even at critical points.
The primitive lies in `[0, pi/R]`; each genuine Hessian-sign term is at most
`pi/R`, and the actual finite critical cardinality is at most `N`. The curvature
term is bounded below by `-(pi/R)*∫ |K|`. These bounds yield the uniform estimate.
Only the separate `MemLp` guard uses fixed-function finiteness, via `|B| ≤ A/R`;
that qualitative finiteness is not used to obtain the count-uniform constant.

Source: Gu–Yau, `critical-points.pdf`, Proposition 2.2, Eq. (2.8), and the smooth
Lorentzian specialization of Proposition 2.3 with the profile (2.11), as used
in Proposition 2.4. No general piecewise-weight or absorption estimate is asserted.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff BigOperators

noncomputable section
namespace CriticalPoint

private theorem lorentzian_sign_mul_le (d w c : ℝ) (hw : 0 ≤ w) (hwc : w ≤ c) :
    d / |d| * w ≤ c := by
  have hd : d / |d| ≤ 1 := by
    by_cases h : d = 0
    · simp [h]
    · exact (div_le_one (abs_pos.mpr h)).2 (le_abs_self d)
  exact (mul_le_mul_of_nonneg_right hd hw).trans (by simpa only [one_mul] using hwc)

private theorem lorentzian_curvature_lower (k w c : ℝ) (hw : 0 ≤ w) (hwc : w ≤ c) :
    -(c * |k|) ≤ k * w := by
  have h₁ := mul_le_mul_of_nonneg_right hwc (abs_nonneg k)
  have h₂ := mul_le_mul_of_nonneg_right (neg_abs_le k) hw
  nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- The actual Lorentzian weighted logarithmic-energy bound, uniform in the
positive eigenvalue and the Morse eigenfunction when the critical count is bounded.
The `MemLp` conjunct supplies the finite `L²` guard for `B = A / sqrt(R² + v²)`. -/
public theorem integral_weightedLogEnergyGradient_lorentzian_le
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI _lorentzianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsEigenfunction u lam)
    (hlam : 0 < lam)
    (hm : letI _lorentzianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsMorse u)
    (hreg : ZeroIsRegular u) (N : ℕ) (hN : (criticalSet u).encard ≤ N)
    (R : ℝ) (hR : 0 < R) :
    letI _lorentzianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    let v : M → ℝ := fun x ↦ Real.log (E x)
    let A : M → ℝ := weightedLogEnergyGradient u lam
    let B : M → ℝ := fun x ↦ A x / Real.sqrt (R ^ 2 + v x ^ 2)
    MemLp B 2 (riemannianVolume g) ∧
      (∫ x, A x ^ 2 / (R ^ 2 + v x ^ 2) ∂riemannianVolume g) ≤
        (4 * Real.pi * (N : ℝ) + 2 * ∫ x, |gaussianCurvature x| ∂riemannianVolume g) *
          Real.pi / R := by
  classical
  let _lorentzianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let v : M → ℝ := fun x ↦ Real.log (E x)
  let A : M → ℝ := weightedLogEnergyGradient u lam
  let B : M → ℝ := fun x ↦ A x / Real.sqrt (R ^ 2 + v x ^ 2)
  let F : ℝ → ℝ := logLorentzianWeight R
  let c : ℝ := Real.pi / R
  let S : Finset M := (criticalSet_finite_of_isMorse u hm).toFinset
  have hEpos (x : M) : 0 < E x := energy_pos_on_surface hlam hreg x
  have hEc : Continuous E := (energy_contMDiff u hu.1 lam).continuous
  have hvc : Continuous v := hEc.log (fun x ↦ (hEpos x).ne')
  have hFc (x : M) : ContDiffAt ℝ ∞ F (E x) :=
    ((logLorentzianWeight_properties hR).2 (E x) (hEpos x)).1
  have hFrange (s : ℝ) : 0 ≤ F s ∧ F s ≤ c :=
    (logLorentzianWeight_properties hR).1 s
  have hFderiv (x : M) : deriv F (E x) = 1 / (E x * (R ^ 2 + v x ^ 2)) :=
    ((logLorentzianWeight_properties hR).2 (E x) (hEpos x)).2.2
  have hA : MemLp A 2 (riemannianVolume g) :=
    memLp_weightedLogEnergyGradient g u hu.1 lam hlam hreg 2
  have hD : Continuous (fun x : M ↦ Real.sqrt (R ^ 2 + v x ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (hvc.pow 2))
  have hB : MemLp B 2 (riemannianVolume g) := by
    apply (hA.const_mul (1 / R)).mono'
      (hA.aestronglyMeasurable.div₀ hD.measurable.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x ↦ by
      have hDx : R ≤ Real.sqrt (R ^ 2 + v x ^ 2) := by
        calc
          R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR.le).symm
          _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (v x)))
      have hAn : 0 ≤ A x := weightedLogEnergyGradient_nonneg u lam x
      change ‖A x / Real.sqrt (R ^ 2 + v x ^ 2)‖ ≤ (1 / R) * A x
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hAn (Real.sqrt_nonneg _))]
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using
        div_le_div_of_nonneg_left hAn hR hDx
  refine ⟨hB, ?_⟩
  have hident := integral_weighted_energy_identity g u lam hu hm F hFc
  have heq (x : M) : deriv F (E x) *
      (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2) =
      A x ^ 2 / (R ^ 2 + v x ^ 2) := by
    rw [hFderiv]
    change 1 / (E x * (R ^ 2 + v x ^ 2)) *
      (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2) =
      weightedLogEnergyGradient u lam x ^ 2 / (R ^ 2 + v x ^ 2)
    rw [weightedLogEnergyGradient_sq u lam hlam hreg x]
    change 1 / (E x * (R ^ 2 + v x ^ 2)) *
      (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2) =
      (‖gradient E x‖ ^ 2 / (E x * ‖gradient u x‖ ^ 2)) / (R ^ 2 + v x ^ 2)
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hident' : (∫ x, A x ^ 2 / (R ^ 2 + v x ^ 2) ∂riemannianVolume g) =
      4 * Real.pi * (∑ p ∈ S,
        (LinearMap.det (hessian u p).toLinearMap / |LinearMap.det (hessian u p).toLinearMap|) *
          F (lam * (u p) ^ 2)) -
      2 * ∫ x, gaussianCurvature x * F (E x) ∂riemannianVolume g := by
    calc
      _ = ∫ x, deriv F (E x) * (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2)
          ∂riemannianVolume g := integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (heq x).symm)
      _ = _ := hident
  have hcard : S.card ≤ N := by
    apply ENat.natCast_le_natCast.mp
    change ((criticalSet_finite_of_isMorse u hm).toFinset.card : ℕ∞) ≤ (N : ℕ∞)
    rwa [← (criticalSet_finite_of_isMorse u hm).encard_eq_coe_toFinset_card]
  have hsum : (∑ p ∈ S,
      (LinearMap.det (hessian u p).toLinearMap / |LinearMap.det (hessian u p).toLinearMap|) *
        F (lam * (u p) ^ 2)) ≤ (N : ℝ) * c := by
    calc
      _ ≤ ∑ p ∈ S, c := Finset.sum_le_sum fun p _ ↦
        lorentzian_sign_mul_le _ _ c (hFrange _).1 (hFrange _).2
      _ = (S.card : ℝ) * c := by simp
      _ ≤ (N : ℝ) * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (div_nonneg Real.pi_pos.le hR.le)
  have hW : Continuous (fun x : M ↦ F (E x)) := continuous_iff_continuousAt.mpr
    (fun x ↦ (hFc x).continuousAt.comp (f := E) (x := x) hEc.continuousAt)
  have hKc : Continuous (fun x : M ↦ gaussianCurvature x) := gaussianCurvature_contMDiff.continuous
  have hK : Integrable (fun x : M ↦ gaussianCurvature x * F (E x)) (riemannianVolume g) :=
    (hKc.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKabs : Integrable (fun x : M ↦ |gaussianCurvature x|) (riemannianVolume g) :=
    hKc.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKlower : -(c * ∫ x, |gaussianCurvature x| ∂riemannianVolume g) ≤
      ∫ x, gaussianCurvature x * F (E x) ∂riemannianVolume g := by
    calc
      _ = ∫ x, -(c * |gaussianCurvature x|) ∂riemannianVolume g := by
        rw [integral_neg, integral_const_mul]
      _ ≤ _ := integral_mono (hKabs.const_mul c).neg hK fun x ↦
        lorentzian_curvature_lower _ _ c (hFrange _).1 (hFrange _).2
  rw [hident']
  have hs := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4 * Real.pi by positivity)
  have hk := mul_le_mul_of_nonneg_left hKlower (show (0 : ℝ) ≤ 2 by norm_num)
  calc
    _ ≤ 4 * Real.pi * ((N : ℝ) * c) +
        2 * (c * ∫ x, |gaussianCurvature x| ∂riemannianVolume g) := by linarith
    _ = _ := by dsimp only [c]; ring

end CriticalPoint
