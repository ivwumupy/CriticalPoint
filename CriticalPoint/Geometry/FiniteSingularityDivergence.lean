module

import CriticalPoint.Geometry.ChartRadialCutoffPairing
import CriticalPoint.Geometry.MetricChartUniformBounds
import CriticalPoint.Analysis.RadialIntegralLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
public import CriticalPoint.Geometry.RiemannianDivergence
import CriticalPoint.Geometry.ConnectionCoordinates
import CriticalPoint.Geometry.FiniteChartCutoffs
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Divergence across finitely many bounded singularities

On a compact Hausdorff smooth Borel surface, let an actual tangent field be
smooth outside a finite set and bounded in the given smooth metric. If an
integrable scalar agrees there with the trace of its actual Levi-Civita
derivative, its integral against that metric's Riemannian volume is zero.
There is no orientation, regularity at the marked points, supplied weak
identity, or boundary-limit hypothesis. All metric-dependent constructions
retain exactly the bundle induced by the metric argument.

Literal shrinking chart cutoffs vanish on genuine neighborhoods of the marked
points. Multiplication makes the field globally smooth, so the actual smooth
divergence theorem and the guarded Leibniz rule give a finite cutoff balance.
Compact chart metric comparison turns the actual norm bound into a bound on
the true densitized coordinate field. Its circular flux is bounded by a
constant times the radius, hence tends to zero. The actual chart radial-pairing
theorem and the weighted radial-integral limit show every cutoff pairing tends
to zero. Finally, finite sets have zero Riemannian volume and the scalar
cutoffs have a common bound, so dominated convergence recovers the integral.

Source: the shrinking-circle excision underlying Gu–Yau, `critical-points.pdf`,
Corollary 3.2. The finite-cutoff algebra follows the same proved geometric
argument used in `WeightedEnergyIdentity`, while the vanishing boundary term
here comes from boundedness rather than a critical-point residue. This
reusable theorem supplies the removal of the finite Morse singular set in the
actual weighted complementary projection's distributional divergence.
-/

public section

open Bundle Filter Function MeasureTheory Set Metric TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private lemma fs_field_on_target (g : SmoothMetric M) (p : M)
    (Z : ∀ y : M, TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    densitizedChartField g p Z z = metricDensity g p z •
      (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z) (Z ((extChartAt model p).symm z)) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let U : Opens Plane := ⟨(extChartAt model p).target, isOpen_extChartAt_target p⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let H : U → Plane := fun w ↦ metricDensity g p w •
    τ.continuousLinearMapAt ℝ ((extChartAt model p).symm w)
      (Z ((extChartAt model p).symm w))
  change Subtype.val.extend H 0 z = H ⟨z, hz⟩
  exact Subtype.val_injective.extend_apply H 0 ⟨z, hz⟩

private lemma fs_coordinate_bound (g : SmoothMetric M) (p : M)
    (Z : ∀ y : M, TangentSpace model y)
    (hbound : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩; ∃ B : ℝ, ∀ y, ‖Z y‖ ≤ B) :
    ∃ δ > 0, ∃ C : ℝ, ∀ z : Plane, ‖z - extChartAt model p p‖ < δ →
      ‖densitizedChartField g p Z z‖ ≤ C := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨B, hB⟩ := hbound
  obtain ⟨δ, hδ, htarget⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := model) p).mem_nhds (mem_extChartAt_target p))
  obtain ⟨c, C, hc, hcC, hcomp⟩ := exists_metricChart_uniformBounds g p
    (closedBall (extChartAt model p p) δ) (isCompact_closedBall _ _) htarget
  let D : ℝ := max 1 (B ^ 2 / c)
  refine ⟨δ, hδ, C * D, ?_⟩
  intro z hz
  have hzK : z ∈ closedBall (extChartAt model p p) δ := by
    simpa only [mem_closedBall, dist_eq_norm] using hz.le
  have hzt := htarget hzK
  let y : M := (extChartAt model p).symm z
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let v : Plane := τ.continuousLinearMapAt ℝ y (Z y)
  have hy : y ∈ τ.baseSet := by
    simpa only [y, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hzt
  have hv : τ.symmL ℝ y v = Z y := τ.symmL_continuousLinearMapAt hy (Z y)
  have hsq : c * ‖v‖ ^ 2 ≤ ‖Z y‖ ^ 2 := by
    have h := ((hcomp z hzK).2.2 v).1
    change c * ‖v‖ ^ 2 ≤ g.inner y (τ.symmL ℝ y v) (τ.symmL ℝ y v) at h
    rw [hv] at h
    change c * ‖v‖ ^ 2 ≤ inner ℝ (Z y) (Z y) at h
    rwa [real_inner_self_eq_norm_sq] at h
  have hB0 : 0 ≤ B := (norm_nonneg (Z y)).trans (hB y)
  have hsqB : c * ‖v‖ ^ 2 ≤ B ^ 2 := hsq.trans (by nlinarith [hB y, norm_nonneg (Z y)])
  have hvD : ‖v‖ ≤ D := by
    by_cases hsmall : ‖v‖ ≤ 1
    · exact hsmall.trans (le_max_left _ _)
    · have hlarge : 1 < ‖v‖ := lt_of_not_ge hsmall
      apply le_trans _ (le_max_right _ _)
      apply (le_div_iff₀ hc).mpr
      nlinarith [sq_nonneg (‖v‖ - 1)]
  rw [fs_field_on_target g p Z hzt, norm_smul, Real.norm_eq_abs,
    abs_of_pos ((metricDensity_pos_and_contDiffOn g p).1 z hzt)]
  exact mul_le_mul (hcomp z hzK).2.1 hvD (norm_nonneg _) (hc.trans_le hcC).le

private lemma fs_circularFlux_limit (Y : ℂ → ℂ)
    (hbound : ∃ δ > 0, ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < δ → ‖Y z‖ ≤ C) :
    Tendsto (circularFlux Y) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ, C, hC⟩ := hbound
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg (Y 0)).trans (hC 0 (by simpa using hδ))
  have hzero : Tendsto (fun r : ℝ ↦ r * C * (2 * Real.pi)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id : Tendsto (fun r : ℝ ↦ r) (𝓝 0) (𝓝 0)).mono_left
      nhdsWithin_le_nhds).mul_const C).mul_const (2 * Real.pi)
  apply squeeze_zero_norm' _ hzero
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  unfold circularFlux
  have hnorm (θ : ℝ) :
      ‖r * inner ℝ (Y (r • Complex.exp (θ * Complex.I))) (Complex.exp (θ * Complex.I))‖ ≤ r * C := by
    have he : ‖Complex.exp (θ * Complex.I)‖ = 1 := by simp
    have hz : ‖r • Complex.exp (θ * Complex.I)‖ < δ := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, he, mul_one] using hr.2
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hr.1]
    apply mul_le_mul_of_nonneg_left _ hr.1.le
    calc
      ‖inner ℝ (Y (r • Complex.exp (θ * Complex.I))) (Complex.exp (θ * Complex.I))‖ ≤
          ‖Y (r • Complex.exp (θ * Complex.I))‖ * ‖Complex.exp (θ * Complex.I)‖ := norm_inner_le_norm _ _
      _ ≤ C := by simpa only [he, mul_one] using hC _ hz
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 2 * Real.pi) (fun θ _ ↦ hnorm θ)
  simpa only [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_comm (r * C)] using h


attribute [local instance] connectionCoordinatesMetricC1

section Differential
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem fs_trace_smul (χ : M → ℝ)
    (X : ∀ x : M, TangentSpace model x) {x : M}
    (hχ : MDifferentiableAt model 𝓘(ℝ, ℝ) χ x)
    (hX : MDifferentiableAt model model.tangent
      (fun y ↦ (X y : TangentBundle model M)) x) :
    LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M (fun y ↦ χ y • X y) x).toLinearMap =
      χ x * LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap +
        mvfderiv model χ x (X x) := by
  change LinearMap.trace ℝ (TangentSpace model x)
    (CovariantDerivative.leviCivitaConnection model M (χ • X) x).toLinearMap = _
  rw [(CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.leibniz hX hχ]
  change LinearMap.trace ℝ (TangentSpace model x)
      (χ x • (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap +
        (mvfderiv model χ x).toLinearMap.smulRight (X x)) = _
  simp only [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
  rfl

end Differential

private theorem fs_cutoff_contMDiff (S : Set M) (Φ : M → ℝ)
    (hΦ : ContMDiff model 𝓘(ℝ, ℝ) ∞ Φ)
    (hzero : ∀ p ∈ S, Φ =ᶠ[𝓝 p] 0)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) x) :
    ContMDiff model model.tangent ∞
      (fun y ↦ ((Φ y • X y : TangentSpace model y) : TangentBundle model M)) := by
  intro x
  by_cases hx : x ∈ S
  · have h0 : ContMDiffAt model model.tangent ∞
        (fun y ↦ ((0 : TangentSpace model y) : TangentBundle model M)) x :=
      contMDiffAt_zeroSection ℝ (TangentSpace model)
    apply h0.congr_of_eventuallyEq
    filter_upwards [hzero x hx] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy, zero_smul]
  · exact (hΦ x).smul_section (hX x hx)

omit [IsManifold model ∞ M] in
private theorem fs_mvfderiv_cutoff (S : Finset M) (χ : M → M → ℝ)
    (hχ : ∀ p ∈ S, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ p)) (x : M)
    (v : TangentSpace model x) :
    mvfderiv model (fun y ↦ 1 - ∑ p ∈ S, χ p y) x v =
      -(∑ p ∈ S, mvfderiv model (χ p) x v) := by
  have hs : ContMDiff model 𝓘(ℝ, ℝ) ∞ (∑ p ∈ S, χ p) :=
    by simpa only [← Finset.sum_apply] using contMDiff_finsetSum hχ
  have hd : mvfderiv model (∑ p ∈ S, χ p) x = ∑ p ∈ S, mvfderiv model (χ p) x := by
    change mfderiv model 𝓘(ℝ, ℝ) (∑ p ∈ S, χ p) x =
      ∑ p ∈ S, mfderiv model 𝓘(ℝ, ℝ) (χ p) x
    exact (HasMFDerivAt.sum fun p hp ↦ ((hχ p hp x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have heq : (fun y ↦ 1 - ∑ p ∈ S, χ p y) = (fun _ : M ↦ (1 : ℝ)) - ∑ p ∈ S, χ p := by
    funext y
    simp only [Pi.sub_apply, Finset.sum_apply]
  rw [heq, mvfderiv_sub mdifferentiableAt_const (hs.mdifferentiable (by simp) x),
    mvfderiv_const, hd]
  simp only [zero_sub, neg_apply, sum_apply]

private theorem fs_cutoff_integral_limit {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [NullSingletonClass μ] (S : Finset A)
    (Φ : ℝ → A → ℝ) (d : A → ℝ) (hd : Integrable d μ) (B : ℝ)
    (hΦ : ∀ᶠ r : ℝ in 𝓝[>] 0, AEStronglyMeasurable (Φ r) μ)
    (hbound : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x, |Φ r x| ≤ B)
    (hone : ∀ x : A, x ∉ S → ∀ᶠ r : ℝ in 𝓝[>] 0, Φ r x = 1) :
    Tendsto (fun r : ℝ ↦ ∫ x, Φ r x * d x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, d x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ B * ‖d x‖)
  · filter_upwards [hΦ] with r hr
    exact hr.mul hd.aestronglyMeasurable
  · filter_upwards [hbound] with r hr
    exact Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hr x) (norm_nonneg _)
  · exact hd.norm.const_mul B
  · filter_upwards [S.finite_toSet.countable.ae_notMem μ] with x hx
    have heq : (fun r : ℝ ↦ d x) =ᶠ[𝓝[>] 0] (fun r ↦ Φ r x * d x) := by
      filter_upwards [hone x hx] with r hr
      simp only [hr, one_mul]
    exact tendsto_const_nhds.congr' heq

section Global
variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private theorem fs_finite_cutoff_balance (g : SmoothMetric M)
    (S : Finset M) (χ : M → M → ℝ)
    (hχ : ∀ p ∈ S, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ p))
    (X : ∀ x : M, TangentSpace model x)
    (hX : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) x)
    (d : M → ℝ) (hd : Integrable d (riemannianVolume g))
    (hdiv : letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ x ∉ S, LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap = d x)
    (hzero : ∀ p ∈ S, (fun y ↦ 1 - ∑ q ∈ S, χ q y) =ᶠ[𝓝 p] 0)
    (B : ℝ) (hbound : ∀ x, |1 - ∑ p ∈ S, χ p x| ≤ B)
    (hPair : ∀ p ∈ S, Integrable (fun x ↦ mvfderiv model (χ p) x (X x))
      (riemannianVolume g)) :
    (∫ x, (1 - ∑ p ∈ S, χ p x) * d x ∂riemannianVolume g) =
      ∑ p ∈ S, ∫ x, mvfderiv model (χ p) x (X x) ∂riemannianVolume g := by
  let _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let Φ : M → ℝ := fun x ↦ 1 - ∑ p ∈ S, χ p x
  have hΦ : ContMDiff model 𝓘(ℝ, ℝ) ∞ Φ :=
    contMDiff_const.sub (contMDiff_finsetSum hχ)
  have hZ : ContMDiff model model.tangent ∞
      (fun x ↦ ((Φ x • X x : TangentSpace model x) : TangentBundle model M)) :=
    fs_cutoff_contMDiff (S : Set M) Φ hΦ hzero X hX
  have hzeroInt := (integral_trace_leviCivita_eq_zero g (fun x ↦ Φ x • X x) hZ).2
  have hΦd : Integrable (fun x ↦ Φ x * d x) (riemannianVolume g) :=
    hd.bdd_mul hΦ.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbound x)
  have heq : (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ Φ y • X y) x).toLinearMap) =ᵐ[riemannianVolume g]
      (fun x ↦ Φ x * d x - ∑ p ∈ S, mvfderiv model (χ p) x (X x)) := by
    filter_upwards [S.finite_toSet.countable.ae_notMem (riemannianVolume g)] with x hx
    rw [fs_trace_smul Φ X (hΦ.mdifferentiable (by simp) x)
      ((hX x hx).mdifferentiableAt (by simp)), hdiv x hx]
    change Φ x * d x + mvfderiv model (fun y ↦ 1 - ∑ p ∈ S, χ p y) x (X x) = _
    rw [fs_mvfderiv_cutoff S χ hχ x (X x)]
    rfl
  have hI : (∫ x, Φ x * d x - ∑ p ∈ S, mvfderiv model (χ p) x (X x)
      ∂riemannianVolume g) = 0 :=
    (integral_congr_ae heq.symm).trans hzeroInt
  rw [integral_sub hΦd (integrable_finsetSum S hPair), integral_finsetSum S hPair] at hI
  exact sub_eq_zero.mp hI

private theorem fs_finite_cutoff_limit (g : SmoothMetric M)
    (S : Finset M) (χ : M → ℝ → M → ℝ)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) x)
    (d : M → ℝ) (hd : Integrable d (riemannianVolume g))
    (hdiv : letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ x ∉ S, LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap = d x)
    (B : ℝ)
    (hcut : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∀ p ∈ S, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ p r)) ∧
      (∀ p ∈ S, (fun x ↦ 1 - ∑ q ∈ S, χ q r x) =ᶠ[𝓝 p] 0) ∧
      (∀ x, |1 - ∑ p ∈ S, χ p r x| ≤ B))
    (haway : ∀ x : M, x ∉ S → ∀ᶠ r : ℝ in 𝓝[>] 0, 1 - ∑ p ∈ S, χ p r x = 1)
    (hPair : ∀ p ∈ S, ∀ᶠ r : ℝ in 𝓝[>] 0,
      Integrable (fun x ↦ mvfderiv model (χ p r) x (X x)) (riemannianVolume g))
    (L : M → ℝ)
    (hL : ∀ p ∈ S, Tendsto (fun r : ℝ ↦
      ∫ x, mvfderiv model (χ p r) x (X x) ∂riemannianVolume g)
      (𝓝[>] 0) (𝓝 (L p))) :
    (∫ x, d x ∂riemannianVolume g) = ∑ p ∈ S, L p := by
  let Φ : ℝ → M → ℝ := fun r x ↦ 1 - ∑ p ∈ S, χ p r x
  have hmeas : ∀ᶠ r : ℝ in 𝓝[>] 0, AEStronglyMeasurable (Φ r) (riemannianVolume g) := by
    filter_upwards [hcut] with r hr
    have hs : ContMDiff model 𝓘(ℝ, ℝ) ∞ (Φ r) :=
      contMDiff_const.sub (contMDiff_finsetSum hr.1)
    exact hs.continuous.measurable.aestronglyMeasurable
  have hbound : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x, |Φ r x| ≤ B := hcut.mono fun _ hr ↦ hr.2.2
  have hIntLim := fs_cutoff_integral_limit (riemannianVolume g) S Φ d hd B hmeas hbound haway
  have hPairAll : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ S,
      Integrable (fun x ↦ mvfderiv model (χ p r) x (X x)) (riemannianVolume g) :=
    (eventually_all_finset S).mpr hPair
  have hEq : (fun r : ℝ ↦ ∫ x, Φ r x * d x ∂riemannianVolume g) =ᶠ[𝓝[>] 0]
      (fun r ↦ ∑ p ∈ S, ∫ x, mvfderiv model (χ p r) x (X x) ∂riemannianVolume g) := by
    filter_upwards [hcut, hPairAll] with r hr hPr
    exact fs_finite_cutoff_balance g S (fun p ↦ χ p r) hr.1 X hX d hd hdiv
      hr.2.1 B hr.2.2 hPr
  have hSumLim := tendsto_finsetSum S hL
  exact tendsto_nhds_unique hIntLim (hSumLim.congr' hEq.symm)

end Global

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private theorem fs_pairing_limit (g : SmoothMetric M) (S : Finset M) (p : M) (hp : p ∈ S)
    (Z : ∀ x : M, TangentSpace model x)
    (hZ : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (Z y : TangentBundle model M)) x)
    (hbound : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩; ∃ B : ℝ, ∀ x, ‖Z x‖ ≤ B)
    (η : ContDiffBump (0 : ℝ)) (hin : η.rIn = 1 / 4) (hout : η.rOut = 1) :
    let χ : ℝ → M → ℝ := fun r ↦ chartScalarExtension p
      (fun z : Plane ↦ η (‖z - extChartAt model p p‖ ^ 2 / r ^ 2))
    (∀ᶠ r : ℝ in 𝓝[>] 0,
      Integrable (fun x ↦ mvfderiv model (χ r) x (Z x)) (riemannianVolume g)) ∧
    Tendsto (fun r : ℝ ↦ ∫ x, mvfderiv model (χ r) x (Z x) ∂riemannianVolume g)
      (𝓝[>] 0) (𝓝 0) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let χ : ℝ → M → ℝ := fun r ↦ chartScalarExtension p
    (fun z : Plane ↦ η (‖z - extChartAt model p p‖ ^ 2 / r ^ 2))
  let J : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let Y : ℂ → ℂ := fun z ↦ J (densitizedChartField g p Z
    (J.symm z + extChartAt model p p))
  have hZon : ContMDiffOn model model.tangent ∞
      (fun x ↦ (Z x : TangentBundle model M)) (S : Set M)ᶜ :=
    fun x hx ↦ (hZ x hx).contMDiffWithinAt
  have hTransfer := eventually_integral_chartRadialCutoff_eq_circularFlux
    g S p hp Z hZon η hin hout J
  have hpair (r : ℝ) : (fun x ↦ inner ℝ (Z x) (gradient (χ r) x)) =
      (fun x ↦ mvfderiv model (χ r) x (Z x)) := by
    funext x
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  change ∀ᶠ r : ℝ in 𝓝[>] 0,
    ContinuousOn Y {z : ℂ | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r} ∧
    Integrable (fun x ↦ inner ℝ (Z x) (gradient (χ r) x)) (riemannianVolume g) ∧
    IntervalIntegrable (fun t : ℝ ↦ 2 * t * deriv (η : ℝ → ℝ) (t ^ 2) *
      circularFlux Y (r * t)) volume (1 / 2) 1 ∧
    (∫ x, inner ℝ (Z x) (gradient (χ r) x) ∂riemannianVolume g) =
      ∫ t in (1 / 2 : ℝ)..1,
        2 * t * deriv (η : ℝ → ℝ) (t ^ 2) * circularFlux Y (r * t) at hTransfer
  simp_rw [hpair] at hTransfer
  have hflux : Tendsto (circularFlux Y) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨δ, hδ, C, hC⟩ := fs_coordinate_bound g p Z hbound
    apply fs_circularFlux_limit Y
    refine ⟨δ, hδ, C, fun z hz ↦ ?_⟩
    simpa only [Y, LinearIsometryEquiv.norm_map] using
      hC (J.symm z + extChartAt model p p) (by simpa using hz)
  have hlim := tendsto_weighted_radial_integral (1 / 2) 1 0
    (fun t : ℝ ↦ 2 * t * deriv (η : ℝ → ℝ) (t ^ 2)) (circularFlux Y)
    (by norm_num) (by norm_num) (continuous_radialCutoff_weight η).continuousOn hflux
    (hTransfer.mono fun _ hr ↦ hr.2.2.1)
  refine ⟨hTransfer.mono fun _ hr ↦ hr.2.1, ?_⟩
  simpa only [zero_mul] using hlim.congr' (hTransfer.mono fun _ hr ↦ hr.2.2.2.symm)

/-- A globally bounded tangent field smooth outside a finite set has total actual
divergence zero whenever its pointwise divergence off that set has an integrable
extension. The bound and Levi-Civita operator use exactly the given metric. -/
theorem integral_trace_leviCivita_eq_zero_of_finite_singularities
    (g : SmoothMetric M) (S : Finset M)
    (Z : ∀ x : M, TangentSpace model x)
    (hZ : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (Z y : TangentBundle model M)) x)
    (hbound : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩; ∃ B : ℝ, ∀ x, ‖Z x‖ ≤ B)
    (d : M → ℝ) (hd : Integrable d (riemannianVolume g))
    (hdiv : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ x ∉ S, LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M Z x).toLinearMap = d x) :
    (∫ x, d x ∂riemannianVolume g) = 0 := by
  let η : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
  let χ : M → ℝ → M → ℝ := fun p r ↦ chartScalarExtension p
    (fun z : Plane ↦ η (‖z - extChartAt model p p‖ ^ 2 / r ^ 2))
  obtain ⟨δ, hδ, hCut, hAway⟩ := exists_eventually_smooth_finiteChartCutoff S η rfl rfl
  have hcut : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∀ p ∈ S, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ p r)) ∧
      (∀ p ∈ S, (fun x ↦ 1 - ∑ q ∈ S, χ q r x) =ᶠ[𝓝 p] 0) ∧
      (∀ x, |1 - ∑ p ∈ S, χ p r x| ≤ 1 + (S.card : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have h := hCut r hr.1 hr.2
    exact ⟨fun p hp ↦ (h.1 p hp).1, h.2.2⟩
  have hPairData (p : M) (hp : p ∈ S) := fs_pairing_limit g S p hp Z hZ hbound η rfl rfl
  have h := fs_finite_cutoff_limit g S χ Z hZ d hd hdiv (1 + (S.card : ℝ))
    hcut hAway (fun p hp ↦ (hPairData p hp).1) (fun _ ↦ 0)
    (fun p hp ↦ (hPairData p hp).2)
  simpa only [Finset.sum_const_zero] using h

end CriticalPoint
