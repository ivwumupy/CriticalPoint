module

public import CriticalPoint.Geometry.MetricVolumeTopology
public import CriticalPoint.Spectral.DirichletForm
import CriticalPoint.Geometry.MetricChartUniformBounds
import CriticalPoint.Geometry.MetricComponentSmoothness
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform variation of the actual Dirichlet form

For any smooth metric on the original compact Hausdorff smooth Borel surface,
its mass-plus-gradient Dirichlet form varies uniformly, relative to the base
form, in the existing C-infinity metric topology. For each positive tolerance,
one neighborhood works for every native smooth real function. The forms use
the actual gradients with their exact metric instances and the corresponding
Riemannian volumes; no conformal restriction or comparison premise is imposed.

Zeroth coordinate jets recover joint continuity of the actual metric
components. In a compact chart region, the existing positive lower bound makes
the base quadratic form strictly positive on the coordinate unit sphere.
Compactness of the region times that sphere turns strict two-sided comparisons
with factor `1 + δ` into one metric neighborhood. Degree-two homogeneity extends
the comparison to every vector, the inverse tangent trivialization transfers
it to the actual fibers, and a finite chart cover makes the neighborhood global.

Riesz duality and Cauchy–Schwarz reverse the tangent comparison to compare the
two actual gradient energies. Supremum-norm continuity of the actual volume
ratio supplies simultaneous bounds `ρ ≤ 1 + δ` and `1 ≤ (1 + δ) * ρ`. The proved
volume-ratio identity and integrability then compare the full forms in both
directions by `(1 + δ)^2`. Taking `δ = min 1 (ε / 3)` proves the relative absolute
error estimate. All intermediate coordinate and comparison facts are private.

Source: the C-infinity topology and Uhlenbeck input to Gu–Yau,
`critical-points.pdf`, p. 2, Theorem 1.2. This is the uniform form estimate needed
for continuity of the actual geometric resolvent under arbitrary metric change.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open Bundle Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology UniformConvergence

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem continuousAt_metricComponent_pair (p : M) (i j : Fin 2)
    (g : SmoothMetric M) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    ContinuousAt (fun a : SmoothMetric M × Plane ↦ metricComponent a.1 p i j a.2)
      (g, z) := by
  have hJ : Continuous (metricJets (M := M)) := continuous_induced_dom
  have hC : Continuous (fun h : SmoothMetric M ↦ metricJets h p i j 0) :=
    (continuous_apply 0).comp ((continuous_apply j).comp
      ((continuous_apply i).comp ((continuous_apply p).comp hJ)))
  obtain ⟨K, hKz, hKt, hKc⟩ := local_compact_nhds
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  have hK : ∃ K ∈ chartCompacts p, K ∈ 𝓝 z := ⟨K, ⟨hKc, hKt⟩, hKz⟩
  have hcont : ContinuousAt
      (UniformOnFun.toFun (chartCompacts p) (metricJets g p i j 0)) z :=
    ((metricComponent_contDiffOn g p i j).contDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)).continuousAt_iteratedFDeriv
      (by simp)
  have hev := (UniformOnFun.continuousAt_eval₂ hK hcont).comp (x := (g, z))
    ((hC.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd)
  change ContinuousAt
    (fun a : SmoothMetric M × Plane ↦ iteratedFDeriv ℝ 0 (metricComponent a.1 p i j) a.2)
    (g, z) at hev
  simpa only [iteratedFDeriv_zero_apply] using hev.eval_const (0 : Fin 0 → Plane)

private lemma chartUniform_frame_eq_inverseChart (p : M) (v : Plane) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v =
      mfderiv model model (extChartAt model p).symm z
        ((NormedSpace.fromTangentSpace z).symm v) := by
  have hx : (extChartAt model p).symm z ∈ (chartAt Plane p).source := by
    simpa only [extChartAt_source] using (extChartAt model p).map_target hz
  have h := congrArg
    (fun L : Plane →L[ℝ] TangentSpace model ((extChartAt model p).symm z) ↦ L v)
    (TangentBundle.symmL_trivializationAt (I := model) hx)
  change (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
      ((extChartAt model p).symm z) v =
    mfderivWithin model model (extChartAt model p).symm (Set.range model)
      (extChartAt model p ((extChartAt model p).symm z))
      ((NormedSpace.fromTangentSpace (extChartAt model p ((extChartAt model p).symm z))).symm v)
    at h
  rw [(extChartAt model p).right_inv hz] at h
  simpa [model] using h

private def chartUniform_quadratic (g : SmoothMetric M) (p : M) (z v : Plane) : ℝ :=
  g.inner ((extChartAt model p).symm z)
    ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
      ((extChartAt model p).symm z) v)
    ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
      ((extChartAt model p).symm z) v)

private lemma chartUniform_quadratic_coordinates (g : SmoothMetric M) (p : M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) (v : Plane) :
    chartUniform_quadratic g p z v =
      ∑ i : Fin 2, ∑ j : Fin 2, v i * v j * metricComponent g p i j z := by
  unfold chartUniform_quadratic
  rw [chartUniform_frame_eq_inverseChart p v hz]
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
    b, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  simp only [metricComponent, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  exact congrArg (fun t : ℝ ↦ v i * (v j * t)) (g.symm _ _ _)

private lemma chartUniform_quadratic_smul (g : SmoothMetric M) (p : M)
    (z v : Plane) (a : ℝ) :
    chartUniform_quadratic g p z (a • v) = a ^ 2 * chartUniform_quadratic g p z v := by
  simp only [chartUniform_quadratic, map_smul, smul_apply, smul_eq_mul, pow_two]
  ring

private lemma chartUniform_quadratic_continuousAt (p : M) (g : SmoothMetric M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) (v : Plane) :
    ContinuousAt (fun a : SmoothMetric M × (Plane × Plane) ↦
      chartUniform_quadratic a.1 p a.2.1 a.2.2) (g, z, v) := by
  have hsum : ContinuousAt
      (fun a : SmoothMetric M × (Plane × Plane) ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        a.2.2 i * a.2.2 j * metricComponent a.1 p i j a.2.1) (g, z, v) := by
    apply tendsto_finsetSum
    intro i _hi
    apply tendsto_finsetSum
    intro j _hj
    have hi : Continuous (fun a : SmoothMetric M × (Plane × Plane) ↦ a.2.2 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
        (continuous_snd.comp continuous_snd)
    have hj : Continuous (fun a : SmoothMetric M × (Plane × Plane) ↦ a.2.2 j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp
        (continuous_snd.comp continuous_snd)
    exact (hi.mul hj).continuousAt.mul
      ((continuousAt_metricComponent_pair p i j g hz).comp (x := (g, z, v))
        (f := fun a : SmoothMetric M × (Plane × Plane) ↦ (a.1, a.2.1))
        (continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)))
  apply hsum.congr_of_eventuallyEq
  have hz' : ∀ᶠ a : SmoothMetric M × (Plane × Plane) in 𝓝 (g, z, v),
      a.2.1 ∈ (extChartAt model p).target :=
    (continuousAt_fst.comp continuousAt_snd).preimage_mem_nhds
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  filter_upwards [hz'] with a ha
  exact chartUniform_quadratic_coordinates a.1 p ha a.2.2

private lemma eventually_chartUniform_comparison (g : SmoothMetric M) (p : M)
    (K : Set Plane) (hK : IsCompact K) (hKt : K ⊆ (extChartAt model p).target)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝 g, ∀ z ∈ K, ∀ v : Plane,
      chartUniform_quadratic h p z v ≤ (1 + δ) * chartUniform_quadratic g p z v ∧
      chartUniform_quadratic g p z v ≤ (1 + δ) * chartUniform_quadratic h p z v := by
  obtain ⟨c, C, hc, _hcC, hbounds⟩ := exists_metricChart_uniformBounds g p K hK hKt
  have hS := hK.prod (isCompact_sphere (0 : Plane) 1)
  have hunit : ∀ᶠ h in 𝓝 g, ∀ y ∈ K ×ˢ sphere (0 : Plane) 1,
      chartUniform_quadratic h p y.1 y.2 ≤ (1 + δ) * chartUniform_quadratic g p y.1 y.2 ∧
      chartUniform_quadratic g p y.1 y.2 ≤ (1 + δ) * chartUniform_quadratic h p y.1 y.2 := by
    apply hS.eventually_forall_of_forall_eventually
    rintro ⟨z, v⟩ ⟨hz, hv⟩
    have hn : ‖v‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hv
    have hpos : 0 < chartUniform_quadratic g p z v := by
      have hb := ((hbounds z hz).2.2 v).1
      change c * ‖v‖ ^ 2 ≤ chartUniform_quadratic g p z v at hb
      rw [hn, one_pow, mul_one] at hb
      exact hc.trans_le hb
    have hh := chartUniform_quadratic_continuousAt p g (hKt hz) v
    have hg : ContinuousAt (fun a : SmoothMetric M × (Plane × Plane) ↦
        chartUniform_quadratic g p a.2.1 a.2.2) (g, z, v) :=
      (chartUniform_quadratic_continuousAt p g (hKt hz) v).comp
        (x := (g, z, v)) (f := fun a : SmoothMetric M × (Plane × Plane) ↦ (g, a.2))
        (continuousAt_const.prodMk continuousAt_snd)
    have hstrict : chartUniform_quadratic g p z v <
        (1 + δ) * chartUniform_quadratic g p z v := by nlinarith
    filter_upwards [hh.eventually_lt (continuousAt_const.mul hg) hstrict,
      hg.eventually_lt (continuousAt_const.mul hh) hstrict] with a ha hb
    exact ⟨ha.le, hb.le⟩
  filter_upwards [hunit] with h hh z hz v
  by_cases hv : v = 0
  · subst v
    simp only [chartUniform_quadratic, map_zero, mul_zero, le_refl, and_self]
  let w : Plane := ‖v‖⁻¹ • v
  have hw : w ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere, dist_zero_right]
    simp only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hrepr : ‖v‖ • w = v := by
    simp only [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have hQrepr (k : SmoothMetric M) : chartUniform_quadratic k p z v =
      ‖v‖ ^ 2 * chartUniform_quadratic k p z w := by
    conv_lhs => rw [← hrepr]
    exact chartUniform_quadratic_smul k p z w ‖v‖
  obtain ⟨h1, h2⟩ := hh (z, w) ⟨hz, hw⟩
  rw [hQrepr h, hQrepr g]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)]
  · nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖v‖)]

private lemma exists_local_metric_comparison (g : SmoothMetric M) (p : M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 p, ∀ᶠ h in 𝓝 g, ∀ x ∈ U, ∀ v : TangentSpace model x,
      h.inner x v v ≤ (1 + δ) * g.inner x v v ∧
      g.inner x v v ≤ (1 + δ) * h.inner x v v := by
  obtain ⟨r, hr, htarget⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := model) p).mem_nhds (mem_extChartAt_target p))
  let K := closedBall (extChartAt model p p) r
  let U := (extChartAt model p).source ∩ (extChartAt model p) ⁻¹' K
  have hU : U ∈ 𝓝 p := inter_mem
    ((isOpen_extChartAt_source (I := model) p).mem_nhds (mem_extChartAt_source p))
    ((continuousAt_extChartAt (I := model) p) (closedBall_mem_nhds _ hr))
  refine ⟨U, hU, ?_⟩
  filter_upwards [eventually_chartUniform_comparison g p K
    (isCompact_closedBall _ _) htarget hδ] with h hh x hx v
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hxt : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx.1
  have hv : τ.symmL ℝ x (τ.continuousLinearMapAt ℝ x v) = v :=
    τ.symmL_continuousLinearMapAt hxt v
  have hb := hh (extChartAt model p x) hx.2 (τ.continuousLinearMapAt ℝ x v)
  dsimp only [chartUniform_quadratic] at hb
  rw [(extChartAt model p).left_inv hx.1] at hb
  change h.inner x (τ.symmL ℝ x (τ.continuousLinearMapAt ℝ x v))
      (τ.symmL ℝ x (τ.continuousLinearMapAt ℝ x v)) ≤
      (1 + δ) * g.inner x (τ.symmL ℝ x (τ.continuousLinearMapAt ℝ x v))
      (τ.symmL ℝ x (τ.continuousLinearMapAt ℝ x v)) ∧
    g.inner x (τ.symmL ℝ x (τ.continuousLinearMapAt ℝ x v))
      (τ.symmL ℝ x (τ.continuousLinearMapAt ℝ x v)) ≤
      (1 + δ) * h.inner x (τ.symmL ℝ x (τ.continuousLinearMapAt ℝ x v))
      (τ.symmL ℝ x (τ.continuousLinearMapAt ℝ x v)) at hb
  rwa [hv] at hb

private lemma eventually_metric_comparison [CompactSpace M] (g : SmoothMetric M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝 g, ∀ (x : M) (v : TangentSpace model x),
      h.inner x v v ≤ (1 + δ) * g.inner x v v ∧
      g.inner x v v ≤ (1 + δ) * h.inner x v v := by
  classical
  choose U hU hlocal using fun p ↦ exists_local_metric_comparison g p hδ
  obtain ⟨S, hS⟩ := CompactSpace.elim_nhds_subcover U hU
  have hfinite : ∀ᶠ h in 𝓝 g, ∀ p ∈ S, ∀ x ∈ U p, ∀ v : TangentSpace model x,
      h.inner x v v ≤ (1 + δ) * g.inner x v v ∧
      g.inner x v v ≤ (1 + δ) * h.inner x v v := by
    exact (eventually_all_finset S).mpr (fun p _ ↦ hlocal p)
  filter_upwards [hfinite] with h hh x v
  have hx : x ∈ ⋃ p ∈ S, U p := by rw [hS]; trivial
  rcases mem_iUnion.mp hx with ⟨p, hp⟩
  rcases mem_iUnion.mp hp with ⟨hpS, hxU⟩
  exact hh p hpS x hxU v

private def metricGradient (g : SmoothMetric M) (u : M → ℝ) (x : M) :
    TangentSpace model x :=
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  gradient u x

private lemma metricGradient_pairing (g : SmoothMetric M) (u : M → ℝ)
    (x : M) (v : TangentSpace model x) :
    g.inner x (metricGradient g u x) v = mvfderiv model u x v := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change inner ℝ (gradient u x) v = (mfderiv model 𝓘(ℝ, ℝ) u x) v
  exact InnerProductSpace.toDual_symm_apply

private lemma metric_quadratic_nonneg (g : SmoothMetric M) (x : M)
    (v : TangentSpace model x) : 0 ≤ g.inner x v v := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change 0 ≤ inner ℝ v v
  exact real_inner_self_nonneg

private lemma metricGradient_energy_le (g h : SmoothMetric M) {C : ℝ}
    (hC : 0 ≤ C)
    (hgh : ∀ (x : M) (v : TangentSpace model x), g.inner x v v ≤ C * h.inner x v v)
    (u : M → ℝ) (x : M) :
    h.inner x (metricGradient h u x) (metricGradient h u x) ≤
      C * g.inner x (metricGradient g u x) (metricGradient g u x) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let v := metricGradient h u x
  let w := metricGradient g u x
  have hp : g.inner x w v = h.inner x v v := by
    rw [metricGradient_pairing g u x v]
    exact (metricGradient_pairing h u x v).symm
  have hCS : g.inner x w v * g.inner x w v ≤ g.inner x w w * g.inner x v v :=
    real_inner_mul_inner_self_le w v
  rw [hp] at hCS
  have hprod := mul_le_mul_of_nonneg_left (hgh x v) (metric_quadratic_nonneg g x w)
  have hv := metric_quadratic_nonneg h x v
  by_cases hv0 : h.inner x v v = 0
  · change h.inner x v v ≤ C * g.inner x w w
    rw [hv0]
    exact mul_nonneg hC (metric_quadratic_nonneg g x w)
  · have hvpos : 0 < h.inner x v v := lt_of_le_of_ne hv (Ne.symm hv0)
    apply (mul_le_mul_iff_left₀ hvpos).mp
    change h.inner x v v * h.inner x v v ≤ (C * g.inner x w w) * h.inner x v v
    calc
      _ ≤ g.inner x w w * g.inner x v v := hCS
      _ ≤ g.inner x w w * (C * h.inner x v v) := hprod
      _ = _ := by ring

private lemma metricGradient_energy_continuous (g : SmoothMetric M)
    (u : C^∞⟮model, M; ℝ⟯) :
    Continuous (fun x ↦ g.inner x (metricGradient g u x) (metricGradient g u x)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact ((gradient_contMDiff u u.contMDiff).inner_bundle
    (gradient_contMDiff u u.contMDiff)).continuous

private lemma eventually_volume_comparison [CompactSpace M] (g : SmoothMetric M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝 g, ∀ x : M,
      metricVolumeRatio g h x ≤ 1 + δ ∧ 1 ≤ (1 + δ) * metricVolumeRatio g h x := by
  let F : SmoothMetric M → C(M, ℝ) := fun h ↦
    ⟨metricVolumeRatio g h, (contMDiff_metricVolumeRatio g h).continuous⟩
  have hself (x : M) : metricVolumeRatio g g x = 1 := by
    exact div_self ((metricDensity_pos_and_contDiffOn g x).1 _
      (mem_extChartAt_target x)).ne'
  have hdpos : 0 < 1 + δ := by positivity
  have hη : 0 < δ / (1 + δ) := div_pos hδ hdpos
  have hev : ∀ᶠ h in 𝓝 g, dist (F h) (F g) < δ / (1 + δ) :=
    (continuous_metricVolumeRatio g).continuousAt (Metric.ball_mem_nhds _ hη)
  filter_upwards [hev] with h hh x
  have hp : |metricVolumeRatio g h x - 1| < δ / (1 + δ) := by
    have hle := (ContinuousMap.dist_apply_le_dist (f := F h) (g := F g) x).trans_lt hh
    simpa only [F, ContinuousMap.coe_mk, Real.dist_eq, hself] using hle
  have hηδ : δ / (1 + δ) ≤ δ := (div_le_iff₀ hdpos).mpr (by nlinarith)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hp
  constructor
  · linarith
  · have hhlo : δ < (metricVolumeRatio g h x - 1 + δ / (1 + δ)) * (1 + δ) + δ := by
      nlinarith [mul_pos (by linarith : 0 < metricVolumeRatio g h x - 1 + δ / (1 + δ)) hdpos]
    have hdiv := div_mul_cancel₀ δ hdpos.ne'
    nlinarith

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private lemma dirichletForm_comparison (g h : SmoothMetric M) {a : ℝ} (ha : 1 ≤ a)
    (hmetric : ∀ (x : M) (v : TangentSpace model x),
      h.inner x v v ≤ a * g.inner x v v ∧ g.inner x v v ≤ a * h.inner x v v)
    (hvolume : ∀ x : M, metricVolumeRatio g h x ≤ a ∧ 1 ≤ a * metricVolumeRatio g h x)
    (u : C^∞⟮model, M; ℝ⟯) :
    dirichletForm h u u ≤ a ^ 2 * dirichletForm g u u ∧
    dirichletForm g u u ≤ a ^ 2 * dirichletForm h u u := by
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  let qg : M → ℝ := fun x ↦ g.inner x (metricGradient g u x) (metricGradient g u x)
  let qh : M → ℝ := fun x ↦ h.inner x (metricGradient h u x) (metricGradient h u x)
  have hqg (x : M) : 0 ≤ qg x := metric_quadratic_nonneg g x _
  have hqh (x : M) : 0 ≤ qh x := metric_quadratic_nonneg h x _
  have hq1 (x : M) : qh x ≤ a * qg x :=
    metricGradient_energy_le g h ha0 (fun x v ↦ (hmetric x v).2) u x
  have hq2 (x : M) : qg x ≤ a * qh x :=
    metricGradient_energy_le h g ha0 (fun x v ↦ (hmetric x v).1) u x
  let I : M → ℝ := fun x ↦ metricVolumeRatio g h x * (u x * u x + qh x)
  let J : M → ℝ := fun x ↦ u x * u x + qg x
  have hIc : Continuous I :=
    (contMDiff_metricVolumeRatio g h).continuous.mul
      ((u.contMDiff.continuous.mul u.contMDiff.continuous).add
        (metricGradient_energy_continuous h u))
  have hI : Integrable I (riemannianVolume g) :=
    hIc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ : Integrable J (riemannianVolume g) := dirichletForm_integrable g u u
  have hform : dirichletForm h u u = ∫ x, I x ∂riemannianVolume g := by
    change (∫ x, u x * u x + qh x ∂riemannianVolume h) = _
    rw [riemannianVolume_eq_withDensity_metricVolumeRatio g h,
      integral_withDensity_eq_integral_toReal_smul
        (contMDiff_metricVolumeRatio g h).continuous.measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (metricVolumeRatio_pos g h _).le, smul_eq_mul, I]
  have hpoint (x : M) : I x ≤ a ^ 2 * J x ∧ J x ≤ a ^ 2 * I x := by
    have hm : 0 ≤ u x * u x := mul_self_nonneg _
    have he1 : u x * u x + qh x ≤ a * (u x * u x + qg x) := by
      nlinarith [mul_le_mul_of_nonneg_right ha hm, hq1 x]
    have he2 : u x * u x + qg x ≤ a * (u x * u x + qh x) := by
      nlinarith [mul_le_mul_of_nonneg_right ha hm, hq2 x]
    constructor
    · calc
        I x ≤ a * (u x * u x + qh x) :=
          mul_le_mul_of_nonneg_right (hvolume x).1 (add_nonneg hm (hqh x))
        _ ≤ a * (a * (u x * u x + qg x)) := mul_le_mul_of_nonneg_left he1 ha0
        _ = a ^ 2 * J x := by dsimp only [J]; ring
    · calc
        J x ≤ a * (u x * u x + qh x) := he2
        _ ≤ a * ((a * metricVolumeRatio g h x) * (u x * u x + qh x)) :=
          mul_le_mul_of_nonneg_left (by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hvolume x).2
              (add_nonneg hm (hqh x))) ha0
        _ = a ^ 2 * I x := by dsimp only [I]; ring
  constructor
  · rw [hform]
    change (∫ x, I x ∂riemannianVolume g) ≤ a ^ 2 * ∫ x, J x ∂riemannianVolume g
    rw [← integral_const_mul]
    exact integral_mono hI (hJ.const_mul _) (fun x ↦ (hpoint x).1)
  · rw [hform]
    change (∫ x, J x ∂riemannianVolume g) ≤ a ^ 2 * ∫ x, I x ∂riemannianVolume g
    rw [← integral_const_mul]
    exact integral_mono hJ (hI.const_mul _) (fun x ↦ (hpoint x).2)

/-- In the original C∞ topology, nearby actual metrics have uniformly close
mass-plus-gradient forms, with one neighborhood for every smooth function. -/
theorem eventually_dirichletForm_sub_le (g : SmoothMetric M) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 g, ∀ u : C^∞⟮model, M; ℝ⟯,
      |dirichletForm h u u - dirichletForm g u u| ≤ ε * dirichletForm g u u := by
  intro ε hε
  let δ : ℝ := min 1 (ε / 3)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : 3 * δ ≤ ε := by have := min_le_right 1 (ε / 3); dsimp only [δ]; linarith
  have ha : 1 ≤ 1 + δ := by linarith
  have hC : (1 + δ) ^ 2 - 1 ≤ ε := by nlinarith
  have hC0 : 0 ≤ (1 + δ) ^ 2 - 1 := by nlinarith
  filter_upwards [eventually_metric_comparison g hδ, eventually_volume_comparison g hδ]
    with h hh hvol u
  obtain ⟨hupper, hlower⟩ := dirichletForm_comparison g h ha hh hvol u
  have hnonneg := dirichletForm_nonneg g u
  have herror : ((1 + δ) ^ 2 - 1) * dirichletForm g u u ≤ ε * dirichletForm g u u :=
    mul_le_mul_of_nonneg_right hC hnonneg
  apply abs_le.mpr
  constructor
  · by_cases horder : dirichletForm g u u ≤ dirichletForm h u u
    · nlinarith
    · have hcorder := mul_le_mul_of_nonneg_left (le_of_not_ge horder) hC0
      nlinarith
  · nlinarith

end CriticalPoint
