module

public import CriticalPoint.Spectral.GeometricResolvent
public import CriticalPoint.Geometry.MetricVolumeTopology
import CriticalPoint.Analysis.WeakJetC2Convergence
import CriticalPoint.Geometry.MetricEllipticJetTopology
import CriticalPoint.Spectral.MetricDirichletTopology
import CriticalPoint.Analysis.H1ChartWeakEigen
import CriticalPoint.Analysis.LocalEllipticBootstrap
import CriticalPoint.Analysis.ContinuousL2Multiplier
import CriticalPoint.Analysis.SmoothL2WeakJet
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-!
# Native chart C2 convergence of varying-metric eigenfunctions

On the original compact Hausdorff smooth Borel surface, actual smooth metrics
converge to `g` in `smoothMetricTopology`. Smooth eigenfunctions with eventually
bounded absolute eigenvalues, whose exact volume-isometrically transported L2
classes converge to the native class of a smooth `u₀`, converge uniformly with
all native chart derivatives through order two on every compact chart subset.
The parameter filter is arbitrary, and the smooth limit need not be assumed
an eigenfunction. All norms, operators and measures retain the actual metric
instances, Levi-Civita Laplacian and Riemannian volume.

Green's identity expresses the moving H1 energy as `(1 + λ)` times the squared
native L2 norm. The transport isometry bounds the latter, and uniform relative
Dirichlet-form comparison gives an H1 bound at the fixed metric. The fixed-g
chart scalar and gradient maps are bounded linear maps; their smooth-input
representatives agree with those for every moving metric. Thus their operator
norms bound both inputs of the actual chart weak eigen-equation uniformly.
Uniform coefficient jets through order eight and ellipticity then give genuine
order-six weak jets on smaller balls via `local_elliptic_eigen_weak_jet`.
The smooth limit's finite jets are bounded separately by compactness.

Uniform continuity of the actual volume ratio removes the exact transport
multiplier: the continuous clipped inverse square root agrees with its true
inverse near `g`. Mutual absolute continuity identifies the representatives.
A fixed chart cutoff and actual chart-volume comparison transfer this native
L2 convergence to each planar ball. The local weak-jet C2 convergence theorem
and a finite ball cover give the asserted compact-chart convergence.

This supplies the analytic input to general metric eigenfunction stability in
the Uhlenbeck theorem used by Gu–Yau, `critical-points.pdf`, p. 2, Theorem 1.2.
The elliptic regularity background is Uhlenbeck, *Generic Properties of
Eigenfunctions*, pp. 1063–1064. The quantitative steps are the proved production
Dirichlet comparison, coefficient-jet estimates, native chart weak equation,
local elliptic bootstrap and weak-jet convergence theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public noncomputable section

open Bundle Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private lemma eigen_weak (g : SmoothMetric M) (u : C^∞⟮model, M; ℝ⟯) (lam : ℝ)
    (he : letI _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction (u : M → ℝ) lam) :
    ∀ t : C^∞⟮model, M; ℝ⟯,
      inner ℝ (smoothToH1 g u) (smoothToH1 g t) =
        (1 + lam) * inner ℝ (h1ToL2 g (smoothToH1 g u))
          (h1ToL2 g (smoothToH1 g t)) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hs : smoothOneSubLaplacian g u = (1 + lam) • u := by
    apply Subtype.ext
    funext x
    change u x - laplacian u x = (1 + lam) * u x
    have hx := he.2.2 x
    linarith
  intro t
  rw [real_inner_comm, h1_green_pairing, hs, map_smul, map_smul,
    real_inner_smul_right, real_inner_comm]

private lemma eventually_fixed_H1_bound
    {α : Type*} {l : Filter α} (g : SmoothMetric M)
    (metric : α → SmoothMetric M) (u : α → C^∞⟮model, M; ℝ⟯)
    (u₀ : C^∞⟮model, M; ℝ⟯) (lam : α → ℝ)
    (hm : Tendsto metric l (𝓝 g))
    (he : ∀ᶠ i in l, letI _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨(metric i).toRiemannianMetric⟩; IsEigenfunction (u i : M → ℝ) (lam i))
    (hL : ∃ L : ℝ, ∀ᶠ i in l, |lam i| ≤ L)
    (hlim : Tendsto (fun i ↦ (exists_metricL2LinearIsometryEquiv g (metric i)).choose
      (h1ToL2 (metric i) (smoothToH1 (metric i) (u i)))) l
      (𝓝 (h1ToL2 g (smoothToH1 g u₀)))) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ i in l, ‖smoothToH1 g (u i)‖ ≤ H := by
  obtain ⟨L, hL⟩ := hL
  let B := ‖h1ToL2 g (smoothToH1 g u₀)‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hn : ∀ᶠ i in l, ‖h1ToL2 (metric i) (smoothToH1 (metric i) (u i))‖ ≤ B := by
    filter_upwards [hlim.norm.eventually (gt_mem_nhds (lt_add_one _))] with i hi
    simpa only [LinearIsometryEquiv.norm_map] using hi.le
  let H := Real.sqrt (2 * (1 + max L 0) * B ^ 2)
  refine ⟨H, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hn, he, hL,
    hm.eventually (eventually_dirichletForm_sub_le g (1 / 2) (by norm_num))]
      with i hni hei hLi hdi
  have henergy := eigen_weak (metric i) (u i) (lam i) hei (u i)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    smoothToH1_norm_sq] at henergy
  have hcompare := (abs_le.mp (hdi (u i))).1
  have hla : lam i ≤ max L 0 := (le_abs_self _).trans (hLi.trans (le_max_left _ _))
  have henergyBound : dirichletForm (metric i) (u i) (u i) ≤ (1 + max L 0) * B ^ 2 := by
    rw [henergy]
    exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hni 2)
        (by positivity))
  have hfixed : ‖smoothToH1 g (u i)‖ ^ 2 ≤ 2 * (1 + max L 0) * B ^ 2 := by
    rw [smoothToH1_norm_sq]
    linarith
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hfixed

private lemma volume_ac (g h : SmoothMetric M) :
    riemannianVolume g ≪ riemannianVolume h := by
  rw [riemannianVolume_eq_withDensity_metricVolumeRatio g h]
  exact withDensity_absolutelyContinuous'
    (contMDiff_metricVolumeRatio g h).continuous.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (metricVolumeRatio_pos g h x)).ne')

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma ratio_self (g : SmoothMetric M) (x : M) : metricVolumeRatio g g x = 1 :=
  div_self ((metricDensity_pos_and_contDiffOn g x).1 _ (mem_extChartAt_target x)).ne'

private lemma fixed_L2_tendsto
    {α : Type*} {l : Filter α} (g : SmoothMetric M)
    (metric : α → SmoothMetric M) (u : α → C^∞⟮model, M; ℝ⟯)
    (u₀ : C^∞⟮model, M; ℝ⟯)
    (hm : Tendsto metric l (𝓝 g))
    (hlim : Tendsto (fun i ↦ (exists_metricL2LinearIsometryEquiv g (metric i)).choose
      (h1ToL2 (metric i) (smoothToH1 (metric i) (u i)))) l
      (𝓝 (h1ToL2 g (smoothToH1 g u₀)))) :
    Tendsto (fun i ↦ h1ToL2 g (smoothToH1 g (u i))) l
      (𝓝 (h1ToL2 g (smoothToH1 g u₀))) := by
  let ρ : SmoothMetric M → C(M, ℝ) := fun h ↦
    ⟨metricVolumeRatio g h, (contMDiff_metricVolumeRatio g h).continuous⟩
  have hρ : Tendsto (fun i ↦ ρ (metric i)) l (𝓝 (1 : C(M, ℝ))) := by
    have heq : ρ g = 1 := by ext x; exact ratio_self g x
    rw [← heq]
    exact (continuous_metricVolumeRatio g).continuousAt.tendsto.comp hm
  let b : C(ℝ, ℝ) := ⟨fun x ↦ (Real.sqrt (max (1 / 2) x))⁻¹,
    (Real.continuous_sqrt.comp (continuous_const.max continuous_id)).inv₀
      (fun x ↦ (Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (le_max_left _ x))).ne')⟩
  let T : C(M, ℝ) → (Lp ℝ 2 (riemannianVolume g) →L[ℝ] Lp ℝ 2 (riemannianVolume g)) :=
    fun a ↦ continuousL2Multiplier (riemannianVolume g) (b.comp a)
  have hT : Continuous T :=
    (continuousL2MultiplierCLM (riemannianVolume g)).continuous.comp
      (ContinuousMap.continuous_postcomp b)
  have hT1 : T 1 = 1 := by
    have hb : b.comp (1 : C(M, ℝ)) = 1 := by ext x; norm_num [b]
    dsimp only [T]
    rw [hb, map_one]
  have hconv := (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto
    (T 1, h1ToL2 g (smoothToH1 g u₀)) |>.comp
      (((hT.tendsto 1).comp hρ).prodMk_nhds hlim)
  dsimp only [Function.comp_def] at hconv
  rw [hT1, one_apply_eq_self] at hconv
  apply hconv.congr'
  have hnear := hρ.eventually (Metric.ball_mem_nhds (1 : C(M, ℝ)) (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hnear] with i hi
  have hlower (x : M) : 1 / 2 ≤ metricVolumeRatio g (metric i) x := by
    have hx := (ContinuousMap.norm_coe_le_norm (ρ (metric i) - 1) x).trans_lt
      (show ‖ρ (metric i) - 1‖ < 1 / 2 from by simpa only [dist_eq_norm] using hi)
    change |metricVolumeRatio g (metric i) x - 1| < 1 / 2 at hx
    linarith [(abs_lt.mp hx).1]
  dsimp only [T]
  apply Lp.ext
  filter_upwards [continuousL2Multiplier_ae (riemannianVolume g)
      (b.comp (ρ (metric i)))
      ((exists_metricL2LinearIsometryEquiv g (metric i)).choose
        (h1ToL2 (metric i) (smoothToH1 (metric i) (u i)))),
    (exists_metricL2LinearIsometryEquiv g (metric i)).choose_spec.1
      (h1ToL2 (metric i) (smoothToH1 (metric i) (u i))),
    (volume_ac g (metric i)).ae_le (h1ToL2_coeFn (metric i) (u i)),
    h1ToL2_coeFn g (u i)] with x hx ht hu hv
  rw [hx, ht, hu, hv]
  change (Real.sqrt (max (1 / 2) (metricVolumeRatio g (metric i) x)))⁻¹ *
    (Real.sqrt (metricVolumeRatio g (metric i) x) * u i x) = u i x
  rw [max_eq_right (hlower x), ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.2 (metricVolumeRatio_pos g (metric i) x)).ne', one_mul]

private theorem ae_inverse_chart_of_ae (g : SmoothMetric M) (p : M) (P : M → Prop)
    (hP : ∀ᵐ x ∂riemannianVolume g, P x) :
    ∀ᵐ z ∂(volume : Measure Plane).restrict (extChartAt model p).target,
      P ((extChartAt model p).symm z) := by
  let U : Set Plane := (extChartAt model p).target
  let ρ : Plane → ENNReal := fun z ↦ ENNReal.ofReal (metricDensity g p z)
  let ν : Measure Plane := ((volume : Measure Plane).restrict U).withDensity ρ
  have hU : MeasurableSet U := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hi : Measurable (fun z : U ↦ (extChartAt model p).symm z) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable
  have hvol : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hPc : ∀ᵐ x ∂metricChartVolume g p, P x := by
    rw [← hvol]
    exact ae_restrict_of_ae hP
  have hPi : ∀ᵐ z : U ∂ν.comap (Subtype.val : U → Plane), P ((extChartAt model p).symm z) :=
    ae_of_ae_map hi.aemeasurable hPc
  have hPν : ∀ᵐ z ∂ν, P ((extChartAt model p).symm z) := by
    have hv : ∀ᵐ z ∂ν.restrict U, P ((extChartAt model p).symm z) :=
      (ae_restrict_iff_subtype hU).2 hPi
    have hrestrict : ν.restrict U = ν := by
      dsimp only [ν]
      rw [restrict_withDensity hU, Measure.restrict_restrict_of_subset (Subset.rfl)]
    rwa [hrestrict] at hv
  have hρ : AEMeasurable ρ ((volume : Measure Plane).restrict U) :=
    aemeasurable_restrict_of_measurable_subtype hU
      (metricDensity_pos_and_contDiffOn g p).2.continuousOn.domRestrict.measurable.ennreal_ofReal
  have hρpos : ∀ᵐ z ∂(volume : Measure Plane).restrict U, ρ z ≠ 0 := by
    filter_upwards [ae_restrict_mem hU] with z hz
    exact ne_of_gt (ENNReal.ofReal_pos.mpr ((metricDensity_pos_and_contDiffOn g p).1 z hz))
  exact (withDensity_absolutelyContinuous' hρ hρpos).ae_le hPν

private lemma scalar_smooth (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (u : C^∞⟮model, M; ℝ⟯) :
    h1ChartScalar g p χ hs (smoothToH1 g u) =ᵐ[volume]
      chartScalarLocalization p (fun x ↦ χ x * u x) := by
  have ha := ae_inverse_chart_of_ae g p _ (h1ToL2_coeFn g u)
  have hat := (ae_restrict_iff' (isOpen_extChartAt_target (I := model) p).measurableSet).mp ha
  filter_upwards [h1ChartScalar_coeFn g p χ hs (smoothToH1 g u), hat] with x hx hu
  rw [hx]
  by_cases hxt : x ∈ (extChartAt model p).target
  · have hloc (f : M → ℝ) : chartScalarLocalization p f x = f ((extChartAt model p).symm x) := by
      dsimp only [chartScalarLocalization]
      exact Subtype.val_injective.extend_apply _ _ ⟨x, hxt⟩
    rw [hloc, hloc, hu hxt]
  · have hloc (f : M → ℝ) : chartScalarLocalization p f x = 0 := by
      dsimp only [chartScalarLocalization]
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨y, hy⟩
      exact hxt (hy ▸ y.property)
    rw [hloc, hloc]

private lemma chart_norm_bounds (g h : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (u : C^∞⟮model, M; ℝ⟯) (U : Set Plane) :
    ‖((Lp.memLp (h1ChartScalar h p χ hs (smoothToH1 h u))).restrict U).toLp
        (h1ChartScalar h p χ hs (smoothToH1 h u))‖ +
      ‖((Lp.memLp (h1ChartGradient h p χ hs (smoothToH1 h u))).restrict U).toLp
        (h1ChartGradient h p χ hs (smoothToH1 h u))‖ ≤
      (‖h1ChartScalar g p χ hs‖ + ‖h1ChartGradient g p χ hs‖) * ‖smoothToH1 g u‖ := by
  have hS : h1ChartScalar h p χ hs (smoothToH1 h u) =
      h1ChartScalar g p χ hs (smoothToH1 g u) :=
    Lp.ext ((scalar_smooth h p χ hs u).trans (scalar_smooth g p χ hs u).symm)
  have hG : h1ChartGradient h p χ hs (smoothToH1 h u) =
      h1ChartGradient g p χ hs (smoothToH1 g u) :=
    Lp.ext ((h1ChartGradient_smooth h p χ hs u).trans (h1ChartGradient_smooth g p χ hs u).symm)
  have hb {E : Type} [NormedAddCommGroup E] (f : Lp E 2 (volume : Measure Plane)) :
      ‖((Lp.memLp f).restrict U).toLp f‖ ≤ ‖f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure f Measure.restrict_le_self)
  calc
    _ ≤ ‖h1ChartScalar h p χ hs (smoothToH1 h u)‖ +
        ‖h1ChartGradient h p χ hs (smoothToH1 h u)‖ := add_le_add (hb _) (hb _)
    _ = ‖h1ChartScalar g p χ hs (smoothToH1 g u)‖ +
        ‖h1ChartGradient g p χ hs (smoothToH1 g u)‖ := by rw [hS, hG]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add ((h1ChartScalar g p χ hs).le_opNorm _) ((h1ChartGradient g p χ hs).le_opNorm _)

omit [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem compact_derivative_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens Plane} {K : Set Plane} {f : Plane → F}
    (hf : ContDiffOn ℝ ∞ f (U : Set Plane)) (hK : IsCompact K) (hKU : K ⊆ (U : Set Plane)) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ N, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
  classical
  have hb (k : Fin (N + 1)) : ∃ B : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ k.val f x‖ ≤ B := by
    apply hK.exists_bound_of_continuousOn
    have hh := hf.continuousOn_iteratedFDerivWithin (m := k.val) (by simp) U.isOpen.uniqueDiffOn
    apply (hh.congr ?_).mono hKU
    intro x hx
    exact (iteratedFDerivWithin_of_isOpen k.val U.isOpen hx).symm
  choose B hB using hb
  refine ⟨∑ k, |B k|, Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _), ?_⟩
  intro k hk x hx
  let i : Fin (N + 1) := ⟨k, by omega⟩
  exact (hB i x hx).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (B j)) (Finset.mem_univ i)))

omit [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem smooth_jet_on_ball {U : TopologicalSpace.Opens Plane} {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set Plane)) {a : Plane} {r : ℝ}
    (hclosed : Metric.closedBall a r ⊆ (U : Set Plane)) (n : ℕ) :
    ∃ C : ℝ, HasL2WeakJet (⟨Metric.ball a r, Metric.isOpen_ball⟩) n f C := by
  let V : TopologicalSpace.Opens Plane := ⟨Metric.ball a r, Metric.isOpen_ball⟩
  have hVU : (V : Set Plane) ⊆ (U : Set Plane) := Metric.ball_subset_closedBall.trans hclosed
  have : IsFiniteMeasure (volume.restrict (V : Set Plane)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨M, _, hb⟩ := compact_derivative_bound hf (isCompact_closedBall a r) hclosed n
  have hm (k : Fin (n + 1)) : MemLp (iteratedFDeriv ℝ k.val f) 2 (volume.restrict V) := by
    have hc : ContinuousOn (iteratedFDeriv ℝ k.val f) (V : Set Plane) := by
      intro x hx
      exact (((hf x (hVU hx)).contDiffAt (U.isOpen.mem_nhds (hVU hx))).continuousAt_iteratedFDeriv
        (k := k.val) (by simp)).continuousWithinAt
    apply (memLp_top_of_bound (hc.aestronglyMeasurable V.isOpen.measurableSet) M ?_).mono_exponent (by simp)
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
    exact hb k.val (by omega) x (Metric.ball_subset_closedBall hx)
  let C : ℝ := ∑ k : Fin (n + 1), (eLpNorm (iteratedFDeriv ℝ k.val f) 2 (volume.restrict V)).toReal
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)
  refine ⟨C, hasL2WeakJet_of_iteratedFDeriv (hf.mono hVU) hC ?_⟩
  intro k hk
  let j : Fin (n + 1) := ⟨k, by omega⟩
  refine ⟨hm j, ?_⟩
  apply (ENNReal.le_ofReal_iff_toReal_le (hm j).eLpNorm_ne_top hC).mpr
  exact Finset.single_le_sum
    (f := fun k : Fin (n + 1) ↦ (eLpNorm (iteratedFDeriv ℝ k.val f) 2 (volume.restrict V)).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem exists_chart_cutoff_ball (p : M) (a : Plane) (ha : a ∈ (extChartAt model p).target) :
    ∃ (χ : C^∞⟮model, M; ℝ⟯) (r : ℝ), 0 < r ∧
      tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source ∧
      closedBall a (2 * r) ⊆ (extChartAt model p).target ∧
      ∀ z ∈ ball a (2 * r),
        (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm z)] fun _ ↦ (1 : ℝ) := by
  let e := extChartAt model p
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := model) p).mem_nhds ha)
  let η : ContDiffBump a := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  have hηs : tsupport (η : Plane → ℝ) ⊆ e.target := by
    rw [η.tsupport_eq]
    exact (closedBall_subset_closedBall (by dsimp [η]; linarith)).trans hball
  obtain ⟨hχ, _, hχs⟩ := contMDiff_hasCompactSupport_chartScalarExtension p η
    η.contDiff η.hasCompactSupport hηs
  let χ : C^∞⟮model, M; ℝ⟯ := ⟨chartScalarExtension p η, hχ⟩
  refine ⟨χ, R / 4, by positivity, hχs, ?_, ?_⟩
  · exact (closedBall_subset_closedBall (by linarith)).trans hball
  · intro z hz
    have hzt : z ∈ e.target := hball
      ((closedBall_subset_closedBall (by linarith)) (ball_subset_closedBall hz))
    have hxs := e.map_target hzt
    have hcont : ContinuousAt e (e.symm z) :=
      (continuousOn_extChartAt (I := model) p).continuousAt
        ((isOpen_extChartAt_source (I := model) p).mem_nhds hxs)
    have hballz : ball a (R / 2) ∈ 𝓝 z := by
      apply isOpen_ball.mem_nhds
      simpa only [show 2 * (R / 4) = R / 2 by ring] using hz
    have hpre : ∀ᶠ x in 𝓝 (e.symm z), e x ∈ ball a (R / 2) := by
      apply hcont.tendsto.eventually
      change ball a (R / 2) ∈ 𝓝 (e (e.symm z))
      rwa [e.right_inv hzt]
    have hnear : ∀ᶠ x in 𝓝 (e.symm z), x ∈ e.source ∧ e x ∈ ball a (R / 2) := by
      filter_upwards [(isOpen_extChartAt_source (I := model) p).mem_nhds hxs, hpre] with x hx hy
      exact ⟨hx, hy⟩
    filter_upwards [hnear] with x hx
    change e.source.indicator (η ∘ e) x = 1
    rw [indicator_of_mem hx.1]
    exact η.one_of_mem_closedBall (ball_subset_closedBall hx.2)

private lemma chart_L2_tendsto
    {α : Type*} {l : Filter α} (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (V : TopologicalSpace.Opens Plane) (hV : (V : Set Plane) ⊆ (extChartAt model p).target)
    (hχ : ∀ x ∈ V, χ ((extChartAt model p).symm x) = 1)
    (u : α → C^∞⟮model, M; ℝ⟯) (u₀ : C^∞⟮model, M; ℝ⟯)
    (hlim : Tendsto (fun i ↦ h1ToL2 g (smoothToH1 g (u i))) l
      (𝓝 (h1ToL2 g (smoothToH1 g u₀)))) :
    Tendsto (fun i ↦ eLpNorm
      ((u i : M → ℝ) ∘ (extChartAt model p).symm -
        (u₀ : M → ℝ) ∘ (extChartAt model p).symm) 2 (volume.restrict V)) l (𝓝 0) := by
  let e := extChartAt model p
  let K := e '' tsupport (χ : M → ℝ)
  have hK : IsCompact K := (isClosed_tsupport (χ : M → ℝ)).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt (I := model) p).mono hs)
  have hKt : K ⊆ e.target := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_source (hs hy)
  obtain ⟨C, _, hcompare⟩ := eLpNorm_chartScalarLocalization_compare g p K hK hKt 2
    (by norm_num) (by norm_num)
  let T := continuousL2Multiplier (riemannianVolume g) ⟨χ, χ.contMDiff.continuous⟩
  have hT := T.continuous.tendsto (h1ToL2 g (smoothToH1 g u₀)) |>.comp hlim
  have hTlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun i ↦ T (h1ToL2 g (smoothToH1 g (u i))))
    (T (h1ToL2 g (smoothToH1 g u₀)))).mp hT
  let f : α → M → ℝ := fun i x ↦ χ x * (u i x - u₀ x)
  have hflim : Tendsto (fun i ↦ eLpNorm (f i) 2 (riemannianVolume g)) l (𝓝 0) := by
    apply hTlim.congr
    intro i
    apply eLpNorm_congr_ae
    filter_upwards [continuousL2Multiplier_ae (riemannianVolume g) ⟨χ, χ.contMDiff.continuous⟩
        (h1ToL2 g (smoothToH1 g (u i))),
      continuousL2Multiplier_ae (riemannianVolume g) ⟨χ, χ.contMDiff.continuous⟩
        (h1ToL2 g (smoothToH1 g u₀)),
      h1ToL2_coeFn g (u i), h1ToL2_coeFn g u₀] with x hx hy hu hv
    change T (h1ToL2 g (smoothToH1 g (u i))) x -
      T (h1ToL2 g (smoothToH1 g u₀)) x = f i x
    rw [hx, hy, hu, hv]
    exact (mul_sub _ _ _).symm
  have hclim : Tendsto (fun i ↦ ENNReal.ofReal C * eLpNorm (f i) 2 (riemannianVolume g)) l
      (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hflim (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hclim
    (fun _ ↦ zero_le) (fun i ↦ ?_)
  have hfsource : tsupport (f i) ⊆ e.source := (tsupport_mul_subset_left).trans hs
  have hfK : e '' tsupport (f i) ⊆ K := image_mono tsupport_mul_subset_left
  calc
    _ = eLpNorm (chartScalarLocalization p (f i)) 2 (volume.restrict V) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
      have hloc : chartScalarLocalization p (f i) x = f i (e.symm x) := by
        dsimp only [chartScalarLocalization]
        exact Subtype.val_injective.extend_apply _ _ ⟨x, hV hx⟩
      rw [hloc]
      simp only [f, e, hχ x hx, one_mul, Pi.sub_apply, Function.comp_apply]
    _ ≤ eLpNorm (chartScalarLocalization p (f i)) 2 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ _ := (hcompare (f i)
      (χ.contMDiff.continuous.mul ((u i).contMDiff.continuous.sub u₀.contMDiff.continuous))
        hfsource hfK).2

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma native_chart_smooth (p : M) (u : C^∞⟮model, M; ℝ⟯) :
    ContDiffOn ℝ ∞ ((u : M → ℝ) ∘ (extChartAt model p).symm) (extChartAt model p).target := by
  exact contMDiffOn_iff_contDiffOn.mp (u.contMDiff.contMDiffOn.comp
    (contMDiffOn_extChartAt_symm (I := model) (n := ∞) p)
      (fun _ hz ↦ (extChartAt model p).map_target hz))

private lemma eventually_chart_weakJet
    {α : Type*} {l : Filter α} (g : SmoothMetric M)
    (metric : α → SmoothMetric M) (u : α → C^∞⟮model, M; ℝ⟯) (lam : α → ℝ)
    (hm : Tendsto metric l (𝓝 g))
    (he : ∀ᶠ i in l, letI _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨(metric i).toRiemannianMetric⟩; IsEigenfunction (u i : M → ℝ) (lam i))
    (hL : ∃ L : ℝ, ∀ᶠ i in l, |lam i| ≤ L)
    {H : ℝ} (hH : 0 ≤ H) (hb : ∀ᶠ i in l, ‖smoothToH1 g (u i)‖ ≤ H)
    (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    {a : Plane} {r : ℝ} (hr : 0 < r)
    (hball : closedBall a (2 * r) ⊆ (extChartAt model p).target)
    (hχ : ∀ x ∈ ball a (2 * r),
      (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm x)] fun _ ↦ (1 : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in l,
      HasL2WeakJet ⟨ball a r, isOpen_ball⟩ 6
        ((u i : M → ℝ) ∘ (extChartAt model p).symm) B := by
  obtain ⟨L, hL⟩ := hL
  obtain ⟨c, D, hc, hD, hcoeff⟩ := eventually_uniform_chartEllipticCoefficient_jet_bounds
    g p (closedBall a (2 * r)) (isCompact_closedBall _ _) hball 8
  let U : TopologicalSpace.Opens Plane := ⟨ball a (2 * r), isOpen_ball⟩
  let V : TopologicalSpace.Opens Plane := ⟨ball a r, isOpen_ball⟩
  have hUt : (U : Set Plane) ⊆ (extChartAt model p).target := ball_subset_closedBall.trans hball
  have hVU : (V : Set Plane) ⊆ (U : Set Plane) := ball_subset_ball (by linarith)
  let D' := (1 + max L 0) * D
  have hD' : 0 ≤ D' := by dsimp [D']; positivity
  have hDD' : D ≤ D' := by dsimp [D']; nlinarith [le_max_right L 0]
  obtain ⟨Q, hQ, hgain⟩ := local_elliptic_eigen_weak_jet 6 (a := a) hr
    (by linarith : r < 2 * r) hc hD'
  let A := ‖h1ChartScalar g p χ hs‖ + ‖h1ChartGradient g p χ hs‖
  refine ⟨Q * (A * H), by dsimp [A]; positivity, ?_⟩
  filter_upwards [hm.eventually hcoeff, he, hL, hb] with i hi hei hLi hbi
  let z := smoothToH1 (metric i) (u i)
  have hu := (Lp.memLp (h1ChartScalar (metric i) p χ hs z)).restrict (U : Set Plane)
  have hG := (Lp.memLp (h1ChartGradient (metric i) p χ hs z)).restrict (U : Set Plane)
  have hweak := fun ψ ↦ (h1_weak_eigen_chart_divergence_on (metric i) p χ hs U hUt hχ
    z (lam i) (eigen_weak (metric i) (u i) (lam i) hei) ψ).2.2
  have hρ : ContDiffOn ℝ ∞ (metricDensity (metric i) p) (U : Set Plane) :=
    (metricDensity_pos_and_contDiffOn (metric i) p).2.mono hUt
  have hjet := hgain hu hG (h1ChartGradient_weakGradient_on (metric i) p χ hs z U)
    hweak ((chartEllipticCoefficient_properties (metric i) p).1.mono hUt)
    (contDiffOn_const.mul hρ)
    (fun k hk x hx ↦ ((hi x (ball_subset_closedBall hx)).2.2.2 k hk).1.trans hDD')
    (fun k hk x hx ↦ ?_) (fun x hx v ↦ (hi x (ball_subset_closedBall hx)).2.2.1 v)
  · have hn := chart_norm_bounds g (metric i) p χ hs (u i) U
    have hj := hjet.mono (mul_le_mul_of_nonneg_left
      (hn.trans (mul_le_mul_of_nonneg_left hbi (by positivity))) hQ.le)
    apply hj.congr
    filter_upwards [ae_restrict_of_ae (scalar_smooth (metric i) p χ hs (u i)),
      ae_restrict_mem V.isOpen.measurableSet] with x hx hxV
    rw [hx]
    have hloc : chartScalarLocalization p (fun y ↦ χ y * u i y) x =
        χ ((extChartAt model p).symm x) * u i ((extChartAt model p).symm x) := by
      dsimp only [chartScalarLocalization]
      exact Subtype.val_injective.extend_apply _ _ ⟨x, hUt (hVU hxV)⟩
    rw [hloc, (hχ x (hVU hxV)).eq_of_nhds, one_mul]
    rfl
  · have hd : ContDiffAt ℝ k (metricDensity (metric i) p) x :=
      (hρ.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp)
    change ‖iteratedFDeriv ℝ k ((lam i) • metricDensity (metric i) p) x‖ ≤ D'
    rw [iteratedFDeriv_const_smul_apply hd, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hLi ((hi x (ball_subset_closedBall hx)).2.2.2 k (by omega)).2
      (norm_nonneg _) ((abs_nonneg _).trans hLi)).trans (by dsimp [D']; nlinarith [le_max_left L 0])

/-- Actual smooth eigenfamilies with bounded eigenvalues and convergent
volume-isometrically transported L2 classes converge in native chart C2 on
compact chart subsets. The filter is arbitrary and the smooth limit need not
be assumed to satisfy an eigen-equation. -/
theorem tendstoUniformlyOn_metric_eigenfunction_twoJets
    {α : Type*} {l : Filter α} (g : SmoothMetric M)
    (metric : α → SmoothMetric M) (u : α → C^∞⟮model, M; ℝ⟯)
    (u₀ : C^∞⟮model, M; ℝ⟯) (lam : α → ℝ)
    (hm : Tendsto metric l (𝓝 g))
    (he : ∀ᶠ i in l,
      letI _metricI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(metric i).toRiemannianMetric⟩
      IsEigenfunction (u i : M → ℝ) (lam i))
    (hL : ∃ L : ℝ, ∀ᶠ i in l, |lam i| ≤ L)
    (hlim : Tendsto (fun i ↦ (exists_metricL2LinearIsometryEquiv g (metric i)).choose
      (h1ToL2 (metric i) (smoothToH1 (metric i) (u i)))) l
      (𝓝 (h1ToL2 g (smoothToH1 g u₀)))) :
    ∀ (p : M) (K : Set Plane), IsCompact K → K ⊆ (extChartAt model p).target →
      ∀ k : ℕ, k ≤ 2 → TendstoUniformlyOn
        (fun i ↦ iteratedFDeriv ℝ k ((u i : M → ℝ) ∘ (extChartAt model p).symm))
        (iteratedFDeriv ℝ k ((u₀ : M → ℝ) ∘ (extChartAt model p).symm)) l K := by
  classical
  obtain ⟨H, hH, hbound⟩ := eventually_fixed_H1_bound g metric u u₀ lam hm he hL hlim
  have hfixed := fixed_L2_tendsto g metric u u₀ hm hlim
  intro p K hK hKt
  have hlocal (a : K) : ∃ t : ℝ, 0 < t ∧ ∀ k ≤ 2, TendstoUniformlyOn
      (fun i ↦ iteratedFDeriv ℝ k ((u i : M → ℝ) ∘ (extChartAt model p).symm))
      (iteratedFDeriv ℝ k ((u₀ : M → ℝ) ∘ (extChartAt model p).symm)) l
      (closedBall (a : Plane) t) := by
    obtain ⟨χ, r, hr, hs, hball, hχ⟩ := exists_chart_cutoff_ball p a (hKt a.property)
    obtain ⟨B, hB, hjet⟩ := eventually_chart_weakJet g metric u lam hm he hL hH hbound
      p χ hs hr hball hχ
    have hrball : closedBall (a : Plane) r ⊆ (extChartAt model p).target :=
      (closedBall_subset_closedBall (by linarith)).trans hball
    obtain ⟨B₀, hjet₀⟩ := smooth_jet_on_ball
      (U := ⟨(extChartAt model p).target, isOpen_extChartAt_target p⟩)
      (native_chart_smooth p u₀) hrball 6
    have hconvergence := chart_L2_tendsto g p χ hs ⟨ball (a : Plane) r, isOpen_ball⟩
      (ball_subset_closedBall.trans hrball)
      (fun x hx ↦ (hχ x (ball_subset_ball (by linarith : r ≤ 2 * r) hx)).eq_of_nhds)
      u u₀ hfixed
    refine ⟨r / 2, by positivity, ?_⟩
    exact tendstoUniformlyOn_twoJets_of_L2_tendsto_uniform_weakJet
      (by positivity : 0 < r / 2) (by linarith : r / 2 < r)
      (show 0 ≤ B + B₀ from add_nonneg hB hjet₀.nonneg)
      (fun i ↦ (native_chart_smooth p (u i)).mono (ball_subset_closedBall.trans hrball))
      ((native_chart_smooth p u₀).mono (ball_subset_closedBall.trans hrball))
      (hjet₀.mono (le_add_of_nonneg_left hB))
      (hjet.mono fun _ hi ↦ hi.mono (le_add_of_nonneg_right hjet₀.nonneg)) hconvergence
  choose r hr hj using hlocal
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun a : K ↦ ball (a : Plane) (r a))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩)
  intro k hk
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hfinite : ∀ᶠ i in l, ∀ a ∈ s, ∀ x ∈ closedBall (a : Plane) (r a),
      dist (iteratedFDeriv ℝ k ((u₀ : M → ℝ) ∘ (extChartAt model p).symm) x)
        (iteratedFDeriv ℝ k ((u i : M → ℝ) ∘ (extChartAt model p).symm) x) < ε := by
    exact s.eventually_all.mpr fun a _ ↦ (Metric.tendstoUniformlyOn_iff.mp (hj a k hk)) ε hε
  filter_upwards [hfinite] with i hi x hx
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hs hx)
  exact hi a ha x (ball_subset_closedBall hxa)

end CriticalPoint
