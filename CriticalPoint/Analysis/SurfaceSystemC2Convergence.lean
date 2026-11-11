module

import CriticalPoint.Analysis.LocalEllipticSystemWeakJetBound
public import CriticalPoint.Analysis.WeakJetC2Convergence
public import CriticalPoint.Analysis.H1ChartWeakEigen
public import CriticalPoint.Analysis.ContinuousL2Multiplier
import CriticalPoint.Geometry.ChartScalarExtension
import CriticalPoint.Analysis.SmoothL2WeakJet
import CriticalPoint.Geometry.MetricEllipticJetTopology
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic
/-!
# Native H1 finite-system convergence implies local chart C² convergence

On an actual compact Hausdorff smooth Borel surface with a fixed smooth metric,
a smooth finite potential system converging in native H1 has uniformly convergent
actual chart derivatives through order two on every compact chart subset. The
potentials need only eventual spatial-jet bounds through order six. The filter
is arbitrary, and the supplied smooth limit need not satisfy a weak equation.

A genuine surface cutoff, centered at an arbitrary point in the chart target,
localizes the native H1 scalar and gradient by bounded linear maps. Their norms
are eventually bounded, and their scalars converge in planar L2. The original
positive chart density transports almost-everywhere representative identities.
Writing the finite sum of smooth products as a smooth source turns the native
multiplier equation into the actual chart divergence equation with principal
coefficient `chartEllipticCoefficient g p` and potential `metricDensity g p * Z`.

Specializing the native metric-jet neighborhood estimate at the fixed metric
supplies coercivity and coefficient/density bounds; Leibniz estimates bound the
weighted potentials. The uniform finite-system estimate at source order four
gives one eventual order-six weak-jet bound on a smaller ball. Smoothness and
compactness give a separate bound for the limit, so the planar L2-to-C2 theorem
applies on nested balls. A finite subcover finishes the compact chart statement.
The original metric, Dirichlet completion, Riemannian volume and chart maps are
used throughout, and no alternative metric topology is introduced.

Source: elliptic regularity in Uhlenbeck (1976), pp. 1063–1064 and 1067, and its
metric application on pp. 1075–1076, supporting the genericity input in Gu–Yau,
`critical-points.pdf`, p. 2. The cutoff adapts `SurfaceEllipticRegularity` to
arbitrary chart points; the measure transport follows `H1ChartLocalization`.
-/

public section

open Bundle MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem exists_system_cutoff_ball (p : M) (a : Plane)
    (ha : a ∈ (extChartAt model p).target) :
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

private theorem system_ae_inverse_chart (g : SmoothMetric M) (p : M) (P : M → Prop)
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

private theorem localized_scalar_eq_on (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (hU : (U : Set Plane) ⊆ (extChartAt model p).target)
    (hχ : ∀ x ∈ U, χ ((extChartAt model p).symm x) = 1)
    (u : C^∞⟮model, M; ℝ⟯) :
    h1ChartScalar g p χ hs (smoothToH1 g u) =ᵐ[volume.restrict U]
      (u : M → ℝ) ∘ (extChartAt model p).symm := by
  have hrep := ae_restrict_of_ae_restrict_of_subset hU
    (system_ae_inverse_chart g p _ (h1ToL2_coeFn g u))
  filter_upwards [ae_restrict_of_ae (h1ChartScalar_coeFn g p χ hs (smoothToH1 g u)),
    hrep, ae_restrict_mem U.isOpen.measurableSet] with x hx hr hxU
  rw [hx]
  have heq : chartScalarLocalization p (fun y ↦ χ y * h1ToL2 g (smoothToH1 g u) y) x =
      χ ((extChartAt model p).symm x) * h1ToL2 g (smoothToH1 g u) ((extChartAt model p).symm x) := by
    dsimp only [chartScalarLocalization]
    exact Subtype.val_injective.extend_apply _ _ ⟨x, hU hxU⟩
  rw [heq, hχ x hxU, one_mul, hr]
  rfl

private theorem multiplier_smooth_product (g : SmoothMetric M)
    (z u : C^∞⟮model, M; ℝ⟯) :
    continuousL2Multiplier (riemannianVolume g) ⟨z, z.contMDiff.continuous⟩
      (h1ToL2 g (smoothToH1 g u)) = h1ToL2 g (smoothToH1 g (z * u)) := by
  apply Lp.ext
  filter_upwards [continuousL2Multiplier_ae (riemannianVolume g)
    ⟨z, z.contMDiff.continuous⟩ (h1ToL2 g (smoothToH1 g u)),
    h1ToL2_coeFn g u, h1ToL2_coeFn g (z * u)] with x hx hu hp
  simpa only [hu, hp, ContMDiffMap.coe_mul, Pi.mul_apply, ContinuousMap.coe_mk] using hx

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem smooth_chart (p : M) (u : C^∞⟮model, M; ℝ⟯) :
    ContDiffOn ℝ ∞ ((u : M → ℝ) ∘ (extChartAt model p).symm)
      (extChartAt model p).target := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact u.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) p)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem smooth_chart_weakJet (p : M) (u : C^∞⟮model, M; ℝ⟯)
    {a : Plane} {r : ℝ} (hball : closedBall a r ⊆ (extChartAt model p).target) :
    ∃ C : ℝ, HasL2WeakJet ⟨ball a r, isOpen_ball⟩ 6
      ((u : M → ℝ) ∘ (extChartAt model p).symm) C := by
  classical
  let f := (u : M → ℝ) ∘ (extChartAt model p).symm
  let V : TopologicalSpace.Opens Plane := ⟨ball a r, isOpen_ball⟩
  have hf := smooth_chart p u
  have : IsFiniteMeasure (volume.restrict (V : Set Plane)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hm (k : Fin 7) : MemLp (iteratedFDeriv ℝ k.val f) 2 (volume.restrict V) := by
    have hc : ContinuousOn (iteratedFDeriv ℝ k.val f) (closedBall a r) := by
      intro x hx
      exact ((hf.contDiffAt ((isOpen_extChartAt_target (I := model) p).mem_nhds (hball hx))).continuousAt_iteratedFDeriv
          (by simp)).continuousWithinAt
    obtain ⟨B, hB⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn hc
    apply (memLp_top_of_bound
      ((hc.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet) B ?_).mono_exponent
        (by simp)
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact hB x (ball_subset_closedBall hx)
  let C : ℝ := ∑ k : Fin 7, (eLpNorm (iteratedFDeriv ℝ k.val f) 2 (volume.restrict V)).toReal
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)
  refine ⟨C, hasL2WeakJet_of_iteratedFDeriv (hf.mono (ball_subset_closedBall.trans hball)) hC ?_⟩
  intro k hk
  let j : Fin 7 := ⟨k, by omega⟩
  refine ⟨hm j, ?_⟩
  apply (ENNReal.le_ofReal_iff_toReal_le (hm j).eLpNorm_ne_top hC).mpr
  exact Finset.single_le_sum
    (f := fun k : Fin 7 ↦ (eLpNorm (iteratedFDeriv ℝ k.val f) 2 (volume.restrict V)).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j)

private theorem density_product_jet_bound {U : Set Plane} (hU : IsOpen U)
    {f z : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hz : ContDiffOn ℝ ∞ z U)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hfB : ∀ k ≤ 6, ∀ x ∈ U, ‖iteratedFDeriv ℝ k f x‖ ≤ A)
    (hzB : ∀ k ≤ 6, ∀ x ∈ U, ‖iteratedFDeriv ℝ k z x‖ ≤ D) :
    ∀ k ≤ 6, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (fun y ↦ f y * z y) x‖ ≤ 2 ^ 6 * A * D := by
  intro k hk x hx
  have h := norm_iteratedFDerivWithin_mul_le hf hz hU.uniqueDiffOn hx (n := k) (by simp)
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU hx] at h
  calc
    _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j f x‖ *
        ‖iteratedFDeriv ℝ (k - j) z x‖ := h
    _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * A * D := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hfB j (hjk.trans hk) x hx) (Nat.cast_nonneg _))
        (hzB (k - j) ((Nat.sub_le _ _).trans hk) x hx)
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA)
    _ = (2 : ℝ) ^ k * A * D := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2 ^ 6 * A * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk) hA) hD

/-- Express the native multiplier source as an actual density-weighted chart system. -/
private theorem localized_system_equation (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (hU : (U : Set Plane) ⊆ (extChartAt model p).target)
    (hχ : ∀ x ∈ U, (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm x)] fun _ ↦ (1 : ℝ))
    {I : Type*} [Fintype I] (u : I → C^∞⟮model, M; ℝ⟯)
    (Z : I → I → C^∞⟮model, M; ℝ⟯)
    (heq : ∀ i, ∀ v : C^∞⟮model, M; ℝ⟯,
      inner ℝ (smoothToH1 g (u i)) (smoothToH1 g v) =
        inner ℝ (h1ToL2 g (smoothToH1 g (u i)) +
          ∑ j, continuousL2Multiplier (riemannianVolume g)
            (⟨Z i j, (Z i j).contMDiff.continuous⟩ : C(M, ℝ))
            (h1ToL2 g (smoothToH1 g (u j)))) (h1ToL2 g (smoothToH1 g v))) :
    ∀ i (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, inner ℝ (chartEllipticCoefficient g p x
        (h1ChartGradient g p χ hs (smoothToH1 g (u i)) x))
        ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) x))) =
      ∫ x in U, (∑ j, (metricDensity g p x * Z i j ((extChartAt model p).symm x)) *
        h1ChartScalar g p χ hs (smoothToH1 g (u j)) x) * ψ x := by
  classical
  intro i ψ
  let f : C^∞⟮model, M; ℝ⟯ := ∑ j, Z i j * u j
  have hf (v : C^∞⟮model, M; ℝ⟯) :
      inner ℝ (smoothToH1 g (u i)) (smoothToH1 g v) =
      (1 + (0 : ℝ)) * inner ℝ (h1ToL2 g (smoothToH1 g (u i)))
        (h1ToL2 g (smoothToH1 g v)) +
        inner ℝ (h1ToL2 g (smoothToH1 g f)) (h1ToL2 g (smoothToH1 g v)) := by
    simpa only [f, map_sum, multiplier_smooth_product, inner_add_left, add_zero, one_mul]
      using heq i v
  have ht := (h1_weak_forced_chart_divergence_on g p χ hs U hU hχ
    (smoothToH1 g (u i)) 0 f hf ψ).2.2
  refine ht.trans (integral_congr_ae ?_)
  have hr : ∀ᵐ x ∂volume.restrict (U : Set Plane), ∀ j,
      h1ChartScalar g p χ hs (smoothToH1 g (u j)) x = u j ((extChartAt model p).symm x) :=
    ae_all_iff.mpr (fun j ↦ localized_scalar_eq_on g p χ hs U hU
      (fun x hx ↦ (hχ x hx).eq_of_nhds) (u j))
  filter_upwards [hr] with x hx
  simp only [zero_mul, add_zero, hx]
  have hfx : f ((extChartAt model p).symm x) =
      ∑ j, Z i j ((extChartAt model p).symm x) * u j ((extChartAt model p).symm x) := by
    change ContMDiffMap.evalRingHom _ (∑ j, Z i j * u j) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ by
      change (Z i j * u j) _ = _
      simp only [ContMDiffMap.coe_mul, Pi.mul_apply])
  rw [hfx, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun j _ ↦ (mul_assoc _ _ _).symm)

private theorem localized_norm_restrict_le {F : Type*} [NormedAddCommGroup F]
    (w : Lp F 2 (volume : Measure Plane)) (U : TopologicalSpace.Opens Plane) :
    ‖((Lp.memLp w).restrict (U : Set Plane)).toLp w‖ ≤ ‖w‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp w).eLpNorm_ne_top
    (eLpNorm_mono_measure w Measure.restrict_le_self)

private theorem localized_L2_tendsto (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (hU : (U : Set Plane) ⊆ (extChartAt model p).target)
    (hχ : ∀ x ∈ U, χ ((extChartAt model p).symm x) = 1)
    {α : Type*} {l : Filter α} (u : α → C^∞⟮model, M; ℝ⟯) (u0 : C^∞⟮model, M; ℝ⟯)
    (hlim : Tendsto (fun s ↦ smoothToH1 g (u s)) l (𝓝 (smoothToH1 g u0))) :
    Tendsto (fun s ↦ eLpNorm (((u s : M → ℝ) ∘ (extChartAt model p).symm) -
      ((u0 : M → ℝ) ∘ (extChartAt model p).symm)) 2 (volume.restrict U)) l (𝓝 0) := by
  let S := h1ChartScalar g p χ hs
  have hS := S.continuous.tendsto (smoothToH1 g u0) |>.comp hlim
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hS
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ bot_le) (fun s ↦ ?_)
  have heq := (localized_scalar_eq_on g p χ hs U hU hχ (u s)).sub
    (localized_scalar_eq_on g p χ hs U hU hχ u0)
  rw [← eLpNorm_congr_ae heq]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- Quantitative elliptic gain and L2 convergence on one arbitrary chart ball. -/
private theorem system_ball_convergence (g : SmoothMetric M)
    {α I : Type*} [Fintype I] (l : Filter α)
    (u : α → I → C^∞⟮model, M; ℝ⟯) (u0 : I → C^∞⟮model, M; ℝ⟯)
    (Z : α → I → I → C^∞⟮model, M; ℝ⟯)
    (hu : ∀ i, Tendsto (fun s ↦ smoothToH1 g (u s i)) l (𝓝 (smoothToH1 g (u0 i))))
    (heq : ∀ᶠ s in l, ∀ i, ∀ v : C^∞⟮model, M; ℝ⟯,
      inner ℝ (smoothToH1 g (u s i)) (smoothToH1 g v) =
        inner ℝ (h1ToL2 g (smoothToH1 g (u s i)) +
          ∑ j, continuousL2Multiplier (riemannianVolume g)
            (⟨Z s i j, (Z s i j).contMDiff.continuous⟩ : C(M, ℝ))
            (h1ToL2 g (smoothToH1 g (u s j)))) (h1ToL2 g (smoothToH1 g v)))
    (p : M) (a : Plane) (r : ℝ) (hr : 0 < r)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (hball : closedBall a (2 * r) ⊆ (extChartAt model p).target)
    (hχ : ∀ x ∈ ball a (2 * r),
      (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm x)] fun _ ↦ (1 : ℝ))
    (D : ℝ) (hD : 0 ≤ D)
    (hZ : ∀ᶠ s in l, ∀ i j, ∀ k ≤ 6, ∀ x ∈ closedBall a (2 * r),
      ‖iteratedFDeriv ℝ k ((Z s i j : M → ℝ) ∘ (extChartAt model p).symm) x‖ ≤ D) :
    ∀ i, ∀ k ≤ 2, TendstoUniformlyOn
      (fun s ↦ iteratedFDeriv ℝ k ((u s i : M → ℝ) ∘ (extChartAt model p).symm))
      (iteratedFDeriv ℝ k ((u0 i : M → ℝ) ∘ (extChartAt model p).symm)) l
      (closedBall a (r / 2)) := by
  classical
  let U : TopologicalSpace.Opens Plane := ⟨ball a (2 * r), isOpen_ball⟩
  let V : TopologicalSpace.Opens Plane := ⟨ball a r, isOpen_ball⟩
  have hUt : (U : Set Plane) ⊆ (extChartAt model p).target :=
    ball_subset_closedBall.trans hball
  have hVU : (V : Set Plane) ⊆ (U : Set Plane) := ball_subset_ball (by linarith)
  let S := h1ChartScalar g p χ hs
  let G := h1ChartGradient g p χ hs
  let N : ℝ := ∑ j, (‖S (smoothToH1 g (u0 j))‖ + ‖G (smoothToH1 g (u0 j))‖)
  have hnorm : ∀ᶠ s in l, ∑ j, (‖S (smoothToH1 g (u s j))‖ +
      ‖G (smoothToH1 g (u s j))‖) ≤ N + 1 := by
    have ht : Tendsto (fun s ↦ ∑ j, (‖S (smoothToH1 g (u s j))‖ +
        ‖G (smoothToH1 g (u s j))‖)) l (𝓝 N) :=
      tendsto_finsetSum _ (fun j _ ↦ ((S.continuous.tendsto _).comp (hu j)).norm.add
        ((G.continuous.tendsto _).comp (hu j)).norm)
    exact (ht.eventually (gt_mem_nhds (lt_add_one N))).mono (fun _ h ↦ h.le)
  obtain ⟨c, A, hc, hApos, hgeom⟩ := eventually_uniform_chartEllipticCoefficient_jet_bounds
    g p (closedBall a (2 * r)) (isCompact_closedBall _ _) hball 6
  have hgeom0 := mem_of_mem_nhds hgeom
  let Q : ℝ := A + 2 ^ 6 * A * D
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hAQ : A ≤ Q := le_add_of_nonneg_right (by positivity)
  have hZQ : 2 ^ 6 * A * D ≤ Q := le_add_of_nonneg_left hApos.le
  obtain ⟨C, hC, hgain⟩ := local_elliptic_system_weakJet_bound (I := I) 4
    (a := a) (r := r) (R := 2 * r) hr (by linarith) hc hQ
  have hjet : ∀ᶠ s in l, ∀ i, HasL2WeakJet V 6
      ((u s i : M → ℝ) ∘ (extChartAt model p).symm) (C * (N + 1)) := by
    filter_upwards [heq, hZ, hnorm] with s heqs hZs hns
    let w (j : I) : Plane → ℝ := S (smoothToH1 g (u s j))
    let W (j : I) : Plane → Plane := G (smoothToH1 g (u s j))
    have hw (j : I) : MemLp (w j) 2 (volume.restrict U) :=
      (Lp.memLp (S (smoothToH1 g (u s j)))).restrict U
    have hW (j : I) : MemLp (W j) 2 (volume.restrict U) :=
      (Lp.memLp (G (smoothToH1 g (u s j)))).restrict U
    have hpot (i j : I) : ContDiffOn ℝ ∞
        (fun x ↦ metricDensity g p x * Z s i j ((extChartAt model p).symm x)) (U : Set Plane) :=
      ((metricDensity_pos_and_contDiffOn g p).2.mul (smooth_chart p (Z s i j))).mono hUt
    have hpotB (i j : I) : ∀ k ≤ 6, ∀ x ∈ (U : Set Plane),
        ‖iteratedFDeriv ℝ k (fun y ↦ metricDensity g p y *
          Z s i j ((extChartAt model p).symm y)) x‖ ≤ Q := by
      have hb := density_product_jet_bound U.isOpen
        ((metricDensity_pos_and_contDiffOn g p).2.mono hUt)
        ((smooth_chart p (Z s i j)).mono hUt) hApos.le hD
        (fun k hk x hx ↦ ((hgeom0 x (ball_subset_closedBall hx)).2.2.2 k hk).2)
        (fun k hk x hx ↦ hZs i j k hk x (ball_subset_closedBall hx))
      exact fun k hk x hx ↦ (hb k hk x hx).trans hZQ
    have hj := hgain (u := w) (F := fun _ _ ↦ 0) (G := W)
      (A := chartEllipticCoefficient g p) (B := fun _ _ _ _ ↦ 0)
      (Z := fun i j x ↦ metricDensity g p x * Z s i j ((extChartAt model p).symm x))
      (H := 0) hw hW le_rfl (fun _ ↦ HasL2WeakJet.zero U 4)
      (fun j ↦ h1ChartGradient_weakGradient_on g p χ hs (smoothToH1 g (u s j)) U)
      (fun i ψ ↦ by
        simpa only [zero_mul, Finset.sum_const_zero, add_zero, zero_add] using
          localized_system_equation g p χ hs U hUt hχ (u s) (Z s) heqs i ψ)
      ((chartEllipticCoefficient_properties g p).1.mono hUt)
      (fun _ _ _ ↦ contDiffOn_const) hpot
      (fun k hk x hx ↦ (((hgeom0 x (ball_subset_closedBall hx)).2.2.2 k hk).1).trans hAQ)
      (fun _ _ _ k _ x _ ↦ by
        by_cases hk : k = 0
        · subst k; simpa only [norm_iteratedFDeriv_zero, norm_zero] using hQ
        · simpa only [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero] using hQ)
      hpotB (fun x hx v ↦ (hgeom0 x (ball_subset_closedBall hx)).2.2.1 v)
    intro i
    have hb : (∑ j, (‖(hw j).toLp (w j)‖ + ‖(hW j).toLp (W j)‖)) + 0 ≤ N + 1 := by
      rw [add_zero]
      apply le_trans (Finset.sum_le_sum (fun j _ ↦ add_le_add
        (localized_norm_restrict_le (S (smoothToH1 g (u s j))) U)
        (localized_norm_restrict_le (G (smoothToH1 g (u s j))) U))) hns
    exact ((hj i).mono (mul_le_mul_of_nonneg_left hb hC.le)).congr
      (localized_scalar_eq_on g p χ hs V (hVU.trans hUt)
        (fun x hx ↦ (hχ x (hVU hx)).eq_of_nhds) (u s i))
  intro i
  have hclosed : closedBall a r ⊆ (extChartAt model p).target :=
    (closedBall_subset_closedBall (by linarith)).trans hball
  obtain ⟨C0, hj0⟩ := smooth_chart_weakJet p (u0 i) hclosed
  apply tendstoUniformlyOn_twoJets_of_L2_tendsto_uniform_weakJet
    (half_pos hr) (half_lt_self hr) (le_max_of_le_right hj0.nonneg)
    (fun s ↦ (smooth_chart p (u s i)).mono (ball_subset_closedBall.trans hclosed))
    ((smooth_chart p (u0 i)).mono (ball_subset_closedBall.trans hclosed))
    (hj0.mono (le_max_right _ _)) (hjet.mono fun s h ↦ (h i).mono (le_max_left _ _))
  exact localized_L2_tendsto g p χ hs V (hVU.trans hUt)
    (fun x hx ↦ (hχ x (hVU hx)).eq_of_nhds) (fun s ↦ u s i) (u0 i) (hu i)

/-- Native H1 convergence of a smooth finite weak potential system, with eventual
bounds on its actual coefficient jets through order six, implies uniform chart
convergence of the actual derivatives through order two on every compact subset
of every chart target. The filter is arbitrary and no limit equation is required. -/
theorem tendstoUniformlyOn_chart_twoJets_of_h1_system (g : SmoothMetric M)
    (α I : Type*) [Fintype I] (l : Filter α)
    (u : α → I → C^∞⟮model, M; ℝ⟯) (u0 : I → C^∞⟮model, M; ℝ⟯)
    (Z : α → I → I → C^∞⟮model, M; ℝ⟯)
    (hu : ∀ i, Tendsto (fun s ↦ smoothToH1 g (u s i)) l (𝓝 (smoothToH1 g (u0 i))))
    (heq : ∀ᶠ s in l, ∀ i, ∀ v : C^∞⟮model, M; ℝ⟯,
      inner ℝ (smoothToH1 g (u s i)) (smoothToH1 g v) =
        inner ℝ (h1ToL2 g (smoothToH1 g (u s i)) +
          ∑ j, continuousL2Multiplier (riemannianVolume g)
            (⟨Z s i j, (Z s i j).contMDiff.continuous⟩ : C(M, ℝ))
            (h1ToL2 g (smoothToH1 g (u s j)))) (h1ToL2 g (smoothToH1 g v)))
    (hZ : ∀ (p : M) (K : Set Plane), IsCompact K → K ⊆ (extChartAt model p).target →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ s in l, ∀ i j, ∀ k ≤ 6, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k ((Z s i j : M → ℝ) ∘ (extChartAt model p).symm) x‖ ≤ D) :
    ∀ (p : M) (K : Set Plane), IsCompact K → K ⊆ (extChartAt model p).target →
      ∀ i, ∀ k ≤ 2, TendstoUniformlyOn
        (fun s ↦ iteratedFDeriv ℝ k ((u s i : M → ℝ) ∘ (extChartAt model p).symm))
        (iteratedFDeriv ℝ k ((u0 i : M → ℝ) ∘ (extChartAt model p).symm)) l K := by
  classical
  intro p K hK hKt
  have hlocal (a : K) : ∃ r : ℝ, 0 < r ∧ ∀ i, ∀ k ≤ 2, TendstoUniformlyOn
      (fun s ↦ iteratedFDeriv ℝ k ((u s i : M → ℝ) ∘ (extChartAt model p).symm))
      (iteratedFDeriv ℝ k ((u0 i : M → ℝ) ∘ (extChartAt model p).symm)) l (ball (a : Plane) r) := by
    obtain ⟨χ, r, hr, hs, hball, hχ⟩ := exists_system_cutoff_ball p a (hKt a.property)
    obtain ⟨D, hD, hbound⟩ := hZ p (closedBall (a : Plane) (2 * r))
      (isCompact_closedBall _ _) hball
    refine ⟨r / 2, half_pos hr, fun i k hk ↦ ?_⟩
    exact (system_ball_convergence g l u u0 Z hu heq p a r hr χ hs hball hχ D hD hbound i k hk).mono ball_subset_closedBall
  choose r hr hlocal using hlocal
  obtain ⟨s, hcover⟩ := hK.elim_finite_subcover (fun a : K ↦ ball (a : Plane) (r a))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩)
  intro i k hk
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hall : ∀ᶠ t in l, ∀ a : s, ∀ x ∈ ball (a.val : Plane) (r a.val),
      dist (iteratedFDeriv ℝ k ((u0 i : M → ℝ) ∘ (extChartAt model p).symm) x)
        (iteratedFDeriv ℝ k ((u t i : M → ℝ) ∘ (extChartAt model p).symm) x) < ε :=
    eventually_all.mpr (fun a ↦ Metric.tendstoUniformlyOn_iff.mp (hlocal a.val i k hk) ε hε)
  filter_upwards [hall] with t ht x hx
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hcover hx)
  exact ht ⟨a, ha⟩ x hxa

end CriticalPoint
