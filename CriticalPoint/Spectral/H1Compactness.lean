module

public import CriticalPoint.Spectral.H1Inclusion
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import CriticalPoint.Analysis.SurfaceCompactness
import CriticalPoint.Analysis.SurfaceSobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Sequences
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Compactness of the actual H1-to-L2 inclusion

For a smooth metric on a compact Hausdorff smooth Borel surface, the canonical
map from the actual Dirichlet-norm completion to the original metric L2 space is
a compact operator. The existing H1 and L2 constructions are unchanged. No
connectedness, nonemptiness, or compactness hypothesis is needed.

On smooth representatives the mass-plus-gradient energy controls both genuine
L2 norms. Finite volume lowers their exponents to 12/7 and 3/2; the actual surface
Sobolev inequality gives a common L12 bound on the smooth H1 ball. Finite-chart
Rellich compactness then supplies a strict L3-convergent subsequence, hence an
L2-convergent subsequence for the original L2 classes. This makes the image of
the smooth radius-two ball totally bounded. Density of smooth representatives
in the native completion places the completed unit-ball image inside its compact
closure, proving compactness of the actual completed inclusion.

Source role: the standard compact Sobolev inclusion needed for the geometric
spectral realization and Uhlenbeck genericity input used by Gu–Yau,
`critical-points.pdf`, Theorem 1.2. The local compactness input is the fixed-exponent
finite-chart surface theorem, derived from the planar weak-gradient Rellich step.
-/

@[expose] public section

open Bundle Set MeasureTheory Metric Filter
open scoped Manifold ContDiff Topology ENNReal

noncomputable section
namespace CriticalPoint


private theorem totallyBounded_of_subseq
    {E : Type*} [UniformSpace E] {s : Set E}
    (h : ∀ u : ℕ → E, (∀ n, u n ∈ s) →
      ∃ x : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x)) :
    TotallyBounded s := by
  intro V V_in
  by_contra! hn
  obtain ⟨u, u_in, hu⟩ : ∃ u : ℕ → E, (∀ n, u n ∈ s) ∧
      ∀ n m, m < n → u m ∉ UniformSpace.ball (u n) V := by
    simp only [not_subset, mem_iUnion₂, not_exists, exists_prop] at hn
    simpa only [forall_and, forall_mem_image, not_and] using!
      seq_of_forall_finite_exists hn
  obtain ⟨x, φ, hφ, hlim⟩ := h u u_in
  obtain ⟨N, hN⟩ : ∃ N, ∀ p q, p ≥ N → q ≥ N → (u (φ p), u (φ q)) ∈ V :=
    hlim.cauchySeq.mem_entourage V_in
  exact hu (φ (N + 1)) (φ N) (hφ (Nat.lt_add_one N))
    (hN (N + 1) N N.le_succ le_rfl)

private theorem isCompactOperator_of_dense_smooth_ball
    {𝕜 E F D : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (e : D →L[𝕜] E) (he : DenseRange e) (hei : Isometry e)
    (f : E →L[𝕜] F)
    (hcompact : TotallyBounded (f '' (e '' closedBall 0 2))) :
    IsCompactOperator f := by
  let K : Set F := closure (f '' (e '' closedBall 0 2))
  have hK : IsCompact K := hcompact.closure.isCompact_of_isClosed isClosed_closure
  refine (isCompactOperator_iff_image_ball_subset_compact f.toLinearMap
    (show (0 : ℝ) < 1 by norm_num)).2 ⟨K, hK, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  apply Metric.mem_closure_iff.2
  intro ε hε
  have hnorm : ‖z‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hz
  have hδ : 0 < min (1 / 2 : ℝ) (ε / (‖f‖ + 1)) := by positivity
  obtain ⟨u, hu⟩ := he.exists_dist_lt z hδ
  have hzu : dist z (e u) < 1 / 2 := hu.trans_le (min_le_left _ _)
  have hEu : ‖e u‖ < 2 := by
    have htr := norm_le_norm_add_norm_sub z (e u)
    rw [norm_sub_rev z (e u)] at htr
    have heq : ‖e u - z‖ < 1 / 2 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hzu
    linarith
  have hDu : u ∈ closedBall (0 : D) 2 := by
    have hi : ‖e u‖ = ‖u‖ := by simpa using hei.dist_eq u 0
    simpa only [mem_closedBall, dist_zero_right, ← hi] using hEu.le
  refine ⟨f (e u), ⟨e u, ⟨u, hDu, rfl⟩, rfl⟩, ?_⟩
  have hsmall : ‖e u - z‖ < ε / (‖f‖ + 1) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hu.trans_le (min_le_right _ _)
  rw [dist_comm]
  calc
    dist (f (e u)) (f z) = ‖f (e u - z)‖ := by rw [dist_eq_norm, map_sub]
    _ ≤ ‖f‖ * ‖e u - z‖ := f.le_opNorm _
    _ ≤ (‖f‖ + 1) * ‖e u - z‖ := by gcongr; linarith
    _ < (‖f‖ + 1) * (ε / (‖f‖ + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ ε (by positivity)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem gradient_norm_continuous (g : SmoothMetric M)
    (u : C^∞⟮model, M; ℝ⟯) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    Continuous (fun x ↦ ‖gradient u x‖) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have h := gradient_contMDiff u u.contMDiff
  have hs := (h.inner_bundle h).continuous.sqrt
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using hs

private theorem smooth_dirichlet_eLpNorm_two (g : SmoothMetric M)
    (u : C^∞⟮model, M; ℝ⟯) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    eLpNorm u 2 (riemannianVolume g) ≤ ENNReal.ofReal ‖smoothToH1 g u‖ ∧
      eLpNorm (fun x ↦ ‖gradient u x‖) 2 (riemannianVolume g) ≤
        ENNReal.ofReal ‖smoothToH1 g u‖ := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hu : MemLp u 2 (riemannianVolume g) := smooth_memLp_two g u
  have hG : MemLp (fun x ↦ ‖gradient u x‖) 2 (riemannianVolume g) :=
    (gradient_norm_continuous g u).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbase (f : M → ℝ) (hf : MemLp f 2 (riemannianVolume g))
      (hb : (∫ x, ‖f x‖ ^ 2 ∂riemannianVolume g) ≤ dirichletForm g u u) :
      eLpNorm f 2 (riemannianVolume g) ≤ ENNReal.ofReal ‖smoothToH1 g u‖ := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    apply ENNReal.ofReal_le_ofReal
    calc
      (∫ x, ‖f x‖ ^ 2 ∂riemannianVolume g) ^ (2 : ℝ)⁻¹ ≤
          (dirichletForm g u u) ^ (2 : ℝ)⁻¹ :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hb (by positivity)
      _ = ‖smoothToH1 g u‖ := by
        rw [← smoothToH1_norm_sq]
        simpa only [Real.sqrt_eq_rpow, one_div] using
          Real.sqrt_sq (norm_nonneg (smoothToH1 g u))
  constructor
  · apply hbase u hu
    simp only [Real.norm_eq_abs, sq_abs]
    apply integral_mono hu.integrable_sq (dirichletForm_integrable g u u)
    intro x
    simpa only [pow_two] using
      (le_add_of_nonneg_right (a := u x * u x) real_inner_self_nonneg)
  · apply hbase _ hG
    simp only [norm_norm]
    apply integral_mono hG.integrable_sq (dirichletForm_integrable g u u)
    intro x
    simpa only [real_inner_self_eq_norm_sq] using
      (le_add_of_nonneg_left (a := inner ℝ (gradient u x) (gradient u x))
        (mul_self_nonneg (u x)))

private theorem smooth_h1_ball_bounds (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ A B : ℝ≥0∞, A < (∞ : ℝ≥0∞) ∧ B < (∞ : ℝ≥0∞) ∧ ∀ u : C^∞⟮model, M; ℝ⟯,
      ‖smoothToH1 g u‖ ≤ 2 →
      eLpNorm u 12 (riemannianVolume g) ≤ A ∧
        eLpNorm (fun x ↦ ‖gradient u x‖) (3 / 2) (riemannianVolume g) ≤ B := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨C, hC, hSob⟩ := surface_sobolev_twelve g
  let V : ℝ≥0∞ := riemannianVolume g univ
  let D : ℝ≥0∞ := 2 * V ^ (1 / 12 : ℝ)
  let E : ℝ≥0∞ := 2 * V ^ (1 / 6 : ℝ)
  let A : ℝ≥0∞ := ENNReal.ofReal C * (D + D)
  have hV : V ≠ (∞ : ℝ≥0∞) := measure_ne_top _ _
  have hD : D ≠ (∞ : ℝ≥0∞) := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hV)
  have hE : E ≠ (∞ : ℝ≥0∞) := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hV)
  have hA : A ≠ (∞ : ℝ≥0∞) := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hD, hD⟩)
  refine ⟨A, E, hA.lt_top, hE.lt_top, ?_⟩
  intro u hu
  have hnorm := smooth_dirichlet_eLpNorm_two g u
  have hbound : ENNReal.ofReal ‖smoothToH1 g u‖ ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal hu
  have hFun : AEStronglyMeasurable u (riemannianVolume g) :=
    u.contMDiff.continuous.aestronglyMeasurable
  have hGrad : AEStronglyMeasurable (fun x ↦ ‖gradient u x‖) (riemannianVolume g) :=
    (gradient_norm_continuous g u).aestronglyMeasurable
  have hp : (12 / 7 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  have hq : (3 / 2 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  have hfunD : eLpNorm u (12 / 7) (riemannianVolume g) ≤ D := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hFun
    have he : (1 / (12 / 7 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 12 : ℝ) := by
      norm_num
    rw [he] at h
    exact h.trans (mul_le_mul_left (hnorm.1.trans hbound) _)
  have hgradD : eLpNorm (fun x ↦ ‖gradient u x‖) (12 / 7) (riemannianVolume g) ≤ D := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hGrad
    have he : (1 / (12 / 7 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 12 : ℝ) := by
      norm_num
    rw [he] at h
    exact h.trans (mul_le_mul_left (hnorm.2.trans hbound) _)
  have hgradE : eLpNorm (fun x ↦ ‖gradient u x‖) (3 / 2) (riemannianVolume g) ≤ E := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hGrad
    have he : (1 / (3 / 2 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 6 : ℝ) := by
      norm_num
    rw [he] at h
    exact h.trans (mul_le_mul_left (hnorm.2.trans hbound) _)
  exact ⟨(hSob u u.contMDiff).trans
    (mul_le_mul_right (add_le_add hfunD hgradD) _), hgradE⟩


private theorem tendsto_smooth_L2_of_tendsto_three (g : SmoothMetric M)
    (w : ℕ → C^∞⟮model, M; ℝ⟯) (u : M → ℝ)
    (hu : MemLp u 12 (riemannianVolume g))
    (hconv : Tendsto (fun n ↦ eLpNorm ((w n : M → ℝ) - u) 3 (riemannianVolume g)) atTop (𝓝 0)) :
    ∃ U : Lp ℝ 2 (riemannianVolume g),
      Tendsto (fun n ↦ h1ToL2 g (smoothToH1 g (w n))) atTop (𝓝 U) := by
  have hu2 := hu.mono_exponent (show (2 : ℝ≥0∞) ≤ 12 by norm_num)
  let U : Lp ℝ 2 (riemannianVolume g) := hu2.toLp u
  let V : ℝ≥0∞ := riemannianVolume g univ ^ (1 / 6 : ℝ)
  have hV : V ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have hmajor : Tendsto (fun n ↦ eLpNorm ((w n : M → ℝ) - u) 3 (riemannianVolume g) * V)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hconv (Or.inr hV)
  have htwo : Tendsto (fun n ↦ eLpNorm ((w n : M → ℝ) - u) 2 (riemannianVolume g))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
      (fun _ ↦ bot_le) (fun n ↦ ?_)
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (show (2 : ℝ≥0∞) ≤ 3 by norm_num)
      ((w n).contMDiff.continuous.aestronglyMeasurable.sub hu.aestronglyMeasurable)
    norm_num only [ENNReal.toReal_ofNat] at h
    convert h using 1
  refine ⟨U, ?_⟩
  apply tendsto_iff_edist_tendsto_0.2
  convert htwo using 1
  ext n
  rw [Lp.edist_def]
  apply eLpNorm_congr_ae
  exact (h1ToL2_coeFn g (w n)).sub hu2.coeFn_toLp


/-- The canonical inclusion from the actual H1 completion to the metric L2 space is compact. -/
theorem isCompactOperator_h1ToL2 (g : SmoothMetric M) :
    IsCompactOperator (h1ToL2 g) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let e : DirichletSmooth g →L[ℝ] H1 g := UniformSpace.Completion.toComplL
  apply isCompactOperator_of_dense_smooth_ball e UniformSpace.Completion.denseRange_coe
    UniformSpace.Completion.coe_isometry (h1ToL2 g)
  apply totallyBounded_of_subseq
  intro z hz
  have hex (n : ℕ) : ∃ u : DirichletSmooth g, u ∈ closedBall 0 2 ∧
      h1ToL2 g (e u) = z n := by
    obtain ⟨_, ⟨u, hu, rfl⟩, heq⟩ := hz n
    exact ⟨u, hu, heq⟩
  choose w hw hzw using hex
  let f : ℕ → C^∞⟮model, M; ℝ⟯ := fun n ↦ dirichletSmoothEquiv g (w n)
  have hnorm (n : ℕ) : ‖smoothToH1 g (f n)‖ ≤ 2 := by
    change ‖(w n : H1 g)‖ ≤ 2
    rw [UniformSpace.Completion.norm_coe]
    simpa only [mem_closedBall, dist_zero_right] using hw n
  obtain ⟨A, B, hA, hB, hbounds⟩ := smooth_h1_ball_bounds g
  obtain ⟨u, hu, _, φ, hφ, _, hlim⟩ :=
    exists_subseq_tendsto_L3_of_surface_gradient_bounds g (fun n ↦ (f n : M → ℝ))
    (fun n ↦ (f n).contMDiff) hA hB
    (fun n ↦ (hbounds (f n) (hnorm n)).1) (fun n ↦ (hbounds (f n) (hnorm n)).2)
  obtain ⟨U, hU⟩ := tendsto_smooth_L2_of_tendsto_three g (fun n ↦ f (φ n)) u hu hlim
  refine ⟨U, φ, hφ, ?_⟩
  have heq : z ∘ φ = (fun n ↦ h1ToL2 g (smoothToH1 g (f (φ n)))) := by
    funext n
    exact (hzw (φ n)).symm
  rw [heq]
  exact hU

end CriticalPoint
