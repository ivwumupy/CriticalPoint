module

public import CriticalPoint.Spectral.SpectralWindowStability
public import CriticalPoint.Spectral.MetricResolventContinuity
public import CriticalPoint.Spectral.SmoothGeometricEigenfunctions
import CriticalPoint.Analysis.MetricEigenfunctionC2Convergence
import Mathlib.Tactic

/-!
# C2 stability of actual simple eigenfunctions under metric change

For a finite family of normalized smooth eigenfunctions at a smooth metric,
assume positive isolated spectral windows whose actual transported projections
are continuous and whose dimensions remain one near the base metric. Construct
normalized native smooth eigenfunctions with the prescribed base values and
continuous resolvent eigenvalues. Their actual chart derivatives through order
two converge uniformly on every compact subset of a spatial chart target as
arbitrary smooth metrics approach the base metric in `smoothMetricTopology`.
The spectral hypotheses are supplied by `exists_finite_simple_band_packet`;
this result is the eigenfunction stability input to finite-band regular openness.

Project each base L2 vector onto its nearby spectral window and normalize it.
The projection is nonzero near the base, and a one-dimensional window consists
of eigenvectors for a single eigenvalue. Its Rayleigh quotient is continuous by
operator-norm continuity of `conjugatedGeometricResolvent`. The exact inverse
volume isometry and smooth resolvent realization give native eigenfunctions;
full support of the Riemannian volume identifies the prescribed base value.
Continuity of the positive resolvent eigenvalue bounds its associated Laplace
eigenvalue locally. The proved varying-metric L2-to-C2 convergence theorem then
applies, and a finite intersection gives simultaneous eigen-equations and norms.

All eigen-equations retain the precise metric bundle, Levi-Civita Laplacian,
Riemannian volume and original C-infinity metric topology. Source: the Uhlenbeck
genericity input used in Gu–Yau, `critical-points.pdf`, p. 2, Theorem 1.2;
elliptic regularity background in Uhlenbeck, *Generic Properties of
Eigenfunctions*, pp. 1063–1064.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Bundle MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology

@[expose] public noncomputable section
namespace CriticalPoint

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma eigen_mem_window (T : E →L[ℝ] E) {μ r ν : ℝ}
    (hν : |ν - μ| < r) {v : E} (hv : T v = ν • v) :
    v ∈ spectralWindow T μ r := by
  apply Submodule.le_topologicalClosure
  exact Submodule.mem_iSup_of_mem ⟨ν, hν⟩ (Module.End.mem_eigenspace_iff.mpr hv)

omit [CompleteSpace E] in
private lemma window_eigenvector (T : E →L[ℝ] E) {μ r : ℝ}
    (hd : Module.finrank ℝ (spectralWindow T μ r) = 1)
    {w : E} (hw : w ∈ spectralWindow T μ r) (hw0 : w ≠ 0) :
    ∃ ν : ℝ, |ν - μ| < r ∧ T w = ν • w := by
  classical
  have hex : ∃ ν : {ν : ℝ // |ν - μ| < r},
      Module.End.HasEigenvalue T.toLinearMap ν := by
    by_contra hn
    push Not at hn
    have hb : (⨆ ν : {ν : ℝ // |ν - μ| < r},
        Module.End.eigenspace T.toLinearMap (ν : ℝ)) = ⊥ := by
      apply iSup_eq_bot.mpr
      intro ν
      exact not_ne_iff.mp (fun h ↦ hn ν (Module.End.hasEigenvalue_iff.mpr h))
    have hw' : w = 0 := by
      have hbot : (⊥ : Submodule ℝ E).closure = (⊥ : ClosedSubmodule ℝ E) :=
        by
          change (⊥ : ClosedSubmodule ℝ E).toSubmodule.closure = _
          exact Submodule.closure_eq
      simpa only [spectralWindow, hb, hbot, ClosedSubmodule.mem_bot] using hw
    exact hw0 hw'
  obtain ⟨ν, hν⟩ := hex
  obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
  have hvw := eigen_mem_window T ν.property hv.apply_eq_smul
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hd hvw hv.2
  have hwspan : w ∈ ℝ ∙ v := by rw [← hspan]; exact hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwspan
  exact ⟨ν, ν.property, by rw [map_smul, show T v = (ν : ℝ) • v from hv.apply_eq_smul, smul_comm]⟩

private lemma normalized_projection
    {A : Type*} [TopologicalSpace A] (a : A)
    (T : A → E →L[ℝ] E) (μ r : ℝ) (f : E) (hf : ‖f‖ = 1)
    (hmem : f ∈ spectralWindow (T a) μ r)
    (hP : ContinuousAt (fun b ↦ spectralWindowProjection (T b) μ r) a) :
    let v := fun b ↦ ‖spectralWindowProjection (T b) μ r f‖⁻¹ •
      spectralWindowProjection (T b) μ r f
    v a = f ∧ ContinuousAt v a ∧
      ∀ᶠ b in 𝓝 a, ‖v b‖ = 1 ∧ v b ∈ spectralWindow (T b) μ r := by
  dsimp only
  let P := fun b ↦ spectralWindowProjection (T b) μ r f
  have hPa : P a = f := Submodule.starProjection_eq_self_iff.mpr hmem
  have hPn : ‖P a‖ ≠ 0 := by rw [hPa, hf]; norm_num
  have hPc : ContinuousAt P a := hP.clm_apply continuousAt_const
  have hvc : ContinuousAt (fun b ↦ ‖P b‖⁻¹ • P b) a :=
    (hPc.norm.inv₀ hPn).smul hPc
  refine ⟨by simp [P, hPa, hf], hvc, ?_⟩
  filter_upwards [hPc.norm.eventually (isOpen_ne.mem_nhds hPn)] with b hb
  refine ⟨?_, (spectralWindow (T b) μ r).smul_mem _
    ((spectralWindow (T b) μ r).starProjection_apply_mem f)⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ hb]

end Hilbert

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private lemma transport_self (g : SmoothMetric M)
    (f : Lp ℝ 2 (riemannianVolume g)) :
    (exists_metricL2LinearIsometryEquiv g g).choose f = f := by
  apply Lp.ext
  filter_upwards [(exists_metricL2LinearIsometryEquiv g g).choose_spec.1 f] with x hx
  have hr : metricVolumeRatio g g x = 1 :=
    div_self ((metricDensity_pos_and_contDiffOn g x).1 _ (mem_extChartAt_target x)).ne'
  simpa only [hr, Real.sqrt_one, one_mul] using hx

private lemma smooth_L2_injective (g : SmoothMetric M) :
    Function.Injective (fun u : C^∞⟮model, M; ℝ⟯ ↦ h1ToL2 g (smoothToH1 g u)) := by
  intro u v h
  change h1ToL2 g (smoothToH1 g u) = h1ToL2 g (smoothToH1 g v) at h
  have hu := h1ToL2_coeFn g u
  have hv := h1ToL2_coeFn g v
  rw [h] at hu
  apply Subtype.ext
  exact (riemannianVolume g).eq_of_ae_eq (hu.symm.trans hv)
    u.contMDiff.continuous v.contMDiff.continuous


/-- Construct a normalized actual eigenfunction branch using only the rank-one
window and projection-continuity data supplied by the finite spectral packet. -/
private theorem single_L2_branch (g : SmoothMetric M) (μ r : ℝ)
    (hr : 0 < r) (hrμ : 2 * r < μ)
    (u₀ : C^∞⟮model, M; ℝ⟯)
    (hunit : ‖h1ToL2 g (smoothToH1 g u₀)‖ = 1)
    (heigen : letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction (u₀ : M → ℝ) (μ⁻¹ - 1))
    (hP : ContinuousAt (fun h : SmoothMetric M ↦
      spectralWindowProjection (conjugatedGeometricResolvent g h) μ r) g)
    (hd : ∀ᶠ h : SmoothMetric M in 𝓝 g,
      Module.finrank ℝ (spectralWindow (conjugatedGeometricResolvent g h) μ r) = 1) :
    ∃ (u : SmoothMetric M → C^∞⟮model, M; ℝ⟯) (ν : SmoothMetric M → ℝ),
      u g = u₀ ∧ ν g = μ ∧ ContinuousAt ν g ∧
      Tendsto (fun h ↦ (exists_metricL2LinearIsometryEquiv g h).choose
        (h1ToL2 h (smoothToH1 h (u h)))) (𝓝 g)
        (𝓝 (h1ToL2 g (smoothToH1 g u₀))) ∧
      ∀ᶠ h : SmoothMetric M in 𝓝 g,
        |ν h - μ| < r ∧ ‖h1ToL2 h (smoothToH1 h (u h))‖ = 1 ∧
        (letI _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨h.toRiemannianMetric⟩; IsEigenfunction (u h : M → ℝ) ((ν h)⁻¹ - 1)) := by
  classical
  let f := h1ToL2 g (smoothToH1 g u₀)
  let T := conjugatedGeometricResolvent g
  let P := fun h ↦ spectralWindowProjection (T h) μ r
  change ‖f‖ = 1 at hunit
  have hμ : 0 < μ := by linarith
  have hf0 : f ≠ 0 := by intro hh; rw [hh] at hunit; simp at hunit
  have hTf : T g f = μ • f := by
    dsimp only [T]
    rw [conjugatedGeometricResolvent_self]
    exact (geometricResolvent_eigenvector_iff_smooth_eigenfunction g μ hμ f hf0).mpr
      ⟨u₀, rfl, heigen⟩
  have hmem : f ∈ spectralWindow (T g) μ r :=
    eigen_mem_window (T g) (by simpa using hr) hTf
  let v := fun h ↦ ‖P h f‖⁻¹ • P h f
  obtain ⟨hvg, hvc, hvm⟩ := normalized_projection g T μ r f hunit hmem hP
  change v g = f at hvg
  change ContinuousAt v g at hvc
  change ∀ᶠ h in 𝓝 g, ‖v h‖ = 1 ∧ v h ∈ spectralWindow (T h) μ r at hvm
  let ν := fun h ↦ inner ℝ (T h (v h)) (v h)
  have hνc : ContinuousAt ν g :=
    ((continuousAt_conjugated_geometricResolvent g).clm_apply hvc).inner hvc
  have hνg : ν g = μ := by
    change inner ℝ (T g (v g)) (v g) = μ
    rw [hvg, hTf, real_inner_smul_left, real_inner_self_eq_norm_sq, hunit]
    ring
  let Good := fun h : SmoothMetric M ↦
    Module.finrank ℝ (spectralWindow (T h) μ r) = 1 ∧
      ‖v h‖ = 1 ∧ v h ∈ spectralWindow (T h) μ r
  have hGood : ∀ᶠ h in 𝓝 g, Good h := hd.and hvm
  have hex (h : SmoothMetric M) (hh : Good h) :
      ∃ u : C^∞⟮model, M; ℝ⟯,
        h1ToL2 h (smoothToH1 h u) =
          (exists_metricL2LinearIsometryEquiv g h).choose.symm (v h) ∧
        |ν h - μ| < r ∧
        (letI _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨h.toRiemannianMetric⟩; IsEigenfunction (u : M → ℝ) ((ν h)⁻¹ - 1)) := by
    have hv0 : v h ≠ 0 := by intro he; simpa [he] using hh.2.1
    obtain ⟨ξ, hξ, he⟩ := window_eigenvector (T h) hh.1 hh.2.2 hv0
    have hν : ν h = ξ := by
      dsimp only [ν]
      rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hh.2.1]
      ring
    have hνpos : 0 < ν h := by rw [hν]; have := (abs_lt.mp hξ).1; linarith
    let e := (exists_metricL2LinearIsometryEquiv g h).choose
    have hfne : e.symm (v h) ≠ 0 := by
      intro hz
      apply hv0
      have hz' := congrArg e hz
      simpa only [e.apply_symm_apply, map_zero] using hz'
    have he' : geometricResolvent h (e.symm (v h)) = ν h • e.symm (v h) := by
      apply e.injective
      change T h (v h) = e (ν h • e.symm (v h))
      rw [e.map_smul, e.apply_symm_apply, hν]
      exact he
    obtain ⟨u, hu, hue⟩ := exists_smooth_geometricResolvent_eigenfunction h (ν h) hνpos
      (e.symm (v h)) hfne he'
    exact ⟨u, hu, hν.symm ▸ hξ, hue⟩
  let u := fun h ↦ if hh : Good h then (hex h hh).choose else u₀
  have hu (h : SmoothMetric M) (hh : Good h) :
      h1ToL2 h (smoothToH1 h (u h)) =
        (exists_metricL2LinearIsometryEquiv g h).choose.symm (v h) ∧
      |ν h - μ| < r ∧
      (letI _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨h.toRiemannianMetric⟩; IsEigenfunction (u h : M → ℝ) ((ν h)⁻¹ - 1)) := by
    simpa only [u, dite_eq_left hh] using (hex h hh).choose_spec
  have hug : u g = u₀ := by
    apply smooth_L2_injective g
    change h1ToL2 g (smoothToH1 g (u g)) = f
    rw [(hu g hGood.self_of_nhds).1, hvg]
    have ht := transport_self g ((exists_metricL2LinearIsometryEquiv g g).choose.symm f)
    rw [LinearIsometryEquiv.apply_symm_apply] at ht
    exact ht.symm
  refine ⟨u, ν, hug, hνg, hνc, ?_, ?_⟩
  · apply (show Tendsto v (𝓝 g) (𝓝 f) from hvg ▸ hvc.tendsto).congr'
    filter_upwards [hGood] with h hh
    rw [(hu h hh).1, LinearIsometryEquiv.apply_symm_apply]
  · filter_upwards [hGood] with h hh
    refine ⟨(hu h hh).2.1, ?_, (hu h hh).2.2⟩
    rw [(hu h hh).1, LinearIsometryEquiv.norm_map, hh.2.1]


/-- A finite family of simple positive resolvent windows admits normalized
native smooth eigenfunctions with the prescribed base values and continuous
resolvent eigenvalues, converging in C2 on every compact spatial chart subset. -/
theorem exists_C2_stable_simple_eigenfunctions
    (g : SmoothMetric M) {n : ℕ} (μ r : Fin n → ℝ)
    (u₀ : Fin n → C^∞⟮model, M; ℝ⟯)
    (hr : ∀ j, 0 < r j) (hrμ : ∀ j, 2 * r j < μ j)
    (hunit : ∀ j, ‖h1ToL2 g (smoothToH1 g (u₀ j))‖ = 1)
    (heigen : ∀ j,
      letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      IsEigenfunction (u₀ j : M → ℝ) ((μ j)⁻¹ - 1))
    (hP : ∀ j, ContinuousAt (fun h : SmoothMetric M ↦
      spectralWindowProjection (conjugatedGeometricResolvent g h) (μ j) (r j)) g)
    (hd : ∀ᶠ h : SmoothMetric M in 𝓝 g, ∀ j,
      Module.finrank ℝ (spectralWindow (conjugatedGeometricResolvent g h) (μ j) (r j)) = 1) :
    ∃ (u : SmoothMetric M → Fin n → C^∞⟮model, M; ℝ⟯)
      (ν : SmoothMetric M → Fin n → ℝ),
      (∀ j, u g j = u₀ j ∧ ν g j = μ j ∧ ContinuousAt (fun h ↦ ν h j) g) ∧
      (∀ᶠ h : SmoothMetric M in 𝓝 g, ∀ j,
        |ν h j - μ j| < r j ∧ ‖h1ToL2 h (smoothToH1 h (u h j))‖ = 1 ∧
        (letI _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨h.toRiemannianMetric⟩;
          IsEigenfunction (u h j : M → ℝ) ((ν h j)⁻¹ - 1))) ∧
      ∀ (j : Fin n) (p : M) (K : Set Plane), IsCompact K →
        K ⊆ (extChartAt model p).target → ∀ k : ℕ, k ≤ 2 → TendstoUniformlyOn
          (fun h ↦ iteratedFDeriv ℝ k ((u h j : M → ℝ) ∘ (extChartAt model p).symm))
          (iteratedFDeriv ℝ k ((u₀ j : M → ℝ) ∘ (extChartAt model p).symm)) (𝓝 g) K := by
  classical
  have hb (j : Fin n) := single_L2_branch g (μ j) (r j) (hr j) (hrμ j)
    (u₀ j) (hunit j) (heigen j) (hP j) (hd.mono fun _ hh ↦ hh j)
  choose u ν hu hν hνc hlim he using hb
  refine ⟨fun h j ↦ u j h, fun h j ↦ ν j h,
    fun j ↦ ⟨hu j, hν j, hνc j⟩, eventually_all.mpr he, ?_⟩
  intro j
  have hμ : ν j g ≠ 0 := by rw [hν j]; have := hr j; have := hrμ j; linarith
  have hlam : ContinuousAt (fun h ↦ (ν j h)⁻¹ - 1) g :=
    ((hνc j).inv₀ hμ).sub continuousAt_const
  have hbound : ∃ L : ℝ, ∀ᶠ h in 𝓝 g, |(ν j h)⁻¹ - 1| ≤ L := by
    refine ⟨|(ν j g)⁻¹ - 1| + 1, ?_⟩
    exact (hlam.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hh ↦ hh.le
  exact tendstoUniformlyOn_metric_eigenfunction_twoJets g id (u j) (u₀ j) (fun h ↦ (ν j h)⁻¹ - 1)
    tendsto_id (he j |>.mono fun _ hh ↦ hh.2.2) hbound (hlim j)

end CriticalPoint
