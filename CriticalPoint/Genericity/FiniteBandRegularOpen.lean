module

public import CriticalPoint.Genericity.FiniteBandRegular
import CriticalPoint.Spectral.FiniteSimpleBandPacket
import CriticalPoint.Spectral.FiniteBandEigenfunctionStability
import CriticalPoint.Geometry.MorseRegularC2Stability
import CriticalPoint.Geometry.MorseMetricInvariance
import CriticalPoint.Geometry.ScalarRegularityInvariance
import Mathlib.Tactic

/-!
# Openness of finite bands of regular eigenfunctions

On a compact Hausdorff smooth Borel surface, the metrics satisfying
`MetricHasSimpleRegularBand g N` form an open set in the actual C-infinity
metric topology. The condition includes simplicity on the closed resolvent
band `[1/(N+2), 1-1/(N+2)]` and the Morse and regular-zero properties for every
nonzero smooth eigenfunction in that band. Connectedness is not required.

The finite simple-band packet gives normalized base eigenfunctions and a
metric neighborhood in which every band eigenvalue lies in one of their
rank-one spectral windows, including at the closed-band endpoints. The actual
eigenfunction C2 stability theorem and finite-chart Morse/regular-zero
tolerances preserve regularity of all chosen representatives on one common
neighborhood. Morse metric invariance transfers this conclusion to each
nearby metric's exact bundle. The actual volume isometry injects each native
eigenspace into its window, proving simplicity. Full support of Riemannian
volume identifies smooth representatives from their L2 classes, so the
one-dimensional windows and nonzero scalar invariance give regularity of
every eigenfunction required by the shared predicate.

All operators, volumes and topologies are the production constructions.
This is the openness input to the countable residual assembly of Uhlenbeck's
genericity theorem, cited in Gu–Yau, `critical-points.pdf`, p. 2, Theorem 1.2.
Density and the residual assembly are separate results.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private lemma band_smooth_L2_injective (g : SmoothMetric M) :
    Function.Injective (fun u : C^∞⟮model, M; ℝ⟯ ↦ h1ToL2 g (smoothToH1 g u)) := by
  intro u v h
  change h1ToL2 g (smoothToH1 g u) = h1ToL2 g (smoothToH1 g v) at h
  have hu := h1ToL2_coeFn g u
  have hv := h1ToL2_coeFn g v
  rw [h] at hu
  apply Subtype.ext
  exact (riemannianVolume g).eq_of_ae_eq (hu.symm.trans hv)
    u.contMDiff.continuous v.contMDiff.continuous

private lemma band_smooth_eigenvector (g : SmoothMetric M) (μ : ℝ) (hμ : 0 < μ)
    (u : C^∞⟮model, M; ℝ⟯)
    (he : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction (u : M → ℝ) (μ⁻¹ - 1)) :
    geometricResolvent g (h1ToL2 g (smoothToH1 g u)) =
      μ • h1ToL2 g (smoothToH1 g u) := by
  have hf0 : h1ToL2 g (smoothToH1 g u) ≠ 0 := by
    intro hz
    have hu0 : u = 0 := band_smooth_L2_injective g (by simpa only [map_zero] using hz)
    exact he.2.1 (congrArg (fun v : C^∞⟮model, M; ℝ⟯ ↦ (v : M → ℝ)) hu0)
  exact (geometricResolvent_eigenvector_iff_smooth_eigenfunction g μ hμ _ hf0).mpr
    ⟨u, rfl, he⟩

private lemma band_transported_eigen_mem_window (g h : SmoothMetric M)
    {ν μ r : ℝ} (hnear : |ν - μ| < r)
    {f : Lp ℝ 2 (riemannianVolume h)} (he : geometricResolvent h f = ν • f) :
    (exists_metricL2LinearIsometryEquiv g h).choose f ∈
      spectralWindow (conjugatedGeometricResolvent g h) μ r := by
  let e := (exists_metricL2LinearIsometryEquiv g h).choose
  apply Submodule.le_topologicalClosure
  apply Submodule.mem_iSup_of_mem ⟨ν, hnear⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change e (geometricResolvent h (e.symm (e f))) = ν • e f
  rw [e.symm_apply_apply, he, map_smul]

private lemma band_eigenspace_finrank (g h : SmoothMetric M)
    {ν μ r : ℝ} (hnear : |ν - μ| < r)
    (hfinite : FiniteDimensional ℝ
      (spectralWindow (conjugatedGeometricResolvent g h) μ r))
    (hdim : Module.finrank ℝ
      (spectralWindow (conjugatedGeometricResolvent g h) μ r) = 1) :
    Module.finrank ℝ (Module.End.eigenspace (geometricResolvent h).toLinearMap ν) ≤ 1 := by
  let := hfinite
  let e := (exists_metricL2LinearIsometryEquiv g h).choose
  let L : Module.End.eigenspace (geometricResolvent h).toLinearMap ν →ₗ[ℝ]
      spectralWindow (conjugatedGeometricResolvent g h) μ r :=
    LinearMap.codRestrict _
      (e.toLinearEquiv.toLinearMap.comp
        (Module.End.eigenspace (geometricResolvent h).toLinearMap ν).subtype)
      (fun f ↦ band_transported_eigen_mem_window g h hnear
        (Module.End.mem_eigenspace_iff.mp f.property))
  have hinj : Function.Injective L := by
    intro x y hxy
    apply Subtype.ext
    exact e.injective (congrArg Subtype.val hxy)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [hdim] at hle

private lemma band_smul_of_window (g h : SmoothMetric M) {μ r : ℝ}
    (hdim : Module.finrank ℝ
      (spectralWindow (conjugatedGeometricResolvent g h) μ r) = 1)
    (u v : C^∞⟮model, M; ℝ⟯) (hu : ‖h1ToL2 h (smoothToH1 h u)‖ = 1)
    (hv : (v : M → ℝ) ≠ 0)
    (humem : (exists_metricL2LinearIsometryEquiv g h).choose
      (h1ToL2 h (smoothToH1 h u)) ∈
        spectralWindow (conjugatedGeometricResolvent g h) μ r)
    (hvmem : (exists_metricL2LinearIsometryEquiv g h).choose
      (h1ToL2 h (smoothToH1 h v)) ∈
        spectralWindow (conjugatedGeometricResolvent g h) μ r) :
    ∃ c : ℝ, c ≠ 0 ∧ (v : M → ℝ) = fun x ↦ c * u x := by
  let e := (exists_metricL2LinearIsometryEquiv g h).choose
  have hu0 : e (h1ToL2 h (smoothToH1 h u)) ≠ 0 := by
    intro hz
    have hn := congrArg norm hz
    rw [e.norm_map, hu, norm_zero] at hn
    exact one_ne_zero hn
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hdim humem hu0
  have hvspan : e (h1ToL2 h (smoothToH1 h v)) ∈
      ℝ ∙ e (h1ToL2 h (smoothToH1 h u)) := by
    rw [← hspan]
    exact hvmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvspan
  have hvc : v = c • u := by
    apply band_smooth_L2_injective h
    change h1ToL2 h (smoothToH1 h v) = h1ToL2 h (smoothToH1 h (c • u))
    rw [map_smul, map_smul]
    apply e.injective
    rw [e.map_smul]
    exact hc.symm
  have heq : (v : M → ℝ) = fun x ↦ c * u x :=
    congrArg (fun w : C^∞⟮model, M; ℝ⟯ ↦ (w : M → ℝ)) hvc
  refine ⟨c, ?_, heq⟩
  intro hc0
  apply hv
  simpa only [hc0, zero_mul, Pi.zero_def] using heq

/-- The actual simple Morse/regular-zero closed spectral-band condition is open
in the C-infinity topology on smooth Riemannian metrics. -/
public theorem isOpen_finiteBand_regular_eigenfunctions (N : ℕ) :
    IsOpen {g : SmoothMetric M | MetricHasSimpleRegularBand g N} := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  let _bandMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨n, μ, r, u₀, V, hVopen, hgV, _, hdata, _, _, hP, hV⟩ :=
    exists_finite_simple_band_packet g N hg.1
  have hVevent : ∀ᶠ h in 𝓝 g, h ∈ V := hVopen.mem_nhds hgV
  obtain ⟨u, ν, _, hbranch, hC2⟩ := exists_C2_stable_simple_eigenfunctions
    g μ r u₀ (fun j ↦ (hdata j).2.2.1) (fun j ↦ (hdata j).2.2.2.1)
    (fun j ↦ (hdata j).2.2.2.2.2.1) (fun j ↦ (hdata j).2.2.2.2.2.2.1)
    hP (hVevent.mono fun h hh j ↦ ((hV h hh).1 j).2)
  have hregular : ∀ᶠ h in 𝓝 g, ∀ j : Fin n,
      IsMorse (u h j : M → ℝ) ∧ ZeroIsRegular (u h j : M → ℝ) := by
    apply eventually_all.mpr
    intro j
    have hμpos : 0 < μ j := by
      have := (hdata j).1
      have : 0 < 1 / (N + 2 : ℝ) := by positivity
      linarith
    have hμlt : μ j < 1 := by
      have := (hdata j).2.1
      have : 0 < 1 / (N + 2 : ℝ) := by positivity
      linarith
    have hlam : 0 < (μ j)⁻¹ - 1 := by
      have : 1 < (μ j)⁻¹ := (one_lt_inv₀ hμpos).mpr hμlt
      linarith
    have hinv : (((μ j)⁻¹ - 1) + 1)⁻¹ = μ j := by simp only [sub_add_cancel, inv_inv]
    have hgood := hg.2 (u₀ j) ((μ j)⁻¹ - 1) (hdata j).2.2.2.2.2.2.1
      hlam (hinv.symm ▸ (hdata j).1) (hinv.symm ▸ (hdata j).2.1)
    obtain ⟨s, K, ε, hε, hK, _, htolerance⟩ :=
      exists_chart_C2_tolerance_morse_regular (u₀ j : M → ℝ) hgood.1 hgood.2
    have hclose : ∀ᶠ h in 𝓝 g, ∀ p ∈ s, ∀ k ∈ Finset.range 3, ∀ z ∈ K p,
        ‖iteratedFDeriv ℝ k ((u h j : M → ℝ) ∘ (extChartAt model p).symm) z -
          iteratedFDeriv ℝ k ((u₀ j : M → ℝ) ∘ (extChartAt model p).symm) z‖ < ε := by
      apply (eventually_all_finset s).mpr
      intro p hp
      apply (eventually_all_finset (Finset.range 3)).mpr
      intro k hk
      have hlim := hC2 j p (K p) (hK p hp).1 (hK p hp).2 k
        (by have := Finset.mem_range.mp hk; omega)
      simpa only [dist_eq_norm_sub, norm_sub_rev] using
        (Metric.tendstoUniformlyOn_iff.mp hlim ε hε)
    filter_upwards [hclose] with h hh
    apply htolerance (u h j) (u h j).contMDiff
    intro p hp k hk z hz
    exact hh p hp k (Finset.mem_range.mpr (by omega)) z hz
  filter_upwards [hVevent, hbranch, hregular] with h hhV hhbranch hhregular
  let _bandMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨h.toRiemannianMetric⟩
  constructor
  · intro ξ hξlo hξhi
    by_cases he : Module.End.HasEigenvalue (geometricResolvent h).toLinearMap ξ
    · obtain ⟨j, hj, _⟩ := (hV h hhV).2 ξ hξlo hξhi he
      exact band_eigenspace_finrank g h hj ((hV h hhV).1 j).1 ((hV h hhV).1 j).2
    · have hbot : Module.End.eigenspace (geometricResolvent h).toLinearMap ξ = ⊥ :=
        not_ne_iff.mp (fun hne ↦ he (Module.End.hasEigenvalue_iff.mpr hne))
      rw [hbot]
      rw [_root_.finrank_bot]
      exact Nat.zero_le _
  · intro v lam hv hlam hlo hhi
    let v' : C^∞⟮model, M; ℝ⟯ := ⟨v, hv.1⟩
    let ξ := (lam + 1)⁻¹
    have hξpos : 0 < ξ := by dsimp only [ξ]; positivity
    have hv' : IsEigenfunction (v' : M → ℝ) (ξ⁻¹ - 1) := by
      change IsEigenfunction v (((lam + 1)⁻¹)⁻¹ - 1)
      simpa only [ξ, inv_inv, add_sub_cancel_right] using hv
    have hveigen := band_smooth_eigenvector h ξ hξpos v' hv'
    have hv0 : h1ToL2 h (smoothToH1 h v') ≠ 0 := by
      intro hz
      have : v' = 0 := band_smooth_L2_injective h (by simpa only [map_zero] using hz)
      exact hv.2.1 (congrArg (fun w : C^∞⟮model, M; ℝ⟯ ↦ (w : M → ℝ)) this)
    have he : Module.End.HasEigenvalue (geometricResolvent h).toLinearMap ξ :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hveigen, hv0⟩
    obtain ⟨j, hj, _⟩ := (hV h hhV).2 ξ hlo hhi he
    have hνpos : 0 < ν h j := by
      have := (abs_lt.mp (hhbranch j).1).1
      have := (hdata j).2.2.1
      have := (hdata j).2.2.2.1
      linarith
    have hueigen := band_smooth_eigenvector h (ν h j) hνpos (u h j) (hhbranch j).2.2
    obtain ⟨c, hc, hvc⟩ := band_smul_of_window g h ((hV h hhV).1 j).2
      (u h j) v' (hhbranch j).2.1 hv.2.1
      (band_transported_eigen_mem_window g h (hhbranch j).1 hueigen)
      (band_transported_eigen_mem_window g h hj hveigen)
    have hmorse : IsMorse (u h j : M → ℝ) :=
      (isMorse_metric_iff g h (u h j)).mp (hhregular j).1
    change v = (fun x ↦ c * u h j x) at hvc
    rw [hvc]
    exact (morse_regular_smul_iff (u h j : M → ℝ) c hc).mpr ⟨hmorse, (hhregular j).2⟩

end CriticalPoint
