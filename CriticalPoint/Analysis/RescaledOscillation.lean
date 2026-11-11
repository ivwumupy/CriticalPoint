module

public import CriticalPoint.RevisedStatements
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

/-! Stability and counting of disjoint strict interior peaks (Proposition 6.10). -/

public section
open Filter Set Metric
open scoped Topology Manifold ContDiff
namespace CriticalPoint

/-- Uniform approximation on the closure preserves the strict gap between
an interior value of the absolute value and all boundary values. A maximizing
point for the approximant is then an interior critical point. -/
theorem eventually_exists_critical_of_boundary_gap
    {Ω : Set Plane} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    {z : Plane} (hz : z ∈ Ω) {U : Plane → ℝ} {V : ℕ → Plane → ℝ}
    (hU : ContinuousOn U (closure Ω))
    (hgap : ∀ y ∈ frontier Ω, |U y| < |U z|)
    (hV : ∀ᶠ j in atTop, ContinuousOn (V j) (closure Ω))
    (hlim : TendstoUniformlyOn V U atTop (closure Ω)) :
    ∀ᶠ j in atTop, ∃ x ∈ Ω, fderiv ℝ (V j) x = 0 := by
  have hfront : (frontier Ω).Nonempty := by
    refine nonempty_frontier_iff.mpr ⟨⟨z, hz⟩, ?_⟩
    rintro rfl
    exact noncompact_univ Plane (by simpa using hc)
  obtain ⟨b, hb, hmax⟩ := (hc.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    |>.exists_isMaxOn hfront (hU.abs.mono frontier_subset_closure)
  let ε := (|U z| - |U b|) / 3
  have he : 0 < ε := by dsimp [ε]; linarith [hgap b hb]
  filter_upwards [hV, Metric.tendstoUniformlyOn_iff.mp hlim ε he] with j hj hclose
  obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn ⟨z, subset_closure hz⟩ hj.abs
  have hi : x ∈ Ω := by
    by_contra hn
    have hfx : x ∈ frontier Ω := ⟨hx, fun hi ↦ hn (interior_subset hi)⟩
    have H (a : Plane) (ha : a ∈ closure Ω) : abs (|U a| - |V j a|) < ε :=
      (abs_abs_sub_abs_le_abs_sub (U a) (V j a)).trans_lt (hclose a ha)
    have hxz := isMaxOn_iff.mp hm z (subset_closure hz)
    have hxb := isMaxOn_iff.mp hmax x hfx
    change |V j z| ≤ |V j x| at hxz
    change |U x| ≤ |U b| at hxb
    linarith [(abs_lt.mp (H x hx)).1, (abs_lt.mp (H z (subset_closure hz))).2,
      show 3 * ε = |U z| - |U b| by dsimp [ε]; ring]
  refine ⟨x, hi, ?_⟩
  have hm' := hm.isLocalMax (mem_of_superset (ho.mem_nhds hi) subset_closure)
  by_cases hsign : 0 ≤ V j x
  · apply IsLocalMax.fderiv_eq_zero
    exact hm'.mono fun y hy ↦ (le_abs_self _).trans (hy.trans_eq (abs_of_nonneg hsign))
  · apply IsLocalMin.fderiv_eq_zero
    filter_upwards [hm'] with y hy
    change |V j y| ≤ |V j x| at hy
    rw [abs_of_neg (lt_of_not_ge hsign)] at hy
    linarith [neg_le_abs (V j y)]

/-- Count the peaks after pulling the normalized functions back by the
wavelength charts. Only the eventual chart domains need contain the regions. -/
theorem disjoint_peaks_le_critical_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {u : ℕ → M → ℝ} (hu : ∀ j, ContMDiff model 𝓘(ℝ, ℝ) ∞ (u j))
    {k N : ℕ} (hN : ∀ j, (criticalSet (u j)).encard ≤ N)
    (Φ : ℕ → PartialDiffeomorph model model Plane M ∞)
    (Ω : Fin k → Set Plane) (ho : ∀ i, IsOpen (Ω i))
    (hc : ∀ i, IsCompact (closure (Ω i))) (hdisj : Pairwise fun i l ↦ Disjoint (Ω i) (Ω l))
    (hdom : ∀ i, ∀ᶠ j in atTop, closure (Ω i) ⊆ (Φ j).source)
    {U : Plane → ℝ} (hU : Continuous U)
    (hlim : ∀ i, TendstoUniformlyOn (fun j ↦ u j ∘ Φ j) U atTop (closure (Ω i)))
    (hpeak : ∀ i, ∃ z ∈ Ω i, ∀ y ∈ frontier (Ω i), |U y| < |U z|) : k ≤ N := by
  classical
  have hev (i : Fin k) : ∀ᶠ j in atTop, ∃ x ∈ Ω i, x ∈ (Φ j).source ∧
      fderiv ℝ (u j ∘ Φ j) x = 0 := by
    obtain ⟨z, hz, hgap⟩ := hpeak i
    have hcont := (hdom i).mono fun j h ↦
      (hu j).continuous.comp_continuousOn ((Φ j).contMDiffOn.continuousOn.mono h)
    filter_upwards [hdom i, eventually_exists_critical_of_boundary_gap (ho i) (hc i)
      hz hU.continuousOn hgap hcont (hlim i)] with j hd hj
    obtain ⟨x, hx, hdv⟩ := hj
    exact ⟨x, hx, hd (subset_closure hx), hdv⟩
  obtain ⟨j, hj⟩ := (Filter.eventually_all.mpr hev).exists
  choose x hx hsource hcrit using hj
  have hinj : Function.Injective (fun i ↦ Φ j (x i)) := by
    intro i l h
    have he := (Φ j).toPartialEquiv.injOn (hsource i) (hsource l) h
    by_contra hil
    exact Set.disjoint_left.mp (hdisj hil) (hx i) (he ▸ hx l)
  have hr : range (fun i ↦ Φ j (x i)) ⊆ criticalSet (u j) := by
    rintro _ ⟨i, rfl⟩
    have hloc : IsLocalDiffeomorphAt model model ∞ (Φ j) (x i) :=
      PartialDiffeomorph.isLocalDiffeomorphAt model model ∞ (Φ j) (hsource i)
    let e := hloc.mfderivToContinuousLinearEquiv (by simp)
    have he := mfderiv_comp (x i) ((hu j).mdifferentiable (by simp) _)
      ((Φ j).mdifferentiableAt (by simp) (hsource i))
    rw [mfderiv_eq_fderiv, hcrit, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero] at he
    ext v
    obtain ⟨w, rfl⟩ := e.surjective v
    exact (DFunLike.congr_fun he w).symm
  have h := (encard_le_encard hr).trans (hN j)
  simpa [hinj.encard_range] using h

end CriticalPoint
