module

public import CriticalPoint.Analysis.SmoothProjectionDisk
import CriticalPoint.Analysis.WeakHarmonic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Tactic

/-! Harmonic tests on the punctured neighborhood of an isolated irregular center. -/

public section
open MeasureTheory Metric Set Filter InnerProductSpace Laplacian
open scoped ContDiff Topology SchwartzMap

namespace CriticalPoint

/-- A smooth harmonic representative of the shifted logarithm annihilates the
divergence tests in every sufficiently small neighborhood of its center. -/
theorem IsRegularProjectionCenter.exists_divergence_test_neighborhood
    {Ω : TopologicalSpace.Opens ℂ} {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    {x : ℂ} (hx : IsRegularProjectionCenter (Ω : Set ℂ) w a b x)
    (hw : IntegrableOn w (Ω : Set ℂ)) (hG : IntegrableOn G (Ω : Set ℂ))
    (hgrad : ∀ (v : ℂ) (φ : TestFunction Ω ℝ ⊤),
      (∫ y in (Ω : Set ℂ), w y * fderiv ℝ φ y v) =
        -(∫ y in (Ω : Set ℂ), inner ℝ (G y) v * φ y))
    {S : Set ℂ} (hS : S ∈ 𝓝 x) :
    ∃ U : TopologicalSpace.Opens ℂ, x ∈ U ∧ (U : Set ℂ) ⊆ S ∧
      ∀ φ : TestFunction U ℝ ⊤, (∫ y in (U : Set ℂ), fderiv ℝ φ y (G y)) = 0 := by
  obtain ⟨r, hr, hsub, W, α, β, hhar, hW, _, _, hrep, _, _⟩ := hx
  obtain ⟨s, hs, hsS⟩ := Metric.mem_nhds_iff.mp hS
  let t := min s (r / 3)
  have ht : 0 < t := lt_min hs (by positivity)
  have htr : t < r := lt_of_le_of_lt (min_le_right ..) (by linarith)
  let U : TopologicalSpace.Opens ℂ := ⟨ball x t, isOpen_ball⟩
  have hUr : (U : Set ℂ) ⊆ ball x r := ball_subset_ball htr.le
  have hUΩ : (U : Set ℂ) ⊆ Ω := hUr.trans (ball_subset_closedBall.trans hsub)
  refine ⟨U, mem_ball_self ht, (ball_subset_ball (min_le_left ..)).trans hsS, ?_⟩
  let η : ContDiffBump x := ⟨t, (r + t) / 2, ht, by linarith⟩
  let F (z : ℂ) := η z * W z
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport (η : ℂ → ℝ)
    · have hz' : z ∈ ball x r := by
        rw [η.tsupport_eq] at hz
        exact closedBall_subset_ball (show η.rOut < r by change (r+t)/2 < r; linarith) hz
      exact η.contDiff.contDiffAt.mul (hW.contDiffAt (isOpen_ball.mem_nhds hz'))
    · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ ↦ (0 : ℝ)) z).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp [F, hy]
  have hFW : EqOn F W (U : Set ℂ) := fun z hz ↦ by
    change η z * W z = W z
    rw [η.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
  let Fs : 𝓢(ℂ, ℝ) := η.hasCompactSupport.mul_right.toSchwartzMap hF
  intro φ
  let φΩ : TestFunction Ω ℝ ⊤ := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hUΩ⟩
  let Φ : 𝓢(ℂ, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hlap : (∫ z, F z * Δ (φ : ℂ → ℝ) z) = ∫ z, Δ F z * φ z := by
    have h := SchwartzMap.integral_mul_laplacian_right_eq_left (μ := volume) Fs Φ
    simp only [SchwartzMap.laplacian_apply] at h
    exact h
  have hz : (∫ z, Δ F z * φ z) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [] with z
    by_cases h : z ∈ U
    · rw [((laplacian_congr_nhds (hFW.eventuallyEq_of_mem (U.isOpen.mem_nhds h))).self_of_nhds),
        (hhar z (hUr h)).2.self_of_nhds]
      simp
    · simp [φ.zero_on_compl h]
  have hl : (∫ z in (Ω : Set ℂ), w z * Δ (φ : ℂ → ℝ) z) = ∫ z, F z * Δ (φ : ℂ → ℝ) z := by
    have hsupp (q : ℂ → ℝ) (V : Set ℂ) (hV : (U : Set ℂ) ⊆ V) :
        (∫ z in V, q z * Δ (φ : ℂ → ℝ) z) = ∫ z, q z * Δ (φ : ℂ → ℝ) z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [laplacianTest_zero_outside φ (fun h ↦ hz (hV h)), mul_zero]
    rw [hsupp w _ hUΩ, ← hsupp w _ Subset.rfl, ← hsupp F _ Subset.rfl]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hUr hrep] with z h he
    rw [hFW h, he]
  have hgradφ := integral_laplacian_eq_neg_gradient_test hw hG hgrad φΩ
  change (∫ z in (Ω : Set ℂ), w z * Δ (φ : ℂ → ℝ) z) =
    -(∫ z in (Ω : Set ℂ), fderiv ℝ φ z (G z)) at hgradφ
  have hsupp (V : Set ℂ) (hV : (U : Set ℂ) ⊆ V) :
      (∫ z in V, fderiv ℝ φ z (G z)) = ∫ z, fderiv ℝ φ z (G z) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (hV (φ.tsupport_subset h)))]
  rw [hl, hlap, hz, hsupp _ hUΩ, ← hsupp _ Subset.rfl] at hgradφ
  linarith

/-- Inside a chart with finitely many irregular centers, a sufficiently small
disk about any given point contains only regular centers away from that point. -/
theorem exists_isolated_projection_disk {Ω : TopologicalSpace.Opens ℂ} {p : ℂ} (hp : p ∈ Ω)
    {w a b : ℂ → ℝ}
    (hfin : {x ∈ (Ω : Set ℂ) | ¬ IsRegularProjectionCenter Ω w a b x}.Finite) :
    ∃ R : ℝ, 0 < R ∧ closedBall p (3 * R) ⊆ (Ω : Set ℂ) ∧
      ∀ x ∈ ball p (3 * R), x ≠ p → IsRegularProjectionCenter Ω w a b x := by
  let bad := {x ∈ (Ω : Set ℂ) | ¬ IsRegularProjectionCenter Ω w a b x} \ {p}
  have hbad : IsClosed bad := (hfin.subset sdiff_subset).isClosed
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    ((Ω.isOpen.inter hbad.isOpen_compl).mem_nhds (x := p) ⟨hp, fun h ↦ h.2 rfl⟩)
  refine ⟨r / 4, by positivity, (closedBall_subset_ball (by linarith : 3*(r/4) < r)).trans
    (hsub.trans inter_subset_left), ?_⟩
  intro x hx hxp
  have h := hsub (ball_subset_ball (by linarith) hx)
  by_contra hn
  exact h.2 ⟨⟨h.1, hn⟩, hxp⟩

end CriticalPoint
