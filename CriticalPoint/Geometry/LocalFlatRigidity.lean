module

public import CriticalPoint.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Rigidity of transitions between two Euclidean metric charts. -/

public section
open Filter Metric Set
open scoped Topology
namespace CriticalPoint

private theorem exists_nonexpansive_ball {f : Plane → Plane} {x : Plane}
    (h : ∀ᶠ z in 𝓝 x, ∃ L : Plane ≃ₗᵢ[ℝ] Plane,
      HasFDerivAt f L.toContinuousLinearEquiv.toContinuousLinearMap z) :
    ∃ r > 0, LipschitzOnWith 1 f (ball x r) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r, hr, Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    (fun z hz ↦ (hsub hz).choose_spec.differentiableAt) ?_ (convex_ball _ _)⟩
  intro z hz
  obtain ⟨L, hL⟩ := hsub hz
  rw [hL.fderiv]
  change ‖L.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp

/-- A coordinate transition with isometric differentials in both directions
is an affine Euclidean motion on a neighborhood of the center. -/
theorem exists_local_affine_of_isometric_derivatives (e : OpenPartialHomeomorph Plane Plane)
    {x : Plane} (hx : x ∈ e.source)
    (hf : ∀ᶠ z in 𝓝 x, ∃ L : Plane ≃ₗᵢ[ℝ] Plane,
      HasFDerivAt (e : Plane → Plane) L.toContinuousLinearEquiv.toContinuousLinearMap z)
    (hg : ∀ᶠ z in 𝓝 (e x), ∃ L : Plane ≃ₗᵢ[ℝ] Plane,
      HasFDerivAt (e.symm : Plane → Plane) L.toContinuousLinearEquiv.toContinuousLinearMap z) :
    ∃ L : Plane ≃ₗᵢ[ℝ] Plane, ∀ᶠ z in 𝓝 x, e z = L (z - x) + e x := by
  obtain ⟨r, hr, h1⟩ := exists_nonexpansive_ball hf
  obtain ⟨s, hs, h2⟩ := exists_nonexpansive_ball hg
  let U := e.source ∩ (ball x r ∩ e ⁻¹' ball (e x) s)
  have hU : U ∈ 𝓝 x := inter_mem (e.open_source.mem_nhds hx)
    (inter_mem (ball_mem_nhds x hr) ((e.continuousAt hx) (ball_mem_nhds _ hs)))
  have hd {y z : Plane} (hy : y ∈ U) (hz : z ∈ U) : ‖e y - e z‖ = ‖y - z‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    apply le_antisymm
    · simpa using h1.dist_le_mul y hy.2.1 z hz.2.1
    · simpa [e.left_inv hy.1, e.left_inv hz.1] using h2.dist_le_mul (e y) hy.2.2 (e z) hz.2.2
  obtain ⟨L, hL⟩ := hf.self_of_nhds
  refine ⟨L, ?_⟩
  filter_upwards [hU] with z hz
  have he : (fun y ↦ ‖e y - e z‖ ^ 2) =ᶠ[𝓝 x] (fun y ↦ ‖y - z‖ ^ 2) := by
    filter_upwards [hU] with y hy
    rw [hd hy hz]
  have hD := (((hL.sub_const (e z)).norm_sq).congr_of_eventuallyEq he.symm).unique
    (((hasFDerivAt_id x).sub_const z).norm_sq)
  have hi (v : Plane) : inner ℝ (e x - e z) (L v) = inner ℝ (x - z) v := by
    have h := congrArg (fun D : Plane →L[ℝ] ℝ ↦ D v) hD
    simp [two_smul] at h
    rw [inner_sub_left, inner_sub_left]
    linarith
  have hval : e x - e z = L (x - z) := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨v, rfl⟩ := L.surjective w
    rw [L.inner_map_map]
    exact hi v
  have hneg := congrArg Neg.neg hval
  rw [← map_neg, neg_sub, neg_sub] at hneg
  exact sub_eq_iff_eq_add.mp hneg

end CriticalPoint
