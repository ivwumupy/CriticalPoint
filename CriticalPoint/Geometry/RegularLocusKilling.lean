module

public import CriticalPoint.Geometry.RegularMetricCover
public import CriticalPoint.Geometry.NormalizedCoverKernel
public import CriticalPoint.Geometry.NormalizedKillingDescent
public import CriticalPoint.Geometry.TranslationCoverField
import Mathlib.Tactic

/-! Descent of the unit kernel field on the regular locus in Theorem 1.1. -/

public section
open Bundle Filter Function Metric Set
open scoped Manifold ContDiff Topology

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- The uniform flat charts on the regular locus and the normalized local fields of
Proposition 5.4 produce a single Killing field there, with its prescribed length. -/
theorem exists_killing_on_regular_locus [T2Space M] (hM : SurfaceOrientable M)
    (g : SmoothMetric M) (v : M → ℝ)
    (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (U : TopologicalSpace.Opens M) [ConnectedSpace U]
    {r : ℝ} (hr : 0 < r)
    (hchart : ∀ x ∈ U, ∃ c : OpenPartialHomeomorph M Plane, IsFlatMetricChart g v c ∧
      c.source ⊆ U ∧ x ∈ c.source ∧ ball (c x) r ⊆ c.target)
    (htrace : ∀ x ∈ U, LinearMap.trace ℝ _ (Q x).toLinearMap = 1)
    (hv : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ v U) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ x ∈ U, ∃ (V : Set M) (Y : ∀ y : M, TangentSpace model y),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsKillingOn Y V ∧
        ∀ y ∈ V, Q y (Y y) = 0 ∧ ‖Y y‖ = Real.exp (-v y) ∧ mvfderiv model v y (Y y) = 0) →
    ∃ X : ∀ x : M, TangentSpace model x, IsKillingOn X U ∧
      ∀ x ∈ U, Q x (X x) = 0 ∧ ‖X x‖ = Real.exp (-v x) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hlocal
  obtain ⟨q, hs, _, hp, hper, hg⟩ := exists_regular_metric_cover hM g v U hr hchart
  let p : Plane → M := Subtype.val ∘ q
  have hpU (z : Plane) : p z ∈ U := (q z).property
  obtain ⟨e, he, hdir⟩ := exists_parallel_kernel_of_normalized_killing g v Q p hp hg
    (fun z ↦ htrace (p z) (hpU z)) (fun z ↦ by
      obtain ⟨V, Y, ho, hy, hsub, hY, hd⟩ := hlocal (p z) (hpU z)
      exact ⟨V, Y, ho, hy, hv.mono hsub, hY, hd⟩)
  let a := ‖e‖⁻¹ • e
  have ha : ‖a‖ = 1 := by simp [a, norm_smul, he]
  obtain ⟨X, hX, hpush⟩ := exists_smooth_field_on_translation_image p hp
    (fun z w hz ↦ (hper z w).mp hz) a
  have hrange : range p = U := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩; exact hpU z
    · intro hx
      obtain ⟨z, hz⟩ := hs ⟨x, hx⟩
      exact ⟨z, congrArg Subtype.val hz⟩
  have hnorm : ∀ x ∈ U, Q x (X x) = 0 ∧ ‖X x‖ = Real.exp (-v x) := by
    intro x hx
    have hx' : x ∈ range p := by rw [hrange]; exact hx
    obtain ⟨z, rfl⟩ := hx'
    rw [hpush]
    constructor
    · simp only [a, map_smul, (hdir z).1, smul_zero]
    · have h := hg z a a
      let w := mfderiv model model p z ((NormedSpace.fromTangentSpace z).symm a)
      change inner ℝ w w = Real.exp (-2 * v (p z)) * inner ℝ a a at h
      change ‖w‖ = _
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, one_pow, mul_one] at h
      apply (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
      rw [h, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
  refine ⟨X, isKillingOn_of_normalized_kernel U.isOpen Q v htrace ?_ X
    (hrange ▸ hX.continuousOn) hnorm, hnorm⟩
  intro x hx
  obtain ⟨V, Y, ho, hy, hsub, hY, hd⟩ := hlocal x hx
  exact ⟨V, Y, ho, hy, hsub, hY, fun y hy ↦ ⟨(hd y hy).1, (hd y hy).2.1⟩⟩

end CriticalPoint
