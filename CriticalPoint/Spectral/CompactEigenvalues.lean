module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Finite spectral windows for compact symmetric operators

A compact symmetric continuous linear map on a real inner-product space has
only finitely many eigenvalues with absolute value at least a fixed positive
number. Completeness of the space is not required.

Choose one unit eigenvector for each eigenvalue in the window. Symmetry makes
eigenvectors for different eigenvalues orthogonal, so their operator images
are uniformly separated. These images lie in the compact closure of the
image of the closed unit ball. A finite approximation to this totally bounded
set therefore contains every image, proving finiteness of the eigenvalues.

This is the standard compact spectral-window argument. Its intended role is
in the compact-resolvent prerequisites for Uhlenbeck, *Generic properties of
eigenfunctions* (1976), DOI 10.2307/2374041, cited by Gu–Yau on p. 2 of
`critical-points.pdf`. This module does not assert that the geometric
Laplacian has compact resolvent, or any genericity conclusion.
-/

public section

open Function Set Metric Module
open scoped RealInnerProductSpace

namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Compact symmetric real operators have only finitely many eigenvalues outside
any prescribed neighborhood of zero. -/
theorem finite_eigenvalues_away_from_zero (T : E →L[ℝ] E)
    (hT : IsCompactOperator T) (hSym : T.toLinearMap.IsSymmetric)
    {ε : ℝ} (hε : 0 < ε) :
    {μ : ℝ | Module.End.HasEigenvalue T.toLinearMap μ ∧ ε ≤ |μ|}.Finite := by
  classical
  let S := {μ : ℝ | Module.End.HasEigenvalue T.toLinearMap μ ∧ ε ≤ |μ|}
  have hex (μ : S) : ∃ u : E, ‖u‖ = 1 ∧ T u = (μ : ℝ) • u := by
    obtain ⟨v, hv⟩ := μ.property.1.exists_hasEigenvector
    have hTv : T v = (μ : ℝ) • v := hv.apply_eq_smul
    refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv.2, ?_⟩
    rw [map_smul, hTv, smul_smul, smul_smul, mul_comm]
  choose u hnorm heigen using hex
  have horth (μ ν : S) (hne : μ ≠ ν) : ⟪u μ, u ν⟫ = 0 := by
    have h := hSym (u μ) (u ν)
    change ⟪T (u μ), u ν⟫ = ⟪u μ, T (u ν)⟫ at h
    simp only [heigen, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h
    by_contra hinner
    exact hne (Subtype.ext (mul_right_cancel₀ hinner h))
  let v : S → E := fun μ ↦ T (u μ)
  have hvnorm (μ : S) : ‖v μ‖ = |(μ : ℝ)| := by
    simp only [v, heigen, norm_smul, Real.norm_eq_abs, hnorm, mul_one]
  have hsep (μ ν : S) (hne : μ ≠ ν) : ε ≤ dist (v μ) (v ν) := by
    have hinner : ⟪v μ, v ν⟫ = 0 := by
      simp only [v, heigen, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, horth μ ν hne, mul_zero]
    have hsq := norm_sub_sq_real (v μ) (v ν)
    rw [hinner] at hsq
    have hle : ‖v μ‖ ≤ ‖v μ - v ν‖ := by
      nlinarith [norm_nonneg (v μ), norm_nonneg (v μ - v ν), sq_nonneg ‖v ν‖]
    rw [dist_eq_norm]
    have hεnorm : ε ≤ ‖v μ‖ := by simpa only [hvnorm] using μ.property.2
    exact hεnorm.trans hle
  have hvinj : Injective v := by
    intro μ ν heq
    by_contra hne
    exact hε.not_ge (by simpa only [heq, dist_self] using hsep μ ν hne)
  have hcompact := hT.isCompact_closure_image_closedBall (f := T.toLinearMap) 1
  have hbounded : TotallyBounded (range v) := by
    apply hcompact.totallyBounded.subset
    rintro _ ⟨μ, rfl⟩
    apply subset_closure
    exact ⟨u μ, by simp [mem_closedBall, dist_zero_right, hnorm], rfl⟩
  obtain ⟨A, hA, hAfin, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded hbounded ε hε
  have hfin : (range v).Finite := hAfin.subset <| by
    rintro _ ⟨μ, rfl⟩
    obtain ⟨z, hzA, hz⟩ := mem_iUnion₂.mp (hcover (mem_range_self μ))
    obtain ⟨ν, rfl⟩ := hA hzA
    have heq : μ = ν := by
      by_contra hne
      exact (not_lt_of_ge (hsep μ ν hne)) hz
    simpa only [heq] using hzA
  exact Set.finite_coe_iff.mp ((Set.finite_range_iff hvinj).mp hfin)

end CriticalPoint
