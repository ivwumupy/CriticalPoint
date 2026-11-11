module

public import CriticalPoint.Spectral.CompactGeometricResolvent
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Positivity

/-!
# A native Hilbert eigenbasis of the actual metric resolvent

For every smooth metric on a compact Hausdorff smooth Borel surface, the
original metric L2 space has a countable-index complete Hilbert basis of
actual `geometricResolvent` eigenvectors. Its eigenvalues lie in `(0, 1]`.
No connectedness, nonemptiness, supplied spectral decomposition, or scalar
smooth regularity hypothesis is required.

The existing geometric resolvent is the actual compact, positive, injective
contraction `J J*` on the original metric L2 Hilbert space. Positivity and
injectivity make every eigenvalue strictly positive; contraction bounds it
by one. The actual finite spectral windows with lower bound `1/(n+1)` cover
the eigenvalues, giving a countable subtype of actual eigenvalues. Native
compact spectral theory makes each such eigenspace finite-dimensional, so
choose its standard finite orthonormal basis. Symmetry makes the collected
sigma family orthonormal. Its span contains every eigenspace. The native
compact spectral theorem says these eigenspaces have trivial common
orthogonal complement, which turns the family into a complete Hilbert basis.
All subspaces, operators, measures and inner products are the original ones.
Identification of these vectors with smooth metric Laplacian eigenfunctions
is a later scalar elliptic regularity step, independent of this theorem.

Source role: the actual Hilbert spectral decomposition underlying Uhlenbeck's
metric spectral genericity input, *Generic properties of eigenfunctions*
(1976), cited by Gu–Yau, `critical-points.pdf`, Theorem 1.2.
-/

public section

open Bundle Module Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private lemma geometric_eigenvalue_bounds (g : SmoothMetric M) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (geometricResolvent g).toLinearMap μ) :
    0 < μ ∧ μ ≤ 1 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hTv : geometricResolvent g v = μ • v := hv.apply_eq_smul
  have hμ0 : μ ≠ 0 := by
    intro h
    have hv0 : geometricResolvent g v = geometricResolvent g 0 := by
      simpa only [h, zero_smul, map_zero] using hTv
    exact hv.2 (geometricResolvent_injective g hv0)
  have hnonneg : 0 ≤ μ := eigenvalue_nonneg_of_nonneg hμ (by
    intro f
    change 0 ≤ inner ℝ f (geometricResolvent g f)
    rw [real_inner_comm, geometricResolvent_inner_self]
    positivity)
  have hpos : 0 < μ := lt_of_le_of_ne hnonneg (Ne.symm hμ0)
  have hn : μ * ‖v‖ ≤ 1 * ‖v‖ := by
    calc
      _ = ‖geometricResolvent g v‖ := by
        rw [hTv, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      _ ≤ ‖geometricResolvent g‖ * ‖v‖ := (geometricResolvent g).le_opNorm v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (geometricResolvent_norm_le g) (norm_nonneg v)
  exact ⟨hpos, (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hv.2)).mp hn⟩

private lemma geometric_eigenvalues_countable (g : SmoothMetric M) :
    {μ : ℝ | Module.End.HasEigenvalue (geometricResolvent g).toLinearMap μ}.Countable := by
  apply Set.Countable.mono (s₂ := ⋃ n : ℕ,
    {μ : ℝ | Module.End.HasEigenvalue (geometricResolvent g).toLinearMap μ ∧
      1 / (n + 1 : ℝ) ≤ |μ|})
  · intro μ hμ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (geometric_eigenvalue_bounds g hμ).1
    apply Set.mem_iUnion.mpr
    refine ⟨n, hμ, ?_⟩
    rw [abs_of_pos (geometric_eigenvalue_bounds g hμ).1]
    exact hn.le
  · apply Set.countable_iUnion
    intro n
    exact (finite_geometricResolvent_eigenvalues_away_from_zero g
      (show 0 < 1 / (n + 1 : ℝ) by positivity)).countable

set_option maxHeartbeats 1000000 in
/-- The original metric L2 space has a complete Hilbert basis of genuine resolvent
eigenvectors with a countable index and strictly positive eigenvalues at most one. -/
theorem exists_geometricResolvent_hilbertBasis (g : SmoothMetric M) :
    ∃ (ι : Type) (_ : Countable ι)
      (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume g))) (μ : ι → ℝ),
      ∀ i, 0 < μ i ∧ μ i ≤ 1 ∧ geometricResolvent g (b i) = μ i • b i := by
  classical
  let E := Lp ℝ 2 (riemannianVolume g)
  let T : E →L[ℝ] E := geometricResolvent g
  let S := {μ : ℝ // Module.End.HasEigenvalue T.toLinearMap μ}
  let V : S → Submodule ℝ E := fun μ ↦ Module.End.eigenspace T.toLinearMap (μ : ℝ)
  have hfin (μ : S) : FiniteDimensional ℝ (V μ) :=
    ContinuousLinearMap.finite_dimensional_eigenspace (isCompactOperator_geometricResolvent g)
      (μ : ℝ) (ne_of_gt (geometric_eigenvalue_bounds g μ.property).1)
  have (μ : S) : FiniteDimensional ℝ (V μ) := hfin μ
  have : Countable S := geometric_eigenvalues_countable g
  let d : S → ℕ := fun μ ↦ Module.finrank ℝ (V μ)
  let e (μ : S) : OrthonormalBasis (Fin (d μ)) ℝ (V μ) := stdOrthonormalBasis ℝ (V μ)
  let ι : Type := Σ μ : S, Fin (d μ)
  let v : ι → E := fun i ↦ (e i.1 i.2 : E)
  have horth : OrthogonalFamily ℝ (fun μ : S ↦ V μ)
      (fun μ ↦ (V μ).subtypeₗᵢ) :=
    (geometricResolvent_isSymmetric g).orthogonalFamily_eigenspaces.comp Subtype.val_injective
  have hv : Orthonormal ℝ v :=
    horth.orthonormal_sigma_orthonormal (fun μ ↦ (e μ).orthonormal)
  have hspan : (⨆ μ : ℝ, Module.End.eigenspace T.toLinearMap μ) ≤
      Submodule.span ℝ (range v) := by
    apply iSup_le
    intro μ
    by_cases hμ : Module.End.HasEigenvalue T.toLinearMap μ
    · let σ : S := ⟨μ, hμ⟩
      have hE : V σ = Submodule.span ℝ (range (fun i : Fin (d σ) ↦ (e σ i : E))) := by
        have hB := congrArg (Submodule.map (V σ).subtype) (e σ).toBasis.span_eq
        simpa only [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
          ← Set.range_comp, Function.comp_def, OrthonormalBasis.coe_toBasis,
          Submodule.subtype_apply] using hB.symm
      change V σ ≤ _
      rw [hE]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨σ, i⟩, rfl⟩
    · have hzero : Module.End.eigenspace T.toLinearMap μ = ⊥ := by
        simpa only [Module.End.hasEigenvalue_iff, not_not] using hμ
      rw [hzero]
      exact bot_le
  have hcomplete : (Submodule.span ℝ (range v))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    have h := Submodule.orthogonal_le hspan
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (isCompactOperator_geometricResolvent g) (geometricResolvent_isSymmetric g)] at h
    exact h
  let b : HilbertBasis ι ℝ E := HilbertBasis.mkOfOrthogonalEqBot hv hcomplete
  refine ⟨ι, inferInstance, b, fun i ↦ (i.1 : ℝ), fun i ↦ ?_⟩
  refine ⟨(geometric_eigenvalue_bounds g i.1.property).1,
    (geometric_eigenvalue_bounds g i.1.property).2, ?_⟩
  have hb : b i = v i := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv hcomplete) i
  rw [hb]
  exact (Module.End.mem_eigenspace_iff.mp (e i.1 i.2).property)

end CriticalPoint
