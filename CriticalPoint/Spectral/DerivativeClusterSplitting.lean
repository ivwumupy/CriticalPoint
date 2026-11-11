module

public import CriticalPoint.Spectral.SpectralWindowStability
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# A nonscalar derivative forces actual spectral cluster splitting

For a literal family of compact symmetric operators on the original complete
real Hilbert space, suppose the true operator-norm derivative exists at zero.
The native complete Hilbert eigenbases satisfy exact eigen-equations for the
same operators. An actual positive base eigenvalue is isolated by the stated
`2*r` gap. If the derivative pairing matrix on a native finite orthonormal
family in that actual eigenspace is nonscalar, there are two distinct actual
eigenvalues in the `r` window at arbitrarily close nonzero parameters.

This is the necessary direct perturbation input for the actual conformal
geometric-resolvent family. It assumes no eigenbranches, eigenvalue derivatives,
projection law or derivative, splitting, smooth eigenfunctions, or replacement
operators. The final actual metric assembly supplies the derivative and its
nonscalar compression from the proved actual conformal derivative and smooth
native-L2 multiplier compression, and derives the original gap from compactness.

Proof sketch: if a window contains at most one actual eigenvalue, the literal
closed sum of its eigenspaces lies in that eigenvalue's actual eigenspace. Thus
the operator acts as a scalar on the entire intrinsic window; this is derived,
not supplied. True operator-norm differentiability implies continuity, so the
proved actual finite-window theorem gives norm convergence of native window
projections `P_t` to `P_0`. The native punctured real slope
`t⁻¹ • (T_t - T_0)` tends in operator norm to the derivative `D`. For original
eigenvectors `u_i,u_j`, symmetry gives
`inner ((T_t-T_0) P_t u_i) u_j = (ν-μ) * inner (P_t u_i) u_j`.
Cross-multiplication with a fixed unit original eigenvector eliminates `ν`
without choosing eigenvalue functions or subsequences. Passing to the true
punctured slope/projection limit forces the `D` pairing matrix to be scalar,
contradicting the hypothesis. Negating arbitrarily close splitting supplies
exactly the needed eventually-unsplit punctured neighborhood.

Source role: the elementary isolated-cluster splitting argument in Uhlenbeck,
*Generic properties of eigenfunctions* (1976), cited by Gu–Yau,
`critical-points.pdf`, p. 2, Theorem 1.2. This module proves actual nearby
splitting, not differentiable eigenbranches or generic Morse/regular-zero or
transversality conclusions.
-/

public section

open Module Set Filter
open scoped Topology
noncomputable section
namespace CriticalPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma scalar_window (S : E →L[ℝ] E) (μ r : ℝ)
    (hno : ¬ ∃ ν₁ ν₂ : ℝ, ν₁ ≠ ν₂ ∧
      Module.End.HasEigenvalue S.toLinearMap ν₁ ∧ Module.End.HasEigenvalue S.toLinearMap ν₂ ∧
      |ν₁ - μ| < r ∧ |ν₂ - μ| < r) :
    ∃ ν : ℝ, ∀ x ∈ spectralWindow S μ r, S x = ν • x := by
  classical
  have heq (ν₁ ν₂ : ℝ) (h₁ : Module.End.HasEigenvalue S.toLinearMap ν₁)
      (h₂ : Module.End.HasEigenvalue S.toLinearMap ν₂) (h₁w : |ν₁ - μ| < r)
      (h₂w : |ν₂ - μ| < r) : ν₁ = ν₂ := by
    by_contra hn
    exact hno ⟨ν₁, ν₂, hn, h₁, h₂, h₁w, h₂w⟩
  have helper (ν : ℝ)
      (h : ∀ v : {v : ℝ // |v - μ| < r},
        Module.End.eigenspace S.toLinearMap (v : ℝ) ≤
          Module.End.eigenspace S.toLinearMap ν) :
      ∀ x ∈ spectralWindow S μ r, S x = ν • x := by
    have hle : (⨆ v : {v : ℝ // |v - μ| < r},
        Module.End.eigenspace S.toLinearMap (v : ℝ)) ≤ (S - ν • 1).ker := by
      apply iSup_le
      intro v x hx
      have heigen := Module.End.mem_eigenspace_iff.mp (h v hx)
      change S x - ν • x = 0
      exact sub_eq_zero.mpr heigen
    intro x hx
    have hk := Submodule.topologicalClosure_minimal _ hle (S - ν • 1).isClosed_ker hx
    change S x - ν • x = 0 at hk
    exact sub_eq_zero.mp hk
  by_cases hex : ∃ ν : ℝ, Module.End.HasEigenvalue S.toLinearMap ν ∧ |ν - μ| < r
  · obtain ⟨ν, hν, hνw⟩ := hex
    refine ⟨ν, helper ν fun v ↦ ?_⟩
    by_cases hv : Module.End.HasEigenvalue S.toLinearMap (v : ℝ)
    · rw [heq v ν hv hν v.property hνw]
    · have hz : Module.End.eigenspace S.toLinearMap (v : ℝ) = ⊥ := by
        simpa only [Module.End.hasEigenvalue_iff, not_not] using hv
      rw [hz]
      exact bot_le
  · refine ⟨0, helper 0 fun v ↦ ?_⟩
    have hv : ¬ Module.End.HasEigenvalue S.toLinearMap (v : ℝ) :=
      fun hv ↦ hex ⟨v, hv, v.property⟩
    have hz : Module.End.eigenspace S.toLinearMap (v : ℝ) = ⊥ := by
      simpa only [Module.End.hasEigenvalue_iff, not_not] using hv
    rw [hz]
    exact bot_le

private lemma cross_identity (S T : E →L[ℝ] E) (hT : T.IsSymmetric) (μ r : ℝ)
    (hno : ¬ ∃ ν₁ ν₂ : ℝ, ν₁ ≠ ν₂ ∧
      Module.End.HasEigenvalue S.toLinearMap ν₁ ∧ Module.End.HasEigenvalue S.toLinearMap ν₂ ∧
      |ν₁ - μ| < r ∧ |ν₂ - μ| < r)
    (u v w : E) (hu : T u = μ • u) (hw : T w = μ • w) :
    inner ℝ ((S - T) (spectralWindowProjection S μ r v)) w *
        inner ℝ (spectralWindowProjection S μ r u) u =
      inner ℝ ((S - T) (spectralWindowProjection S μ r u)) u *
        inner ℝ (spectralWindowProjection S μ r v) w := by
  obtain ⟨ν, hν⟩ := scalar_window S μ r hno
  have hpair (x y : E) (hy : T y = μ • y) :
      inner ℝ ((S - T) (spectralWindowProjection S μ r x)) y =
        (ν - μ) * inner ℝ (spectralWindowProjection S μ r x) y := by
    have hSx : S (spectralWindowProjection S μ r x) =
        ν • spectralWindowProjection S μ r x :=
      hν _ ((spectralWindow S μ r).toSubmodule.starProjection_apply_mem x)
    rw [sub_apply, inner_sub_left, hSx, real_inner_smul_left]
    have hs := hT (spectralWindowProjection S μ r x) y
    change inner ℝ (T (spectralWindowProjection S μ r x)) y =
      inner ℝ (spectralWindowProjection S μ r x) (T y) at hs
    rw [hs, hy, real_inner_smul_right]
    ring
  rw [hpair v w hw, hpair u u hu]
  ring

omit [CompleteSpace E] in
private lemma tendsto_apply {α : Type*} {l : Filter α} {A : α → E →L[ℝ] E}
    {A₀ : E →L[ℝ] E} {x : α → E} {x₀ : E}
    (hA : Tendsto A l (𝓝 A₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun t ↦ A t (x t)) l (𝓝 (A₀ x₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto (A₀, x₀)).comp
    (hA.prodMk_nhds hx)

private lemma projection_eigen_self (T : E →L[ℝ] E) {μ r : ℝ} (hr : 0 < r)
    {u : E} (hu : T u = μ • u) : spectralWindowProjection T μ r u = u := by
  apply Submodule.starProjection_eq_self_iff.mpr
  change u ∈ (⨆ ν : {ν : ℝ // |ν - μ| < r},
    Module.End.eigenspace T.toLinearMap (ν : ℝ)).topologicalClosure
  apply Submodule.le_topologicalClosure
  exact Submodule.mem_iSup_of_mem ⟨μ, by simpa using hr⟩ (Module.End.mem_eigenspace_iff.mpr hu)

set_option maxHeartbeats 1000000 in
private lemma scalar_derivative_compression (T : ℝ → E →L[ℝ] E) (D : E →L[ℝ] E)
    (hT : (T 0).IsSymmetric) (hderiv : HasDerivAt T D 0) {μ r : ℝ} (hr : 0 < r)
    (hP : Tendsto (fun t ↦ spectralWindowProjection (T t) μ r) (𝓝[≠] 0)
      (𝓝 (spectralWindowProjection (T 0) μ r)))
    (hunsplit : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬ ∃ ν₁ ν₂ : ℝ, ν₁ ≠ ν₂ ∧
      Module.End.HasEigenvalue (T t).toLinearMap ν₁ ∧
      Module.End.HasEigenvalue (T t).toLinearMap ν₂ ∧ |ν₁ - μ| < r ∧ |ν₂ - μ| < r)
    {n : ℕ} (hn : 2 ≤ n) (u : Fin n → E) (hu : Orthonormal ℝ u)
    (heigen : ∀ i, T 0 (u i) = μ • u i) :
    ∃ c : ℝ, Matrix.of (fun i j : Fin n ↦ inner ℝ (D (u i)) (u j)) = Matrix.scalar (Fin n) c := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hSlope : Tendsto (fun t : ℝ ↦ t⁻¹ • (T t - T 0)) (𝓝[≠] 0) (𝓝 D) := by
    have hslope : slope T 0 = fun t : ℝ ↦ t⁻¹ • (T t - T 0) := by
      funext t
      rw [slope_def_module, sub_zero]
    rw [← hslope]
    exact hderiv.tendsto_slope
  have hp (i : Fin n) : Tendsto (fun t ↦ spectralWindowProjection (T t) μ r (u i))
      (𝓝[≠] 0) (𝓝 (u i)) := by
    have h := tendsto_apply hP (tendsto_const_nhds (x := u i))
    rw [projection_eigen_self (T 0) hr (heigen i)] at h
    exact h
  have hpair (i j : Fin n) :
      Tendsto (fun t ↦ inner ℝ ((t⁻¹ • (T t - T 0))
        (spectralWindowProjection (T t) μ r (u i))) (u j))
        (𝓝[≠] 0) (𝓝 (inner ℝ (D (u i)) (u j))) :=
    (tendsto_apply hSlope (hp i)).inner tendsto_const_nhds
  have hprojpair (i j : Fin n) :
      Tendsto (fun t ↦ inner ℝ (spectralWindowProjection (T t) μ r (u i)) (u j))
        (𝓝[≠] 0) (𝓝 (inner ℝ (u i) (u j))) := (hp i).inner tendsto_const_nhds
  have hlimit (i j : Fin n) :
      inner ℝ (D (u i)) (u j) * inner ℝ (u i₀) (u i₀) =
        inner ℝ (D (u i₀)) (u i₀) * inner ℝ (u i) (u j) := by
    apply tendsto_nhds_unique_of_eventuallyEq
      ((hpair i j).mul (hprojpair i₀ i₀)) ((hpair i₀ i₀).mul (hprojpair i j))
    filter_upwards [hunsplit] with t ht
    have hcross := cross_identity (T t) (T 0) hT μ r ht (u i₀) (u i) (u j)
      (heigen i₀) (heigen j)
    simp only [smul_apply, real_inner_smul_left]
    nlinarith [congrArg (fun s : ℝ ↦ t⁻¹ * s) hcross]
  refine ⟨inner ℝ (D (u i₀)) (u i₀), ?_⟩
  ext i j
  have h := hlimit i j
  rw [(orthonormal_iff_ite.mp hu) i₀ i₀, ite_eq_left rfl, mul_one,
    (orthonormal_iff_ite.mp hu) i j] at h
  simpa only [Matrix.of_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    mul_ite, mul_one, mul_zero] using h

set_option maxHeartbeats 1000000 in
/-- A nonscalar compression of the true operator derivative forces two distinct
actual eigenvalues in the isolated window at arbitrarily close nonzero parameters. -/
theorem exists_arbitrarily_close_spectralWindow_split
    (T : ℝ → E →L[ℝ] E) (D : E →L[ℝ] E)
    (hTc : ∀ t, IsCompactOperator (T t)) (hT : ∀ t, (T t).IsSymmetric)
    (κ : ℝ → Type*) (b : ∀ t, HilbertBasis (κ t) ℝ E) (a : ∀ t, κ t → ℝ)
    (hb : ∀ t i, T t (b t i) = a t i • b t i) (hderiv : HasDerivAt T D 0)
    {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) (hrμ : 2 * r < μ)
    (hgap : ∀ i, a 0 i = μ ∨ 2 * r ≤ |a 0 i - μ|)
    {n : ℕ} (hn : 2 ≤ n) (u : Fin n → E) (hu : Orthonormal ℝ u)
    (heigen : ∀ i, T 0 (u i) = μ • u i)
    (hnonscalar : ∀ c : ℝ, Matrix.of (fun i j : Fin n ↦ inner ℝ (D (u i)) (u j)) ≠
      Matrix.scalar (Fin n) c) :
    ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < |t| ∧ |t| < δ ∧ ∃ ν₁ ν₂ : ℝ, ν₁ ≠ ν₂ ∧
      Module.End.HasEigenvalue (T t).toLinearMap ν₁ ∧
      Module.End.HasEigenvalue (T t).toLinearMap ν₂ ∧ |ν₁ - μ| < r ∧ |ν₂ - μ| < r := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hEigen : Module.End.HasEigenvalue (T 0).toLinearMap μ :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (heigen i₀), hu.ne_zero i₀⟩
  have hP := tendsto_spectralWindowProjection (T 0) T (hTc 0) hTc (hT 0) hT
    (b 0) (a 0) (hb 0) κ b a hb hμ hr hrμ hEigen hgap hderiv.continuousAt.tendsto
  intro δ hδ
  by_contra hno
  have hδnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < δ := by
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    simpa only [Real.dist_eq, sub_zero] using ht
  have hunsplit : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬ ∃ ν₁ ν₂ : ℝ, ν₁ ≠ ν₂ ∧
      Module.End.HasEigenvalue (T t).toLinearMap ν₁ ∧
      Module.End.HasEigenvalue (T t).toLinearMap ν₂ ∧ |ν₁ - μ| < r ∧ |ν₂ - μ| < r := by
    filter_upwards [hδnear.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with t ht htne
    intro hs
    exact hno ⟨t, abs_pos.mpr htne, ht, hs⟩
  obtain ⟨c, hc⟩ := scalar_derivative_compression T D (hT 0) hderiv hr
    (hP.mono_left nhdsWithin_le_nhds) hunsplit hn u hu heigen
  exact hnonscalar c hc

end CriticalPoint
