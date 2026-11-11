module

public import CriticalPoint.Spectral.H1Completion
public import CriticalPoint.Analysis.QuadraticCompression
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Nonscalar smooth multiplication on an actual metric L2 family

Let `g` be the original smooth metric on a compact Hausdorff smooth Borel
surface. Every native smooth finite family with at least two members, whose
classes through `smoothToH1` and `h1ToL2` are orthonormal in the actual metric
L2 space, admits a native smooth scalar weight whose full weighted Gram matrix
is nonscalar. The entries are the original integrals `∫ φ uᵢ uⱼ dvol_g`, and
a scalar matrix means `Matrix.scalar (Fin n) c`, the scalar identity matrix.
No connectedness, nonemptiness, eigenfunction equation, or unique continuation
hypothesis is needed.

The original L2 inner product and the almost-everywhere smooth representatives
identify the square mass of the first function as one. Smooth functions on the
compact surface belong to actual L4. The proved general-measure quadratic-weight
theorem therefore supplies either the product of the first two functions or
the square of the first one, whose actual two-by-two matrix is nonscalar. Both
polynomial weights are native smooth functions. If the full matrix were scalar,
its first two coordinates would be the same scalar identity matrix, a
contradiction. Every entry integrand is a smooth scalar on the compact surface,
so the original finite metric measure makes these genuine integrals.

Source role: the nonscalar multiplication prerequisite for conformal splitting
of a multiple smooth metric eigenspace in the Uhlenbeck genericity route,
*Generic properties of eigenfunctions* (1976), cited by Gu–Yau,
`critical-points.pdf`, p. 2, Theorem 1.2. The theorem applies to every actual
smooth orthonormal family, and in particular an eigenspace family. Identifying
the compressed conformal derivative, constructing branches, and proving
spectral splitting or genericity are separate later steps.
-/

public section

open Bundle Matrix Set MeasureTheory
open scoped Manifold ContDiff

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- A finite smooth orthonormal family of dimension at least two admits a smooth
scalar multiplication weight with a nonscalar full matrix in the original metric L2 pairing. -/
theorem exists_nonscalar_smooth_multiplication_compression (g : SmoothMetric M)
    {n : ℕ} (hn : 2 ≤ n) (u : Fin n → C^∞⟮model, M; ℝ⟯)
    (hu : Orthonormal ℝ (fun i ↦ h1ToL2 g (smoothToH1 g (u i)))) :
    ∃ φ : C^∞⟮model, M; ℝ⟯, ∀ c : ℝ,
      Matrix.of (fun i j : Fin n ↦ ∫ x, φ x * u i x * u j x ∂riemannianVolume g) ≠
        Matrix.scalar (Fin n) c := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let e : Fin 2 → Fin n := fun i ↦ ⟨i, lt_of_lt_of_le i.isLt hn⟩
  have he : Function.Injective e := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun k : Fin n ↦ k.val) h
  have hpair (i : Fin 2) : ![(u i₀ : M → ℝ), (u i₁ : M → ℝ)] i = u (e i) := by
    fin_cases i <;> rfl
  have hmem₄ (i : Fin n) : MemLp (u i) 4 (riemannianVolume g) :=
    (u i).contMDiff.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmass : 0 < ∫ x, u i₀ x ^ 2 ∂riemannianVolume g := by
    have hI : (∫ x, u i₀ x ^ 2 ∂riemannianVolume g) =
        inner ℝ (h1ToL2 g (smoothToH1 g (u i₀)))
          (h1ToL2 g (smoothToH1 g (u i₀))) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [h1ToL2_coeFn g (u i₀)] with x hx
      simp only [hx, Real.inner_apply, pow_two]
    rw [hI, real_inner_self_eq_norm_sq, hu.1 i₀]
    norm_num
  obtain ⟨φ, hφ, _, hnon⟩ := exists_nonscalar_quadratic_weight
    (hmem₄ i₀) (hmem₄ i₁) (smooth_memLp_two g (u i₀)).integrable_sq hmass
  have hφsmooth : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ := by
    rcases hφ with rfl | rfl
    · exact (u i₀).contMDiff.mul (u i₁).contMDiff
    · exact (u i₀).contMDiff.pow 2
  refine ⟨⟨φ, hφsmooth⟩, fun c hc ↦ hnon c ?_⟩
  ext i j
  have hij := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A (e i) (e j)) hc
  simpa only [quadraticCompression, Matrix.of_apply, hpair, ContMDiffMap.coeFn_mk,
    Matrix.scalar_apply, Matrix.diagonal_apply, he.eq_iff] using hij

end CriticalPoint
