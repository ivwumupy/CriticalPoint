module

public import CriticalPoint.Analysis.TracefreeFiniteAtlas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Injectivity of the native tracefree H1 mass projection

For an actual smooth metric on a compact Hausdorff smooth Borel surface,
`tracefreeH1Mass_injective` proves that the original native H1 completion is
faithfully represented by its actual completed mass component. No global
dependent measurable tensor field, compatibility, regularity, or compactness
hypothesis is supplied.

If the mass component of a native H1 element vanishes, its genuine localized
mass and mass-only Christoffel/cutoff correction maps vanish. The actual local
compact-test weak derivative identity therefore makes every scalar functional
of each localized LC derivative integrate to zero against every native smooth
compact test. These scalar functions belong to L2 and are locally integrable;
the fundamental lemma for compact smooth tests makes them almost everywhere
zero. Separable dual separation gives vector-valued vanishing in each constant
direction. A countable dense set of directions and continuity of the actual
operator values give zero in the original directional Lp space.

The finite-atlas lower estimate now forces the original completed covariant
derivative norm to vanish. The exact native H1 mass-plus-derivative norm split
then makes the original H1 element zero. Linearity yields the advertised
injectivity. All measures, metrics, completions and operator norms are the
original ones; no Hilbert--Schmidt/operator-norm equality or cutoff division is
used. This is the actual native H1 identification step needed behind Gu--Yau,
`critical-points.pdf`, Theorem 3.6. Local compactness and smooth elliptic
realization are separate results.
-/

public section

open Bundle MeasureTheory Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

attribute [local instance] finiteAtlasEndNormed finiteAtlasEndSpace
  finiteAtlasDerivativeEndNormed finiteAtlasDerivativeEndSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private theorem chart_derivative_eq_zero_of_mass_eq_zero (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (z : TracefreeH1 g) (hz : tracefreeH1Mass g z = 0) :
    tracefreeDerivativeChart g p χ hs (tracefreeH1Derivative g z) = 0 := by
  let N := tracefreeDerivativeChart g p χ hs (tracefreeH1Derivative g z)
  have hscalar (v : Plane) (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) :
      (fun x : Plane ↦ ell (N x v)) =ᵐ[volume] 0 := by
    let ev : (Plane →L[ℝ] (Plane →L[ℝ] Plane)) →L[ℝ] ℝ :=
      ell.comp (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) v)
    have hm : MemLp (fun x : Plane ↦ ell (N x v)) 2 volume :=
      ev.comp_memLp' (Lp.memLp N)
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hm.locallyIntegrable (by norm_num))
    intro ψ hψ hcψ
    let test : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ :=
      ⟨ψ, hψ, hcψ, subset_univ _⟩
    have hw := tracefreeH1Chart_weakDerivative_functional g p χ hs z ell v test
    rw [hz, map_zero, map_zero] at hw
    have hleft : (∫ x, ell ((0 : Lp (Plane →L[ℝ] Plane) 2 (volume : Measure Plane)) x) *
        fderiv ℝ (test : Plane → ℝ) x v) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero (Plane →L[ℝ] Plane) 2 (volume : Measure Plane)] with x hx
      simp only [hx, Pi.zero_apply, map_zero, zero_mul]
    have hright : (∫ x, ell ((N x +
        (0 : Lp (Plane →L[ℝ] (Plane →L[ℝ] Plane)) 2 (volume : Measure Plane)) x) v) * test x) =
        ∫ x, ell (N x v) * ψ x := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero (Plane →L[ℝ] (Plane →L[ℝ] Plane)) 2
        (volume : Measure Plane)] with x hx
      simp only [hx, Pi.zero_apply, add_zero]
      rfl
    change (∫ x, ell ((0 : Lp (Plane →L[ℝ] Plane) 2 (volume : Measure Plane)) x) *
      fderiv ℝ (test : Plane → ℝ) x v) =
      -(∫ x, ell ((N x + (0 : Lp (Plane →L[ℝ] (Plane →L[ℝ] Plane)) 2
        (volume : Measure Plane)) x) v) * test x) at hw
    rw [hleft, hright] at hw
    have hi : (∫ x, ell (N x v) * ψ x) = 0 := neg_eq_zero.mp hw.symm
    simpa only [smul_eq_mul, mul_comm] using hi
  have hv (v : Plane) : (fun x : Plane ↦ N x v) =ᵐ[volume] 0 :=
    ae_eq_zero_of_forall_dual ℝ (hscalar v)
  have hseq : ∀ᵐ x : Plane ∂volume, ∀ n : ℕ, N x (denseSeq Plane n) = 0 :=
    ae_all_iff.mpr (fun n ↦ hv (denseSeq Plane n))
  have hN : (fun x : Plane ↦ N x) =ᵐ[volume] 0 := by
    filter_upwards [hseq] with x hx
    apply ContinuousLinearMap.ext
    intro v
    change N x v = 0
    exact isClosed_property (denseRange_denseSeq Plane)
      (isClosed_eq (N x).continuous continuous_const) hx v
  apply Lp.ext
  exact hN.trans (Lp.coeFn_zero (Plane →L[ℝ] (Plane →L[ℝ] Plane)) 2
    (volume : Measure Plane)).symm

private theorem tracefreeH1_eq_zero_of_mass_eq_zero (g : SmoothMetric M)
    (z : TracefreeH1 g) (hz : tracefreeH1Mass g z = 0) : z = 0 := by
  obtain ⟨n, p, χ, hs, C, _hnonneg, _hcompact, _hsum, _hC, _hmass, hderiv⟩ :=
    exists_tracefree_finiteAtlas_lowerBounds g
  have hD := hderiv (tracefreeH1Derivative g z)
  have hi (i : Fin n) : tracefreeDerivativeChart g (p i) (χ i) (hs i)
      (tracefreeH1Derivative g z) = 0 := chart_derivative_eq_zero_of_mass_eq_zero g (p i) (χ i) (hs i) z hz
  simp only [hi, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero] at hD
  have hDz : ‖tracefreeH1Derivative g z‖ ^ 2 = 0 := le_antisymm hD (sq_nonneg _)
  have hnorm := tracefreeH1_norm_sq g z
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), hDz, add_zero] at hnorm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- The original native tracefree H1 mass projection is injective. -/
theorem tracefreeH1Mass_injective (g : SmoothMetric M) :
    Function.Injective (tracefreeH1Mass g) := by
  intro z w hzw
  apply sub_eq_zero.mp
  apply tracefreeH1_eq_zero_of_mass_eq_zero g
  simp only [map_sub, hzw, sub_self]

end CriticalPoint
