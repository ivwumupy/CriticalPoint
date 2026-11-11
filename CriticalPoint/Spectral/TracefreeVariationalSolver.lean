module

public import CriticalPoint.Spectral.TracefreeH1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Native tracefree tensor variational solution

Fix a smooth metric on a compact Hausdorff smooth Borel surface. For every mass
and divergence datum in the respective actual pairing completions from
`TracefreeH1`, the genuine divergence-plus-mass variational equation has a unique
solution in the native tracefree H1 completion. One positive constant, depending
only on the metric, bounds every solution by the sum of the two data norms.
Uniqueness is asserted for the equation itself; the bound is also proved for
every solution of that equation.

The bounded right-hand side is the sum of the completed component pairings.
Riesz representation and native Lax–Milgram, using the actual proved tensor
coercivity theorem, give existence and uniqueness. Testing the equation with
its solution, applying Cauchy–Schwarz and the component operator norm bounds,
and cancelling its H1 norm give the estimate. No PDE solver, coercivity bound,
or regularity estimate is supplied as a hypothesis.

The data here belong to the native completed pairing spaces. In particular,
the divergence datum belongs to the completion of the actual smooth-divergence
range. Arbitrary tangent bundle L2 data are not identified with that completion.
A later genuine bounded-functional lift and measurable bundle-field realization
are required to feed arbitrary actual field data into this result and interpret
solutions as tensor fields. No L1-to-Lp correction estimate or elliptic
regularity is asserted here.

Source: Gu–Yau, `critical-points.pdf`, Theorem 3.6, equation (3.3) and the H1 bound
obtained by testing with B. This module proves that step for the native completed
pairing data, with the field-realization obligations stated above.
-/

@[expose] public section

open Bundle InnerProductSpace
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private def dataFunctional (g : SmoothMetric M) (A : TracefreeCompletion g .mass)
    (G : TracefreeCompletion g .divergence) : TracefreeH1 g →L[ℝ] ℝ :=
  ((innerSL ℝ G).comp (tracefreeH1Divergence g)) +
    ((innerSL ℝ A).comp (tracefreeH1Mass g))

private lemma solution_exists_unique (g : SmoothMetric M) (A : TracefreeCompletion g .mass)
    (G : TracefreeCompletion g .divergence) :
    ∃! B : TracefreeH1 g, ∀ V : TracefreeH1 g,
      tracefreeH1DivergenceForm g B V =
        inner ℝ G (tracefreeH1Divergence g V) + inner ℝ A (tracefreeH1Mass g V) := by
  let e := (tracefreeH1DivergenceForm_isCoercive g).continuousLinearEquivOfBilin
  let f := (InnerProductSpace.toDual ℝ (TracefreeH1 g)).symm (dataFunctional g A G)
  refine ⟨e.symm f, ?_, ?_⟩
  · intro V
    calc
      _ = inner ℝ (e (e.symm f)) V :=
        (tracefreeH1DivergenceForm_isCoercive g).continuousLinearEquivOfBilin_apply _ _ |>.symm
      _ = inner ℝ f V := by rw [e.apply_symm_apply]
      _ = dataFunctional g A G V := InnerProductSpace.toDual_symm_apply
      _ = _ := rfl
  · intro B hB
    apply e.injective
    rw [e.apply_symm_apply]
    apply ext_inner_right ℝ
    intro V
    rw [(tracefreeH1DivergenceForm_isCoercive g).continuousLinearEquivOfBilin_apply]
    rw [hB, InnerProductSpace.toDual_symm_apply]
    rfl

/-- The native completed-data variational problem has a unique solution, with a
positive bound depending only on the fixed metric. -/
theorem exists_unique_tracefreeVariationalSolution (g : SmoothMetric M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : TracefreeCompletion g .mass)
      (G : TracefreeCompletion g .divergence),
      (∃! B : TracefreeH1 g, ∀ V : TracefreeH1 g,
        tracefreeH1DivergenceForm g B V =
          inner ℝ G (tracefreeH1Divergence g V) + inner ℝ A (tracefreeH1Mass g V)) ∧
      ∀ B : TracefreeH1 g,
        (∀ V : TracefreeH1 g, tracefreeH1DivergenceForm g B V =
          inner ℝ G (tracefreeH1Divergence g V) + inner ℝ A (tracefreeH1Mass g V)) →
        ‖B‖ ≤ C * (‖A‖ + ‖G‖) := by
  obtain ⟨c, hc, hcoer⟩ := tracefreeH1DivergenceForm_isCoercive g
  let D := 1 + ‖tracefreeH1Divergence g‖ + ‖tracefreeH1Mass g‖
  have hD : 0 < D := by
    dsimp only [D]
    positivity
  refine ⟨D / c, div_pos hD hc, ?_⟩
  intro A G
  refine ⟨solution_exists_unique g A G, ?_⟩
  intro B hB
  have htest := hB B
  have hco := hcoer B
  have hm := (tracefreeH1Mass g).le_opNorm B
  have hd := (tracefreeH1Divergence g).le_opNorm B
  have ham := real_inner_le_norm A (tracefreeH1Mass g B)
  have hgd := real_inner_le_norm G (tracefreeH1Divergence g B)
  have henergy : tracefreeH1DivergenceForm g B B ≤
      (‖A‖ + ‖G‖) * D * ‖B‖ := by
    rw [htest]
    calc
      _ ≤ ‖G‖ * ‖tracefreeH1Divergence g B‖ + ‖A‖ * ‖tracefreeH1Mass g B‖ :=
        add_le_add hgd ham
      _ ≤ ‖G‖ * (‖tracefreeH1Divergence g‖ * ‖B‖) +
          ‖A‖ * (‖tracefreeH1Mass g‖ * ‖B‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hd (norm_nonneg G))
          (mul_le_mul_of_nonneg_left hm (norm_nonneg A))
      _ ≤ ‖G‖ * (D * ‖B‖) + ‖A‖ * (D * ‖B‖) := by
        have hdD : ‖tracefreeH1Divergence g‖ ≤ D := by
          dsimp only [D]
          linarith [norm_nonneg (tracefreeH1Mass g)]
        have hmD : ‖tracefreeH1Mass g‖ ≤ D := by
          dsimp only [D]
          linarith [norm_nonneg (tracefreeH1Divergence g)]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdD (norm_nonneg B)) (norm_nonneg G))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmD (norm_nonneg B)) (norm_nonneg A))
      _ = _ := by ring
  by_cases hzero : B = 0
  · rw [hzero, norm_zero]
    exact mul_nonneg (le_of_lt (div_pos hD hc)) (add_nonneg (norm_nonneg A) (norm_nonneg G))
  · have hn : 0 < ‖B‖ := norm_pos_iff.mpr hzero
    have hcancel : c * ‖B‖ ≤ (‖A‖ + ‖G‖) * D :=
      (mul_le_mul_iff_left₀ hn).mp (hco.trans henergy)
    calc
      ‖B‖ ≤ ((‖A‖ + ‖G‖) * D) / c := (le_div_iff₀ hc).mpr (by nlinarith only [hcancel])
      _ = _ := by ring

end CriticalPoint
