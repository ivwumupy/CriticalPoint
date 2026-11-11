module

public import CriticalPoint.Geometry.SupportedLaplacianJets
public import CriticalPoint.Geometry.ConformalInvariantDifferential
public import CriticalPoint.Geometry.ConformalMetricTopology
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Ring

/-!
# Pointwise density of independent curvature differentials

On a Hausdorff smooth real surface, at any fixed point `p`, the smooth metrics
for which the two actual covectors `dK_g(p)` and `d(Δ_g K_g)(p)` jointly define an
injective tangent map form a dense set in the actual compact-open C∞ metric
topology. Compactness, connectedness and orientation are unnecessary.

Choose the two coordinate covectors of the actual tangent plane. The compact
chart-supported Laplacian jet theorem realizes the first covector and the
second minus its curvature correction. The exact finite conformal response
then makes both invariant covectors affine in the same real parameter, with
these two coordinate covectors as their respective negative slopes. Their
determinant is a monic quadratic. Its root set is finite, so good parameters
are dense in the real line. Nonzero determinant gives injectivity by solving
the two scalar equations in the tangent coordinates. Finally, continuity of
the actual exponential conformal metric family and its value at parameter
zero place a good perturbation in every neighborhood of the original metric.
Every operator uses the bundle induced by its metric, including the exact
original bundle in the jet construction and finite response formula.

Source: the supported conformal perturbation argument in Beig–Chruściel–Schoen,
*KIDs are non-generic*, Theorem 3.1 and the opening of §4, used in the metric
genericity discussion of Gu–Yau, `critical-points.pdf`, p. 2. Openness and the
countable residual no-local-Killing assembly are separate results.
-/

public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology Polynomial

noncomputable section
namespace CriticalPoint

private lemma determinant_good_dense (a b c d : ℝ) :
    Dense {t : ℝ | (a - t) * (d - t) - b * c ≠ 0} := by
  let P : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X +
    Polynomial.C (a * d - b * c)
  have hP : P ≠ 0 := by
    intro h
    have h₂ := congrArg (fun Q : ℝ[X] ↦ Q.coeff 2) h
    norm_num [P] at h₂
  have hd := (Polynomial.finite_setOfPred_isRoot hP).countable.dense_compl ℝ
  have heval (t : ℝ) : P.eval t = (a - t) * (d - t) - b * c := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  simpa only [Set.compl_ofPred, Polynomial.IsRoot, heval] using hd

private lemma plane_covector_apply (A : Plane →L[ℝ] ℝ) (v : Plane) :
    A v = A (EuclideanSpace.single 0 1) * v 0 + A (EuclideanSpace.single 1 1) * v 1 := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

private lemma plane_pair_injective_of_det (A B : Plane →L[ℝ] ℝ)
    (hd : A (EuclideanSpace.single 0 1) * B (EuclideanSpace.single 1 1) -
      A (EuclideanSpace.single 1 1) * B (EuclideanSpace.single 0 1) ≠ 0) :
    Function.Injective (fun v : Plane ↦ (A v, B v)) := by
  intro u v huv
  have hA : A (u - v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Prod.fst huv
  have hB : B (u - v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Prod.snd huv
  rw [plane_covector_apply] at hA hB
  have h0 : (A (EuclideanSpace.single 0 1) * B (EuclideanSpace.single 1 1) -
      A (EuclideanSpace.single 1 1) * B (EuclideanSpace.single 0 1)) * (u - v) 0 = 0 := by
    linear_combination B (EuclideanSpace.single 1 1) * hA - A (EuclideanSpace.single 1 1) * hB
  have h1 : (A (EuclideanSpace.single 0 1) * B (EuclideanSpace.single 1 1) -
      A (EuclideanSpace.single 1 1) * B (EuclideanSpace.single 0 1)) * (u - v) 1 = 0 := by
    linear_combination A (EuclideanSpace.single 0 1) * hB - B (EuclideanSpace.single 0 1) * hA
  have hz : u - v = 0 := by
    ext i
    fin_cases i
    · exact (mul_eq_zero.mp h0).resolve_left hd
    · exact (mul_eq_zero.mp h1).resolve_left hd
  exact sub_eq_zero.mp hz

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [T2Space M]

/-- At each fixed point of a Hausdorff smooth surface, metrics whose actual Gaussian
curvature and Laplace–Beltrami curvature differentials jointly give an injective
map on the tangent space are dense in the actual C∞ topology on smooth metrics. -/
theorem dense_independent_curvature_differentials (p : M) :
    Dense {g : SmoothMetric M |
      letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      Function.Injective (fun v : TangentSpace model p ↦
        (mvfderiv model (gaussianCurvature (M := M)) p v,
          mvfderiv model (laplacian (gaussianCurvature (M := M))) p v))} := by
  intro g
  apply mem_closure_iff_nhds.mpr
  intro U hU
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let a : TangentSpace model p →L[ℝ] ℝ := EuclideanSpace.proj 0
  let b : TangentSpace model p →L[ℝ] ℝ := EuclideanSpace.proj 1
  let A : TangentSpace model p →L[ℝ] ℝ := mvfderiv model (gaussianCurvature (M := M)) p
  let B : TangentSpace model p →L[ℝ] ℝ :=
    mvfderiv model (laplacian (gaussianCurvature (M := M))) p
  obtain ⟨φ, hφ, _hφc, _hφs, hφ0, hdφ, hhφ, hL, hLL⟩ :=
    exists_supported_laplacian_jets g p a
      (b - (2 * gaussianCurvature (M := M) p) • a)
  have hresponse (t : ℝ) :
      (letI _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(expConformalMetric g φ hφ t).toRiemannianMetric⟩;
        mvfderiv model (gaussianCurvature (M := M)) p) = A - t • a ∧
      (letI _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(expConformalMetric g φ hφ t).toRiemannianMetric⟩;
        mvfderiv model (laplacian (gaussianCurvature (M := M))) p) = B - t • b := by
    obtain ⟨hK, hDK⟩ := mvfderiv_invariants_expConformalMetric g φ hφ t p hφ0 hdφ hhφ
    constructor
    · simpa only [hL] using hK
    · simpa only [hL, hLL, sub_add_cancel] using hDK
  have hdense := determinant_good_dense
    (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1))
    (B (EuclideanSpace.single 0 1)) (B (EuclideanSpace.single 1 1))
  have hpre : (fun t : ℝ ↦ expConformalMetric g φ hφ t) ⁻¹' U ∈ 𝓝 0 := by
    apply (continuous_expConformalMetric g φ hφ).continuousAt.preimage_mem_nhds
    simpa only [expConformalMetric_zero] using hU
  obtain ⟨t, ht, htU⟩ := hdense.inter_nhds_nonempty hpre
  refine ⟨expConformalMetric g φ hφ t, htU, ?_⟩
  obtain ⟨hK, hDK⟩ := hresponse t
  change Function.Injective (fun v : TangentSpace model p ↦ (_, _))
  simp only [hK, hDK]
  apply plane_pair_injective_of_det
  change (A (EuclideanSpace.single 0 1) - t * 1) *
      (B (EuclideanSpace.single 1 1) - t * 1) -
    (A (EuclideanSpace.single 1 1) - t * 0) *
      (B (EuclideanSpace.single 0 1) - t * 0) ≠ 0
  simpa only [mul_one, mul_zero, sub_zero, Set.mem_ofPred_eq] using ht

end CriticalPoint
