module

public import CriticalPoint.Spectral.TracefreeH1
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Topology.ContinuousMap.Compact
import CriticalPoint.Analysis.TracefreePairingRegularity
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Smooth cutoff action on the native tracefree mass completion

A genuine smooth real scalar multiplies native smooth tangent Hom sections
pointwise, preserving metric self-adjointness and zero trace. On a compact
Hausdorff smooth Borel surface, this action extends to a bounded linear map of
the original `TracefreeCompletion g .mass`. The principal theorem
`tracefreeMassMul_smooth` identifies its value on each actual smooth tensor
with the original smooth-to-mass image of the pointwise product.

The same metric instance used by the smooth tracefree submodule and its actual
Hilbert–Schmidt pairing gives `|χ U|² = χ² |U|²`. Integrating for the original
Riemannian volume bounds multiplication by the scalar continuous-map sup norm.
The dense smooth mass map then supplies the continuous extension. Density also
transfers addition and multiplication of cutoffs, the unit, and finite partition
identities. The finite partition theorem reconstructs every native completed
mass from its cutoff pieces without assuming a global measurable realization.

Source role: cutoff and gluing infrastructure for smooth dual realization in
Gu–Yau, `critical-points.pdf`, Theorem 3.6, pp. 10–12, equation (3.4).
The actual manifold, metric, smooth sections, volume and mass completion are
those of `Spectral.TracefreeH1`; no elliptic regularity is assumed here.
-/

@[expose] public section

open Bundle MeasureTheory ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- Pointwise multiplication of an actual smooth tracefree tensor by a smooth scalar. -/
def tracefreeSmoothMul (g : SmoothMetric M) (χ : C^∞⟮model, M; ℝ⟯) :
    TracefreeSmooth g →ₗ[ℝ] TracefreeSmooth g where
  toFun U := by
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    refine ⟨⟨fun x ↦ χ x • U.1 x, χ.contMDiff.smul_section U.1.contMDiff⟩, ?_⟩
    constructor
    · intro x v w
      change inner ℝ (χ x • U.1 x v) w = inner ℝ v (χ x • U.1 x w)
      rw [real_inner_smul_left, inner_smul_right, U.selfAdjoint g]
    · intro x
      change LinearMap.trace ℝ (TangentSpace model x) (χ x • (U.1 x).toLinearMap) = 0
      rw [map_smul, U.trace_zero g, smul_zero]
  map_add' U V := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    exact smul_add (χ x) (U.1 x) (V.1 x)
  map_smul' r U := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    exact smul_comm (χ x) r (U.1 x)

@[simp] theorem tracefreeSmoothMul_apply (g : SmoothMetric M)
    (χ : C^∞⟮model, M; ℝ⟯) (U : TracefreeSmooth g) (x : M) :
    (tracefreeSmoothMul g χ U).1 x = χ x • U.1 x := rfl

@[simp] theorem tracefreeSmoothMul_one (g : SmoothMetric M) (U : TracefreeSmooth g) :
    tracefreeSmoothMul g 1 U = U := by
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro x
  change (1 : ℝ) • U.1 x = U.1 x
  exact one_smul ℝ _

theorem tracefreeSmoothMul_add (g : SmoothMetric M) (χ η : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) :
    tracefreeSmoothMul g (χ + η) U = tracefreeSmoothMul g χ U + tracefreeSmoothMul g η U := by
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro x
  exact add_smul (χ x) (η x) (U.1 x)

theorem tracefreeSmoothMul_mul (g : SmoothMetric M) (χ η : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) :
    tracefreeSmoothMul g (χ * η) U = tracefreeSmoothMul g χ (tracefreeSmoothMul g η U) := by
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro x
  exact mul_smul (χ x) (η x) (U.1 x)

private lemma massIntegrand_mul (g : SmoothMetric M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) (x : M) :
    tracefreeIntegrand g .mass (tracefreeSmoothMul g χ U) (tracefreeSmoothMul g χ U) x =
      (χ x) ^ 2 * tracefreeIntegrand g .mass U U x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  simp only [tracefreeIntegrand, tracefreeMassIntegrand, tracefreeSmoothMul_apply,
    smul_apply, real_inner_smul_left, inner_smul_right,
    ← Finset.mul_sum]
  ring

@[simp] theorem tracefreeSmoothMul_zero (g : SmoothMetric M) (U : TracefreeSmooth g) :
    tracefreeSmoothMul g 0 U = 0 := by
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro x
  exact zero_smul ℝ (U.1 x)

theorem tracefreeSmoothMul_sum (g : SmoothMetric M) {ι : Type*} (s : Finset ι)
    (χ : ι → C^∞⟮model, M; ℝ⟯) (U : TracefreeSmooth g) :
    tracefreeSmoothMul g (∑ i ∈ s, χ i) U = ∑ i ∈ s, tracefreeSmoothMul g (χ i) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, tracefreeSmoothMul_add, ih]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private lemma smooth_mul_mass_bound (g : SmoothMetric M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) :
    ‖tracefreeSmoothToCompletion g .mass (tracefreeSmoothMul g χ U)‖ ≤
      ‖(χ : C(M, ℝ))‖ * ‖tracefreeSmoothToCompletion g .mass U‖ := by
  have hsq : tracefreePair g .mass (tracefreeSmoothMul g χ U) (tracefreeSmoothMul g χ U) ≤
      ‖(χ : C(M, ℝ))‖ ^ 2 * tracefreePair g .mass U U := by
    unfold tracefreePair
    rw [← integral_const_mul]
    apply integral_mono
      (tracefreeIntegrand_integrable g .mass _ _)
      ((tracefreeIntegrand_integrable g .mass U U).const_mul _)
    intro x
    rw [massIntegrand_mul]
    apply mul_le_mul_of_nonneg_right _ (tracefreeIntegrand_nonneg g .mass U x)
    have hχ := (χ : C(M, ℝ)).norm_coe_le_norm x
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg (χ x)) hχ 2
  have hn (V : TracefreeSmooth g) :
      ‖tracefreeSmoothToCompletion g .mass V‖ ^ 2 = tracefreePair g .mass V V := by
    rw [← real_inner_self_eq_norm_sq, tracefreeSmoothToCompletion_inner]
  rw [← hn, ← hn] at hsq
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  nlinarith only [hsq]

/-- Bounded extension of genuine smooth scalar multiplication to the native mass completion. -/
def tracefreeMassMul (g : SmoothMetric M) (χ : C^∞⟮model, M; ℝ⟯) :
    TracefreeCompletion g .mass →L[ℝ] TracefreeCompletion g .mass :=
  ((tracefreeSmoothToCompletion g .mass).comp (tracefreeSmoothMul g χ)).extendOfNorm
    (tracefreeSmoothToCompletion g .mass)

/-- The completed cutoff action agrees literally with pointwise smooth multiplication. -/
@[simp] theorem tracefreeMassMul_smooth (g : SmoothMetric M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) :
    tracefreeMassMul g χ (tracefreeSmoothToCompletion g .mass U) =
      tracefreeSmoothToCompletion g .mass (tracefreeSmoothMul g χ U) :=
  LinearMap.extendOfNorm_eq (tracefreeSmoothToCompletion_denseRange g .mass)
    ⟨‖(χ : C(M, ℝ))‖, smooth_mul_mass_bound g χ⟩ U

/-- The original scalar sup norm controls multiplication in the actual HS mass norm. -/
theorem tracefreeMassMul_norm_le (g : SmoothMetric M) (χ : C^∞⟮model, M; ℝ⟯)
    (a : TracefreeCompletion g .mass) :
    ‖tracefreeMassMul g χ a‖ ≤ ‖(χ : C(M, ℝ))‖ * ‖a‖ :=
  LinearMap.norm_extendOfNorm_apply_le (tracefreeSmoothToCompletion_denseRange g .mass)
    _ (smooth_mul_mass_bound g χ) a

theorem tracefreeMassMul_opNorm_le (g : SmoothMetric M) (χ : C^∞⟮model, M; ℝ⟯) :
    ‖tracefreeMassMul g χ‖ ≤ ‖(χ : C(M, ℝ))‖ :=
  LinearMap.opNorm_extendOfNorm_le (tracefreeSmoothToCompletion_denseRange g .mass)
    (norm_nonneg _) (smooth_mul_mass_bound g χ)

private lemma mass_maps_ext (g : SmoothMetric M)
    {f h : TracefreeCompletion g .mass →L[ℝ] TracefreeCompletion g .mass}
    (he : ∀ U : TracefreeSmooth g,
      f (tracefreeSmoothToCompletion g .mass U) = h (tracefreeSmoothToCompletion g .mass U)) :
    f = h := by
  ext a
  exact (tracefreeSmoothToCompletion_denseRange g .mass).induction_on a
    (isClosed_eq f.continuous h.continuous) he

@[simp] theorem tracefreeMassMul_one (g : SmoothMetric M) :
    tracefreeMassMul g 1 = ContinuousLinearMap.id ℝ (TracefreeCompletion g .mass) := by
  apply mass_maps_ext g
  intro U
  simp

theorem tracefreeMassMul_add (g : SmoothMetric M) (χ η : C^∞⟮model, M; ℝ⟯) :
    tracefreeMassMul g (χ + η) = tracefreeMassMul g χ + tracefreeMassMul g η := by
  apply mass_maps_ext g
  intro U
  simp only [add_apply, tracefreeMassMul_smooth, tracefreeSmoothMul_add, map_add]

theorem tracefreeMassMul_mul (g : SmoothMetric M) (χ η : C^∞⟮model, M; ℝ⟯) :
    tracefreeMassMul g (χ * η) = (tracefreeMassMul g χ).comp (tracefreeMassMul g η) := by
  apply mass_maps_ext g
  intro U
  simp only [comp_apply, tracefreeMassMul_smooth, tracefreeSmoothMul_mul]

@[simp] theorem tracefreeMassMul_zero (g : SmoothMetric M) : tracefreeMassMul g 0 = 0 := by
  apply mass_maps_ext g
  intro U
  simp

theorem tracefreeMassMul_sum (g : SmoothMetric M) {ι : Type*} (s : Finset ι)
    (χ : ι → C^∞⟮model, M; ℝ⟯) :
    tracefreeMassMul g (∑ i ∈ s, χ i) = ∑ i ∈ s, tracefreeMassMul g (χ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, tracefreeMassMul_add, ih]

/-- A finite smooth partition of unity reconstructs every element of the native mass completion. -/
theorem tracefreeMassMul_partition (g : SmoothMetric M) {ι : Type*} (s : Finset ι)
    (χ : ι → C^∞⟮model, M; ℝ⟯) (hχ : ∀ x, ∑ i ∈ s, χ i x = 1)
    (a : TracefreeCompletion g .mass) :
    ∑ i ∈ s, tracefreeMassMul g (χ i) a = a := by
  have hs : ∑ i ∈ s, χ i = 1 := by
    ext x
    change ContMDiffMap.coeFnAddMonoidHom (∑ i ∈ s, χ i) x = 1
    rw [map_sum, Finset.sum_apply]
    exact hχ x
  have he := congrArg (fun L : TracefreeCompletion g .mass →L[ℝ]
    TracefreeCompletion g .mass ↦ L a) (tracefreeMassMul_sum g s χ)
  simpa [hs] using he.symm

end CriticalPoint
