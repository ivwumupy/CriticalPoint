module

public import CriticalPoint.Geometry.WeightedProjectionDivergenceLp
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The native weak product identity for the logarithmic weighted complement

For a normalized positive-eigenvalue Morse eigenfunction on a compact connected
smooth Borel surface, with regular zero and a finite critical-point bound, put
`v = log E`, `W = weightedComplementaryProjection u lam`, `D = div W`, and
`P = id - gradientProjection u`. The actual weak divergence of `vW` is
`vD - 2PD`, with both pairings integrable against every smooth tangent field.

Test the genuine weak divergence identity for W against vX. The Levi-Civita
Leibniz rule and the trace of a rank-one map yield the extra term
`inner (W (gradient v)) X`, using self-adjointness. Equation (4.5) identifies
this with `inner (-2PD) X` away from the finite, volume-null critical set.
Smooth v is bounded on the compact surface; the original test pairings against
X and vX therefore also establish integrability of the product pairings.
All operators and integrals retain the exact given metric and Riemannian volume.

Source: Gu–Yau, `critical-points.pdf`, Proposition 4.5, p.15, equation (4.5)
and the distributional product calculation. This supplies the original-data
product identity needed for the subsequent canonical chart tests.
-/

open Bundle ContinuousLinearMap Filter MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

local instance weightedComplementaryLogProductMetricC1
    [RiemannianBundle (TangentSpace model : M → Type _)]
    [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] :
    IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma trace_test_smul
    [RiemannianBundle (TangentSpace model : M → Type _)]
    [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]
    (f : M → ℝ) (X : ∀ x : M, TangentSpace model x) {x : M}
    (Q : TangentSpace model x →L[ℝ] TangentSpace model x) (hQ : Q.adjoint = Q)
    (hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f x)
    (hX : MDifferentiableAt model model.tangent
      (fun y ↦ (X y : TangentBundle model M)) x) :
    LinearMap.trace ℝ (TangentSpace model x)
      (Q.comp (∇ (fun y ↦ f y • X y) x)).toLinearMap =
      f x * LinearMap.trace ℝ (TangentSpace model x) (Q.comp (∇ X x)).toLinearMap +
        inner ℝ (Q (gradient f x)) (X x) := by
  have hcomp : Q.comp ((mvfderiv model f x).smulRight (X x)) =
      (mvfderiv model f x).smulRight (Q (X x)) := by
    ext Y
    simp only [comp_apply, ContinuousLinearMap.smulRight_apply, map_smul]
  change LinearMap.trace ℝ (TangentSpace model x) (Q.comp (∇ (f • X) x)).toLinearMap = _
  rw [(∇).isCovariantDerivativeOnUniv.leibniz hX hf, comp_add, comp_smul, hcomp,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add, map_smul]
  change f x * _ + LinearMap.trace ℝ (TangentSpace model x)
    ((mvfderiv model f x).toLinearMap.smulRight (Q (X x))) = _
  rw [LinearMap.trace_smulRight]
  have hgrad : inner ℝ (gradient f x) (Q (X x)) = mvfderiv model f x (Q (X x)) :=
    InnerProductSpace.toDual_symm_apply
  change f x * _ + mvfderiv model f x (Q (X x)) = _
  rw [← hgrad, ← ContinuousLinearMap.adjoint_inner_left, hQ]

/-- The actual logarithmic weighted complement has global weak divergence
`vD - 2PD`, including integrability of both smooth test pairings. -/
public theorem weakDivergence_logEnergy_weightedComplementaryProjection
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (N : ℕ) (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 0 < lam →
      IsMorse u → ZeroIsRegular u → (criticalSet u).encard ≤ N →
      (∫ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g) = 0 →
    let v := fun x ↦ Real.log (energy lam (u x) (gradient u x))
    let W := weightedComplementaryProjection u lam
    let D := endomorphismDivergence W
    let P := fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x
    ∀ X : ∀ x : M, TangentSpace model x,
      ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
      Integrable (fun x ↦ inner ℝ (v x • D x - (2 : ℝ) • P x (D x)) (X x))
        (riemannianVolume g) ∧
      Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        (((v x) • W x).comp (∇ X x)).toLinearMap) (riemannianVolume g) ∧
      (∫ x, inner ℝ (v x • D x - (2 : ℝ) • P x (D x)) (X x) ∂riemannianVolume g) =
        -(∫ x, LinearMap.trace ℝ (TangentSpace model x)
          (((v x) • W x).comp (∇ X x)).toLinearMap ∂riemannianVolume g) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro N u lam hu hlam hm hreg hN hmean v W D P X hX
  let μ := riemannianVolume g
  have hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v := log_energy_contMDiff u hu.1 hlam hreg
  have hvX : ContMDiff model model.tangent ∞
      (fun x ↦ ((v x • X x : TangentSpace model x) : TangentBundle model M)) :=
    fun x ↦ (hv x).smul_section (hX x)
  obtain ⟨_, _, hb⟩ := exists_uniform_weakDivergence_weightedComplementaryProjection_lp_bounds
    g N 1 (by norm_num) (by norm_num)
  obtain ⟨_, _, hregular, hweak⟩ := hb u lam hu hlam hm hreg hN hmean
  obtain ⟨_, ht, _⟩ := hweak X hX
  obtain ⟨ha, hb, hab⟩ := hweak (fun x ↦ v x • X x) hvX
  let a := fun x ↦ inner ℝ (D x) (v x • X x)
  let b := fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
    ((W x).comp (∇ (fun y ↦ v y • X y) x)).toLinearMap
  let c := fun x ↦ v x * LinearMap.trace ℝ (TangentSpace model x)
    ((W x).comp (∇ X x)).toLinearMap
  change Integrable a μ at ha
  change Integrable b μ at hb
  change (∫ x, a x ∂μ) = -(∫ x, b x ∂μ) at hab
  have hc : Integrable c μ := by
    have h : Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((W x).comp (∇ X x)).toLinearMap * v x) μ :=
      ht.mul_of_top_left (hv.continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace v))
    exact h.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  have htrace (x : M) : LinearMap.trace ℝ (TangentSpace model x)
      (((v x) • W x).comp (∇ X x)).toLinearMap = c x := by
    simp only [c, smul_comp, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
  have hWadj (x : M) : (W x).adjoint = W x := by
    simp only [W, weightedComplementaryProjection, map_smul, map_sub,
      ContinuousLinearMap.adjoint_id, gradientProjection_adjoint]
  have hproduct (x : M) : b x = c x + inner ℝ (W x (gradient v x)) (X x) :=
    trace_test_smul v X (W x) (hWadj x)
      (hv.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp))
  have hS : (criticalSet u).Finite := finite_of_encard_le_coe hN
  have heq : (fun x ↦ inner ℝ (v x • D x - (2 : ℝ) • P x (D x)) (X x)) =ᵐ[μ]
      (fun x ↦ a x + b x - c x) := by
    filter_upwards [hS.countable.ae_notMem μ] with x hx
    have hPD := hregular x hx
    have hWgrad : W x (gradient v x) = -(2 : ℝ) • P x (D x) := by
      change _ = -(2 : ℝ) • ((ContinuousLinearMap.id ℝ (TangentSpace model x) -
        gradientProjection u x) (D x))
      rw [hPD]
      change (‖gradient u x‖ / Real.sqrt (energy lam (u x) (gradient u x))) •
        (P x (gradient v x)) = _
      rw [smul_smul]
      congr 1
      ring
    rw [hproduct, hWgrad]
    simp only [a, inner_sub_left, real_inner_smul_left, real_inner_smul_right]
    ring
  refine ⟨((ha.add hb).sub hc).congr heq.symm, ?_, ?_⟩
  · simpa only [htrace] using hc
  · calc
      _ = ∫ x, a x + b x - c x ∂μ := integral_congr_ae heq
      _ = (∫ x, a x ∂μ) + (∫ x, b x ∂μ) - ∫ x, c x ∂μ := by
        change (∫ x, (a + b) x - c x ∂μ) = _
        rw [integral_sub (ha.add hb) hc]
        rw [show (∫ x, (a + b) x ∂μ) = (∫ x, a x ∂μ) + ∫ x, b x ∂μ from
          integral_add ha hb]
      _ = -(∫ x, c x ∂μ) := by rw [hab]; ring
      _ = _ := by simp only [htrace]; rfl

end CriticalPoint
