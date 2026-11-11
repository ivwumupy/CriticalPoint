module

public import CriticalPoint.Analysis.BoundedProjectionProduct
public import CriticalPoint.Geometry.Surface
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-!
# Weak derivative of the bounded tensor projection product

On a finite-volume open subset of the native model `Plane`, let `v` be L12 with
its genuine L3/2 weak gradient `G`, and let `A` be an a.e. strongly measurable
field in a finite-dimensional real normed space with genuine operator-valued
L2 weak derivative `K`. If `B = (1 + v²) • A` a.e. and `B` is uniformly a.e.
bounded, then `B` and the operator-valued field
`H = (1 + v²) • K + ((2*v) • toDual G).smulRight A` belong to L3/2. The field
`H` satisfies the actual weak derivative identity for every continuous scalar
linear functional, direction, and smooth compactly supported test. The given
target norm, native planar Lebesgue measure, and Fréchet derivatives are retained.

For integrability, Hölder puts `v²` in L6 and `(1 + v²) • K` in L3/2. The
bounded product and `2*abs(v) ≤ 1 + v²` bound `(2*v) • A`; the continuous bilinear
`smulRightL` then puts the other operator-valued summand in L3/2. For the weak
identities, apply domain Riesz duality to each functional of `K`, preserving
the target's norm. The actual volume-preserving Plane/complex linear isometry
transports the restricted measure, compact tests and their derivatives to the
proved scalar `bounded_projection_product_weak_gradient`, then back again.
The scalar theorem supplies the truncation and weak product argument.

Source: Gu–Yau, `critical-points.pdf`, Proposition 4.4, p.14, differentiation of
(4.2). This is the fixed-exponent local analytic prerequisite for the projection
limit divergence theorem. Geometric localization, the Levi-Civita correction,
and the original Riemannian volume enter in that theorem's assembly; the paper's
all-exponent assertion remains separate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CriticalPoint

private theorem plane_bounded_projection_product
    {Ω : TopologicalSpace.Opens Plane}
    [IsFiniteMeasure ((volume : Measure Plane).restrict (Ω : Set Plane))]
    {v A B : Plane → ℝ} {G H : Plane → Plane}
    (hv : MemLp v 12 (volume.restrict (Ω : Set Plane)))
    (hG : MemLp G (3 / 2) (volume.restrict (Ω : Set Plane)))
    (hA : AEStronglyMeasurable A (volume.restrict (Ω : Set Plane)))
    (hH : MemLp H 2 (volume.restrict (Ω : Set Plane)))
    (hgradv : ∀ (ξ : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set Plane), v x * fderiv ℝ (ψ : Plane → ℝ) x ξ) =
        -(∫ x in (Ω : Set Plane), inner ℝ (G x) ξ * ψ x))
    (hgradA : ∀ (ξ : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set Plane), A x * fderiv ℝ (ψ : Plane → ℝ) x ξ) =
        -(∫ x in (Ω : Set Plane), inner ℝ (H x) ξ * ψ x))
    {R : ℝ} (hR : 0 ≤ R)
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set Plane), ‖B x‖ ≤ R)
    (hformula : ∀ᵐ x ∂volume.restrict (Ω : Set Plane), B x = (1 + v x ^ 2) * A x)
    (ξ : Plane) (ψ : TestFunction Ω ℝ ⊤) :
    (∫ x in (Ω : Set Plane), B x * fderiv ℝ (ψ : Plane → ℝ) x ξ) =
      -(∫ x in (Ω : Set Plane),
        inner ℝ ((1 + v x ^ 2) • H x + (2 * v x * A x) • G x) ξ * ψ x) := by
  let J : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let U : TopologicalSpace.Opens ℂ :=
    ⟨J.symm ⁻¹' (Ω : Set Plane), Ω.isOpen.preimage J.symm.continuous⟩
  have hJ : MeasurePreserving J.symm (volume.restrict (U : Set ℂ))
      (volume.restrict (Ω : Set Plane)) :=
    J.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict (U : Set ℂ)) := by
    have : IsFiniteMeasure (((volume : Measure ℂ).restrict (U : Set ℂ)).map J.symm) := by
      rw [hJ.map_eq]
      infer_instance
    exact Measure.isFiniteMeasure_of_map hJ.measurable.aemeasurable
  have htransport {f : Plane → ℝ} {K : Plane → Plane}
      (hweak : ∀ (v : Plane) (φ : TestFunction Ω ℝ ⊤),
        (∫ x in (Ω : Set Plane), f x * fderiv ℝ (φ : Plane → ℝ) x v) =
          -(∫ x in (Ω : Set Plane), inner ℝ (K x) v * φ x)) :
      ∀ (v : ℂ) (φ : TestFunction U ℝ ⊤),
        (∫ x in (U : Set ℂ), f (J.symm x) * fderiv ℝ (φ : ℂ → ℝ) x v) =
          -(∫ x in (U : Set ℂ), inner ℝ (J (K (J.symm x))) v * φ x) := by
    intro v φ
    let η : TestFunction Ω ℝ ⊤ :=
      ⟨(φ : ℂ → ℝ) ∘ J, φ.contDiff.comp J.contDiff,
        φ.hasCompactSupport.comp_homeomorph J.toHomeomorph, by
          intro x hx
          have hxU := φ.tsupport_subset
            (tsupport_comp_subset_preimage (φ : ℂ → ℝ) J.continuous hx)
          change J.symm (J x) ∈ (Ω : Set Plane) at hxU
          simpa using hxU⟩
    have hD (x : Plane) : fderiv ℝ (η : Plane → ℝ) x (J.symm v) =
        fderiv ℝ (φ : ℂ → ℝ) (J x) v := by
      have h := ((φ.contDiff.differentiable (by simp) (J x)).hasFDerivAt.comp x
        J.hasFDerivAt).fderiv
      change fderiv ℝ ((φ : ℂ → ℝ) ∘ J) x (J.symm v) = _
      rw [h]
      simp
    have hinner (x : Plane) : inner ℝ (K x) (J.symm v) = inner ℝ (J (K x)) v := by
      rw [← J.inner_map_map]
      simp
    have h := hweak (J.symm v) η
    simp_rw [hD, hinner] at h
    change (∫ x in (Ω : Set Plane), f x * fderiv ℝ (φ : ℂ → ℝ) (J x) v) =
      -(∫ x in (Ω : Set Plane), inner ℝ (J (K x)) v * φ (J x)) at h
    rw [← hJ.integral_comp J.symm.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ f x * fderiv ℝ (φ : ℂ → ℝ) (J x) v),
      ← hJ.integral_comp J.symm.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ inner ℝ (J (K x)) v * φ (J x))] at h
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h
  let η : TestFunction U ℝ ⊤ :=
    ⟨(ψ : Plane → ℝ) ∘ J.symm, ψ.contDiff.comp J.symm.contDiff,
      ψ.hasCompactSupport.comp_homeomorph J.symm.toHomeomorph, by
        intro x hx
        exact ψ.tsupport_subset
          (tsupport_comp_subset_preimage (ψ : Plane → ℝ) J.symm.continuous hx)⟩
  have hD (x : ℂ) : fderiv ℝ (η : ℂ → ℝ) x (J ξ) =
      fderiv ℝ (ψ : Plane → ℝ) (J.symm x) ξ := by
    have h := ((ψ.contDiff.differentiable (by simp) (J.symm x)).hasFDerivAt.comp x
      J.symm.hasFDerivAt).fderiv
    change fderiv ℝ ((ψ : Plane → ℝ) ∘ J.symm) x (J ξ) = _
    rw [h]
    simp
  have h := (bounded_projection_product_weak_gradient
    (hv.comp_measurePreserving hJ)
    (J.toContinuousLinearMap.comp_memLp' (hG.comp_measurePreserving hJ))
    (hA.comp_measurePreserving hJ)
    (J.toContinuousLinearMap.comp_memLp' (hH.comp_measurePreserving hJ))
    (htransport hgradv) (htransport hgradA) hR
    (hJ.quasiMeasurePreserving.ae hB)
    (hJ.quasiMeasurePreserving.ae hformula)).2.2 (J ξ) η
  simp_rw [hD] at h
  have hi (x : ℂ) :
      inner ℝ ((1 + v (J.symm x) ^ 2) • J (H (J.symm x)) +
        (2 * v (J.symm x) * A (J.symm x)) • J (G (J.symm x))) (J ξ) =
      inner ℝ ((1 + v (J.symm x) ^ 2) • H (J.symm x) +
        (2 * v (J.symm x) * A (J.symm x)) • G (J.symm x)) ξ := by
    rw [← map_smul, ← map_smul, ← map_add, J.inner_map_map]
  change (∫ x in (U : Set ℂ),
    B (J.symm x) * fderiv ℝ (ψ : Plane → ℝ) (J.symm x) ξ) =
      -(∫ x in (U : Set ℂ), inner ℝ
        ((1 + v (J.symm x) ^ 2) • J (H (J.symm x)) +
          (2 * v (J.symm x) * A (J.symm x)) • J (G (J.symm x))) (J ξ) *
            ψ (J.symm x)) at h
  simp_rw [hi] at h
  rw [hJ.integral_comp J.symm.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ B x * fderiv ℝ (ψ : Plane → ℝ) x ξ),
    hJ.integral_comp J.symm.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ inner ℝ ((1 + v x ^ 2) • H x + (2 * v x * A x) • G x) ξ * ψ x)] at h
  exact h

private instance bounded_tensor_holder_twelve_twelve_six :
    ENNReal.HolderTriple (12 : ℝ≥0∞) 12 6 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness)
    (by norm_num [ENNReal.inv_ne_top, ENNReal.div_eq_zero_iff])).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_div]

private instance bounded_tensor_holder_six_two_threeHalf :
    ENNReal.HolderTriple (6 : ℝ≥0∞) 2 (3 / 2) := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness)
    (by norm_num [ENNReal.inv_ne_top, ENNReal.div_eq_zero_iff])).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_div]

/-- The bounded product `(1+v²) • A` has its actual operator-valued L3/2 weak
derivative on the native plane, retaining the given norm of the target. -/
public theorem bounded_tensor_projection_product_weak_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : TopologicalSpace.Opens Plane}
    [IsFiniteMeasure ((volume : Measure Plane).restrict (Ω : Set Plane))]
    {v : Plane → ℝ} {G : Plane → Plane} {A B : Plane → E}
    {K : Plane → Plane →L[ℝ] E}
    (hv : MemLp v 12 (volume.restrict (Ω : Set Plane)))
    (hG : MemLp G (3 / 2) (volume.restrict (Ω : Set Plane)))
    (hA : AEStronglyMeasurable A (volume.restrict (Ω : Set Plane)))
    (hK : MemLp K 2 (volume.restrict (Ω : Set Plane)))
    (hgradv : ∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), v z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), inner ℝ (G z) a * ψ z))
    (hgradA : ∀ (ell : E →L[ℝ] ℝ) (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (A z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (K z a) * ψ z))
    {R : ℝ} (hR : 0 ≤ R)
    (hB : ∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖B z‖ ≤ R)
    (hformula : ∀ᵐ z ∂volume.restrict (Ω : Set Plane), B z = (1 + v z ^ 2) • A z) :
    let H : Plane → Plane →L[ℝ] E := fun z ↦
      (1 + v z ^ 2) • K z +
        ((2 * v z) • InnerProductSpace.toDual ℝ Plane (G z)).smulRight (A z)
    MemLp B (3 / 2) (volume.restrict (Ω : Set Plane)) ∧
    MemLp H (3 / 2) (volume.restrict (Ω : Set Plane)) ∧
    (∀ (ell : E →L[ℝ] ℝ) (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (B z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (H z a) * ψ z)) := by
  let μ := (volume : Measure Plane).restrict (Ω : Set Plane)
  let H : Plane → Plane →L[ℝ] E := fun z ↦
    (1 + v z ^ 2) • K z +
      ((2 * v z) • InnerProductSpace.toDual ℝ Plane (G z)).smulRight (A z)
  have hBm : AEStronglyMeasurable B μ :=
    ((aestronglyMeasurable_const.add (hv.aestronglyMeasurable.pow 2)).smul hA).congr
      (hformula.mono (fun z hz ↦ hz.symm))
  have htwoB : ∀ᵐ z ∂μ, ‖(2 * v z) • A z‖ ≤ R := by
    filter_upwards [hB, hformula] with z hb hf
    have hF : 0 ≤ 1 + v z ^ 2 := by positivity
    have hFA : (1 + v z ^ 2) * ‖A z‖ ≤ R := by
      simpa only [hf, norm_smul, Real.norm_eq_abs, abs_of_nonneg hF] using hb
    have hratio : 2 * |v z| ≤ 1 + v z ^ 2 := by
      nlinarith [sq_nonneg (|v z| - 1), sq_abs (v z)]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)).trans hFA
  have htwo : MemLp (fun z ↦ (2 * v z) • A z) ⊤ μ :=
    memLp_top_of_bound ((hv.aestronglyMeasurable.const_mul 2).smul hA) R htwoB
  have hv2 : MemLp (fun z ↦ v z ^ 2) 6 μ := by
    simpa only [pow_two] using hv.fun_mul hv
  have hF : MemLp (fun z ↦ 1 + v z ^ 2) 6 μ := (memLp_const 1).add hv2
  have hdual : MemLp (fun z ↦ InnerProductSpace.toDual ℝ Plane (G z)) (3 / 2) μ :=
    (InnerProductSpace.toDual ℝ Plane).toContinuousLinearMap.comp_memLp' hG
  have hsecond : MemLp
      (fun z ↦ ((2 * v z) • InnerProductSpace.toDual ℝ Plane (G z)).smulRight (A z))
      (3 / 2) μ := by
    refine MemLp.ae_eq ?_ ((ContinuousLinearMap.smulRightL ℝ Plane E).memLp_of_bilin
      (3 / 2) hdual htwo)
    filter_upwards [] with z
    ext a
    change (InnerProductSpace.toDual ℝ Plane (G z) a) • ((2 * v z) • A z) =
      (((2 * v z) • InnerProductSpace.toDual ℝ Plane (G z)) a) • A z
    rw [smul_apply, smul_eq_mul, smul_smul, mul_comm]
  have hH : MemLp H (3 / 2) μ := (hF.smul hK).add hsecond
  refine ⟨MemLp.of_bound hBm R hB, hH, ?_⟩
  intro ell a ψ
  let T : (Plane →L[ℝ] E) →L[ℝ] Plane :=
    (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.compL ℝ Plane E ℝ ell)
  let L : Plane → Plane := fun z ↦ T (K z)
  have hL : MemLp L 2 μ := T.comp_memLp' hK
  have hLinner (z ξ : Plane) : inner ℝ (L z) ξ = ell (K z ξ) := by
    change inner ℝ ((InnerProductSpace.toDual ℝ Plane).symm (ell.comp (K z))) ξ = _
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hscalar : ∀ (ξ : Plane) (φ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (A z) * fderiv ℝ (φ : Plane → ℝ) z ξ) =
        -(∫ z in (Ω : Set Plane), inner ℝ (L z) ξ * φ z) := by
    intro ξ φ
    simpa only [hLinner] using hgradA ell ξ φ
  have hbound : ∀ᵐ z ∂μ, ‖ell (B z)‖ ≤ ‖ell‖ * R := by
    filter_upwards [hB] with z hz
    exact (ell.le_opNorm (B z)).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  have hscalarFormula : ∀ᵐ z ∂μ, ell (B z) = (1 + v z ^ 2) * ell (A z) := by
    filter_upwards [hformula] with z hz
    simp only [hz, map_smul, smul_eq_mul]
  have hprod := plane_bounded_projection_product hv hG
    (ell.continuous.comp_aestronglyMeasurable hA) hL hgradv hscalar
    (mul_nonneg (norm_nonneg _) hR) hbound hscalarFormula a ψ
  have hidentity (z : Plane) :
      inner ℝ ((1 + v z ^ 2) • L z + (2 * v z * ell (A z)) • G z) a = ell (H z a) := by
    simp only [H, inner_add_left, real_inner_smul_left, hLinner,
      add_apply, smulRight_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      map_add, map_smul, smul_eq_mul]
    ring
  simpa only [hidentity] using hprod

end CriticalPoint
