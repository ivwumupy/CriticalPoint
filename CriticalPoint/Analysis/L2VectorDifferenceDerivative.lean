module

public import CriticalPoint.Analysis.L2DifferenceDerivative
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.NormNum

/-!
# Actual L2 vector derivative operators from local difference quotients

Let G be an actual globally L1 and L2 vector field on a finite-dimensional real
inner product space. A uniform local L2 bound C for its genuine positive
difference quotients in every unit direction produces an actual L2 field H of
continuous linear operators. On the original open set H satisfies the native
weak derivative identity for every direction, every output vector and every
smooth compact scalar test. The operator-norm L2 bound is the explicit coarse
constant (dimension squared) times C. Neither a derivative, convergence,
representation, regularity, nor a PDE premise is supplied. The native volume,
inner product and norm are unchanged. Dimension zero is included.

Choose the native finite orthonormal basis. Projection onto each output basis
vector contracts the actual vector quotient norm. The scalar difference-quotient
criterion supplies a genuine L2 derivative for each input/output component.
Their finite sum of native rank-one operators defines H, and Minkowski gives the
dimension-squared bound. For an arbitrary compact test, both the original field
times its test differential and the new operator times the test are integrable
operator-valued functions. Component integration by parts identifies their
Bochner integrals on the orthonormal basis; extensionality then gives all
input/output directions without a supplied limit.

Source role: the standard finite-component vector Sobolev difference-quotient
criterion, used to extract the actual weak Hessian after interior elliptic
quotient estimates in the geometric regularity supporting Gu–Yau,
`critical-points.pdf`, Theorem 1.2.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
namespace CriticalPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem scalar_component_bound {G : E → E} (hG : MemLp G 2 volume)
    (Ω : TopologicalSpace.Opens E) (v w : E) (hw : ‖w‖ = 1) (t C : ℝ)
    (hb : eLpNorm (fun x ↦ t⁻¹ • (G (x + t • v) - G x)) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal C) :
    eLpNorm (fun x ↦ t⁻¹ * (inner ℝ (G (x + t • v)) w - inner ℝ (G x) w))
      2 (volume.restrict Ω) ≤ ENNReal.ofReal C := by
  have hq : MemLp (fun x ↦ t⁻¹ • (G (x + t • v) - G x)) 2 volume := by
    simpa only [Function.comp_def, Pi.sub_def, Pi.smul_def] using
      ((hG.comp_measurePreserving (measurePreserving_add_right volume (t • v))).sub hG).const_smul t⁻¹
  have heq : (fun x ↦ t⁻¹ * (inner ℝ (G (x + t • v)) w - inner ℝ (G x) w)) =
      fun x ↦ inner ℝ (t⁻¹ • (G (x + t • v) - G x)) w := by
    funext x
    rw [real_inner_smul_left, inner_sub_left]
  rw [heq]
  refine (eLpNorm_mono ((hq.restrict (Ω : Set E)).inner_const w).aestronglyMeasurable ?_).trans hb
  intro x
  simpa only [hw, mul_one] using norm_inner_le_norm (t⁻¹ • (G (x + t • v) - G x)) w

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem rankOne_field_memLp {μ : Measure E} (d : Lp ℝ 2 μ) (a b : E) :
    MemLp (fun x ↦ d x • InnerProductSpace.rankOne ℝ a b) 2 μ := by
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (InnerProductSpace.rankOne ℝ a b)).comp_memLp d

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem rankOne_field_bound {μ : Measure E} (d : Lp ℝ 2 μ) (a b : E)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {C : ℝ} (hd : ‖d‖ ≤ C) :
    eLpNorm (fun x ↦ d x • InnerProductSpace.rankOne ℝ a b) 2 μ ≤ ENNReal.ofReal C := by
  calc
    _ ≤ eLpNorm d 2 μ := eLpNorm_mono (rankOne_field_memLp d a b).aestronglyMeasurable
      (fun x ↦ by simp [norm_smul, InnerProductSpace.norm_rankOne, ha, hb])
    _ = ENNReal.ofReal ‖d‖ := by rw [← Lp.enorm_def, ofReal_norm]
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hd

/-- Genuine local vector quotient bounds yield an actual L2 weak derivative operator. -/
theorem exists_L2_weak_derivative_operator_of_difference_bound
    {Ω : TopologicalSpace.Opens E} {G : E → E}
    (hG : Integrable G volume) (hG2 : MemLp G 2 volume)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hbound : ∀ v : E, ‖v‖ = 1 → ∀ t : ℝ, 0 < t → t < ε →
      eLpNorm (fun x ↦ t⁻¹ • (G (x + t • v) - G x)) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal C) :
    ∃ H : E → (E →L[ℝ] E), MemLp H 2 (volume.restrict Ω) ∧
      eLpNorm H 2 (volume.restrict Ω) ≤ ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ 2 * C) ∧
      ∀ (v w : E) (ψ : TestFunction Ω ℝ ⊤),
        (∫ x in Ω, inner ℝ (G x) w * fderiv ℝ (ψ : E → ℝ) x v) =
          -(∫ x in Ω, inner ℝ (H x v) w * ψ x) := by
  let b := stdOrthonormalBasis ℝ E
  let I := Fin (Module.finrank ℝ E)
  have hex (i j : I) : ∃ d : Lp ℝ 2 (volume.restrict Ω), ‖d‖ ≤ C ∧
      ∀ ψ : TestFunction Ω ℝ ⊤,
        (∫ x in Ω, inner ℝ (G x) (b i) * fderiv ℝ (ψ : E → ℝ) x (b j)) =
          -(∫ x in Ω, d x * ψ x) := by
    apply exists_L2_weak_derivative_of_difference_bound (hG.inner_const (b i))
      (hG2.inner_const (b i)) (b j) hε hC
    intro t ht htε
    exact scalar_component_bound hG2 Ω (b j) (b i) (b.norm_eq_one i) t C
      (hbound (b j) (b.norm_eq_one j) t ht htε)
  choose d hd hid using hex
  let H : E → (E →L[ℝ] E) := fun x ↦
    ∑ ij : I × I, d ij.1 ij.2 x • InnerProductSpace.rankOne ℝ (b ij.1) (b ij.2)
  have hH : MemLp H 2 (volume.restrict Ω) := by
    exact memLp_finsetSum (p := (2 : ENNReal)) (μ := volume.restrict Ω)
      (f := fun ij : I × I ↦ fun x ↦ d ij.1 ij.2 x •
        InnerProductSpace.rankOne ℝ (b ij.1) (b ij.2)) Finset.univ
      (fun ij _ ↦ rankOne_field_memLp (d ij.1 ij.2) (b ij.1) (b ij.2))
  have hHb : eLpNorm H 2 (volume.restrict Ω) ≤
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ 2 * C) := by
    calc
      _ ≤ ∑ ij : I × I, eLpNorm (fun x ↦ d ij.1 ij.2 x •
          InnerProductSpace.rankOne ℝ (b ij.1) (b ij.2)) 2 (volume.restrict Ω) := by
        have hsumeq : H = ∑ ij : I × I, (fun x ↦ d ij.1 ij.2 x •
            InnerProductSpace.rankOne ℝ (b ij.1) (b ij.2)) := by
          funext x
          simp only [H, Finset.sum_apply]
        rw [hsumeq]
        exact
          (eLpNorm_sum_le (p := (2 : ENNReal)) (μ := volume.restrict Ω)
            (f := fun ij : I × I ↦ fun x ↦ d ij.1 ij.2 x •
              InnerProductSpace.rankOne ℝ (b ij.1) (b ij.2)) (s := Finset.univ) (by norm_num))
      _ ≤ ∑ _ij : I × I, ENNReal.ofReal C := Finset.sum_le_sum fun ij _ ↦
        rankOne_field_bound (d ij.1 ij.2) _ _ (b.norm_eq_one _) (b.norm_eq_one _) (hd _ _)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          I, nsmul_eq_mul, Nat.cast_mul, pow_two]
        rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
          ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        simp
  have hHentry (x : E) (i j : I) : inner ℝ (H x (b j)) (b i) = d i j x := by
    simp [H, Fintype.sum_prod_type, InnerProductSpace.rankOne_apply,
      sum_inner, inner_smul_left, b.inner_eq_ite]
  refine ⟨H, hH, hHb, ?_⟩
  intro v w ψ
  let L : E → (E →L[ℝ] E) := fun x ↦ (fderiv ℝ (ψ : E → ℝ) x).smulRight (G x)
  let R : E → (E →L[ℝ] E) := fun x ↦ ψ x • H x
  have hDc : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (ψ : E → ℝ)) :=
    ψ.contDiff.fderiv_right (by simp)
  have hD : Continuous (fderiv ℝ (ψ : E → ℝ)) := hDc.continuous
  obtain ⟨B, hB⟩ := (ψ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hD
  have hL : Integrable L (volume.restrict Ω) := by
    exact ((ContinuousLinearMap.smulRightL ℝ E E).integrable_of_bilin_of_bdd_left B
      hD.aestronglyMeasurable (Filter.Eventually.of_forall hB) hG).restrict
  have hR : Integrable R (volume.restrict Ω) := by
    have hψ : MemLp (ψ : E → ℝ) 2 (volume.restrict Ω) :=
      ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
    exact memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 1 hψ hH)
  have hLeval (v' w' : E) : inner ℝ ((∫ x in Ω, L x) v') w' =
      ∫ x in Ω, inner ℝ (G x) w' * fderiv ℝ (ψ : E → ℝ) x v' := by
    rw [ContinuousLinearMap.integral_apply hL]
    rw [real_inner_comm, ← integral_inner (hL.apply_continuousLinearMap v') w']
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [L, ContinuousLinearMap.smulRight_apply, inner_smul_right, real_inner_comm, mul_comm]
  have hReval (v' w' : E) : inner ℝ ((∫ x in Ω, R x) v') w' =
      ∫ x in Ω, inner ℝ (H x v') w' * ψ x := by
    rw [ContinuousLinearMap.integral_apply hR]
    rw [real_inner_comm, ← integral_inner (hR.apply_continuousLinearMap v') w']
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [R, smul_apply, inner_smul_right, real_inner_comm, mul_comm]
  have hLR : (∫ x in Ω, L x) = -(∫ x in Ω, R x) := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro j
    apply InnerProductSpace.ext_inner_right_basis b.toBasis
    intro i
    change inner ℝ ((∫ x in Ω, L x) (b j)) (b i) =
      inner ℝ (-((∫ x in Ω, R x) (b j))) (b i)
    rw [inner_neg_left, hLeval, hReval]
    simpa only [hHentry] using hid i j ψ
  rw [← hLeval v w, hLR, neg_apply, inner_neg_left, hReval]

end CriticalPoint
