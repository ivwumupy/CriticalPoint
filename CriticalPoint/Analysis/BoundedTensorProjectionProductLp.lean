module

public import CriticalPoint.Analysis.BoundedTensorProjectionProduct

/-!
# All-exponent weak derivative of the bounded tensor projection product

On a finite-volume open subset of the native `Plane`, let `v` belong to every
finite Lq, with one genuine weak gradient `G` in every Lp for `1 < p < 2`.
Let `A` be an a.e. strongly measurable field in a finite-dimensional real normed
space, with genuine operator-valued L2 weak derivative `K`. If
`B = (1 + v²) • A` a.e. is uniformly bounded, then the same field
`H = (1 + v²) • K + ((2*v) • toDual G).smulRight A` is a weak derivative of `B`,
and `B` and `H` belong to Lp for every `1 < p < 2`. The identities quantify over
all continuous scalar linear functionals, directions and smooth compact tests.
The given target norm and native planar Lebesgue measure are retained.

The fixed-exponent `bounded_tensor_projection_product_weak_derivative` supplies
the genuine weak identity at exponent 3/2. For each `p`, set `r = 2*p/(2-p)` so
that `1/p = 1/r + 1/2`. Hölder puts `v²` in Lr and `(1 + v²) • K` in Lp.
The bound on `B` and `2*abs(v) ≤ 1 + v²` bound `(2*v) • A` in L∞. Applying the
continuous bilinear `smulRightL` to `toDual G` and this bounded field puts the
second summand in Lp. The duality map acts only on the native plane, and the
same explicit derivative field works for all exponents.

Source: Gu–Yau, `critical-points.pdf`, Proposition 4.4, p.14, differentiation of
(4.2) and the following Hölder estimate. This is the local analytic ingredient
for the all-exponent projection-limit assembly, which supplies the geometric
localization, Levi-Civita operators and original Riemannian volume.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CriticalPoint

/-- The bounded product `(1 + v²) • A` has one genuine operator-valued weak
derivative in every Lp for `1 < p < 2`, with the given target norm. -/
public theorem bounded_tensor_projection_product_weak_derivative_all_exponents
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : TopologicalSpace.Opens Plane}
    [IsFiniteMeasure ((volume : Measure Plane).restrict (Ω : Set Plane))]
    {v : Plane → ℝ} {G : Plane → Plane} {A B : Plane → E}
    {K : Plane → Plane →L[ℝ] E}
    (hv : ∀ q : ℝ, 1 ≤ q → MemLp v (ENNReal.ofReal q) (volume.restrict (Ω : Set Plane)))
    (hG : ∀ p : ℝ, 1 < p → p < 2 →
      MemLp G (ENNReal.ofReal p) (volume.restrict (Ω : Set Plane)))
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
    (∀ p : ℝ, 1 < p → p < 2 →
      MemLp B (ENNReal.ofReal p) (volume.restrict (Ω : Set Plane)) ∧
      MemLp H (ENNReal.ofReal p) (volume.restrict (Ω : Set Plane))) ∧
    (∀ (ell : E →L[ℝ] ℝ) (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (B z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (H z a) * ψ z)) := by
  let μ := (volume : Measure Plane).restrict (Ω : Set Plane)
  let H : Plane → Plane →L[ℝ] E := fun z ↦
    (1 + v z ^ 2) • K z +
      ((2 * v z) • InnerProductSpace.toDual ℝ Plane (G z)).smulRight (A z)
  have hv12 : MemLp v 12 μ := by simpa using hv 12 (by norm_num)
  have hG32 : MemLp G (3 / 2) μ := by
    simpa only [μ, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat] using hG (3 / 2) (by norm_num) (by norm_num)
  obtain ⟨hB32, _, hweak⟩ := bounded_tensor_projection_product_weak_derivative
    hv12 hG32 hA hK hgradv hgradA hR hB hformula
  refine ⟨?_, hweak⟩
  intro p hp hp2
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd0 : 0 < 2 - p := sub_pos.mpr hp2
  let r : ℝ := 2 * p / (2 - p)
  have hr : 0 < r := div_pos (by positivity) hd0
  have hr1 : 1 ≤ r := by
    apply (le_div_iff₀ hd0).mpr
    linarith
  have htwo : 0 < 2 * r := by positivity
  let : ENNReal.HolderTriple (ENNReal.ofReal (2 * r))
      (ENNReal.ofReal (2 * r)) (ENNReal.ofReal r) := by
    apply ENNReal.HolderTriple.of_toReal
    simp only [ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal htwo.le]
    constructor
    · field_simp
      ring
    · exact htwo
    · exact htwo
  let : ENNReal.HolderTriple (ENNReal.ofReal r) 2 (ENNReal.ofReal p) := by
    apply ENNReal.HolderTriple.of_toReal
    simp only [ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_ofNat]
    constructor
    · dsimp [r]
      field_simp
      ring
    · exact hr
    · norm_num
  have hv2 : MemLp (fun z ↦ v z ^ 2) (ENNReal.ofReal r) μ := by
    simpa only [pow_two] using (hv (2 * r) (by linarith)).fun_mul
      (hv (2 * r) (by linarith))
  have hF : MemLp (fun z ↦ 1 + v z ^ 2) (ENNReal.ofReal r) μ :=
    (memLp_const 1).add hv2
  have htwoB : ∀ᵐ z ∂μ, ‖(2 * v z) • A z‖ ≤ R := by
    filter_upwards [hB, hformula] with z hb hf
    have hFpos : 0 ≤ 1 + v z ^ 2 := by positivity
    have hFA : (1 + v z ^ 2) * ‖A z‖ ≤ R := by
      simpa only [hf, norm_smul, Real.norm_eq_abs, abs_of_nonneg hFpos] using hb
    have hratio : 2 * |v z| ≤ 1 + v z ^ 2 := by
      nlinarith [sq_nonneg (|v z| - 1), sq_abs (v z)]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)).trans hFA
  have htwoLp : MemLp (fun z ↦ (2 * v z) • A z) ⊤ μ :=
    memLp_top_of_bound ((hv12.aestronglyMeasurable.const_mul 2).smul hA) R htwoB
  have hdual : MemLp (fun z ↦ InnerProductSpace.toDual ℝ Plane (G z))
      (ENNReal.ofReal p) μ :=
    (InnerProductSpace.toDual ℝ Plane).toContinuousLinearMap.comp_memLp' (hG p hp hp2)
  have hsecond : MemLp
      (fun z ↦ ((2 * v z) • InnerProductSpace.toDual ℝ Plane (G z)).smulRight (A z))
      (ENNReal.ofReal p) μ := by
    refine MemLp.ae_eq ?_ ((ContinuousLinearMap.smulRightL ℝ Plane E).memLp_of_bilin
      (ENNReal.ofReal p) hdual htwoLp)
    filter_upwards [] with z
    ext a
    change (InnerProductSpace.toDual ℝ Plane (G z) a) • ((2 * v z) • A z) =
      (((2 * v z) • InnerProductSpace.toDual ℝ Plane (G z)) a) • A z
    rw [smul_apply, smul_eq_mul, smul_smul, mul_comm]
  exact ⟨MemLp.of_bound hB32.aestronglyMeasurable R hB, (hF.smul hK).add hsecond⟩

end CriticalPoint
