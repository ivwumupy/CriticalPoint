module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import CriticalPoint.Analysis.WeakHessianSymmetry
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiate the genuine local elliptic weak equation

Let u, its actual weak gradient G, the actual weak derivative H of G, and the
source f be L2 on an open subset of a finite-dimensional real Hilbert space,
with its canonical Lebesgue volume. For a smooth operator coefficient A, the
original native compact-test equation div(A G) = -f can be differentiated in
any fixed direction v when the original source has the supplied actual weak
derivative f_v. The original Hessian is almost everywhere symmetric by the
proved mixed-test derivative theorem, so the scalar component <G,v> has actual
weak gradient H v. Its genuine differentiated weak equation has the literal
L2 source f_v + sum_k <(D(DA[v])[e_k]) G + DA[v](H e_k), e_k>, for the native
orthonormal basis. The sign of this commutator trace is positive. No symmetry,
classical derivative of u/G/H, differentiated equation, smooth representative,
or product rule for weak fields is assumed.

All coefficient bounds are finite real bounds on the actual A, DA[v], and
D(DA[v]) on the original open set. In applications they follow from smoothness
on a larger region and restriction to a compact interior ball. Smoothness on
the open set, rather than only C2, keeps coefficient-weighted tests genuinely
C∞ without requiring an unproved extension to finite-smooth test classes.
Ellipticity is not needed to differentiate an already established weak equation.

The proof expands vector tests in a fixed finite orthonormal basis, deriving
vector integration by parts from the original scalar pairings. Multiplying a
compact scalar test by a locally smooth coefficient produces a genuine global
smooth compact test, since the product vanishes near every point outside the
open set. Native smooth product differentiation gives the actual coefficient
product identity. Apply the original PDE to a true directional derivative of
the test and commute its smooth mixed derivatives to obtain the differentiated
flux equation. Apply the same product identity to each basis direction of the
commutator flux; its finite trace is L2 by the actual G/H memberships and finite
coefficient bounds. Original L2 and compact-test L2 justify every integral split.

The cohesive scalar product theorem is public for the finite-order weak-jet
bootstrap. The eigen-source companion derives the actual weak derivative of
lambda*rho*u, namely lambda*((D_v rho)*u + rho*<G,v>), and its L2 membership
from the original scalar weak-gradient equation, not from an assumed source
product rule. Source: the standard differentiated divergence equation in the
local elliptic regularity behind Gu–Yau, `critical-points.pdf`, Theorems 3.6 and
1.2. This module asserts the differentiated equation, not higher regularity.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace CriticalPoint
namespace EllipticWeakEquationDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem compact_smul_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens E} {B : E → F}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (U : Set E)) (ψ : TestFunction U ℝ ⊤) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ψ x • B x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ (U : Set E)
  · exact ψ.contDiff.contDiffAt.smul ((hB x hx).contDiffAt (U.isOpen.mem_nhds hx))
  · have hxs : x ∉ tsupport (ψ : E → ℝ) := fun hs ↦ hx (ψ.tsupport_subset hs)
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (ψ : E → ℝ)).isOpen_compl.mem_nhds hxs] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

private theorem memLp_apply {U : TopologicalSpace.Opens E} {H : E → E →L[ℝ] E}
    (hH : MemLp H 2 (volume.restrict (U : Set E))) (v : E) :
    MemLp (fun x ↦ H x v) 2 (volume.restrict (U : Set E)) := by
  apply hH.of_le_mul (hH.aestronglyMeasurable.apply_continuousLinearMap v)
  filter_upwards [] with x
  simpa only [mul_comm] using (H x).le_opNorm v

private theorem test_inner_integrable {U : TopologicalSpace.Opens E}
    {X : E → E} (hX : MemLp X 2 (volume.restrict (U : Set E)))
    (w : E) (ψ : TestFunction U ℝ ⊤) :
    Integrable (fun x ↦ inner ℝ (X x) w * ψ x) (volume.restrict (U : Set E)) :=
  (hX.inner_const w).integrable_mul
    (ψ.continuous.memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞)) ψ.hasCompactSupport)

private theorem vector_test_weak_derivative {U : TopologicalSpace.Opens E}
    {X Y : E → E} (hX : MemLp X 2 (volume.restrict (U : Set E)))
    (hY : MemLp Y 2 (volume.restrict (U : Set E))) (v : E)
    (hweak : ∀ (w : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set E), inner ℝ (X x) w * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in (U : Set E), inner ℝ (Y x) w * ψ x))
    (Φ : TestFunction U E ⊤) :
    (∫ x in (U : Set E), inner ℝ (X x) (fderiv ℝ (Φ : E → E) x v)) =
      -(∫ x in (U : Set E), inner ℝ (Y x) (Φ x)) := by
  let b := stdOrthonormalBasis ℝ E
  let φ (i : Fin (Module.finrank ℝ E)) : TestFunction U ℝ ⊤ :=
    TestFunction.postcompCLM (innerSL ℝ (b i)) Φ
  have hφ (i : Fin (Module.finrank ℝ E)) (x : E) : φ i x = inner ℝ (b i) (Φ x) := rfl
  have hdφ (i : Fin (Module.finrank ℝ E)) (x : E) :
      fderiv ℝ (φ i : E → ℝ) x v = inner ℝ (b i) (fderiv ℝ (Φ : E → E) x v) := by
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
      (((innerSL ℝ (b i)).hasFDerivAt.comp x
        (Φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv)
  have hLI (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ inner ℝ (X x) (b i) * fderiv ℝ (φ i : E → ℝ) x v)
        (volume.restrict (U : Set E)) := by
    let dφ : TestFunction U ℝ ⊤ := TestFunction.lineDerivCLM ℝ v (φ i)
    simpa only [dφ, TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply,
      top_add, le_top, ite_true] using test_inner_integrable hX (b i) dφ
  have hRI (i : Fin (Module.finrank ℝ E)) := test_inner_integrable hY (b i) (φ i)
  calc
    _ = ∫ x in (U : Set E), ∑ i, inner ℝ (X x) (b i) * fderiv ℝ (φ i : E → ℝ) x v := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [hdφ]
      exact (b.sum_inner_mul_inner _ _).symm
    _ = ∑ i, ∫ x in (U : Set E), inner ℝ (X x) (b i) * fderiv ℝ (φ i : E → ℝ) x v :=
      integral_finsetSum _ (fun i _ ↦ hLI i)
    _ = ∑ i, -(∫ x in (U : Set E), inner ℝ (Y x) (b i) * φ i x) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hweak (b i) (φ i)
    _ = -(∫ x in (U : Set E), ∑ i, inner ℝ (Y x) (b i) * φ i x) := by
      rw [integral_finsetSum _ (fun i _ ↦ hRI i), Finset.sum_neg_distrib]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [hφ]
      exact b.sum_inner_mul_inner _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem smooth_directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens E} {B : E → F}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (U : Set E)) (v : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ B x v) (U : Set E) := by
  intro x hx
  exact (((hB x hx).contDiffAt (U.isOpen.mem_nhds hx)).fderiv_right (by simp)).clm_apply
    contDiffAt_const |>.contDiffWithinAt

private noncomputable def coefficient_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens E} {B : E → F}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (U : Set E)) (ψ : TestFunction U ℝ ⊤) :
    TestFunction U F ⊤ :=
  ⟨(fun x ↦ ψ x • B x), compact_smul_contDiff hB ψ,
    ψ.hasCompactSupport.smul_right, (tsupport_smul_subset_left _ _).trans ψ.tsupport_subset⟩

private theorem memLp_inner {U : TopologicalSpace.Opens E} {X Y : E → E}
    (hX : MemLp X 2 (volume.restrict (U : Set E)))
    (hY : MemLp Y 2 (volume.restrict (U : Set E))) :
    Integrable (fun x ↦ inner ℝ (X x) (Y x)) (volume.restrict (U : Set E)) :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hX hY)

private theorem coefficient_integrable {U : TopologicalSpace.Opens E} {X B : E → E}
    (hX : MemLp X 2 (volume.restrict (U : Set E)))
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (U : Set E)) (ψ : TestFunction U ℝ ⊤) :
    Integrable (fun x ↦ inner ℝ (X x) (B x) * ψ x) (volume.restrict (U : Set E)) := by
  let Φ := coefficient_test hB ψ
  have hi := memLp_inner hX
    (Φ.continuous.memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞)) Φ.hasCompactSupport)
  change Integrable (fun x ↦ inner ℝ (X x) (ψ x • B x)) _ at hi
  simpa only [real_inner_smul_right, mul_comm] using hi

private theorem weak_coefficient_product {U : TopologicalSpace.Opens E}
    {X Y B : E → E} (hX : MemLp X 2 (volume.restrict (U : Set E)))
    (hY : MemLp Y 2 (volume.restrict (U : Set E))) (v : E)
    (hweak : ∀ (w : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set E), inner ℝ (X x) w * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in (U : Set E), inner ℝ (Y x) w * ψ x))
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (U : Set E)) (ψ : TestFunction U ℝ ⊤) :
    (∫ x in (U : Set E), inner ℝ (X x) (B x) * fderiv ℝ (ψ : E → ℝ) x v) =
      -(∫ x in (U : Set E),
        (inner ℝ (Y x) (B x) + inner ℝ (X x) (fderiv ℝ B x v)) * ψ x) := by
  let Φ := coefficient_test hB ψ
  let dψ : TestFunction U ℝ ⊤ := TestFunction.lineDerivCLM ℝ v ψ
  have hdψ (x : E) : dψ x = fderiv ℝ (ψ : E → ℝ) x v := by
    simp only [dψ, TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply,
      top_add, le_top, ite_true]
  have hdΦ (x : E) (hx : x ∈ (U : Set E)) :
      fderiv ℝ (Φ : E → E) x v =
        (fderiv ℝ (ψ : E → ℝ) x v) • B x + ψ x • fderiv ℝ B x v := by
    change fderiv ℝ (fun x ↦ ψ x • B x) x v = _
    simpa only [add_apply, smul_apply, Pi.smul_def',
      ContinuousLinearMap.smulRight_apply, add_comm] using
      congrArg (fun L : E →L[ℝ] E ↦ L v)
        (((ψ.contDiff.differentiable (by simp) x).hasFDerivAt.smul
          (((hB x hx).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt
            (by simp)).hasFDerivAt).fderiv)
  have hleft : Integrable
      (fun x ↦ inner ℝ (X x) (B x) * fderiv ℝ (ψ : E → ℝ) x v)
      (volume.restrict (U : Set E)) := by
    simpa only [hdψ] using coefficient_integrable hX hB dψ
  have hright := coefficient_integrable hY hB ψ
  have hcomm := coefficient_integrable hX (smooth_directional hB v) ψ
  have htest := vector_test_weak_derivative hX hY v hweak Φ
  have hexpand : (∫ x in (U : Set E), inner ℝ (X x) (fderiv ℝ (Φ : E → E) x v)) =
      (∫ x in (U : Set E), inner ℝ (X x) (B x) * fderiv ℝ (ψ : E → ℝ) x v) +
      ∫ x in (U : Set E), inner ℝ (X x) (fderiv ℝ B x v) * ψ x := by
    rw [← integral_add hleft hcomm]
    apply setIntegral_congr_fun U.isOpen.measurableSet
    intro x hx
    change inner ℝ (X x) (fderiv ℝ (Φ : E → E) x v) = _
    rw [hdΦ x hx, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have hΦval (x : E) : inner ℝ (Y x) (Φ x) = inner ℝ (Y x) (B x) * ψ x := by
    change inner ℝ (Y x) (ψ x • B x) = _
    rw [real_inner_smul_right, mul_comm]
  rw [hexpand] at htest
  simp only [hΦval] at htest
  rw [show (fun x ↦ (inner ℝ (Y x) (B x) + inner ℝ (X x) (fderiv ℝ B x v)) * ψ x) =
    (fun x ↦ inner ℝ (Y x) (B x) * ψ x + inner ℝ (X x) (fderiv ℝ B x v) * ψ x) by
      funext x; ring, integral_add hright hcomm]
  linarith

private noncomputable def adjoint_eval (w : E) : (E →L[ℝ] E) →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ E w).comp
    (ContinuousLinearMap.adjoint : (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem weak_operator_product {U : TopologicalSpace.Opens E}
    {X Y : E → E} {A : E → E →L[ℝ] E}
    (hX : MemLp X 2 (volume.restrict (U : Set E)))
    (hY : MemLp Y 2 (volume.restrict (U : Set E))) (v : E)
    (hweak : ∀ (w : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set E), inner ℝ (X x) w * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in (U : Set E), inner ℝ (Y x) w * ψ x))
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A (U : Set E)) (w : E) (ψ : TestFunction U ℝ ⊤) :
    (∫ x in (U : Set E), inner ℝ (A x (X x)) w * fderiv ℝ (ψ : E → ℝ) x v) =
      -(∫ x in (U : Set E),
        inner ℝ (A x (Y x) + fderiv ℝ A x v (X x)) w * ψ x) := by
  let L := adjoint_eval w
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ L (A x)) (U : Set E) :=
    L.contDiff.comp_contDiffOn hA
  have hdB (x : E) (hx : x ∈ (U : Set E)) :
      fderiv ℝ (fun x ↦ L (A x)) x v = L (fderiv ℝ A x v) := by
    simpa only [ContinuousLinearMap.comp_apply, Function.comp_def] using
      congrArg (fun C : E →L[ℝ] E ↦ C v)
        ((L.hasFDerivAt.comp x
          (((hA x hx).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt
            (by simp)).hasFDerivAt).fderiv)
  have htest := weak_coefficient_product hX hY v hweak hB ψ
  have hleft (x : E) : inner ℝ (X x) (L (A x)) = inner ℝ (A x (X x)) w :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  have hright (x : E) (hx : x ∈ (U : Set E)) :
      (inner ℝ (Y x) (L (A x)) + inner ℝ (X x) (fderiv ℝ (fun x ↦ L (A x)) x v)) * ψ x =
        inner ℝ (A x (Y x) + fderiv ℝ A x v (X x)) w * ψ x := by
    rw [hdB x hx, inner_add_left]
    simp only [show ∀ C : E →L[ℝ] E, L C = C.adjoint w from fun _ ↦ rfl,
      ContinuousLinearMap.adjoint_inner_right]
  simp only [hleft] at htest
  rw [htest]
  congr 1
  exact setIntegral_congr_fun U.isOpen.measurableSet hright

private theorem memLp_operator_mul {U : TopologicalSpace.Opens E}
    {X : E → E} {A : E → E →L[ℝ] E}
    (hX : MemLp X 2 (volume.restrict (U : Set E)))
    (hA : ContinuousOn A (U : Set E)) {C : ℝ} (hC : ∀ x ∈ (U : Set E), ‖A x‖ ≤ C) :
    MemLp (fun x ↦ A x (X x)) 2 (volume.restrict (U : Set E)) := by
  have hm : AEStronglyMeasurable (fun x ↦ A x (X x)) (volume.restrict (U : Set E)) :=
    (ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ E)).aestronglyMeasurable_comp₂
      (hA.aestronglyMeasurable U.isOpen.measurableSet) hX.aestronglyMeasurable
  apply hX.of_le_mul hm
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
  exact (A x).le_opNorm (X x) |>.trans
    (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))

private noncomputable def gradient_test {U : TopologicalSpace.Opens E}
    (ψ : TestFunction U ℝ ⊤) : TestFunction U E ⊤ :=
  TestFunction.postcompCLM
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    (TestFunction.fderivCLM ℝ ⊤ ⊤ ψ)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_test_coe {U : TopologicalSpace.Opens E}
    (ψ : TestFunction U ℝ ⊤) : (gradient_test ψ : E → E) =
      fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x) := by
  funext x
  simp only [gradient_test, TestFunction.postcompCLM_apply, Function.comp_apply]
  rw [TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem line_test_coe {U : TopologicalSpace.Opens E}
    (ψ : TestFunction U ℝ ⊤) (v : E) :
    (TestFunction.lineDerivCLM (k := ⊤) ℝ v ψ : E → ℝ) =
      fun x ↦ fderiv ℝ (ψ : E → ℝ) x v := by
  funext x
  rw [TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_test_directional {U : TopologicalSpace.Opens E}
    (ψ : TestFunction U ℝ ⊤) (v x : E) :
    (gradient_test (TestFunction.lineDerivCLM (k := ⊤) ℝ v ψ)) x =
      fderiv ℝ (gradient_test ψ : E → E) x v := by
  let R := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : DifferentiableAt ℝ (fderiv ℝ (ψ : E → ℝ)) x :=
    (ψ.contDiff.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  have hR := (R.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have hsnd : (fderiv ℝ (fderiv ℝ (ψ : E → ℝ)) x).flip v =
      fderiv ℝ (fderiv ℝ (ψ : E → ℝ)) x v := by
    ext w
    exact (ψ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp) :
      IsSymmSndFDerivAt ℝ (ψ : E → ℝ) x) w v
  rw [gradient_test_coe, line_test_coe, gradient_test_coe]
  change R (fderiv ℝ (fun y ↦ fderiv ℝ (ψ : E → ℝ) y v) x) = _
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  rw [hsnd]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  change R (fderiv ℝ (fderiv ℝ (ψ : E → ℝ)) x v) =
    fderiv ℝ (fun x ↦ R (fderiv ℝ (ψ : E → ℝ) x)) x v
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using
    (congrArg (fun C : E →L[ℝ] E ↦ C v) hR).symm

private theorem differentiated_flux_equation {U : TopologicalSpace.Opens E}
    {X Y : E → E} {f fv : E → ℝ}
    (hX : MemLp X 2 (volume.restrict (U : Set E)))
    (hY : MemLp Y 2 (volume.restrict (U : Set E))) (v : E)
    (hweak : ∀ (w : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set E), inner ℝ (X x) w * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in (U : Set E), inner ℝ (Y x) w * ψ x))
    (hpde : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in (U : Set E), inner ℝ (X x)
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x in (U : Set E), f x * ψ x)
    (hfweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in (U : Set E), f x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in (U : Set E), fv x * ψ x)) :
    ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in (U : Set E), inner ℝ (Y x)
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x in (U : Set E), fv x * ψ x := by
  intro ψ
  have htest := vector_test_weak_derivative hX hY v hweak (gradient_test ψ)
  have hp := hpde (TestFunction.lineDerivCLM (k := ⊤) ℝ v ψ)
  have hgrad (x : E) :
      (InnerProductSpace.toDual ℝ E).symm
          (fderiv ℝ (TestFunction.lineDerivCLM (k := ⊤) ℝ v ψ : E → ℝ) x) =
        fderiv ℝ (gradient_test ψ : E → E) x v := by
    rw [← gradient_test_directional ψ v x]
    exact congrFun (gradient_test_coe _) x |>.symm
  simp_rw [hgrad] at hp
  rw [line_test_coe] at hp
  rw [hfweak ψ, htest] at hp
  simpa only [gradient_test_coe] using neg_injective hp

private theorem weak_divergence_operator_product {U : TopologicalSpace.Opens E}
    {G : E → E} {H : E → E →L[ℝ] E} {C : E → E →L[ℝ] E}
    (hG : MemLp G 2 (volume.restrict (U : Set E)))
    (hH : MemLp H 2 (volume.restrict (U : Set E)))
    (hHweak : ∀ (v w : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set E), inner ℝ (G x) w * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in (U : Set E), inner ℝ (H x v) w * ψ x))
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) C (U : Set E))
    (hC0 : ∃ B : ℝ, ∀ x ∈ (U : Set E), ‖C x‖ ≤ B)
    (hC1 : ∃ B : ℝ, ∀ x ∈ (U : Set E), ‖fderiv ℝ C x‖ ≤ B) :
    let b := stdOrthonormalBasis ℝ E
    let J := fun x ↦ ∑ k, inner ℝ
      (fderiv ℝ C x (b k) (G x) + C x (H x (b k))) (b k)
    MemLp J 2 (volume.restrict (U : Set E)) ∧
      ∀ ψ : TestFunction U ℝ ⊤,
        (∫ x in (U : Set E), inner ℝ (C x (G x))
          ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
            -(∫ x in (U : Set E), J x * ψ x) := by
  classical
  dsimp only
  let b := stdOrthonormalBasis ℝ E
  let j (k : Fin (Module.finrank ℝ E)) := fun x ↦ inner ℝ
    (fderiv ℝ C x (b k) (G x) + C x (H x (b k))) (b k)
  obtain ⟨B0, hB0⟩ := hC0
  obtain ⟨B1, hB1⟩ := hC1
  have hCG := memLp_operator_mul hG hC.continuousOn hB0
  have hj (k : Fin (Module.finrank ℝ E)) : MemLp (j k) 2 (volume.restrict (U : Set E)) := by
    have hD : ∀ x ∈ (U : Set E), ‖fderiv ℝ C x (b k)‖ ≤ B1 * ‖b k‖ := by
      intro x hx
      exact (fderiv ℝ C x).le_opNorm (b k) |>.trans
        (mul_le_mul_of_nonneg_right (hB1 x hx) (norm_nonneg _))
    exact ((memLp_operator_mul hG (smooth_directional hC (b k)).continuousOn hD).add
      (memLp_operator_mul (memLp_apply hH (b k)) hC.continuousOn hB0)).inner_const (b k)
  have hJ : MemLp (fun x ↦ ∑ k, j k x) 2 (volume.restrict (U : Set E)) :=
    memLp_finsetSum _ (fun k _ ↦ hj k)
  refine ⟨hJ, ?_⟩
  intro ψ
  let dψ (k : Fin (Module.finrank ℝ E)) : TestFunction U ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ (b k) ψ
  have hdψ (k : Fin (Module.finrank ℝ E)) (x : E) :
      dψ k x = fderiv ℝ (ψ : E → ℝ) x (b k) := congrFun (line_test_coe ψ (b k)) x
  have hLI (k : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ inner ℝ (C x (G x)) (b k) * fderiv ℝ (ψ : E → ℝ) x (b k))
        (volume.restrict (U : Set E)) := by
    simpa only [hdψ] using test_inner_integrable hCG (b k) (dψ k)
  have hRI (k : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ j k x * ψ x) (volume.restrict (U : Set E)) :=
    (hj k).integrable_mul (ψ.continuous.memLp_of_hasCompactSupport
      (p := (2 : ℝ≥0∞)) ψ.hasCompactSupport)
  calc
    _ = ∫ x in (U : Set E), ∑ k, inner ℝ (C x (G x)) (b k) *
        fderiv ℝ (ψ : E → ℝ) x (b k) := by
      apply integral_congr_ae
      filter_upwards [] with x
      have he := b.sum_inner_mul_inner (C x (G x))
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))
      rw [← he]
      apply Finset.sum_congr rfl
      intro k _
      rw [real_inner_comm
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x)) (b k),
        InnerProductSpace.toDual_symm_apply]
    _ = ∑ k, ∫ x in (U : Set E), inner ℝ (C x (G x)) (b k) *
        fderiv ℝ (ψ : E → ℝ) x (b k) := integral_finsetSum _ (fun k _ ↦ hLI k)
    _ = ∑ k, -(∫ x in (U : Set E), j k x * ψ x) := by
      apply Finset.sum_congr rfl
      intro k _
      simpa only [j, add_comm] using
        weak_operator_product hG (memLp_apply hH (b k)) (b k) (hHweak (b k)) hC (b k) ψ
    _ = -(∫ x in (U : Set E), ∑ k, j k x * ψ x) := by
      rw [integral_finsetSum _ (fun k _ ↦ hRI k), Finset.sum_neg_distrib]
    _ = _ := by simp only [Finset.sum_mul, j, b]

end EllipticWeakEquationDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A locally smooth scalar coefficient obeys the genuine weak product rule
when tested against native smooth compact tests; no coefficient bound is needed. -/
public theorem weak_derivative_smooth_mul {U : TopologicalSpace.Opens E}
    {u w c : E → ℝ} (hu : MemLp u 2 (volume.restrict (U : Set E)))
    (hw : MemLp w 2 (volume.restrict (U : Set E))) (v : E)
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in (U : Set E), u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in (U : Set E), w x * ψ x))
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) c (U : Set E)) :
    ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in (U : Set E), (c x * u x) * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in (U : Set E),
          (fderiv ℝ c x v * u x + c x * w x) * ψ x) := by
  intro ψ
  let Φ := EllipticWeakEquationDerivative.coefficient_test hc ψ
  let dc := fun x ↦ fderiv ℝ c x v
  have hdc := EllipticWeakEquationDerivative.smooth_directional hc v
  let dψ : TestFunction U ℝ ⊤ := TestFunction.lineDerivCLM ℝ v ψ
  have hφ (x : E) : Φ x = c x * ψ x := by
    change ψ x • c x = _
    simp only [smul_eq_mul, mul_comm]
  have hdφ (x : E) (hx : x ∈ (U : Set E)) :
      fderiv ℝ (Φ : E → ℝ) x v =
        c x * fderiv ℝ (ψ : E → ℝ) x v + fderiv ℝ c x v * ψ x := by
    change fderiv ℝ (fun x ↦ ψ x • c x) x v = _
    simpa only [Pi.mul_def, add_apply, smul_apply, smul_eq_mul, add_comm, mul_comm] using
      congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
        (((ψ.contDiff.differentiable (by simp) x).hasFDerivAt.mul
          (((hc x hx).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt
            (by simp)).hasFDerivAt).fderiv)
  have hLp (B : E → ℝ) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (U : Set E))
      (κ : TestFunction U ℝ ⊤) :
      MemLp (fun x ↦ B x * κ x) 2 (volume.restrict (U : Set E)) := by
    let φ := EllipticWeakEquationDerivative.coefficient_test hB κ
    have h := φ.continuous.memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞))
      (μ := volume.restrict (U : Set E)) φ.hasCompactSupport
    change MemLp (fun x ↦ κ x • B x) _ _ at h
    simpa only [smul_eq_mul, mul_comm] using h
  have hli : Integrable (fun x ↦ (c x * u x) * fderiv ℝ (ψ : E → ℝ) x v)
      (volume.restrict (U : Set E)) := by
    have h := hu.integrable_mul (hLp c hc dψ)
    change Integrable (fun x ↦ u x * (c x * dψ x)) _ at h
    simp only [dψ, TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)] at h
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  have hci : Integrable (fun x ↦ (fderiv ℝ c x v * u x) * ψ x)
      (volume.restrict (U : Set E)) := by
    simpa only [dc, Pi.mul_def, mul_comm, mul_left_comm, mul_assoc] using
      hu.integrable_mul (hLp dc hdc ψ)
  have hri : Integrable (fun x ↦ (c x * w x) * ψ x)
      (volume.restrict (U : Set E)) := by
    simpa only [Pi.mul_def, mul_comm, mul_left_comm, mul_assoc] using
      hw.integrable_mul (hLp c hc ψ)
  have heq : (∫ x in (U : Set E), u x * fderiv ℝ (Φ : E → ℝ) x v) =
      (∫ x in (U : Set E), (c x * u x) * fderiv ℝ (ψ : E → ℝ) x v) +
        ∫ x in (U : Set E), (fderiv ℝ c x v * u x) * ψ x := by
    rw [← integral_add hli hci]
    apply setIntegral_congr_fun U.isOpen.measurableSet
    intro x hx
    change u x * fderiv ℝ (Φ : E → ℝ) x v = _
    rw [hdφ x hx]
    ring
  have ht := hweak Φ
  rw [heq] at ht
  simp only [hφ] at ht
  have hright : (∫ x in (U : Set E), w x * (c x * ψ x)) =
      ∫ x in (U : Set E), (c x * w x) * ψ x := by
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [hright] at ht
  rw [show (fun x ↦ (fderiv ℝ c x v * u x + c x * w x) * ψ x) =
      (fun x ↦ (fderiv ℝ c x v * u x) * ψ x + (c x * w x) * ψ x) by funext x; ring,
    integral_add hci hri]
  linarith

/-- The actual eigen-source and its literal directional weak derivative are L2,
and the latter satisfies the native test identity derived from the original u/G. -/
public theorem weak_eigen_source_directional_derivative
    {U : TopologicalSpace.Opens E} {u ρ : E → ℝ} {G : E → E}
    (hu : MemLp u 2 (volume.restrict (U : Set E)))
    (hG : MemLp G 2 (volume.restrict (U : Set E)))
    (hgrad : ∀ (v : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set E), u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in (U : Set E), inner ℝ (G x) v * ψ x))
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (U : Set E))
    (hρ0 : ∃ B : ℝ, ∀ x ∈ (U : Set E), ‖ρ x‖ ≤ B) (lam : ℝ) (v : E)
    (hρv : ∃ B : ℝ, ∀ x ∈ (U : Set E), ‖fderiv ℝ ρ x v‖ ≤ B) :
    MemLp (fun x ↦ lam * ρ x * u x) 2 (volume.restrict (U : Set E)) ∧
      MemLp (fun x ↦ lam * (fderiv ℝ ρ x v * u x + ρ x * inner ℝ (G x) v))
        2 (volume.restrict (U : Set E)) ∧
      ∀ ψ : TestFunction U ℝ ⊤,
        (∫ x in (U : Set E), (lam * ρ x * u x) * fderiv ℝ (ψ : E → ℝ) x v) =
          -(∫ x in (U : Set E),
            (lam * (fderiv ℝ ρ x v * u x + ρ x * inner ℝ (G x) v)) * ψ x) := by
  have hρm := hρ.continuousOn.aestronglyMeasurable (μ := (volume : Measure E))
    U.isOpen.measurableSet
  have hρdm := (EllipticWeakEquationDerivative.smooth_directional hρ v).continuousOn.aestronglyMeasurable
    (μ := (volume : Measure E)) U.isOpen.measurableSet
  obtain ⟨B, hB⟩ := hρ0
  obtain ⟨D, hD⟩ := hρv
  have hρLp : MemLp ρ ⊤ (volume.restrict (U : Set E)) :=
    memLp_top_of_bound hρm B (by
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
      exact hB x hx)
  have hρdLp : MemLp (fun x ↦ fderiv ℝ ρ x v) ⊤ (volume.restrict (U : Set E)) :=
    memLp_top_of_bound hρdm D (by
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
      exact hD x hx)
  have hf : MemLp (fun x ↦ lam * (ρ x * u x)) 2 (volume.restrict (U : Set E)) :=
    (hρLp.mul hu).const_mul lam
  have hfv : MemLp (fun x ↦ lam * (fderiv ℝ ρ x v * u x + ρ x * inner ℝ (G x) v))
      2 (volume.restrict (U : Set E)) :=
    ((hρdLp.mul hu).add (hρLp.mul (hG.inner_const v))).const_mul lam
  refine ⟨by simpa only [mul_assoc] using hf, hfv, ?_⟩
  intro ψ
  have ht := congrArg (fun a : ℝ ↦ lam * a)
    (weak_derivative_smooth_mul hu (hG.inner_const v) v (hgrad v) hρ ψ)
  rw [mul_neg, ← integral_const_mul, ← integral_const_mul] at ht
  simpa only [mul_assoc] using ht

/-- Differentiate the original divergence equation using its actual local H2
weak derivative; the scalar component has actual weak gradient H v and a literal
L2 commutator source under the same coefficient and original volume. -/
public theorem differentiated_elliptic_weak_equation
    {U : TopologicalSpace.Opens E} {u f fv : E → ℝ}
    {G : E → E} {H : E → E →L[ℝ] E} {A : E → E →L[ℝ] E}
    (hu : MemLp u 2 (volume.restrict (U : Set E)))
    (hG : MemLp G 2 (volume.restrict (U : Set E)))
    (hH : MemLp H 2 (volume.restrict (U : Set E)))
    (_hf : MemLp f 2 (volume.restrict (U : Set E)))
    (hfv : MemLp fv 2 (volume.restrict (U : Set E)))
    (hgrad : ∀ (w : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set E), u x * fderiv ℝ (ψ : E → ℝ) x w) =
        -(∫ x in (U : Set E), inner ℝ (G x) w * ψ x))
    (hHweak : ∀ (v w : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set E), inner ℝ (G x) w * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in (U : Set E), inner ℝ (H x v) w * ψ x))
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A (U : Set E))
    (hA0 : ∃ B : ℝ, ∀ x ∈ (U : Set E), ‖A x‖ ≤ B)
    (v : E)
    (hAv0 : ∃ B : ℝ, ∀ x ∈ (U : Set E), ‖fderiv ℝ A x v‖ ≤ B)
    (hAv1 : ∃ B : ℝ, ∀ x ∈ (U : Set E), ‖fderiv ℝ (fun y ↦ fderiv ℝ A y v) x‖ ≤ B)
    (hpde : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in (U : Set E), inner ℝ (A x (G x))
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x in (U : Set E), f x * ψ x)
    (hfweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in (U : Set E), f x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in (U : Set E), fv x * ψ x)) :
    let b := stdOrthonormalBasis ℝ E
    let source := fun x ↦ fv x + ∑ k, inner ℝ
      (fderiv ℝ (fun y ↦ fderiv ℝ A y v) x (b k) (G x) +
        fderiv ℝ A x v (H x (b k))) (b k)
    MemLp source 2 (volume.restrict (U : Set E)) ∧
      (∀ (w : E) (ψ : TestFunction U ℝ ⊤),
        (∫ x in (U : Set E), inner ℝ (G x) v * fderiv ℝ (ψ : E → ℝ) x w) =
          -(∫ x in (U : Set E), inner ℝ (H x v) w * ψ x)) ∧
      ∀ ψ : TestFunction U ℝ ⊤,
        (∫ x in (U : Set E), inner ℝ (A x (H x v))
          ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
            ∫ x in (U : Set E), source x * ψ x := by
  let C := fun x ↦ fderiv ℝ A x v
  have hC := EllipticWeakEquationDerivative.smooth_directional hA v
  obtain ⟨hJ, hcomm⟩ := EllipticWeakEquationDerivative.weak_divergence_operator_product
    hG hH hHweak hC hAv0 hAv1
  have hsymmetric := ae_isSymmetric_of_weak_hessian hu hG hH hgrad hHweak
  refine ⟨hfv.add hJ, ?_, ?_⟩
  · intro w ψ
    rw [hHweak w v ψ]
    congr 1
    apply integral_congr_ae
    filter_upwards [hsymmetric] with x hx
    rw [hx w v]
  · intro ψ
    obtain ⟨B0, hB0⟩ := hA0
    obtain ⟨B1, hB1⟩ := hAv0
    have hHv := EllipticWeakEquationDerivative.memLp_apply hH v
    have hAG := EllipticWeakEquationDerivative.memLp_operator_mul hG hA.continuousOn hB0
    have hAH := EllipticWeakEquationDerivative.memLp_operator_mul hHv hA.continuousOn hB0
    have hCG := EllipticWeakEquationDerivative.memLp_operator_mul hG hC.continuousOn hB1
    have hflux := EllipticWeakEquationDerivative.differentiated_flux_equation hAG
      (hAH.add hCG) v
      (fun w κ ↦ EllipticWeakEquationDerivative.weak_operator_product hG hHv v
        (hHweak v) hA w κ) hpde hfweak ψ
    have hgradψ := (EllipticWeakEquationDerivative.gradient_test ψ).continuous.memLp_of_hasCompactSupport
      (p := (2 : ℝ≥0∞)) (μ := volume.restrict (U : Set E))
      (EllipticWeakEquationDerivative.gradient_test ψ).hasCompactSupport
    rw [EllipticWeakEquationDerivative.gradient_test_coe] at hgradψ
    have hIA := EllipticWeakEquationDerivative.memLp_inner hAH hgradψ
    have hIC := EllipticWeakEquationDerivative.memLp_inner hCG hgradψ
    have hIf := hfv.integrable_mul
      (ψ.continuous.memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞)) ψ.hasCompactSupport)
    have hIJ := hJ.integrable_mul
      (ψ.continuous.memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞)) ψ.hasCompactSupport)
    have hsplit : (∫ x in (U : Set E),
        inner ℝ (A x (H x v) + C x (G x))
          ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
        (∫ x in (U : Set E), inner ℝ (A x (H x v))
          ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) +
        ∫ x in (U : Set E), inner ℝ (C x (G x))
          ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x)) := by
      simp only [inner_add_left]
      exact integral_add hIA hIC
    change (∫ x in (U : Set E), inner ℝ (A x (H x v) + C x (G x))
      ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) = _ at hflux
    rw [hsplit, hcomm ψ] at hflux
    dsimp only
    simp_rw [add_mul]
    simp only [Pi.mul_def] at hIf hIJ
    rw [integral_add hIf hIJ]
    linarith

end CriticalPoint
