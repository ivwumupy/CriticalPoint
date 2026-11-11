module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Ring

/-!
# Continuous scalar multiplication on native L2

For a compact topological Borel space `X` and an arbitrary original measure `μ`,
`continuousL2Multiplier μ` is the actual unital real algebra map from `C(X,ℝ)`
to continuous endomorphisms of native `Lp ℝ 2 μ`. Its action agrees almost
everywhere for `μ` with pointwise multiplication, and its operator norm is at
most the coefficient's supremum norm. The same map is bundled linearly and
continuously in its coefficient as `continuousL2MultiplierCLM μ`, with a
definitional application identity. No finite-measure or nonempty-space
hypothesis is used.

The pointwise inequality `‖a(x)f(x)‖ ≤ ‖a‖ ‖f(x)‖` gives native L2 membership
and its norm bound directly. Native `MemLp.toLp` constructs the product for the
original measure. Almost-everywhere extensionality proves linearity in the L2
input, coefficient additivity, the true composition/product law, and the unit
and scalar laws. The same bound packages the coefficient linear map as a
continuous linear map. There is no replacement L2 space, norm, or measure.

This is the standard bounded-multiplier construction used when conformal
metric changes act on the original L2 space by exponential coefficients.
It supports the actual operator-norm derivative of the conjugated geometric
resolvent, in the analytic framework for Gu–Yau, `critical-points.pdf`,
Theorem 1.2. The ingredients here are native Mathlib Lp membership, AE
extensionality, the compact continuous-map supremum norm, and bounded linear
operators; no representation or differentiability assumption is supplied.
-/

public section

open MeasureTheory Filter

noncomputable section
namespace CriticalPoint

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X)

private theorem continuous_mul_memLp (a : C(X, ℝ)) (f : Lp ℝ 2 μ) :
    MemLp (fun x ↦ a x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _))

private def continuousMulValue (a : C(X, ℝ)) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (continuous_mul_memLp μ a f).toLp (fun x ↦ a x * f x)

private theorem continuousMulValue_ae (a : C(X, ℝ)) (f : Lp ℝ 2 μ) :
    continuousMulValue μ a f =ᵐ[μ] fun x ↦ a x * f x :=
  (continuous_mul_memLp μ a f).coeFn_toLp

private theorem continuousMulValue_norm (a : C(X, ℝ)) (f : Lp ℝ 2 μ) :
    ‖continuousMulValue μ a f‖ ≤ ‖a‖ * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [continuousMulValue_ae μ a f] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)

private def continuousMulOp (a : C(X, ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := continuousMulValue μ a
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [continuousMulValue_ae μ a (f + g), Lp.coeFn_add f g,
          continuousMulValue_ae μ a f, continuousMulValue_ae μ a g,
          Lp.coeFn_add (continuousMulValue μ a f) (continuousMulValue μ a g)] with x h₁ h₂ h₃ h₄ h₅
        simp only [Pi.add_apply] at h₂ h₅
        rw [h₁, h₂, h₅, h₃, h₄, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [continuousMulValue_ae μ a (c • f), Lp.coeFn_smul c f,
          continuousMulValue_ae μ a f, Lp.coeFn_smul c (continuousMulValue μ a f)] with x h₁ h₂ h₃ h₄
        simp only [Pi.smul_apply, smul_eq_mul] at h₂ h₄
        simp only [RingHom.id_apply]
        rw [h₁, h₂, h₄, h₃]
        ring }
    ‖a‖ (continuousMulValue_norm μ a)

private theorem continuousMulOp_ae (a : C(X, ℝ)) (f : Lp ℝ 2 μ) :
    continuousMulOp μ a f =ᵐ[μ] fun x ↦ a x * f x := continuousMulValue_ae μ a f

private theorem continuousMulOp_norm (a : C(X, ℝ)) : ‖continuousMulOp μ a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (continuousMulValue_norm μ a)

/-- The actual unital algebra of continuous scalar multiplication operators on
native real L2 for the original measure. -/
def continuousL2Multiplier : C(X, ℝ) →ₐ[ℝ] (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) where
  toFun := continuousMulOp μ
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [zero_apply]
    apply Lp.ext
    filter_upwards [continuousMulOp_ae μ 0 f, Lp.coeFn_zero ℝ 2 μ] with x h₁ h₂
    simp only [ContinuousMap.zero_apply, zero_mul] at h₁
    simp only [Pi.zero_apply] at h₂
    exact h₁.trans h₂.symm
  map_one' := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [continuousMulOp_ae μ 1 f] with x hx
    simpa using hx
  map_add' := by
    intro a b
    apply ContinuousLinearMap.ext
    intro f
    simp only [add_apply]
    apply Lp.ext
    filter_upwards [continuousMulOp_ae μ (a + b) f,
      Lp.coeFn_add (continuousMulOp μ a f) (continuousMulOp μ b f),
      continuousMulOp_ae μ a f, continuousMulOp_ae μ b f] with x h₁ h₂ h₃ h₄
    simp only [ContinuousMap.add_apply, Pi.add_apply] at h₁ h₂
    rw [h₁, h₂, h₃, h₄, add_mul]
  map_mul' := by
    intro a b
    apply ContinuousLinearMap.ext
    intro f
    simp only [mul_apply_eq_comp]
    apply Lp.ext
    filter_upwards [continuousMulOp_ae μ (a * b) f,
      continuousMulOp_ae μ a (continuousMulOp μ b f),
      continuousMulOp_ae μ b f] with x h₁ h₂ h₃
    simp only [ContinuousMap.mul_apply] at h₁
    rw [h₁, h₂, h₃, mul_assoc]
  commutes' := by
    intro c
    apply ContinuousLinearMap.ext
    intro f
    simp only [ContinuousLinearMap.algebraMap_apply]
    apply Lp.ext
    filter_upwards [continuousMulOp_ae μ (algebraMap ℝ C(X, ℝ) c) f,
      Lp.coeFn_smul c f] with x h₁ h₂
    simp only [algebraMap_apply, smul_eq_mul, mul_one] at h₁
    simp only [Pi.smul_apply, smul_eq_mul] at h₂
    exact h₁.trans h₂.symm

/-- The native L2 representative of the multiplier agrees almost everywhere
with pointwise multiplication for the original measure. -/
theorem continuousL2Multiplier_ae (a : C(X, ℝ)) (f : Lp ℝ 2 μ) :
    continuousL2Multiplier μ a f =ᵐ[μ] fun x ↦ a x * f x := continuousMulOp_ae μ a f

/-- Continuous scalar multiplication has operator norm at most the coefficient
supremum norm, with no finiteness assumption on the measure. -/
theorem norm_continuousL2Multiplier_le (a : C(X, ℝ)) :
    ‖continuousL2Multiplier μ a‖ ≤ ‖a‖ := continuousMulOp_norm μ a

/-- The same actual multipliers, bundled as a continuous linear function of the
continuous coefficient. -/
@[expose] def continuousL2MultiplierCLM :
    C(X, ℝ) →L[ℝ] (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :=
  (continuousL2Multiplier μ).toLinearMap.mkContinuous 1 fun a ↦ by
    simpa only [AlgHom.toLinearMap_apply, one_mul] using norm_continuousL2Multiplier_le μ a

@[simp] theorem continuousL2MultiplierCLM_apply (a : C(X, ℝ)) :
    continuousL2MultiplierCLM μ a = continuousL2Multiplier μ a := rfl

end CriticalPoint
