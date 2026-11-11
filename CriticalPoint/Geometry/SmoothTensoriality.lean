module

public import CriticalPoint.Geometry.Surface
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Pointwise descent from smooth-only tensorial laws

An operation from tangent sections to an arbitrary real module depends only on
its input's value at `x` if it respects addition and multiplication by scalar
functions for inputs C∞ at `x`. Neither the inputs nor the scalar functions
are required to be globally smooth, and no topology on the output is needed.

First, a scalar indicator equal to one near `x` gives germ locality directly
from the scalar law. Such an indicator is C∞ at `x` despite potentially being
discontinuous elsewhere. A smooth local frame then expands each section near
`x` into finitely many smooth scalar coefficients times frame sections. Germ
locality and finite additivity reduce the operation to those coefficients at
`x`, which depend only on the section's value there.

This adapts the local-frame argument of Mathlib's `TensorialAt.pointwise`,
using its public C∞ frame/coefficient APIs instead of its differentiable-input
tensoriality interface. It supplies the regularity-preserving descent needed
for the actual second-order curvature in the Gu–Yau §2 calculus. No curvature,
metric, pointwise-dependence premise, or smooth extension is assumed.
-/

@[expose] public section

open Bundle FiberBundle Filter Module
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  {A : Type*} [AddCommGroup A] [Module ℝ A]
  {Φ : (∀ y : M, TangentSpace model y) → A} {x : M}

variable
  (hadd : ∀ {V W : ∀ y : M, TangentSpace model y},
    ContMDiffAt model model.tangent ∞ (fun y ↦ (V y : TangentBundle model M)) x →
    ContMDiffAt model model.tangent ∞ (fun y ↦ (W y : TangentBundle model M)) x →
    Φ (V + W) = Φ V + Φ W)
  (hsmul : ∀ {f : M → ℝ} {V : ∀ y : M, TangentSpace model y},
    ContMDiffAt model 𝓘(ℝ, ℝ) ∞ f x →
    ContMDiffAt model model.tangent ∞ (fun y ↦ (V y : TangentBundle model M)) x →
    Φ (f • V) = f x • Φ V)

include hsmul in
private lemma smooth_tensorial_local
    {V W : ∀ y : M, TangentSpace model y}
    (hV : ContMDiffAt model model.tangent ∞ (fun y ↦ (V y : TangentBundle model M)) x)
    (hW : ContMDiffAt model model.tangent ∞ (fun y ↦ (W y : TangentBundle model M)) x)
    (hVW : ∀ᶠ y in 𝓝 x, V y = W y) : Φ V = Φ W := by
  classical
  let ψ (y : M) : ℝ := if V y = W y then 1 else 0
  have hψx : ψ x = 1 := by simp [ψ, hVW.self_of_nhds]
  have heq (y : M) : (ψ • V) y = (ψ • W) y := by
    dsimp [ψ]
    split_ifs with hy <;> simp [hy]
  have hψ : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ ψ x := by
    exact (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (hVW.mono fun y hy ↦ by simp [ψ, hy])
  calc
    Φ V = Φ (ψ • V) := by simp [hsmul hψ hV, hψx]
    _ = Φ (ψ • W) := by rw [funext heq]
    _ = Φ W := by simp [hsmul hψ hW, hψx]

include hsmul in
private lemma smooth_tensorial_zero : Φ 0 = 0 := by
  calc
    Φ 0 = Φ ((0 : M → ℝ) • (0 : ∀ y : M, TangentSpace model y)) := by simp
    _ = 0 • Φ 0 := hsmul contMDiffAt_const (contMDiffAt_zeroSection ..)
    _ = 0 := by simp

include hadd hsmul

private lemma smooth_tensorial_sum {ι : Type*} {s : Finset ι}
    (V : ι → ∀ y : M, TangentSpace model y)
    (hV : ∀ i ∈ s, ContMDiffAt model model.tangent ∞
      (fun y ↦ (V i y : TangentBundle model M)) x) :
    Φ (fun y ↦ ∑ i ∈ s, V i y) = ∑ i ∈ s, Φ (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact smooth_tensorial_zero hsmul
  | insert i s hi ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp] at hV
      simp only [Finset.sum_insert hi, ← ih hV.2]
      exact hadd hV.1 (.sum_section hV.2)

/-- Additivity and scalar-linearity on sections C∞ at `x` imply that the
operation depends only on their value at `x`. No global regularity is needed. -/
theorem smooth_tensorial_pointwise
    {V W : ∀ y : M, TangentSpace model y}
    (hV : ContMDiffAt model model.tangent ∞ (fun y ↦ (V y : TangentBundle model M)) x)
    (hW : ContMDiffAt model model.tangent ∞ (fun y ↦ (W y : TangentBundle model M)) x)
    (hVW : V x = W x) : Φ V = Φ W := by
  let t := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
  let b := Basis.ofVectorSpace ℝ Plane
  let s := t.localFrame b
  let c := t.localFrameCoeff model b
  have hs (i) : ContMDiffAt model model.tangent ∞
      (fun y ↦ (s i y : TangentBundle model M)) x :=
    contMDiffAt_localFrame_of_mem ∞ t b i hx
  have hc {U : ∀ y : M, TangentSpace model y}
      (hU : ContMDiffAt model model.tangent ∞
        (fun y ↦ (U y : TangentBundle model M)) x) (i) :
      ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (LinearMap.piApply (c i) U) x :=
    contMDiffAt_localFrameCoeff b hx hU i
  have hΦ_eq {U : ∀ y : M, TangentSpace model y}
      (hU : ContMDiffAt model model.tangent ∞
        (fun y ↦ (U y : TangentBundle model M)) x) :
      Φ U = ∑ i, c i x (U x) • Φ (s i) := by
    calc
      Φ U = Φ (fun y ↦ ∑ i, c i y (U y) • s i y) :=
        smooth_tensorial_local hsmul hU
          (.sum_section fun i _ ↦ (hc hU i).smul_section (hs i))
          (t.eventually_eq_localFrame_sum_coeff_smul b hx)
      _ = ∑ i, Φ (fun y ↦ c i y (U y) • s i y) :=
        smooth_tensorial_sum hadd hsmul _
          (fun i _ ↦ (hc hU i).smul_section (hs i))
      _ = ∑ i, c i x (U x) • Φ (s i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hsmul (hc hU i) (hs i)
  rw [hΦ_eq hV, hΦ_eq hW, hVW]

end CriticalPoint
