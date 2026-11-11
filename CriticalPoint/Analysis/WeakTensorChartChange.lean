module

public import CriticalPoint.Analysis.WeakLinearCoefficientChartChange
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Weak tensor conjugation under a smooth change of planar coordinates

The endomorphism in the new coordinates is `De · C · De⁻¹`, using the real
derivative of the actual partial homeomorphism and of its actual inverse.
If `C` and its genuine operator-valued weak derivative `H` are L1 on the
chart source and both chart maps are smooth, their transformed tensor and
three-term chain and product jet are L1 on every open set with compact
closure inside the target. The jet satisfies the weak derivative identity
for every real continuous linear functional, direction, and compact smooth
test. The original `H` appears in the middle term; smoothness or L2 bounds
for `C` and an isometry assumption on the chart are unnecessary.

Regard conjugation by the two chart derivatives as a smooth linear
coefficient acting on endomorphisms. Differentiating that coefficient gives
the two outer terms of the tensor jet. The proved local L1 linear-coefficient
chart rule supplies integrability and the genuine compact-test identity;
its chain term gives the middle tensor term. Pointwise identification of
the bundled jets on the target transfers both conclusions to the literal
tensor expressions. The norms are the native operator norms and the measure
is the native planar volume.

These are the coordinate tensor and jet used to pass to an isothermal chart
in Gu--Yau, `critical-points.pdf`, Propositions 5.1--5.2, pp. 16--17, from
the weak tensor of Proposition 4.4. The subsequent geometric assembly uses
the original manifold, metric, Levi-Civita connection, and Riemannian volume.
-/

public section

open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace CriticalPoint

/-- The genuine conjugated endomorphism under the actual chart derivative. -/
@[expose] def chartConjugateEndomorphism (e : OpenPartialHomeomorph ℂ ℂ)
    (C : ℂ → ℂ →L[ℝ] ℂ) (y : ℂ) : ℂ →L[ℝ] ℂ :=
  (fderiv ℝ e (e.symm y)).comp ((C (e.symm y)).comp (fderiv ℝ e.symm y))

/-- The three-term tensor jet, with the supplied original weak jet in the middle term. -/
@[expose] def chartConjugateDerivative (e : OpenPartialHomeomorph ℂ ℂ)
    (C : ℂ → ℂ →L[ℝ] ℂ) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ)
    (y : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  let x := e.symm y
  let A := fderiv ℝ e x
  let B := fderiv ℝ e.symm y
  let L := ContinuousLinearMap.compL ℝ ℂ ℂ ℂ
  (L.flip ((C x).comp B)).comp ((fderiv ℝ (fderiv ℝ e) x).comp B) +
    (L A).comp ((L.flip B).comp ((H x).comp B)) +
    (L (A.comp (C x))).comp (fderiv ℝ (fderiv ℝ e.symm) y)

/-- Evaluation displays the actual three-term chain and product expression. -/
theorem chartConjugateDerivative_apply (e : OpenPartialHomeomorph ℂ ℂ)
    (C : ℂ → ℂ →L[ℝ] ℂ) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (y a : ℂ) :
    chartConjugateDerivative e C H y a =
      (fderiv ℝ (fderiv ℝ e) (e.symm y) (fderiv ℝ e.symm y a)).comp
        ((C (e.symm y)).comp (fderiv ℝ e.symm y)) +
      (fderiv ℝ e (e.symm y)).comp
        ((H (e.symm y) (fderiv ℝ e.symm y a)).comp (fderiv ℝ e.symm y)) +
      (fderiv ℝ e (e.symm y)).comp
        ((C (e.symm y)).comp (fderiv ℝ (fderiv ℝ e.symm) y a)) := by
  rfl

local instance tensorChartEndNormed : NormedAddCommGroup (ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance tensorChartEndSpace : NormedSpace ℝ (ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedSpace
local instance tensorChartJetNormed : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance tensorChartJetSpace : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedSpace

private def conjugateCoefficient (e : OpenPartialHomeomorph ℂ ℂ)
    (y : ℂ) : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (fderiv ℝ e (e.symm y))).comp
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip (fderiv ℝ e.symm y))

private theorem conjugateCoefficient_contDiffOn (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (conjugateCoefficient e) e.target := by
  have hA := (he.fderiv_of_isOpen e.open_source (m := ∞) (by simp)).comp hes
    (fun _ hy ↦ e.map_target hy)
  have hB := hes.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  exact ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).contDiff.comp_contDiffOn hA).clm_comp
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip.contDiff.comp_contDiffOn hB)

private theorem conjugateCoefficient_fderiv_apply (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {y : ℂ} (hy : y ∈ e.target) (a : ℂ) (T : ℂ →L[ℝ] ℂ) :
    fderiv ℝ (conjugateCoefficient e) y a T =
      (fderiv ℝ (fderiv ℝ e) (e.symm y) (fderiv ℝ e.symm y a)).comp
        (T.comp (fderiv ℝ e.symm y)) +
      (fderiv ℝ e (e.symm y)).comp
        (T.comp (fderiv ℝ (fderiv ℝ e.symm) y a)) := by
  have hD := ((he.fderiv_of_isOpen e.open_source (m := ∞) (by simp)).contDiffAt
    (e.open_source.mem_nhds (e.map_target hy))).differentiableAt (by simp)
  have hi := (hes.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hB := ((hes.fderiv_of_isOpen e.open_target (m := ∞) (by simp)).contDiffAt
    (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hA := hD.hasFDerivAt.comp y hi.hasFDerivAt
  have hF := ((conjugateCoefficient_contDiffOn e he hes).contDiffAt
    (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hf := hF.hasFDerivAt.clm_apply (hasFDerivAt_const T y)
  have hp := hA.clm_comp ((hasFDerivAt_const T y).clm_comp hB.hasFDerivAt)
  have hfd := congrArg (fun D : ℂ →L[ℝ] ℂ →L[ℝ] ℂ ↦ D a) (hf.unique hp)
  simp only [ContinuousLinearMap.comp_zero, zero_add, add_zero, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply] at hfd
  rw [hfd]
  exact add_comm _ _

private theorem conjugateCoefficient_jet (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (C : ℂ → ℂ →L[ℝ] ℂ) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ)
    {y : ℂ} (hy : y ∈ e.target) :
    (fderiv ℝ (conjugateCoefficient e) y).flip (C (e.symm y)) +
      (conjugateCoefficient e y).comp ((H (e.symm y)).comp (fderiv ℝ e.symm y)) =
      chartConjugateDerivative e C H y := by
  ext a : 1
  rw [add_apply, ContinuousLinearMap.flip_apply,
    conjugateCoefficient_fderiv_apply e he hes hy, chartConjugateDerivative_apply]
  change _ + _ + _ = _ + _ + _
  exact add_right_comm _ _ _

/-- Conjugation through a genuine smooth chart preserves local L1 weak
differentiability, with the actual three-term tensor jet. -/
theorem weak_derivative_conjugate_comp_chart
    (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (C : ℂ → ℂ →L[ℝ] ℂ) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ)
    (hC : IntegrableOn C e.source volume) (hH : IntegrableOn H e.source volume)
    (hweak : ∀ (ell : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ) (a : ℂ)
      (ψ : TestFunction ⟨e.source, e.open_source⟩ ℝ ⊤),
      (∫ x in e.source, ell (C x) * fderiv ℝ (ψ : ℂ → ℝ) x a) =
        -(∫ x in e.source, ell (H x a) * ψ x))
    (Ω : TopologicalSpace.Opens ℂ) (hΩ : IsCompact (closure (Ω : Set ℂ)))
    (hsub : closure (Ω : Set ℂ) ⊆ e.target) :
    IntegrableOn (chartConjugateEndomorphism e C) (Ω : Set ℂ) volume ∧
      IntegrableOn (chartConjugateDerivative e C H) (Ω : Set ℂ) volume ∧
      ∀ (ell : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ) (a : ℂ) (ψ : TestFunction Ω ℝ ⊤),
        (∫ y in (Ω : Set ℂ), ell (chartConjugateEndomorphism e C y) *
          fderiv ℝ (ψ : ℂ → ℝ) y a) =
        -(∫ y in (Ω : Set ℂ), ell (chartConjugateDerivative e C H y a) * ψ y) := by
  obtain ⟨hval, hjet, hw⟩ := weak_derivative_linear_coefficient_comp_chart e he hes C H hC hH hweak
    (conjugateCoefficient e) (conjugateCoefficient_contDiffOn e he hes) Ω hΩ hsub
  refine ⟨hval, hjet.congr ?_, ?_⟩
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    exact conjugateCoefficient_jet e he hes C H (hsub (subset_closure hy))
  · intro ell a ψ
    calc
      _ = -(∫ y in (Ω : Set ℂ), ell
          (((fderiv ℝ (conjugateCoefficient e) y).flip (C (e.symm y)) +
            (conjugateCoefficient e y).comp
              ((H (e.symm y)).comp (fderiv ℝ e.symm y))) a) * ψ y) := hw ell a ψ
      _ = _ := by
        congr 1
        apply setIntegral_congr_fun Ω.isOpen.measurableSet
        intro y hy
        dsimp only
        rw [conjugateCoefficient_jet e he hes C H (hsub (subset_closure hy))]

end CriticalPoint
