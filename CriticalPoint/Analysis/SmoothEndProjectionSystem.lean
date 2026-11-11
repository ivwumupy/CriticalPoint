module

public import CriticalPoint.Analysis.WeakLogEndSystem
import CriticalPoint.Analysis.ContinuousWeakGradient

/-! Classical projection equations for smooth representatives on the regular part of an end. -/

public section
open MeasureTheory Set Filter Complex
open scoped ContDiff Topology ComplexConjugate
namespace CriticalPoint

private theorem endWeakGradient_congr {U : TopologicalSpace.Opens ℂ} {f F : ℂ → ℝ}
    {g G : ℂ → ℂ} (h : HasLogEndWeakGradient U f g)
    (hf : F =ᵐ[volume.restrict (U : Set ℂ)] f) (hg : G =ᵐ[volume.restrict (U : Set ℂ)] g) :
    HasLogEndWeakGradient U F G := by
  intro v φ
  calc
    _ = ∫ x in (U : Set ℂ), f x * fderiv ℝ (φ : ℂ → ℝ) x v :=
      integral_congr_ae (hf.mono fun x hx ↦ congrArg (· * _) hx)
    _ = _ := h v φ
    _ = _ := congrArg Neg.neg (integral_congr_ae (hg.symm.mono
      fun x hx ↦ congrArg (fun q : ℂ ↦ inner ℝ q v * φ x) hx))

/-- The almost-everywhere projection equations become the classical coupled equations
on every open subset where the scalar and projection components have smooth representatives. -/
theorem WeakLogEndSystem.classical_on {D U : TopologicalSpace.Opens ℂ} (hUD : U ≤ D)
    {w a b W A B σ : ℂ → ℝ} {G : ℂ → ℂ} (h : WeakLogEndSystem D w a b G σ)
    (hW : ContDiffOn ℝ ∞ W (U : Set ℂ)) (hA : ContinuousOn A (U : Set ℂ))
    (hB : ContinuousOn B (U : Set ℂ)) (hσ : ContDiffOn ℝ ∞ σ (U : Set ℂ))
    (hw : W =ᵐ[volume.restrict (U : Set ℂ)] w) (ha : A =ᵐ[volume.restrict (U : Set ℂ)] a)
    (hb : B =ᵐ[volume.restrict (U : Set ℂ)] b) :
    (fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ W x)) =ᵐ[volume.restrict (U : Set ℂ)] G ∧
    ∀ x ∈ U,
      let H := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ W x)
      let v := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (W - σ) x)
      ((A x : ℂ) + (B x : ℂ) * I) * conj v = v ∧
      HasFDerivAt A (InnerProductSpace.toDual ℝ ℂ ((2 * B x) • (I * H))) x ∧
      HasFDerivAt B (InnerProductSpace.toDual ℝ ℂ (-(2 * A x) • (I * H))) x := by
  let H := fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ W x)
  let V := fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (W - σ) x)
  have hU := h.mono hUD
  have hH : H =ᵐ[volume.restrict (U : Set ℂ)] G :=
    gradient_ae_of_local_smooth_representative hW hw hU.hG hU.hgradw
  have hCH : ContinuousOn H (U : Set ℂ) := (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_continuousOn
    (hW.continuousOn_fderiv_of_isOpen U.isOpen (by simp))
  have hCV : ContinuousOn V (U : Set ℂ) := (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_continuousOn
    ((hW.sub hσ).continuousOn_fderiv_of_isOpen U.isOpen (by simp))
  have hval : ∀ x ∈ U, V x = H x - (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ x) := by
    intro x hx
    dsimp only [H, V]
    rw [fderiv_sub ((hW.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp))
      ((hσ.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)), map_sub]
  have hfixed : (fun z ↦ ((A z : ℂ) + (B z : ℂ) * I) * conj (V z))
      =ᵐ[volume.restrict (U : Set ℂ)] V := by
    filter_upwards [hH,ha,hb,hU.halign,ae_restrict_mem U.isOpen.measurableSet] with z h1 h2 h3 h4 hz
    rw [hval z hz, h1, h2, h3]
    exact h4
  have hp := (volume : Measure ℂ).eqOn_open_of_ae_eq hfixed U.isOpen
    (((Complex.continuous_ofReal.comp_continuousOn hA).add
      ((Complex.continuous_ofReal.comp_continuousOn hB).mul continuousOn_const)).mul
      (Complex.continuous_conj.comp_continuousOn hCV)) hCV
  refine ⟨hH, fun x hx ↦ ⟨hp hx, ?_, ?_⟩⟩
  · apply hasFDerivAt_of_continuous_weak_gradient hA
      ((continuousOn_const.mul hB).smul (continuousOn_const.mul hCH)) _ hx
    exact endWeakGradient_congr hU.hgrada ha
      ((hb.and hH).mono fun z ⟨hb', hg'⟩ ↦ by
        change (2 * B z) • (I * H z) = (2 * b z) • (I * G z)
        rw [hb', hg'])
  · apply hasFDerivAt_of_continuous_weak_gradient hB
      ((continuousOn_const.mul hA).neg.smul (continuousOn_const.mul hCH)) _ hx
    exact endWeakGradient_congr hU.hgradb hb
      ((ha.and hH).mono fun z ⟨ha', hg'⟩ ↦ by
        change -(2 * A z) • (I * H z) = -(2 * a z) • (I * G z)
        rw [ha', hg'])

end CriticalPoint
