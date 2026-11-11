module

public import CriticalPoint.Analysis.HelmholtzCriticalNodalSet
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic

/-! Almost-everywhere nonvanishing of the gradient of a nonzero planar Helmholtz solution. -/

public section
open Complex Filter Set MeasureTheory
open scoped ContDiff Topology
namespace CriticalPoint

/-- On each line the regular zeros of a scalar are isolated. Disintegrating
along parallel lines makes each directional derivative vanish almost everywhere
on the zero set. -/
private theorem ae_directional_zero_on_level {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    ∀ᵐ z ∂volume, f z = 0 → fderiv ℝ f z v = 0 := by
  let L : ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  let S := {z : ℂ | f z = 0 → fderiv ℝ f z v = 0}
  have hm : MeasurableSet S := by
    change MeasurableSet {z : ℂ | f z = 0 → fderiv ℝ f z v = 0}
    simp only [imp_iff_not_or, ofPred_or]
    exact (isOpen_ne_fun hf.continuous continuous_const).measurableSet.union
      ((isClosed_eq ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
        continuous_const).measurableSet)
  apply ae_mem_of_ae_add_linearMap_mem L.toLinearMap volume volume hm
  intro p
  let g (t : ℝ) := f (p + L t)
  let d (t : ℝ) := fderiv ℝ f (p + L t) v
  let T := {t : ℝ | g t = 0 ∧ d t ≠ 0}
  have hg (t : ℝ) : HasDerivAt g (d t) t := by
    have hL : HasDerivAt (fun t : ℝ ↦ t • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hL.const_add p)
  have hdis : IsDiscrete T := by
    apply isDiscrete_iff_nhdsNE.mpr
    intro x hx
    apply inf_principal_eq_bot.mpr
    exact ((hg x).eventually_ne (c := 0) hx.2).mono fun t ht hT ↦ ht hT.1
  filter_upwards [((HereditarilyLindelofSpace.isLindelof T).countable_of_isDiscrete hdis).ae_notMem volume]
    with t ht
  exact fun hz ↦ not_ne_iff.mp fun hd ↦ ht ⟨hz,hd⟩

/-- The diagonal Hessian entries vanish almost everywhere on the critical set.
The Helmholtz equation then forces those points to be critical nodal points,
which form a discrete set. -/
theorem ae_fderiv_ne_zero_of_helmholtz (U : ℂ → ℝ) (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z) (hn : U ≠ 0) :
    ∀ᵐ z ∂volume, fderiv ℝ U z ≠ 0 := by
  let d (v z : ℂ) := fderiv ℝ U z v
  have hd (v : ℂ) : ContDiff ℝ ∞ (d v) := (hU.fderiv_right (by simp)).clm_apply contDiff_const
  have hzero := ((HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_helmholtz_energy_zeros U hU he hn)).ae_notMem volume
  filter_upwards [hzero, ae_directional_zero_on_level (hd 1) 1,
    ae_directional_zero_on_level (hd I) I] with z hE h₁ h₂
  intro hgrad
  have hΔ : Laplacian.laplacian U z = fderiv ℝ (d 1) z 1 + fderiv ℝ (d I) z I := by
    have ha := (hU.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp [d, iteratedFDeriv_two_apply, fderiv_clm_apply ha (differentiableAt_const (1 : ℂ)),
      fderiv_clm_apply ha (differentiableAt_const I)]
  have hu := he z
  rw [hΔ,h₁ (by simp [d,hgrad]),h₂ (by simp [d,hgrad]),add_zero,neg_zero] at hu
  exact hE (by simp [helmholtzEnergy, hgrad, ← hu])

/-- Almost-everywhere regularity persists under positive wavelength dilations. -/
theorem ae_fderiv_ne_zero_helmholtzDilation (U : ℂ → ℝ) (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z) (hn : U ≠ 0) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ z ∂volume, fderiv ℝ (helmholtzDilation U R) z ≠ 0 := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℂ) hR.ne').ae
    (ae_fderiv_ne_zero_of_helmholtz U hU he hn)] with z hz
  let b := Real.exp (-diskMean (fun z ↦ Real.log (helmholtzEnergy U z)) R / 2)
  have hf : DifferentiableAt ℝ (fun x : ℂ ↦ U (R • x)) z :=
    (hU.differentiable (by simp) _).comp z (differentiableAt_id.const_smul R)
  change fderiv ℝ (fun x : ℂ ↦ (b / R) * U (R • x)) z ≠ 0
  rw [fderiv_const_mul hf, fderiv_comp_smul, smul_smul, div_mul_cancel₀ b hR.ne']
  exact smul_ne_zero (Real.exp_ne_zero _) hz

end CriticalPoint
