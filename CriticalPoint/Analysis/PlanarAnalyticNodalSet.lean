module

public import CriticalPoint.Analysis.HelmholtzEnergyDilation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Topology
import Mathlib.Tactic

/-! Planar nullity of real-analytic nodal sets and the logarithm of the dilated energy. -/

public section
open Complex Filter Set MeasureTheory
open scoped Topology

namespace CriticalPoint

private theorem ae_ne_zero_of_analytic_line {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) {a : ℝ} (ha : f a ≠ 0) :
    ∀ᵐ x ∂volume, f x ≠ 0 := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
  · exact False.elim (ha (h (mem_univ a)))
  · have h' : ∀ᵐ x ∂(volume : Measure ℝ).restrict univ, f x ≠ 0 :=
      ae_restrict_le_codiscreteWithin MeasurableSet.univ h
    rwa [Measure.restrict_univ] at h'

/-- A nonzero real-analytic scalar on the plane is nonzero almost everywhere. -/
theorem ae_ne_zero_of_planar_analytic {U : ℂ → ℝ} (hU : AnalyticOnNhd ℝ U univ)
    {a : ℂ} (ha : U a ≠ 0) : ∀ᵐ z ∂volume, U z ≠ 0 := by
  let F (x y : ℝ) := U ((x : ℂ) + (y : ℂ) * I)
  have hline (x : ℝ) : AnalyticOnNhd ℝ (F x) univ := by
    intro y _
    apply (hU _ (mem_univ _)).comp
    exact analyticAt_const.add ((ofRealCLM.analyticAt _).mul analyticAt_const)
  have hcross : AnalyticOnNhd ℝ (fun x ↦ F x a.im) univ := by
    intro x _
    apply (hU _ (mem_univ _)).comp
    exact (ofRealCLM.analyticAt _).add analyticAt_const
  have hx : F a.re a.im ≠ 0 := by simpa [F] using ha
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ), F x y ≠ 0 := by
    filter_upwards [ae_ne_zero_of_analytic_line hcross hx] with x hx
    exact ae_ne_zero_of_analytic_line (hline x) hx
  have hcont : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℝ × ℝ ↦ U ((p.1 : ℂ) + (p.2 : ℂ) * I))
    exact (continuousOn_univ.mp hU.continuousOn).comp (by fun_prop)
  have hprod : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), F p.1 p.2 ≠ 0 :=
    (Measure.ae_prod_iff_ae_ae ((isOpen_ne_fun hcont continuous_const).measurableSet)).2 hne
  filter_upwards [volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hprod] with z hz
  simpa [F] using hz

/-- Positivity almost everywhere of the unscaled energy follows already from
almost-everywhere nonvanishing of the scalar. -/
theorem helmholtzEnergy_pos_ae_of_ae_ne_zero {U : ℂ → ℝ} (hU : ∀ᵐ z ∂volume, U z ≠ 0) :
    ∀ᵐ z ∂volume, 0 < helmholtzEnergy U z := by
  filter_upwards [hU] with z hz
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hz) (sq_nonneg _)

/-- Outside a null set, the totalized logarithm commutes with energy normalization. -/
theorem log_helmholtzDilation_energy_ae {U : ℂ → ℝ} (hU : Differentiable ℝ U)
    (hpos : ∀ᵐ z ∂volume, 0 < helmholtzEnergy U z) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂volume, Real.log (R ^ 2 * helmholtzDilation U R x ^ 2 +
      ‖fderiv ℝ (helmholtzDilation U R) x‖ ^ 2) =
        Real.log (helmholtzEnergy U (R • x)) -
          diskMean (fun z ↦ Real.log (helmholtzEnergy U z)) R := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℂ) hR.ne').ae hpos]
    with x hx
  exact log_helmholtzDilation_energy U hU hR hx.ne'

end CriticalPoint
