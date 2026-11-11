module

public import CriticalPoint.Geometry.RegularizedLogEnergyEstimates
public import CriticalPoint.Geometry.WeightedLogEnergyGradient
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Passing regularized weighted-gradient bounds to singular logarithmic energy

For a smooth function with positive energy parameter and finitely many critical
points, positive additive regularizations converge almost everywhere to the
actual weighted logarithmic-energy gradient. Fatou's inequality for Lp norms
passes any common bound to the unregularized field. The actual gradient of
logarithmic energy is measurable and dominated almost everywhere by that field.
No regular-zero or Morse hypothesis is used. This is the gradient transfer step
in the regularized extension of Gu–Yau, Section 2, Proposition 2.4.
-/

@[expose] public section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem weightedLogEnergy_gradient_log (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ)
    {x : M} (hpos : 0 < energy lam (u x) (gradient u x)) :
    gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x =
      (energy lam (u x) (gradient u x))⁻¹ •
        gradient (fun y ↦ energy lam (u y) (gradient u y)) x := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu lam
  change gradient (fun y ↦ Real.log (E y)) x = (E x)⁻¹ • gradient E x
  apply ext_inner_right ℝ
  intro v
  have hleft : inner ℝ (gradient (fun y ↦ Real.log (E y)) x) v =
      mvfderiv model (fun y ↦ Real.log (E y)) x v := InnerProductSpace.toDual_symm_apply
  have hright : inner ℝ (gradient E x) v = mvfderiv model E x v :=
    InnerProductSpace.toDual_symm_apply
  rw [hleft, real_inner_smul_left, hright]
  change mvfderiv model (Real.log ∘ E) x v = _
  rw [mvfderiv_comp x (Real.hasDerivAt_log hpos.ne').differentiableAt.mdifferentiableAt
    (hE.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ Real.log (E x) (mvfderiv model E x v) = _
  rw [(Real.hasDerivAt_log hpos.ne').hasFDerivAt.fderiv]
  change mvfderiv model E x v * (E x)⁻¹ = (E x)⁻¹ * mvfderiv model E x v
  exact mul_comm _ _

private theorem weightedLogEnergyGradient_eq_source_of_energy_pos (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ)
    {x : M} (hpos : 0 < energy lam (u x) (gradient u x)) :
    weightedLogEnergyGradient u lam x =
      Real.sqrt (energy lam (u x) (gradient u x)) / ‖gradient u x‖ *
        ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖ := by
  rw [weightedLogEnergyGradient, weightedLogEnergy_gradient_log u hu lam hpos,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    Real.sqrt_div (sq_nonneg _) _, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul hpos.le _, Real.sqrt_sq (norm_nonneg _)]
  have hs : Real.sqrt (energy lam (u x) (gradient u x)) *
      (energy lam (u x) (gradient u x))⁻¹ =
      (Real.sqrt (energy lam (u x) (gradient u x)))⁻¹ := by
    simpa only [div_eq_mul_inv] using
      (Real.sqrt_div_self (x := energy lam (u x) (gradient u x)))
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [← hs]
  ring

private theorem norm_gradient_logEnergy_le_of_not_critical (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ) (hlam : 0 < lam)
    {x : M} (hx : x ∉ criticalSet u) :
    ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖ ≤
      weightedLogEnergyGradient u lam x := by
  have hz : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  have hpos : 0 < energy lam (u x) (gradient u x) :=
    (energy_pos_iff hlam).mpr (Or.inl hz)
  rw [weightedLogEnergyGradient_eq_source_of_energy_pos u hu lam hpos]
  have hnorm : 0 < ‖gradient u x‖ := norm_pos_iff.mpr hz
  have hEbound : ‖gradient u x‖ ≤ Real.sqrt (energy lam (u x) (gradient u x)) := by
    calc
      _ = Real.sqrt (‖gradient u x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by
        dsimp only [energy]
        linarith [mul_nonneg hlam.le (sq_nonneg (u x))])
  have hweight : 1 ≤ Real.sqrt (energy lam (u x) (gradient u x)) / ‖gradient u x‖ :=
    (le_div_iff₀ hnorm).2 (by simpa only [one_mul] using hEbound)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hweight
    (norm_nonneg (gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x))

private theorem normSq_gradient_continuous (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) :
    Continuous (fun x ↦ ‖gradient u x‖ ^ 2) := by
  simpa only [energy, zero_mul, add_zero] using (energy_contMDiff u hu 0).continuous

variable [MeasurableSpace M] [BorelSpace M]

/-- The actual weighted logarithmic-energy length is measurable without requiring
positive energy at every point. -/
theorem measurable_weightedLogEnergyGradient (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ) :
    Measurable (weightedLogEnergyGradient u lam) := by
  have hN := (normSq_gradient_continuous
    (fun y ↦ energy lam (u y) (gradient u y)) (energy_contMDiff u hu lam)).measurable
  have hD := (normSq_gradient_continuous u hu).measurable
  have hE := (energy_contMDiff u hu lam).continuous.measurable
  exact Real.continuous_sqrt.measurable.comp (hN.div (hE.mul hD))

private theorem measurable_regularizedLogEnergyGradient (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam eps : ℝ) :
    Measurable (regularizedLogEnergyGradient u lam eps) := by
  have hN := (normSq_gradient_continuous
    (fun y ↦ energy lam (u y) (gradient u y)) (energy_contMDiff u hu lam)).measurable
  have hD := (normSq_gradient_continuous u hu).measurable
  have hE := (energy_contMDiff u hu lam).continuous.measurable
  exact Real.continuous_sqrt.measurable.comp (hN.div ((hE.add measurable_const).mul hD))

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]
  [BorelSpace M] in
/-- Away from the finite critical set the regularized weighted gradients converge
pointwise to the actual weighted logarithmic-energy gradient. -/
theorem ae_tendsto_regularizedLogEnergyGradient (μ : Measure M) [NullSingletonClass μ]
    (u : M → ℝ) (lam : ℝ) (hlam : 0 < lam) (hcrit : (criticalSet u).Finite)
    (eps : ℕ → ℝ) (heps : Tendsto eps atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ regularizedLogEnergyGradient u lam (eps n) x)
      atTop (𝓝 (weightedLogEnergyGradient u lam x)) := by
  filter_upwards [hcrit.countable.ae_notMem μ] with x hx
  have hg : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  have hE : energy lam (u x) (gradient u x) ≠ 0 :=
    ((energy_pos_iff hlam).mpr (Or.inl hg)).ne'
  have hden : energy lam (u x) (gradient u x) * ‖gradient u x‖ ^ 2 ≠ 0 :=
    mul_ne_zero hE (pow_ne_zero _ (norm_ne_zero_iff.mpr hg))
  have hadd : Tendsto (fun n ↦ energy lam (u x) (gradient u x) + eps n)
      atTop (𝓝 (energy lam (u x) (gradient u x))) := by
    simpa only [add_zero] using tendsto_const_nhds.add heps
  exact Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_const_nhds.div (hadd.mul tendsto_const_nhds) hden)

/-- Fatou transfers a common regularized weighted-gradient bound to the actual
weighted logarithmic-energy length, with the same exponent and constant. -/
theorem eLpNorm_weightedLogEnergyGradient_le_of_regularized_bound
    (μ : Measure M) [NullSingletonClass μ] (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ) (hlam : 0 < lam)
    (hcrit : (criticalSet u).Finite) (eps : ℕ → ℝ)
    (heps : Tendsto eps atTop (𝓝 0)) (p C : ℝ≥0∞)
    (hbound : ∀ n, eLpNorm (regularizedLogEnergyGradient u lam (eps n)) p μ ≤ C) :
    eLpNorm (weightedLogEnergyGradient u lam) p μ ≤ C := by
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound)
    (fun n ↦ (measurable_regularizedLogEnergyGradient u hu lam (eps n)).aestronglyMeasurable)
    (measurable_weightedLogEnergyGradient u hu lam).aestronglyMeasurable
    (ae_tendsto_regularizedLogEnergyGradient μ u lam hlam hcrit eps heps)

omit [BorelSpace M] in
private theorem ae_logGradient_norm_formula (μ : Measure M) [NullSingletonClass μ]
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ)
    (hlam : 0 < lam) (hcrit : (criticalSet u).Finite) :
    (fun x ↦ ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖)
      =ᵐ[μ] (fun x ↦ (energy lam (u x) (gradient u x))⁻¹ *
        Real.sqrt (‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2)) := by
  filter_upwards [hcrit.countable.ae_notMem μ] with x hx
  have hg : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  have hE : 0 < energy lam (u x) (gradient u x) := (energy_pos_iff hlam).mpr (Or.inl hg)
  rw [weightedLogEnergy_gradient_log u hu lam hE, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hE), Real.sqrt_sq (norm_nonneg _)]

/-- The actual log-energy gradient norm is measurable up to null sets when the
critical set is finite; the totalized logarithm at critical zeros is immaterial. -/
theorem aestronglyMeasurable_norm_gradient_logEnergy_of_finite_criticalSet
    (μ : Measure M) [NullSingletonClass μ] (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ)
    (hlam : 0 < lam) (hcrit : (criticalSet u).Finite) :
    AEStronglyMeasurable
      (fun x ↦ ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖) μ := by
  have hE := (energy_contMDiff u hu lam).continuous.measurable
  have hN := (normSq_gradient_continuous
    (fun y ↦ energy lam (u y) (gradient u y)) (energy_contMDiff u hu lam)).measurable
  exact (hE.inv.mul (Real.continuous_sqrt.measurable.comp hN)).aestronglyMeasurable.congr
    (ae_logGradient_norm_formula μ u hu lam hlam hcrit).symm

/-- Both actual weighted and ordinary log-energy gradient lengths inherit every
finite common Lp bound for the regularized weighted lengths. -/
theorem memLp_logEnergyGradients_of_regularized_bound
    (μ : Measure M) [NullSingletonClass μ] (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ) (hlam : 0 < lam)
    (hcrit : (criticalSet u).Finite) (eps : ℕ → ℝ)
    (heps : Tendsto eps atTop (𝓝 0)) (p C : ℝ≥0∞) (hC : C < ⊤)
    (hbound : ∀ n, eLpNorm (regularizedLogEnergyGradient u lam (eps n)) p μ ≤ C) :
    MemLp (weightedLogEnergyGradient u lam) p μ ∧
      eLpNorm (weightedLogEnergyGradient u lam) p μ ≤ C ∧
      MemLp (fun x ↦ ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖) p μ ∧
      eLpNorm (fun x ↦ ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖) p μ ≤ C := by
  have hA := eLpNorm_weightedLogEnergyGradient_le_of_regularized_bound μ u hu lam hlam
    hcrit eps heps p C hbound
  have hGm := aestronglyMeasurable_norm_gradient_logEnergy_of_finite_criticalSet
    μ u hu lam hlam hcrit
  have hpoint : ∀ᵐ x ∂μ,
      ‖(‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖ : ℝ)‖ ≤
        weightedLogEnergyGradient u lam x := by
    filter_upwards [hcrit.countable.ae_notMem μ] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      norm_gradient_logEnergy_le_of_not_critical u hu lam hlam hx
  have hG : eLpNorm (fun x ↦ ‖gradient (fun y ↦ Real.log
      (energy lam (u y) (gradient u y))) x‖) p μ ≤ C :=
    (eLpNorm_mono_ae_real hGm hpoint).trans hA
  exact ⟨hA.trans_lt hC, hA, hG.trans_lt hC, hG⟩

end CriticalPoint
