module

public import CriticalPoint.Asymptotics.PlanarLimitLorentzian
public import CriticalPoint.Analysis.DilationLocalBounds
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! The truncated Dirichlet budget for the actual centered dilations in §6.2. -/

public section
open Filter MeasureTheory Set Real
open scoped Topology ContDiff Manifold

namespace CriticalPoint

theorem fderiv_log_nonnegative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} (hE : Differentiable ℝ E) (h0 : ∀ x, 0 ≤ E x) (x : X) :
    fderiv ℝ (fun z ↦ log (E z)) x = (E x)⁻¹ • fderiv ℝ E x := by
  by_cases he : E x = 0
  · simp only [he, inv_zero, zero_smul]
    by_cases h : DifferentiableAt ℝ (fun z ↦ log (E z)) x
    · have hl : ∀ᶠ y in 𝓝 x, -1 < log (E y) :=
        h.continuousAt.eventually (lt_mem_nhds (by simp [he]))
      have hu : ∀ᶠ y in 𝓝 x, E y < exp (-1) :=
        (hE x).continuousAt.eventually (gt_mem_nhds (by rw [he]; positivity))
      have hz : (fun z ↦ log (E z)) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        filter_upwards [hl, hu] with y hy hz
        by_cases hEy : E y = 0
        · simp [hEy]
        · exact False.elim ((not_lt_of_ge hy.le) ((log_lt_iff_lt_exp (lt_of_le_of_ne
            (h0 y) (Ne.symm hEy))).mpr hz))
      simpa using hz.fderiv_eq (𝕜 := ℝ)
    · exact fderiv_zero_of_not_differentiableAt h
  · exact fderiv.log (hE x) he

namespace SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

theorem planar_energy_calculus {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U) :
    let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
    ContDiff ℝ ∞ E ∧ ∀ x, fderiv ℝ U x = 0 → fderiv ℝ E x = 0 := by
  intro E
  let L := (InnerProductSpace.toDual ℝ Plane).symm
  let G := fun x ↦ L (fderiv ℝ U x)
  have hG : ContDiff ℝ ∞ G := L.toContinuousLinearEquiv.contDiff.comp (hU.fderiv_right (by simp))
  have heq : E = fun x ↦ U x ^ 2 + ‖G x‖ ^ 2 := by simp [E, G]
  refine ⟨heq ▸ (hU.pow 2).add (hG.norm_sq (𝕜 := ℝ)), ?_⟩
  intro x hx
  have hg : G x = 0 := by simp [G,hx]
  rw [heq]
  exact (((hU.differentiable (by simp) x).hasFDerivAt.pow 2).add
    (hG.differentiable (by simp) x).hasFDerivAt.norm_sq).fderiv.trans (by simp [hx,hg])

/-- The actual smooth approximations to every dilation have uniform local
first moments of the centered scalar and of its differential. -/
theorem planar_regularized_dilation_local_bounds {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) :
    let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
    ∀ r ≥ 1, ∃ B : ℝ, ∀ ε > 0, ∀ R > (0 : ℝ),
      let v := fun x : Plane ↦ log (E (R • x) + ε)
      (∫ x in Metric.ball (0 : Plane) r, |v x - ⨍ y in Metric.ball (0 : Plane) 1, v y|) ≤ B ∧
      (∫ x in Metric.ball (0 : Plane) r, ‖fderiv ℝ v x‖) ≤ B := by
  intro E r hr
  obtain ⟨K, hK, hL⟩ := s.planar_limit_regularized_lorentzian_bound hφ
    (hU.of_le (by simp)) hu hd hdd
  obtain ⟨B, hB⟩ := dilated_local_logEnergy_bounds r K hr hK
  obtain ⟨hE,hzero⟩ := planar_energy_calculus hU
  change ContDiff ℝ ∞ E at hE
  refine ⟨B, ?_⟩
  intro ε hε R hR
  have hpos (x : Plane) : 0 < E x + ε := by dsimp [E]; positivity
  let f := fun x ↦ log (E x + ε)
  have hf : ContDiff ℝ ∞ f := (hE.add contDiff_const).log fun x ↦ (hpos x).ne'
  apply hB f hf _ R hR
  intro H hH m
  let d := fun x ↦ H^2 + (f x - m)^2
  let A := fun x ↦ ‖fderiv ℝ f x‖^2 / d x
  let W := fun x ↦ ‖fderiv ℝ E x‖^2 / (‖fderiv ℝ U x‖^2 * (E x + ε) * d x)
  obtain ⟨hi,hI⟩ := hL ε hε.le m H hH
  change Integrable W at hi
  change (∫ x, W x) ≤ _ at hI
  have hle (x : Plane) : A x ≤ W x := by
    have hD : fderiv ℝ f x = (E x + ε)⁻¹ • fderiv ℝ E x := by
      change fderiv ℝ (fun x ↦ log (E x + ε)) x = _
      rw [fderiv.log ((hE.differentiable (by simp) x).add_const _) (hpos x).ne', fderiv_add_const]
    dsimp only [A, W]
    rw [hD, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos x).le)]
    by_cases hz : fderiv ℝ U x = 0
    · simp [hz, show fderiv ℝ E x = 0 from hzero x hz]
    have hdpos : 0 < d x := by dsimp [d]; positivity
    have hgrad := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hae : ‖fderiv ℝ U x‖^2 ≤ E x + ε := by dsimp [E]; linarith [sq_nonneg (U x)]
    rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_div, div_le_div_iff₀ (by positivity [hpos x])
      (by positivity [hpos x])]
    gcongr
    simpa only [sq] using mul_le_mul_of_nonneg_right hae (hpos x).le
  have hd0 (x : Plane) : 0 ≤ d x := by dsimp [d]; positivity
  have hm : Measurable A := ((hf.continuous_fderiv (by simp)).norm.pow 2).measurable.div
    ((continuous_const.add ((hf.continuous.sub continuous_const).pow 2)).measurable)
  have hAi : Integrable A := hi.mono' hm.aestronglyMeasurable (.of_forall fun x ↦ by
    simpa only [Real.norm_of_nonneg (show 0 ≤ A x from div_nonneg (sq_nonneg _) (hd0 x))] using hle x)
  exact ⟨hAi,(integral_mono hAi hi hle).trans hI⟩

/-- The integral over the full truncation strip is bounded uniformly in the
dilation and in the additive normalization, including at critical points. -/
theorem planar_dilation_truncated_energy {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) :
    let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
    ∃ C : ℝ, 0 < C ∧ ∀ R > (0 : ℝ), ∀ m : ℝ, ∀ T > 0,
      let v := fun x : Plane ↦ log (E (R • x)) - m
      IntegrableOn (fun x ↦ ‖fderiv ℝ v x‖ ^ 2) {x | |v x| ≤ T} ∧
        (∫ x in {x | |v x| ≤ T}, ‖fderiv ℝ v x‖ ^ 2) ≤ C * T := by
  intro E
  obtain ⟨K, hK, hL⟩ := s.planar_limit_lorentzian_bound hφ (hU.of_le (by simp)) hu hd hdd
  obtain ⟨hE,hzero⟩ := planar_energy_calculus hU
  change ContDiff ℝ ∞ E at hE
  have he (x : Plane) : 0 ≤ E x := by dsimp [E]; positivity
  change ∀ x, fderiv ℝ U x = 0 → fderiv ℝ E x = 0 at hzero
  let v₀ := fun x ↦ log (E x)
  have hD := fderiv_log_nonnegative (hE.differentiable (by simp)) he
  refine ⟨2 * K * π, by positivity, ?_⟩
  intro R hR m T hT v
  let W := fun x ↦ ‖fderiv ℝ E x‖ ^ 2 /
    (‖fderiv ℝ U x‖ ^ 2 * E x * (T ^ 2 + (v₀ x - m) ^ 2))
  obtain ⟨hi,hI⟩ := hL m T hT
  change Integrable W at hi
  change (∫ x, W x) ≤ _ at hI
  have hW (x : Plane) : 0 ≤ W x := by dsimp [W]; positivity [he x]
  have hstrip (x : Plane) (hx : |v₀ x - m| ≤ T) :
      ‖fderiv ℝ v₀ x‖ ^ 2 ≤ (2 * T ^ 2) * W x := by
    rw [show fderiv ℝ v₀ x = _ from hD x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (he x))]
    by_cases hz : fderiv ℝ U x = 0
    · simp [W, hz, hzero x hz]
    have ha := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hae : ‖fderiv ℝ U x‖ ^ 2 ≤ E x := le_add_of_nonneg_left (sq_nonneg _)
    have hep := ha.trans_le hae
    have ht : (v₀ x - m)^2 ≤ T^2 := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
    dsimp only [W]
    rw [mul_pow, inv_pow, ← div_eq_inv_mul]
    rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hep) (by positivity)]
    calc
      _ ≤ ‖fderiv ℝ E x‖ ^ 2 * ((E x * E x) * (2 * T ^ 2)) := by
        gcongr
        linarith
      _ = _ := by ring
  let S := {x : Plane | |v x| ≤ T}
  have hS : MeasurableSet S :=
    measurableSet_le ((hE.continuous.measurable.comp (continuous_const_smul R).measurable).log.sub
      measurable_const).norm measurable_const
  let F := fun x : Plane ↦ (R^2 * (2*T^2)) * W (R • x)
  have hFi : Integrable F := (integrable_comp_smul_iff volume W hR.ne').mpr hi |>.const_mul _
  have hF0 (x : Plane) : 0 ≤ F x := by dsimp only [F]; positivity [hW (R • x)]
  have hDv (x : Plane) : fderiv ℝ v x = R • fderiv ℝ v₀ (R • x) := by
    change fderiv ℝ (fun z : Plane ↦ v₀ (R • z) - m) x = _
    rw [fderiv_sub_const, fderiv_comp_smul]
  have hm : Measurable (fun x ↦ ‖fderiv ℝ v x‖ ^ 2) := by
    simp_rw [hDv, show ∀ y, fderiv ℝ v₀ y = _ from hD]
    exact (((hE.continuous.measurable.inv.smul (hE.continuous_fderiv (by simp)).measurable).comp
      (continuous_const_smul R).measurable).const_smul R).norm.pow_const 2
  have hle : ∀ᵐ x ∂volume.restrict S, ‖fderiv ℝ v x‖ ^ 2 ≤ F x := by
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [hDv, norm_smul, Real.norm_of_nonneg hR.le, mul_pow]
    exact (mul_le_mul_of_nonneg_left (hstrip _ hx) (sq_nonneg R)).trans_eq (mul_assoc ..).symm
  have hInt := hFi.integrableOn.mono' hm.aestronglyMeasurable
    (hle.mono fun x hx ↦ by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx)
  refine ⟨hInt, (integral_mono_ae hInt hFi.integrableOn hle).trans
    ((setIntegral_le_integral hFi (.of_forall hF0)).trans ?_)⟩
  have hchange := Measure.setIntegral_comp_smul_of_pos volume W univ hR
  simp only [Measure.restrict_univ, Set.smul_set_univ₀ hR.ne', smul_eq_mul,
    show Module.finrank ℝ Plane = 2 by simp [Plane]] at hchange
  change (∫ x, (R^2 * (2*T^2)) * W (R • x)) ≤ _
  rw [integral_const_mul, hchange]
  calc
    _ = (2*T^2) * ∫ x, W x := by field_simp
    _ ≤ (2*T^2) * (K * π / T) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by field_simp

end SphereWavelengthSequence
end CriticalPoint
