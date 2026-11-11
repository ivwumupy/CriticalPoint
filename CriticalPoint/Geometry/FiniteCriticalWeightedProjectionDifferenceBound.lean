module

public import CriticalPoint.Geometry.WeightedAuxiliaryTensorEstimates
public import CriticalPoint.Geometry.SingularLogGradientTransfer
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Weighted projection error from a finite-critical Lorentzian bound

For a smooth eigenfunction with positive eigenvalue and finitely many critical
points, the squared intrinsic weighted auxiliary-minus-gradient projection
error is bounded by the Lorentzian logarithmic-gradient integrand divided by
twice the eigenvalue, away from the null critical set. An explicit common
Lorentzian integral bound therefore gives uniform L² control and strong L3/2
error decay when the eigenvalues diverge. No Morse or regular-zero condition
is required. All fields and the volume are the actual production definitions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal NNReal
noncomputable section
namespace CriticalPoint.FiniteCriticalWeightedProjectionDifferenceBound

private theorem scalar_weighted_difference_bound {lam E a u v w : ℝ}
    (hlam : 0<lam) (ha : 0<a) (hE : lam*u^2≤E) :
    auxiliaryTensorWeight v^2*(u^2/(2*a^2)*w^2)≤
      (1/(2*lam))*(E/a^2*w^2/(1+v^2)) := by
  have hF : 0<1+v^2 := by positivity
  have hfp : 0≤auxiliaryTensorWeight v := by dsimp [auxiliaryTensorWeight]; positivity
  have hf1 : auxiliaryTensorWeight v≤1 := (inv_le_one₀ hF).2 (by nlinarith [sq_nonneg v])
  have hff : auxiliaryTensorWeight v^2≤auxiliaryTensorWeight v := by nlinarith
  have hu : u^2≤E/lam := (le_div_iff₀ hlam).2 (by nlinarith)
  calc
    _ ≤ auxiliaryTensorWeight v*(u^2/(2*a^2)*w^2) :=
      mul_le_mul_of_nonneg_right hff (by positivity)
    _ ≤ auxiliaryTensorWeight v*((E/lam)/(2*a^2)*w^2) := by
      apply mul_le_mul_of_nonneg_left _ hfp
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact div_le_div_of_nonneg_right hu (by positivity)
    _ = _ := by dsimp [auxiliaryTensorWeight]; field_simp

section Ambient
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

private theorem gradient_norm_continuous (f : M → ℝ)
    (hf : ContMDiff model 𝓘(ℝ,ℝ) ∞ f) : Continuous (fun x ↦ ‖gradient f x‖) := by
  have h := gradient_contMDiff f hf
  have hs := (h.inner_bundle h).continuous.sqrt
  simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq_eq_abs,abs_norm] using hs

private theorem weighted_difference_HS_identity
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) (hlam : 0<lam)
    {x : M} (hx : x∉criticalSet u)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    (∑ i, ‖(auxiliaryTensorWeight (Real.log (energy lam (u x) (gradient u x))) •
      (auxiliaryTensor u lam x-gradientProjection u x)) (b i)‖^2)=
      auxiliaryTensorWeight (Real.log (energy lam (u x) (gradient u x)))^2*
        (u x^2/(2*‖gradient u x‖^2)*
          ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖^2) := by
  rw [← (auxiliaryTensor_sub_gradientProjection_identities u lam hu hx
    ((energy_pos_iff hlam).mpr
      (Or.inl (fun hg ↦ hx ((gradient_eq_zero_iff u x).mp hg)))) b).1]
  simp only [smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    ← Finset.mul_sum]

private theorem weighted_difference_HS_bound
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) (hlam : 0<lam)
    {x : M} (hx : x∉criticalSet u)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    (∑ i, ‖(auxiliaryTensorWeight (Real.log (energy lam (u x) (gradient u x))) •
      (auxiliaryTensor u lam x-gradientProjection u x)) (b i)‖^2)≤
      (1/(2*lam))*(weightedLogEnergyGradient u lam x^2/
        (1+Real.log (energy lam (u x) (gradient u x))^2)) := by
  have ha : 0<‖gradient u x‖ := norm_pos_iff.2 (fun hg ↦ hx ((gradient_eq_zero_iff u x).mp hg))
  have hE : 0 < energy lam (u x) (gradient u x) :=
    (energy_pos_iff hlam).mpr (Or.inl (fun hg ↦ hx ((gradient_eq_zero_iff u x).mp hg)))
  have hsource : weightedLogEnergyGradient u lam x^2=
      energy lam (u x) (gradient u x)/‖gradient u x‖^2*
        ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖^2 := by
    rw [weightedLogEnergyGradient_eq_source_of_energy_pos u hu.1 lam hE,mul_pow,div_pow,Real.sq_sqrt hE.le]
  rw [weighted_difference_HS_identity u lam hu hlam hx b,hsource]
  apply scalar_weighted_difference_bound hlam ha
  simp only [energy]
  exact le_add_of_nonneg_left (sq_nonneg _)

end Ambient

end CriticalPoint.FiniteCriticalWeightedProjectionDifferenceBound

open CriticalPoint.FiniteCriticalWeightedProjectionDifferenceBound
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- A common Lorentzian integral bound controls the actual weighted projection
error for every pointwise orthonormal basis, without regular critical points. -/
public theorem exists_weighted_projection_difference_bound_of_lorentzian_bound
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric M) (D : ℝ) (hD : 0 ≤ D) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0<C ∧ ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 0<lam →
      (criticalSet u).Finite →
      Integrable (fun x ↦ weightedLogEnergyGradient u lam x ^ 2 /
        (1 + Real.log (energy lam (u x) (gradient u x)) ^ 2)) (riemannianVolume g) →
      (∫ x, weightedLogEnergyGradient u lam x ^ 2 /
        (1 + Real.log (energy lam (u x) (gradient u x)) ^ 2) ∂riemannianVolume g) ≤ D →
      ∀ b : ∀ x, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x),
        let H : M → ℝ := fun x ↦ ∑ i, ‖(auxiliaryTensorWeight
          (Real.log (energy lam (u x) (gradient u x))) •
            (auxiliaryTensor u lam x-gradientProjection u x)) (b x i)‖^2
        MemLp (fun x ↦ Real.sqrt (H x)) 2 (riemannianVolume g) ∧
          Integrable H (riemannianVolume g) ∧
          (∫ x, H x ∂riemannianVolume g)≤C/lam := by
  let _finiteCriticalProjectionMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  let μ := riemannianVolume g
  let C : ℝ := 1 + D
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u lam hu hlam hS hL hLD b
  let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  let H : M → ℝ := fun x ↦ ∑ i, ‖(auxiliaryTensorWeight (v x) •
    (auxiliaryTensor u lam x-gradientProjection u x)) (b x i)‖^2
  let L : M → ℝ := fun x ↦ weightedLogEnergyGradient u lam x^2/(1+v x^2)
  have hH0 (x : M) : 0≤H x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hae : ∀ᵐ x ∂μ, x∉criticalSet u := by
    apply ae_iff.mpr
    convert hS.countable.measure_zero μ using 2
    ext x
    simp only [Set.mem_ofPred_eq,not_not]
  have hgrad : Continuous (fun x ↦ ‖gradient u x‖) := gradient_norm_continuous u hu.1
  have hum : Measurable u := hu.1.continuous.measurable
  have hvm : Measurable v := (energy_contMDiff u hu.1 lam).continuous.measurable.log
  have hgm : Measurable (fun x ↦ ‖gradient u x‖) := hgrad.measurable
  have hgvm : AEStronglyMeasurable (fun x ↦ ‖gradient v x‖) μ :=
    aestronglyMeasurable_norm_gradient_logEnergy_of_finite_criticalSet μ u hu.1 lam hlam hS
  have hscalar : AEStronglyMeasurable (fun x ↦ auxiliaryTensorWeight (v x)^2*
      (u x^2/(2*‖gradient u x‖^2)*‖gradient v x‖^2)) μ := by
    have hw : Measurable (fun x ↦ auxiliaryTensorWeight (v x)^2 *
      (u x^2/(2*‖gradient u x‖^2))) := by
      dsimp only [auxiliaryTensorWeight]
      fun_prop
    have hm : AEStronglyMeasurable (fun x ↦
        (auxiliaryTensorWeight (v x)^2 * (u x^2/(2*‖gradient u x‖^2))) *
          ‖gradient v x‖^2) μ := hw.aestronglyMeasurable.mul (hgvm.pow 2)
    simpa only [mul_assoc] using hm
  have hHmeas : AEStronglyMeasurable H μ := hscalar.congr (by
    filter_upwards [hae] with x hx
    exact (weighted_difference_HS_identity u lam hu hlam hx (b x)).symm)
  have hpoint : ∀ᵐ x ∂μ,H x≤(1/(2*lam))*L x := hae.mono (fun x hx ↦
    weighted_difference_HS_bound u lam hu hlam hx (b x))
  have hHint : Integrable H μ := by
    apply (hL.const_mul (1/(2*lam))).mono' hHmeas
    filter_upwards [hpoint] with x hx
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hH0 x)] using hx
  have hHlp : MemLp (fun x ↦ Real.sqrt (H x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hHmeas)).mpr
    simpa only [Real.sq_sqrt (hH0 _)] using hHint
  refine ⟨hHlp,hHint,?_⟩
  calc
    (∫ x,H x ∂μ)≤∫ x,(1/(2*lam))*L x ∂μ :=
      integral_mono_ae hHint (hL.const_mul _) hpoint
    _ = (1/(2*lam))*(∫ x,L x ∂μ) := integral_const_mul _ _
    _ ≤ (1/(2*lam))*D := mul_le_mul_of_nonneg_left hLD (by positivity)
    _ ≤ C/lam := by dsimp only [C]; apply (le_div_iff₀ hlam).2; field_simp; nlinarith

/-- The intrinsic weighted projection error tends to zero in L3/2 for any
finite-critical sequence with a common Lorentzian integral bound. -/
public theorem tendsto_weighted_projection_difference_eLpNorm_of_lorentzian_bound
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric M) (D : ℝ) (hD : 0 ≤ D) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
      (∀ n, IsEigenfunction (u n) (lam n)) → (∀ n, 0<lam n) →
      (∀ n, (criticalSet (u n)).Finite) →
      (∀ n, Integrable (fun x ↦ weightedLogEnergyGradient (u n) (lam n) x ^ 2 /
        (1 + Real.log (energy (lam n) (u n x) (gradient (u n) x)) ^ 2))
          (riemannianVolume g)) →
      (∀ n, (∫ x, weightedLogEnergyGradient (u n) (lam n) x ^ 2 /
        (1 + Real.log (energy (lam n) (u n x) (gradient (u n) x)) ^ 2)
          ∂riemannianVolume g) ≤ D) →
      Tendsto lam atTop atTop →
      ∀ b : ∀ (_n : ℕ) x, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x),
        Tendsto (fun n ↦ eLpNorm (fun x ↦ Real.sqrt (∑ i, ‖(auxiliaryTensorWeight
          (Real.log (energy (lam n) (u n x) (gradient (u n) x))) •
            (auxiliaryTensor (u n) (lam n) x-gradientProjection (u n) x)) (b n x i)‖^2))
          (3/2) (riemannianVolume g)) atTop (𝓝 0) := by
  let _finiteCriticalProjectionMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  let μ := riemannianVolume g
  obtain ⟨C,_,hC⟩ := exists_weighted_projection_difference_bound_of_lorentzian_bound g D hD
  intro u lam hu hlam hS hL hLD ht b
  let H : ℕ → M → ℝ := fun n x ↦ ∑ i, ‖(auxiliaryTensorWeight
    (Real.log (energy (lam n) (u n x) (gradient (u n) x))) •
      (auxiliaryTensor (u n) (lam n) x-gradientProjection (u n) x)) (b n x i)‖^2
  let S : ℕ → M → ℝ := fun n x ↦ Real.sqrt (H n x)
  have hH0 (n : ℕ) (x : M) : 0≤H n x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hdata : ∀ n, MemLp (S n) 2 μ ∧ Integrable (H n) μ ∧ (∫ x,H n x ∂μ)≤C/lam n :=
    fun n ↦ hC (u n) (lam n) (hu n) (hlam n) (hS n) (hL n) (hLD n) (b n)
  have hint : Tendsto (fun n ↦ ∫ x,H n x ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ integral_nonneg (hH0 n)) (fun n ↦ (hdata n).2.2) (ht.const_div_atTop C)
  have htwo : Tendsto (fun n ↦ eLpNorm (S n) 2 μ) atTop (𝓝 0) := by
    have hsq := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp hint)
    simp only [Real.sqrt_zero,ENNReal.ofReal_zero] at hsq
    convert hsq using 1
    funext n
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (hdata n).1]
    congr 1
    have hfun : (fun x ↦ ‖S n x‖^(2 : ℝ≥0∞).toReal)=H n := by
      funext x
      dsimp only [S]
      simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hH0 n x)]
    rw [hfun]
    simpa only [ENNReal.toReal_ofNat,one_div,Function.comp_apply] using (Real.sqrt_eq_rpow (∫ x,H n x ∂μ)).symm
  let V : ℝ≥0∞ := μ univ^((1/(3/2 : ℝ≥0∞).toReal)-(1/(2 : ℝ≥0∞).toReal))
  have hV : V≠(∞ : ℝ≥0∞) := by
    apply (ENNReal.rpow_lt_top_of_nonneg _ (measure_lt_top μ univ).ne).ne
    norm_num
  have hmul := ENNReal.Tendsto.mul_const htwo (Or.inr hV)
  simp only [zero_mul] at hmul
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
  · intro n
    exact bot_le
  · intro n
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by
      apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).2
      norm_num : (3/2 : ℝ≥0∞)≤2) (hdata n).1.aestronglyMeasurable

end CriticalPoint
