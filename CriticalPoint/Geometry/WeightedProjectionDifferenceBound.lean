module

public import CriticalPoint.Geometry.WeightedAuxiliaryTensorEstimates
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-!
# Actual weighted projection difference decay

Fix a smooth metric g and a critical-point bound N on a compact Hausdorff smooth
Borel surface. One positive constant C, chosen before u, the positive eigenvalue
lam, and any pointwise actual-metric orthonormal basis b, bounds the squared
Hilbert-Schmidt norm of the actual weighted difference
D = f(log E) * (auxiliaryTensor u lam - gradientProjection u),
where f(s)=1/(1+s^2). Its actual integral is at most C/lam. The squared norm is
genuinely integrable, and its square root is genuinely in L2. No regularity or
measurability of the basis choice, logarithmic normalization, or assumed error
estimate is needed. For any genuine sequence with positive eigenvalues tending
to infinity and the same critical-point bound, the actual intrinsic scalar norm
of D tends strongly to zero in L3/2 for the original Riemannian volume.

Off the actual finite critical set, Proposition 3.4 identifies the unweighted
squared Hilbert-Schmidt norm with u^2/(2*norm(grad u)^2)*norm(grad log E)^2.
The scalar identity proves measurability independently of b. Since E>=lam*u^2
and 0<f<=1, the squared norm of D is at most 1/(2*lam) times the actual
Lorentzian integrand weightedLogEnergyGradient^2/(1+(log E)^2). The genuine
Lorentzian estimate with R=1 supplies integrability and the uniform bound.
Finite volume compares L3/2 to L2; the actual integral bound and lam tending
to infinity therefore yield the sequence error convergence.

These are intrinsic Hilbert-Schmidt statements for the original metric.
Transport to a chart's operator norm requires the genuine local frame bounds;
no equality with a coordinate operator norm or convergence of the projection
fields is assumed. This supplies the actual small-error input for the separate
positive-weight projection-limit recovery theorem, not tensor compactness.

Source: Gu-Yau, `critical-points.pdf`, Proposition 3.4 and the Lorentzian
weighted-gradient estimate used in the weighted projection compactness step.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal NNReal
noncomputable section
namespace CriticalPoint.WeightedProjectionDifferenceBound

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

private theorem gradient_norm_continuous (f : M → ℝ)
    (hf : ContMDiff model 𝓘(ℝ,ℝ) ∞ f) : Continuous (fun x ↦ ‖gradient f x‖) := by
  have h := gradient_contMDiff f hf
  have hs := (h.inner_bundle h).continuous.sqrt
  simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq_eq_abs,abs_norm] using hs

private theorem weighted_difference_HS_identity
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) (hlam : 0<lam)
    (hreg : ZeroIsRegular u) {x : M} (hx : x∉criticalSet u)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    (∑ i, ‖(auxiliaryTensorWeight (Real.log (energy lam (u x) (gradient u x))) •
      (auxiliaryTensor u lam x-gradientProjection u x)) (b i)‖^2)=
      auxiliaryTensorWeight (Real.log (energy lam (u x) (gradient u x)))^2*
        (u x^2/(2*‖gradient u x‖^2)*
          ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖^2) := by
  rw [← (auxiliaryTensor_sub_gradientProjection_identities u lam hu hx
    (energy_pos_on_surface hlam hreg x) b).1]
  simp only [smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    ← Finset.mul_sum]

private theorem weighted_difference_HS_bound
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) (hlam : 0<lam)
    (hreg : ZeroIsRegular u) {x : M} (hx : x∉criticalSet u)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    (∑ i, ‖(auxiliaryTensorWeight (Real.log (energy lam (u x) (gradient u x))) •
      (auxiliaryTensor u lam x-gradientProjection u x)) (b i)‖^2)≤
      (1/(2*lam))*(weightedLogEnergyGradient u lam x^2/
        (1+Real.log (energy lam (u x) (gradient u x))^2)) := by
  have ha : 0<‖gradient u x‖ := norm_pos_iff.2 (fun hg ↦ hx ((gradient_eq_zero_iff u x).mp hg))
  have hE := energy_pos_on_surface hlam hreg x
  have hsource : weightedLogEnergyGradient u lam x^2=
      energy lam (u x) (gradient u x)/‖gradient u x‖^2*
        ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖^2 := by
    rw [weightedLogEnergyGradient_eq_source u hu.1 lam hlam hreg x,mul_pow,div_pow,Real.sq_sqrt hE.le]
  rw [weighted_difference_HS_identity u lam hu hlam hreg hx b,hsource]
  apply scalar_weighted_difference_bound hlam ha
  simp only [energy]
  exact le_add_of_nonneg_left (sq_nonneg _)

end Ambient

end CriticalPoint.WeightedProjectionDifferenceBound

open CriticalPoint.WeightedProjectionDifferenceBound
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

public theorem exists_uniform_weighted_projection_difference_bound
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric M) (N : ℕ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0<C ∧ ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 0<lam →
      IsMorse u → ZeroIsRegular u → (criticalSet u).encard≤N →
      ∀ b : ∀ x, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x),
        let H : M → ℝ := fun x ↦ ∑ i, ‖(auxiliaryTensorWeight
          (Real.log (energy lam (u x) (gradient u x))) •
            (auxiliaryTensor u lam x-gradientProjection u x)) (b x i)‖^2
        MemLp (fun x ↦ Real.sqrt (H x)) 2 (riemannianVolume g) ∧
          Integrable H (riemannianVolume g) ∧
          (∫ x, H x ∂riemannianVolume g)≤C/lam := by
  let _weightedProjectionMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  let μ := riemannianVolume g
  let K : ℝ := ∫ x, |gaussianCurvature (M := M) x| ∂μ
  let D : ℝ := (4*Real.pi*N+2*K)*Real.pi
  let C : ℝ := 1+D
  have hK : 0≤K := integral_nonneg (fun x ↦ abs_nonneg _)
  have hD : 0≤D := by dsimp only [D]; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u lam hu hlam hm hreg hN b
  let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  let H : M → ℝ := fun x ↦ ∑ i, ‖(auxiliaryTensorWeight (v x) •
    (auxiliaryTensor u lam x-gradientProjection u x)) (b x i)‖^2
  let L : M → ℝ := fun x ↦ weightedLogEnergyGradient u lam x^2/(1+v x^2)
  have hH0 (x : M) : 0≤H x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hS : (criticalSet u).Finite := finite_of_encard_le_coe hN
  have hae : ∀ᵐ x ∂μ, x∉criticalSet u := by
    apply ae_iff.mpr
    convert hS.countable.measure_zero μ using 2
    ext x
    simp only [Set.mem_ofPred_eq,not_not]
  have hvc : Continuous v := (log_energy_contMDiff u hu.1 hlam hreg).continuous
  have hgrad : Continuous (fun x ↦ ‖gradient u x‖) := gradient_norm_continuous u hu.1
  have hgradv : Continuous (fun x ↦ ‖gradient v x‖) :=
    gradient_norm_continuous v (log_energy_contMDiff u hu.1 hlam hreg)
  have hum : Measurable u := hu.1.continuous.measurable
  have hvm : Measurable v := hvc.measurable
  have hgm : Measurable (fun x ↦ ‖gradient u x‖) := hgrad.measurable
  have hgvm : Measurable (fun x ↦ ‖gradient v x‖) := hgradv.measurable
  have hscalar : Measurable (fun x ↦ auxiliaryTensorWeight (v x)^2*
      (u x^2/(2*‖gradient u x‖^2)*‖gradient v x‖^2)) := by
    dsimp only [auxiliaryTensorWeight]
    fun_prop
  have hHmeas : AEStronglyMeasurable H μ := hscalar.aestronglyMeasurable.congr (by
    filter_upwards [hae] with x hx
    exact (weighted_difference_HS_identity u lam hu hlam hreg hx (b x)).symm)
  obtain ⟨hB,hbound⟩ := integral_weightedLogEnergyGradient_lorentzian_le
    g u lam hu hlam hm hreg N hN 1 (by norm_num)
  have hL : Integrable L μ := by
    convert hB.integrable_sq using 1
    funext x
    rw [div_pow,Real.sq_sqrt (by positivity)]
    simp only [one_pow]
    rfl
  have hLD : (∫ x,L x ∂μ)≤D := by simpa only [one_pow,div_one] using hbound
  have hpoint : ∀ᵐ x ∂μ,H x≤(1/(2*lam))*L x := hae.mono (fun x hx ↦
    weighted_difference_HS_bound u lam hu hlam hreg hx (b x))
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

public theorem tendsto_weighted_projection_difference_eLpNorm
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric M) (N : ℕ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
      (∀ n, IsEigenfunction (u n) (lam n)) → (∀ n, 0<lam n) →
      (∀ n, IsMorse (u n)) → (∀ n, ZeroIsRegular (u n)) →
      (∀ n, (criticalSet (u n)).encard≤N) → Tendsto lam atTop atTop →
      ∀ b : ∀ (_n : ℕ) x, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x),
        Tendsto (fun n ↦ eLpNorm (fun x ↦ Real.sqrt (∑ i, ‖(auxiliaryTensorWeight
          (Real.log (energy (lam n) (u n x) (gradient (u n) x))) •
            (auxiliaryTensor (u n) (lam n) x-gradientProjection (u n) x)) (b n x i)‖^2))
          (3/2) (riemannianVolume g)) atTop (𝓝 0) := by
  let _weightedProjectionMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  let μ := riemannianVolume g
  obtain ⟨C,_,hC⟩ := exists_uniform_weighted_projection_difference_bound g N
  intro u lam hu hlam hm hreg hN ht b
  let H : ℕ → M → ℝ := fun n x ↦ ∑ i, ‖(auxiliaryTensorWeight
    (Real.log (energy (lam n) (u n x) (gradient (u n) x))) •
      (auxiliaryTensor (u n) (lam n) x-gradientProjection (u n) x)) (b n x i)‖^2
  let S : ℕ → M → ℝ := fun n x ↦ Real.sqrt (H n x)
  have hH0 (n : ℕ) (x : M) : 0≤H n x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hdata : ∀ n, MemLp (S n) 2 μ ∧ Integrable (H n) μ ∧ (∫ x,H n x ∂μ)≤C/lam n :=
    fun n ↦ hC (u n) (lam n) (hu n) (hlam n) (hm n) (hreg n) (hN n) (b n)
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
