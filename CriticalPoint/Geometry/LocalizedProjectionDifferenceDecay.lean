module

public import CriticalPoint.Geometry.WeightedProjectionDifferenceBound
public import CriticalPoint.Geometry.EndomorphismCoordinates
public import CriticalPoint.Geometry.SurfaceCutoffLocalizationLp
import CriticalPoint.Geometry.MetricChartUniformBounds
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Tactic

/-!
# Actual native chart weighted projection error decay

Fix the original smooth metric g, a critical-point bound N, an actual surface
chart at p, and a smooth scalar cutoff chi whose closed support lies in the
true chart source. For any genuine positive-eigenvalue sequence with the
Morse, regular-zero and critical-count hypotheses and eigenvalues tending to
infinity, the actual native chart field
  chartScalarLocalization p chi z *
    endomorphismCoordinate p (f(log E_j) * (P_j-Q_j)) z
is genuinely a.e. strongly measurable and tends to zero in L3/2 for Lebesgue
measure on the native plane. The field takes values in Plane ->L[Real] Plane
with its coordinate operator norm. Here P_j and Q_j are the actual auxiliary
and gradient-line projections, and f(s)=1/(1+s^2). No coordinate error
estimate, measurable frame, projection convergence, or tensor compactness is
assumed. No logarithmic normalization is required.

The scalar cutoff is truly zero-extended by chartScalarLocalization; the Hom
coordinate is the raw canonical conjugation from EndomorphismCoordinates.
Thus no false convention for raw coordinates outside the chart target is
introduced. On the compact chart image of the cutoff support, the actual
metric quadratic bounds control both the canonical tangent chart map and its
inverse. The genuine inequality operatorNorm(D)<=HilbertSchmidtNorm(D), proved
by orthonormal-basis expansion and Cauchy-Schwarz, then bounds the native chart
norm by one fixed frame constant times the intrinsic scalar norm. This is an
inequality between genuinely different norms, not an isometric identification.

The exact projection-difference identity makes the intrinsic scalar norm
measurable even for an arbitrary nonmeasurable pointwise ONB: it is a countable
modification of an explicit measurable scalar. Actual Hom coordinates are
continuous away from the finite critical set on the true target. Injectivity
of the inverse chart preserves countability of that exceptional set, so
measurable extension proves measurability of the actual localized native
field. The proved scalar cutoff Lp bound transports the intrinsic L3/2 error
from WeightedProjectionDifferenceBound to the native chart, giving the actual
small-error premise for the separate positive-weight projection-limit transfer.
This does not supply strong compactness of the weighted tensor sequence.

Source: Gu-Yau, `critical-points.pdf`, the local-coordinate version of the
weighted projection-difference error in the compactness argument. The intrinsic
bound uses Proposition 3.4 and the actual Lorentzian weighted-gradient estimate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Bundle ContinuousLinearMap MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal NNReal
noncomputable section
namespace CriticalPoint.LocalizedProjectionDifferenceDecay

private lemma hs_apply_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ E) (A : E →L[ℝ] F) (v : E) :
    ‖A v‖ ^ 2 ≤ (∑ i, ‖A (b i)‖ ^ 2) * ‖v‖ ^ 2 := by
  have hrepr : v = ∑ i, inner ℝ (b i) v • b i := (b.sum_repr' v).symm
  have hinner (w : F) : inner ℝ (A v) w ^ 2 ≤
      (∑ i, inner ℝ (A (b i)) w ^ 2) * ‖v‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ inner ℝ (A (b i)) w) (fun i ↦ inner ℝ (b i) v)
    rw [b.sum_sq_inner_right v] at h
    have heq : inner ℝ (A v) w = ∑ i, inner ℝ (A (b i)) w * inner ℝ (b i) v := by
      calc
        _ = inner ℝ (A (∑ i, inner ℝ (b i) v • b i)) w := congrArg (fun z ↦ inner ℝ (A z) w) hrepr
        _ = _ := by
          rw [map_sum, sum_inner]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul, real_inner_smul_left, mul_comm]
    rwa [heq]
  have h := hinner (A v)
  have hbound : (∑ i, inner ℝ (A (b i)) (A v) ^ 2) ≤
      (∑ i, ‖A (b i)‖ ^ 2) * ‖A v‖ ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have h := norm_inner_le_norm (𝕜 := ℝ) (A (b i)) (A v)
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hs
  rw [real_inner_self_eq_norm_sq] at h
  by_cases hv : ‖A v‖ = 0
  · simpa only [hv, zero_pow (by decide : 2 ≠ 0)] using
      mul_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖A (b i)‖) (sq_nonneg ‖v‖)
  · have hp := sq_pos_of_ne_zero hv
    nlinarith [mul_le_mul_of_nonneg_right hbound (sq_nonneg ‖v‖)]

private lemma hs_opNorm_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ E) (A : E →L[ℝ] F) :
    ‖A‖ ≤ Real.sqrt (∑ i, ‖A (b i)‖ ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  exact hs_apply_le b A v

private theorem metric_frame_opNorm_bounds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hquad : ∀ v : F, c * ‖v‖ ^ 2 ≤ ‖e.symm v‖ ^ 2 ∧
      ‖e.symm v‖ ^ 2 ≤ C * ‖v‖ ^ 2) :
    ‖(e.symm : F →L[ℝ] E)‖ ≤ Real.sqrt C ∧
      ‖(e : E →L[ℝ] F)‖ ≤ Real.sqrt c⁻¹ := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC]
    exact (hquad v).2
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc.le)]
    have h := mul_le_mul_of_nonneg_left (hquad (e v)).1 (inv_nonneg.mpr hc.le)
    simpa only [e.symm_apply_apply, ContinuousLinearEquiv.coe_apply,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem exists_chart_frame_opNorm_bounds (g : SmoothMetric M) (p : M)
    (K : Set Plane) (hK : IsCompact K) (hU : K ⊆ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z ∈ K,
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z)‖ ≤ A ∧
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z)‖ ≤ B := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨c, C, hc, hcC, hquad⟩ := exists_metricChart_uniformBounds g p K hK hU
  refine ⟨Real.sqrt C, Real.sqrt c⁻¹, Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩
  intro z hz
  have hx : (extChartAt model p).symm z ∈
      (trivializationAt Plane (TangentSpace model : M → Type _) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target (hU hz)
  let e := (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearEquivAt ℝ
    ((extChartAt model p).symm z) hx
  have hq (v : Plane) : c * ‖v‖ ^ 2 ≤ ‖e.symm v‖ ^ 2 ∧
      ‖e.symm v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
    have h := (hquad z hz).2.2 v
    change c * ‖v‖ ^ 2 ≤ inner ℝ
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v)
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v) ∧ inner ℝ
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v)
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v) ≤ C * ‖v‖ ^ 2 at h
    simpa only [e, Trivialization.symm_continuousLinearEquivAt_eq,
      real_inner_self_eq_norm_sq] using h
  have h := metric_frame_opNorm_bounds e hc (hc.le.trans hcC) hq
  simpa only [e, Trivialization.coe_continuousLinearEquivAt_eq',
    Trivialization.symm_continuousLinearEquivAt_eq'] using h

section Ambient
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private def difference (u : M → ℝ) (lam : ℝ) (x : M) :
    TangentSpace model x →L[ℝ] TangentSpace model x :=
  auxiliaryTensorWeight (Real.log (energy lam (u x) (gradient u x))) •
    (auxiliaryTensor u lam x-gradientProjection u x)

private lemma difference_smoothAt (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ,ℝ) ∞ u) (hlam : 0<lam) (hreg : ZeroIsRegular u)
    {x : M} (hx : x∉criticalSet u) :
    ContMDiffAt model (model.prod 𝓘(ℝ,Plane →L[ℝ]Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ]Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ]TangentSpace model z) y (difference u lam y)) x := by
  have hv := log_energy_contMDiff u hu hlam hreg
  have hf : ContMDiff model 𝓘(ℝ,ℝ) ∞ (fun y ↦ auxiliaryTensorWeight
      (Real.log (energy lam (u y) (gradient u y)))) := by
    dsimp only [auxiliaryTensorWeight]
    apply (contMDiff_const.add (hv.pow 2)).inv₀
    intro y
    change 1+Real.log (energy lam (u y) (gradient u y))^2≠0
    positivity
  exact (hf x).smul_section
    ((auxiliaryTensor_contMDiffAt u lam hu (energy_pos_on_surface hlam hreg x).ne').sub_section
      (gradientProjection_contMDiffAt u hu hx))

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma coordinate_continuousAt (p : M)
    (U : ∀ x : M,TangentSpace model x →L[ℝ]TangentSpace model x) {z : Plane}
    (hz : z∈(extChartAt model p).target)
    (hU : ContMDiffAt model (model.prod 𝓘(ℝ,Plane →L[ℝ]Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ]Plane)
        (E := fun q : M ↦ TangentSpace model q →L[ℝ]TangentSpace model q) y (U y))
        ((extChartAt model p).symm z)) : ContinuousAt (endomorphismCoordinate p U) z := by
  let e := trivializationAt (Plane →L[ℝ]Plane)
    (fun q : M ↦ TangentSpace model q →L[ℝ]TangentSpace model q) p
  have hx : (extChartAt model p).symm z∈e.baseSet := by
    simpa only [e,hom_trivializationAt_baseSet,TangentBundle.trivializationAt_baseSet,
      extChartAt_source,mem_inter_iff,and_self] using (extChartAt model p).map_target hz
  have hc := (e.contMDiffAt_section_iff (IB := model) (n := ∞) hx).mp hU
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) p z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  exact (hc.comp z hi).continuousAt

private lemma coordinate_measurable_on_target [MeasurableSpace M] [BorelSpace M]
    (p : M) (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ,ℝ) ∞ u) (hlam : 0<lam) (hreg : ZeroIsRegular u)
    (hcritical : (criticalSet u).Finite) :
    Measurable (fun z : (extChartAt model p).target ↦ endomorphismCoordinate p (difference u lam) z) := by
  let U := (extChartAt model p).target
  let F : U → (Plane →L[ℝ]Plane) := fun z ↦ endomorphismCoordinate p (difference u lam) z
  let bad : Set U := {z | (extChartAt model p).symm z∈criticalSet u}
  have hi : Function.Injective (fun z : U ↦ (extChartAt model p).symm z) := by
    intro z w hzw
    apply Subtype.ext
    simpa only [(extChartAt model p).right_inv z.property,(extChartAt model p).right_inv w.property]
      using congrArg (extChartAt model p) hzw
  have hbad : bad.Countable := hcritical.countable.preimage hi
  apply ContinuousOn.measurable_of_countable_compl (s := badᶜ) _ (by simpa only [compl_compl])
  intro z hz
  exact ((coordinate_continuousAt p (difference u lam) z.property
    (difference_smoothAt u lam hu hlam hreg hz)).comp continuous_subtype_val.continuousAt).continuousWithinAt

omit [IsManifold model ∞ M] [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma scalarLocalization_on_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z∈(extChartAt model p).target) :
    chartScalarLocalization p f z=f ((extChartAt model p).symm z) := by
  dsimp only [chartScalarLocalization]
  exact Subtype.val_injective.extend_apply _ _ ⟨z,hz⟩

omit [IsManifold model ∞ M] [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma scalarLocalization_off_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z∉(extChartAt model p).target) : chartScalarLocalization p f z=0 := by
  dsimp only [chartScalarLocalization]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y,hy⟩
  exact hz (hy ▸ y.property)

private lemma localized_measurable [MeasurableSpace M] [BorelSpace M]
    (p : M) (χ : M → ℝ) (hχ : Continuous χ) (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ,ℝ) ∞ u) (hlam : 0<lam) (hreg : ZeroIsRegular u)
    (hcritical : (criticalSet u).Finite) :
    Measurable (fun z ↦ chartScalarLocalization p χ z • endomorphismCoordinate p (difference u lam) z) := by
  let U := (extChartAt model p).target
  have hU : MeasurableSet U := (isOpen_extChartAt_target (I := model) p).measurableSet
  let F : U → (Plane →L[ℝ]Plane) := fun z ↦ χ ((extChartAt model p).symm z) •
    endomorphismCoordinate p (difference u lam) z
  have hi : Continuous (fun z : U ↦ (extChartAt model p).symm z) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict
  have hF : Measurable F := (hχ.comp hi).measurable.smul
    (coordinate_measurable_on_target p u lam hu hlam hreg hcritical)
  have hext := (MeasurableEmbedding.subtype_coe hU).measurable_extend hF
    (measurable_const (a := (0 : Plane →L[ℝ]Plane)))
  convert hext using 1
  funext z
  by_cases hz : z∈U
  · rw [scalarLocalization_on_target p χ hz]
    exact (Subtype.val_injective.extend_apply F (fun _ : Plane ↦ (0 : Plane →L[ℝ]Plane)) ⟨z,hz⟩).symm
  · rw [scalarLocalization_off_target p χ hz]
    have he : Function.extend Subtype.val F (fun _ : Plane ↦ (0 : Plane →L[ℝ]Plane)) z=0 := by
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨y,hy⟩
      exact hz (hy ▸ y.property)
    rw [he]
    ext w
    simp

private lemma gradient_norm_continuous (f : M → ℝ)
    (hf : ContMDiff model 𝓘(ℝ,ℝ) ∞ f) : Continuous (fun x ↦ ‖gradient f x‖) := by
  have h := gradient_contMDiff f hf
  have hs := (h.inner_bundle h).continuous.sqrt
  simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq_eq_abs,abs_norm] using hs

private lemma intrinsic_norm_measurable [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) (hlam : 0<lam)
    (hreg : ZeroIsRegular u) (hcritical : (criticalSet u).Finite)
    (b : ∀ x, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    Measurable (fun x ↦ Real.sqrt (∑ i, ‖difference u lam x (b x i)‖^2)) := by
  let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  let H : M → ℝ := fun x ↦ ∑ i, ‖difference u lam x (b x i)‖^2
  let F : M → ℝ := fun x ↦ auxiliaryTensorWeight (v x)^2*
    (u x^2/(2*‖gradient u x‖^2)*‖gradient v x‖^2)
  have hum : Measurable u := hu.1.continuous.measurable
  have hvm : Measurable v := (log_energy_contMDiff u hu.1 hlam hreg).continuous.measurable
  have hgm : Measurable (fun x ↦ ‖gradient u x‖) := (gradient_norm_continuous u hu.1).measurable
  have hgvm : Measurable (fun x ↦ ‖gradient v x‖) :=
    (gradient_norm_continuous v (log_energy_contMDiff u hu.1 hlam hreg)).measurable
  have hF : Measurable F := by dsimp only [F,auxiliaryTensorWeight]; fun_prop
  have heq (x : M) (hx : x∉criticalSet u) : H x=F x := by
    dsimp only [H,F,difference]
    rw [← (auxiliaryTensor_sub_gradientProjection_identities u lam hu hx
      (energy_pos_on_surface hlam hreg x) (b x)).1]
    simp only [v,smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum]
  have hH : Measurable H := hF.measurable_of_countable_ne (hcritical.countable.mono (by
    intro x hx
    by_contra hnot
    exact hx (heq x hnot).symm))
  exact Real.continuous_sqrt.measurable.comp hH

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma coordinate_norm_le (p : M)
    (U : ∀ x : M,TangentSpace model x →L[ℝ]TangentSpace model x) (z : Plane)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model ((extChartAt model p).symm z))) :
    ‖endomorphismCoordinate p U z‖≤
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z)‖*
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z)‖*
      Real.sqrt (∑ i,‖U ((extChartAt model p).symm z) (b i)‖^2) := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  change ‖(τ.continuousLinearMapAt ℝ x).comp ((U x).comp (τ.symmL ℝ x))‖≤_
  calc
    _ ≤ ‖τ.continuousLinearMapAt ℝ x‖*(‖U x‖*‖τ.symmL ℝ x‖) :=
      (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖τ.continuousLinearMapAt ℝ x‖*(Real.sqrt (∑ i,‖U x (b i)‖^2)*‖τ.symmL ℝ x‖) := by
      gcongr
      exact hs_opNorm_le b (U x)
    _ = _ := by ring

end Ambient

end CriticalPoint.LocalizedProjectionDifferenceDecay

open CriticalPoint.LocalizedProjectionDifferenceDecay
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

public theorem tendsto_localized_weighted_projection_difference_eLpNorm
    (g : SmoothMetric M) (N : ℕ) (p : M) (χ : M → ℝ)
    (hχ : ContMDiff model 𝓘(ℝ,ℝ) ∞ χ)
    (hsource : tsupport χ⊆(extChartAt model p).source) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
      (∀ n, IsEigenfunction (u n) (lam n)) → (∀ n, 0<lam n) →
      (∀ n, IsMorse (u n)) → (∀ n, ZeroIsRegular (u n)) →
      (∀ n, (criticalSet (u n)).encard≤N) → Tendsto lam atTop atTop →
      let F : ℕ → Plane → (Plane →L[ℝ]Plane) := fun n z ↦
        chartScalarLocalization p χ z • endomorphismCoordinate p (fun x ↦
          auxiliaryTensorWeight (Real.log (energy (lam n) (u n x) (gradient (u n) x))) •
            (auxiliaryTensor (u n) (lam n) x-gradientProjection (u n) x)) z
      (∀ n, AEStronglyMeasurable (F n) volume) ∧
        Tendsto (fun n ↦ eLpNorm (F n) (3/2) volume) atTop (𝓝 0) := by
  let _localizedProjectionMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro u lam hu hlam hm hreg hN ht
  let F : ℕ → Plane → (Plane →L[ℝ]Plane) := fun n z ↦
    chartScalarLocalization p χ z • endomorphismCoordinate p (difference (u n) (lam n)) z
  let b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x) := fun x ↦ by
    have hd : Module.finrank ℝ (TangentSpace model x)=2 := by
      change Module.finrank ℝ Plane=2
      simp [Plane]
    exact (stdOrthonormalBasis ℝ (TangentSpace model x)).reindex (finCongr hd)
  let S : ℕ → M → ℝ := fun n x ↦ Real.sqrt (∑ i,‖difference (u n) (lam n) x (b x i)‖^2)
  have hSm (n : ℕ) : Measurable (S n) := intrinsic_norm_measurable (u n) (lam n) (hu n)
    (hlam n) (hreg n) (finite_of_encard_le_coe (hN n)) b
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (localized_measurable p χ hχ.continuous (u n) (lam n) (hu n).1 (hlam n) (hreg n)
      (finite_of_encard_le_coe (hN n))).aestronglyMeasurable
  refine ⟨hFm,?_⟩
  have hSzero : Tendsto (fun n ↦ eLpNorm (S n) (3/2) (riemannianVolume g)) atTop (𝓝 0) :=
    tendsto_weighted_projection_difference_eLpNorm g N u lam hu hlam hm hreg hN ht (fun _ ↦ b)
  let K : Set Plane := (extChartAt model p) '' tsupport χ
  obtain ⟨hK,hKt,hLocK⟩ := chartScalarLocalization_fixedSupport p χ
    (HasCompactSupport.of_compactSpace _) hsource
  obtain ⟨A,B,hA,hB,hframe⟩ := exists_chart_frame_opNorm_bounds g p K hK hKt
  obtain ⟨L,hL,hlocal,_⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hsource
    (3/2) (by
      apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).2
      norm_num) (by finiteness)
  have hlocalZero : Tendsto (fun n ↦ eLpNorm (chartScalarLocalization p (fun x ↦ χ x*S n x))
      (3/2) volume) atTop (𝓝 0) := by
    have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal L) hSzero (Or.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    · intro n; exact bot_le
    · intro n; exact (hlocal (S n) (hSm n)).2
  have hsupport : tsupport (chartScalarLocalization p χ)⊆K := by
    simpa only [mul_one] using hLocK (fun _ ↦ (1 : ℝ))
  have hpoint (n : ℕ) (z : Plane) : ‖F n z‖≤(B*A)*
      ‖chartScalarLocalization p (fun x ↦ χ x*S n x) z‖ := by
    by_cases hc : chartScalarLocalization p χ z=0
    · dsimp only [F]
      rw [hc]
      have hnonneg : 0≤(B*A)*‖chartScalarLocalization p (fun x ↦ χ x*S n x) z‖ := by positivity
      have heq : (0 : ℝ) • endomorphismCoordinate p (difference (u n) (lam n)) z=0 := by
        ext w
        simp
      rw [heq,norm_zero]
      exact hnonneg
    · have hzK : z∈K := hsupport (subset_tsupport _ hc)
      have hz := hKt hzK
      have hcoord := coordinate_norm_le p (difference (u n) (lam n)) z (b ((extChartAt model p).symm z))
      have hbound : ‖endomorphismCoordinate p (difference (u n) (lam n)) z‖≤
          (B*A)*S n ((extChartAt model p).symm z) := by
        apply hcoord.trans
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hframe z hzK).2 (hframe z hzK).1
          (ContinuousLinearMap.opNorm_nonneg _) hB) (Real.sqrt_nonneg _)
      dsimp only [F]
      rw [_root_.norm_smul,scalarLocalization_on_target p χ hz,
        scalarLocalization_on_target p (fun x ↦ χ x*S n x) hz]
      rw [norm_mul,Real.norm_eq_abs (S n ((extChartAt model p).symm z)),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ ≤ ‖χ ((extChartAt model p).symm z)‖*((B*A)*S n ((extChartAt model p).symm z)) :=
          mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
        _ = _ := by ring
  have hbound (n : ℕ) : eLpNorm (F n) (3/2) volume≤ENNReal.ofReal (B*A)*
      eLpNorm (chartScalarLocalization p (fun x ↦ χ x*S n x)) (3/2) volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hFm n) (Eventually.of_forall (hpoint n)) (3/2)
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (B*A)) hlocalZero (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro n; exact bot_le
  · exact hbound

end CriticalPoint
