module

public import CriticalPoint.Geometry.SingularAuxiliaryMeasurability
public import CriticalPoint.Geometry.SingularAuxiliaryPointwise
import CriticalPoint.Geometry.EndomorphismTraceSmoothness
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Linarith

/-!
# Auxiliary tensor estimates across a finite critical set

For a positive eigenvalue and finitely many critical points, an explicit
Lorentzian weighted logarithmic-energy integral bound gives uniform L² bounds
for the actual auxiliary tensor and divergence main term and an L¹ bound for
the remainder. The constants precede the eigenfunction and eigenvalue. No
Morse or regular-zero hypothesis is used. Local smoothness off the critical
set gives scalar norm measurability; the finite exceptional set is volume-null.
Pointwise inequalities and an integrable majorant then establish all guards.

This is the integrability step in the finite-critical-set extension of Gu–Yau,
Eq. (3.1) and Proposition 3.5. The Lorentzian bound is explicit; its derivation
from the critical-point count and the distributional divergence extension are
separate results.
-/

open Bundle Set Filter MeasureTheory ContinuousLinearMap
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

private lemma square_trace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    (b : OrthonormalBasis (Fin 2) ℝ V)
    (A : V →L[ℝ] V) (hsym : A.adjoint = A) :
    LinearMap.trace ℝ V (A.comp A).toLinearMap = ∑ i, ‖A (b i)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (A (A (b i))) = _
  rw [← A.adjoint_inner_left, hsym, real_inner_self_eq_norm_sq]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private abbrev homSection (A : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) :=
  fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
    (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (A y)

private lemma weightedAuxiliary_adjoint (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    (weightedAuxiliaryTensor u lam x).adjoint = weightedAuxiliaryTensor u lam x := by
  simp only [weightedAuxiliaryTensor, map_smul, map_sub, ContinuousLinearMap.adjoint_id,
    auxiliaryTensor_adjoint u lam hu]

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma hom_comp_smooth
    (A B : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hA : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection A) x)
    (hB : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection B) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (homSection (fun y ↦ (A y).comp (B y))) x := by
  let t := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hAC := ((contMDiffAt_hom_bundle _).mp hA).2
  have hBC := ((contMDiffAt_hom_bundle _).mp hB).2
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (hAC.clm_comp hBC).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  rw [ContinuousLinearMap.inCoordinates_eq hy hy,
    ContinuousLinearMap.inCoordinates_eq hy hy, ContinuousLinearMap.inCoordinates_eq hy hy]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

private lemma tensor_hs_continuousAt (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hlam : 0 < lam)
    (b : ∀ x, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    {x : M} (hx : x ∉ criticalSet u) :
    ContinuousAt (fun x ↦ ∑ i, ‖weightedAuxiliaryTensor u lam x (b x i)‖ ^ 2) x := by
  have heq : (fun x ↦ ∑ i, ‖weightedAuxiliaryTensor u lam x (b x i)‖ ^ 2) =
      (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((weightedAuxiliaryTensor u lam x).comp (weightedAuxiliaryTensor u lam x)).toLinearMap) := by
    funext x
    exact (square_trace (b x) _ (weightedAuxiliary_adjoint u lam hu x)).symm
  rw [heq]
  have hA := (auxiliary_fields_contMDiffAt_of_not_critical u lam hu hlam hx).1
  exact (contMDiffAt_trace_endomorphism _ (hom_comp_smooth _ _ hA hA)).continuousAt

private lemma norm_vector_continuousAt
    (V : ∀ y : M, TangentSpace model y) {x : M}
    (hV : ContMDiffAt model model.tangent ∞ (fun y ↦ (V y : TangentBundle model M)) x) :
    ContinuousAt (fun y ↦ ‖V y‖) x := by
  have h := (hV.inner_bundle hV).continuousAt.sqrt
  simpa only [← norm_eq_sqrt_real_inner] using h

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
omit [ChartedSpace Plane M] [IsManifold model ∞ M] in
private lemma measurable_off_finite [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (S : Set M) (hS : S.Finite) (f : M → ℝ)
    (hf : ∀ x ∉ S, ContinuousAt f x) : Measurable f := by
  apply ContinuousOn.measurable_of_countable_compl (s := Sᶜ)
    (fun x hx ↦ (hf x hx).continuousWithinAt)
  simpa only [compl_compl] using hS.countable

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
/-- Uniform L² tensor/main-term and L¹ remainder bounds from an explicit
Lorentzian integral bound, with constants independent of the eigenfunction. -/
public theorem weightedAuxiliaryTensor_bounds_of_lorentzian_estimate
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric M) (D : ℝ) (hD : 0 ≤ D) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 1 ≤ lam →
      (criticalSet u).Finite →
      let L : M → ℝ := fun x ↦ weightedLogEnergyGradient u lam x ^ 2 /
        (1 + Real.log (energy lam (u x) (gradient u x)) ^ 2)
      Integrable L (riemannianVolume g) →
      (∫ x, L x ∂riemannianVolume g) ≤ D →
      ∀ b : ∀ x, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x),
        MemLp (fun x ↦ Real.sqrt (∑ i, ‖weightedAuxiliaryTensor u lam x (b x i)‖ ^ 2))
          2 (riemannianVolume g) ∧
        MemLp (fun x ↦ ‖auxiliaryDivergenceMain u lam x‖) 2 (riemannianVolume g) ∧
        Integrable (fun x ↦ ‖auxiliaryDivergenceError u lam x‖) (riemannianVolume g) ∧
        (∫ x, ∑ i, ‖weightedAuxiliaryTensor u lam x (b x i)‖ ^ 2 ∂riemannianVolume g) ≤ C ^ 2 ∧
        (∫ x, ‖auxiliaryDivergenceMain u lam x‖ ^ 2 ∂riemannianVolume g) ≤ C ^ 2 ∧
        (∫ x, ‖auxiliaryDivergenceError u lam x‖ ∂riemannianVolume g) ≤ C / Real.sqrt lam := by
  let _weightedAuxiliaryMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  let μ := riemannianVolume g
  let K : ℝ := ∫ x, |gaussianCurvature (M := M) x| ∂μ
  let V : ℝ := μ.real Set.univ
  let C : ℝ := 1 + V + 9 * D + K
  have hK0 : 0 ≤ K := integral_nonneg (fun x ↦ abs_nonneg _)
  have hD0 : 0 ≤ D := hD
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith
  have hC2 : C ≤ C ^ 2 := by nlinarith
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC1, ?_⟩
  intro u lam hu hlam hS
  dsimp only
  intro hL hLD b
  have hlpos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let v : M → ℝ := fun x ↦ Real.log (E x)
  let L : M → ℝ := fun x ↦ weightedLogEnergyGradient u lam x ^ 2 / (1 + v x ^ 2)
  let H : M → ℝ := fun x ↦ ∑ i, ‖weightedAuxiliaryTensor u lam x (b x i)‖ ^ 2
  let G : M → ℝ := fun x ↦ ‖auxiliaryDivergenceMain u lam x‖
  let R : M → ℝ := fun x ↦ ‖auxiliaryDivergenceError u lam x‖
  have hH0 (x : M) : 0 ≤ H x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hHm : Measurable H := measurable_off_finite _ hS _
    (fun x hx ↦ tensor_hs_continuousAt u lam hu.1 hlpos b hx)
  have hGm : Measurable G := measurable_off_finite _ hS _ (fun x hx ↦
    norm_vector_continuousAt _
      (auxiliary_fields_contMDiffAt_of_not_critical u lam hu.1 hlpos hx).2.1)
  have hRm : Measurable R := measurable_off_finite _ hS _ (fun x hx ↦
    norm_vector_continuousAt _
      (auxiliary_fields_contMDiffAt_of_not_critical u lam hu.1 hlpos hx).2.2)
  have hae : ∀ᵐ x ∂μ, x ∉ criticalSet u := by
    apply ae_iff.mpr
    convert hS.countable.measure_zero μ using 2
    ext x
    simp only [Set.mem_ofPred_eq, not_not]
  have hpoint : ∀ᵐ x ∂μ, H x ≤ 1 + L x ∧ G x ^ 2 ≤ 9 * L x ∧
      R x ≤ (L x + |gaussianCurvature x|) / (2 * Real.sqrt lam) := by
    filter_upwards [hae] with x hx
    exact pointwise_weightedAuxiliary_bounds_of_not_critical u lam hu hlam hx (b x)
  have hH : Integrable H μ := by
    apply ((integrable_const 1).add hL).mono' hHm.aestronglyMeasurable
    filter_upwards [hpoint] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hH0 x)]
    exact hx.1
  have hG2 : Integrable (fun x ↦ G x ^ 2) μ := by
    apply (hL.const_mul 9).mono' (hGm.pow_const 2).aestronglyMeasurable
    filter_upwards [hpoint] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (G x))]
    exact hx.2.1
  have hKi : Integrable (fun x : M ↦ |gaussianCurvature x|) μ :=
    gaussianCurvature_contMDiff.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hR : Integrable R μ := by
    apply ((hL.add hKi).div_const (2 * Real.sqrt lam)).mono' hRm.aestronglyMeasurable
    filter_upwards [hpoint] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ R x from norm_nonneg _)]
    exact hx.2.2
  have hA2 : MemLp (fun x ↦ Real.sqrt (H x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hHm.sqrt.aestronglyMeasurable)).mpr
    simpa only [Real.sq_sqrt (hH0 _)] using hH
  have hGL2 : MemLp G 2 μ := (memLp_two_iff_integrable_sq hGm.aestronglyMeasurable).mpr hG2
  have hHint : (∫ x, H x ∂μ) ≤ V + D := by
    calc
      _ ≤ ∫ x, 1 + L x ∂μ := integral_mono_ae hH ((integrable_const 1).add hL) (hpoint.mono (fun _ h ↦ h.1))
      _ = V + ∫ x, L x ∂μ := by rw [integral_add (integrable_const 1) hL]; simp only [integral_const, smul_eq_mul, mul_one, V]; rfl
      _ ≤ _ := by linarith
  have hGint : (∫ x, G x ^ 2 ∂μ) ≤ 9 * D := by
    calc
      _ ≤ ∫ x, 9 * L x ∂μ := integral_mono_ae hG2 (hL.const_mul 9) (hpoint.mono (fun _ h ↦ h.2.1))
      _ = 9 * ∫ x, L x ∂μ := integral_const_mul _ _
      _ ≤ _ := by linarith
  have hRint : (∫ x, R x ∂μ) ≤ (D + K) / (2 * Real.sqrt lam) := by
    calc
      _ ≤ ∫ x, (L x + |gaussianCurvature x|) / (2 * Real.sqrt lam) ∂μ :=
        integral_mono_ae hR ((hL.add hKi).div_const _) (hpoint.mono (fun _ h ↦ h.2.2))
      _ = ((∫ x, L x ∂μ) + K) / (2 * Real.sqrt lam) := by
        rw [integral_div, integral_add hL hKi]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨hA2, hGL2, hR, ?_, ?_, ?_⟩
  · exact hHint.trans (by dsimp only [C] at hC2; linarith)
  · exact hGint.trans (by dsimp only [C] at hC2; linarith)
  · apply hRint.trans
    have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlpos
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt lam) hs).mpr
    have hdc : D + K ≤ 2 * C := by dsimp only [C]; linarith
    nlinarith

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
/-- The totalized auxiliary tensor is symmetric and tracefree almost everywhere
when its exceptional critical set is finite. -/
public theorem weightedAuxiliaryTensor_symmetric_tracefree_ae
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsEigenfunction u lam → 0 < lam → (criticalSet u).Finite →
    ∀ᵐ x ∂riemannianVolume g,
      (∀ v w : TangentSpace model x,
        inner ℝ (weightedAuxiliaryTensor u lam x v) w =
          inner ℝ v (weightedAuxiliaryTensor u lam x w)) ∧
      LinearMap.trace ℝ (TangentSpace model x)
        (weightedAuxiliaryTensor u lam x).toLinearMap = 0 := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hu hlam hS
  filter_upwards [hS.countable.ae_notMem (riemannianVolume g)] with x hx
  constructor
  · intro v w
    have hAdj := weightedAuxiliary_adjoint u lam hu.1 x
    rw [← hAdj, ContinuousLinearMap.adjoint_inner_left, hAdj]
  · have hE : 0 < energy lam (u x) (gradient u x) := by
      apply (energy_pos_iff hlam).mpr
      exact Or.inl (fun hg ↦ hx ((gradient_eq_zero_iff u x).mp hg))
    have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
      change Module.finrank ℝ Plane = 2
      simp [Plane]
    change LinearMap.trace ℝ (TangentSpace model x)
      (auxiliaryTensorWeight (Real.log (energy lam (u x) (gradient u x))) •
        ((auxiliaryTensor u lam x).toLinearMap - (1 / 2 : ℝ) • LinearMap.id)) = 0
    rw [map_smul, map_sub, map_smul, trace_auxiliaryTensor u lam hu hE.ne',
      LinearMap.trace_id, hdim]
    norm_num

end CriticalPoint
