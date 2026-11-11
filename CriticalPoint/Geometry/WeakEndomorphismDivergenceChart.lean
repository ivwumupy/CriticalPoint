module

public import CriticalPoint.Analysis.CanonicalWeakDivergence
public import CriticalPoint.Geometry.ChartVectorTestExtension
public import CriticalPoint.Geometry.RiemannianVolume
import CriticalPoint.Geometry.ChartEnergyPairing
import CriticalPoint.Geometry.ConnectionCoordinates
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Actual surface weak divergence localized to coordinate tests

On a compact Hausdorff smooth Borel surface with its original smooth metric,
let `U` be a tangent endomorphism field and `D` a tangent field. Assume their
genuine surface weak divergence identity against smooth compact tangent tests,
including integrability of both native pairings. On any open subset of a true
canonical chart target where `endomorphismCoordinate p U` is locally L1, the
literal coordinates of the same `U` and `D` satisfy
`CanonicalWeakDivergenceTests`. No smoothness or symmetry of the rough fields,
coordinate divergence formula, or pointwise balance is assumed. The locally
integrable tensor guard is sufficient: integrability of the native weak tests
already supplies the needed integrability for the pairing with `D`.

For each scalar test `ψ` and basis vector `e_l`, the proved chart extension
constructs a globally smooth compact tangent test with coordinates `ψ • e_l`.
Its proved Levi-Civita derivative has coordinates
`Dψ[v] • e_l + ψ • Γ(v)e_l`. Trace invariance under the actual tangent
trivialization therefore expands `trace (U ∘ ∇X)` using the derivative/output
contraction. The original metric's Gram matrix gives the left pairing.
This calculation applies to arbitrary endomorphisms, without a transpose.

The true chart measure is a pushforward of the density-weighted target volume.
Native map, subtype-comap and withDensity integration transport the merely
integrable pairings, retaining the actual positive metric density. Compact
source support makes the vector field and its LC derivative zero off source.
Compact coordinate support then restricts the transported integrals to the
chosen patch. Local L1 of the tensor coordinates and a differentiated compact
test give integrability of the ordinary derivative term; subtracting it from
the transported trace gives integrability of the connection term before the
integral is split. Every metric-dependent construction uses the same instance.

Source: Gu--Yau, `critical-points.pdf`, Proposition 4.4, p. 14 (distributional
divergence passage), Proposition 4.5, p. 15 (testing against smooth vector
fields), and Section 5.1, p. 16 (actual coordinate divergence). This module
supplies localization; `canonicalEndomorphismDivergence_eq_of_weak_tests`
identifies the resulting divergence when an actual weak tensor jet is available.
-/

@[expose] public section

open Bundle MeasureTheory Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology BigOperators ENNReal
noncomputable section
namespace CriticalPoint

local instance surfaceWeakDivergenceEndNormedAddCommGroup :
    NormedAddCommGroup (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance surfaceWeakDivergenceEndNormedSpace :
    NormedSpace ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem chart_integral_of_integrable [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric M) (p : M) (f : M → ℝ)
    (hf : Integrable f (metricChartVolume g p)) :
    IntegrableOn (fun z ↦ metricDensity g p z * f ((extChartAt model p).symm z))
      (extChartAt model p).target volume ∧
    (∫ x, f x ∂metricChartVolume g p) =
      ∫ z in (extChartAt model p).target,
        metricDensity g p z * f ((extChartAt model p).symm z) := by
  let T := (extChartAt model p).target
  let ρ := fun z ↦ ENNReal.ofReal (metricDensity g p z)
  let ν := (volume.restrict T).withDensity ρ
  have hT : MeasurableSet T := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hi : Measurable (fun z : T ↦ (extChartAt model p).symm z) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable
  have hρ : AEMeasurable ρ (volume.restrict T) :=
    aemeasurable_restrict_of_measurable_subtype hT
      (metricDensity_pos_and_contDiffOn g p).2.continuousOn.domRestrict.measurable.ennreal_ofReal
  have hfin : ∀ᵐ z ∂volume.restrict T, ρ z < ⊤ := Eventually.of_forall fun _ ↦
    ENNReal.ofReal_lt_top
  have hsub : Integrable (fun z : T ↦ f ((extChartAt model p).symm z))
      (ν.comap (Subtype.val : T → Plane)) :=
    (integrable_map_measure hf.aestronglyMeasurable hi.aemeasurable).mp hf
  have hν : Integrable (fun z ↦ f ((extChartAt model p).symm z)) ν := by
    have h := ((MeasurableEmbedding.subtype_coe hT).integrable_map_iff
      (g := fun z : Plane ↦ f ((extChartAt model p).symm z))
      (μ := ν.comap (Subtype.val : T → Plane))).mpr hsub
    rw [map_comap_subtype_coe hT, restrict_withDensity hT,
      Measure.restrict_restrict_of_subset (Subset.rfl)] at h
    exact h
  have heq : (fun z ↦ (ρ z).toReal • f ((extChartAt model p).symm z)) =ᵐ[
      volume.restrict T] (fun z ↦ metricDensity g p z * f ((extChartAt model p).symm z)) := by
    filter_upwards [ae_restrict_mem hT] with z hz
    rw [ENNReal.toReal_ofReal ((metricDensity_pos_and_contDiffOn g p).1 z hz).le]
    rfl
  refine ⟨((integrable_withDensity_iff_integrable_smul₀' hρ hfin).mp hν).congr heq, ?_⟩
  change (∫ x, f x ∂(ν.comap (Subtype.val : T → Plane)).map
    (fun z : T ↦ (extChartAt model p).symm z)) = _
  rw [integral_map hi.aemeasurable hf.aestronglyMeasurable,
    integral_subtype_comap hT (fun z : Plane ↦ f ((extChartAt model p).symm z)),
    restrict_withDensity hT,
    Measure.restrict_restrict_of_subset (Subset.rfl),
    integral_withDensity_eq_integral_toReal_smul₀ hρ hfin]
  exact integral_congr_ae heq

private theorem trace_actual_coordinates (p : M) {x : M}
    (hx : x ∈ (extChartAt model p).source)
    (L : TangentSpace model x →L[ℝ] TangentSpace model x) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    LinearMap.trace ℝ (TangentSpace model x) L.toLinearMap =
      ∑ i : Fin 2, (τ.continuousLinearMapAt ℝ x
        (L (τ.symmL ℝ x (EuclideanSpace.single i 1)))) i := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  let e := τ.continuousLinearEquivAt ℝ x hτ
  calc
    LinearMap.trace ℝ (TangentSpace model x) L.toLinearMap =
        LinearMap.trace ℝ Plane (e.toLinearEquiv.conj L.toLinearMap) :=
      (LinearMap.trace_conj' L.toLinearMap e.toLinearEquiv).symm
    _ = ∑ i : Fin 2, inner ℝ (EuclideanSpace.single i 1)
        (e (L (e.symm (EuclideanSpace.single i 1)))) := by
      simpa only [EuclideanSpace.basisFun_apply, LinearEquiv.conj_apply_apply,
        ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearMap.coe_coe,
        ContinuousLinearEquiv.coe_symm_toLinearEquiv] using
        LinearMap.trace_eq_sum_inner (e.toLinearEquiv.conj L.toLinearMap)
          (EuclideanSpace.basisFun (Fin 2) ℝ)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [EuclideanSpace.inner_single_left]
      simp only [map_one, one_mul]
      rw [show (e : TangentSpace model x → Plane) = τ.continuousLinearMapAt ℝ x from
        τ.coe_continuousLinearEquivAt_eq hτ]
      rw [show (e.symm : Plane → TangentSpace model x) = τ.symmL ℝ x from
        τ.symm_continuousLinearEquivAt_eq hτ]

attribute [local instance] connectionCoordinatesMetricC1

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The genuine surface weak identity gives the actual density-weighted tests
in every canonical chart patch. The tensor need only have locally L1 coordinates. -/
theorem chart_weak_divergence_of_surface_weak_divergence
    (g : SmoothMetric M) (p : M) {Ω : TopologicalSpace.Opens Plane}
    (hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (U : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (D : ∀ x : M, TangentSpace model x)
    (hU : LocallyIntegrableOn (endomorphismCoordinate p U) (Ω : Set Plane) volume) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    (∀ X : ∀ x : M, TangentSpace model x,
      ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
      HasCompactSupport (fun x : M ↦ ‖X x‖) →
      Integrable (fun x ↦ inner ℝ (D x) (X x)) (riemannianVolume g) ∧
      Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((U x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap)
          (riemannianVolume g) ∧
      (∫ x, inner ℝ (D x) (X x) ∂riemannianVolume g) =
        -(∫ x, LinearMap.trace ℝ (TangentSpace model x)
          ((U x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap
            ∂riemannianVolume g)) →
    CanonicalWeakDivergenceTests g p Ω (endomorphismCoordinate p U)
      (fun z ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z) (D ((extChartAt model p).symm z))) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hweak l ψ
  let e := extChartAt model p
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let b (i : Fin 2) : Plane := EuclideanSpace.single i 1
  let C := endomorphismCoordinate p U
  let ξ : Plane → Plane := fun z ↦ ψ z • b l
  have hξ : ContDiff ℝ ∞ ξ := ψ.contDiff.smul contDiff_const
  have hξc : HasCompactSupport ξ := ψ.hasCompactSupport.smul_right
  have hξt : tsupport ξ ⊆ e.target :=
    (tsupport_smul_subset_left (f := (ψ : Plane → ℝ)) (g := fun _ ↦ b l)).trans
      (ψ.tsupport_subset.trans hΩ)
  obtain ⟨X, hX, hXc, hXs, hXzero, hXcoord, hXderiv⟩ :=
    exists_chart_vector_test_extension g p ξ hξ hξc hξt
  obtain ⟨hPi, hQi, hPQ⟩ := hweak X hX hXc
  let P : M → ℝ := fun x ↦ inner ℝ (D x) (X x)
  let Q : M → ℝ := fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
    ((U x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap
  let A : Plane → ℝ := fun z ↦ metricDensity g p z *
    (∑ k : Fin 2, metricComponent g p l k z *
      (τ.continuousLinearMapAt ℝ (e.symm z) (D (e.symm z))) k) * ψ z
  let B : Plane → ℝ := fun z ↦ metricDensity g p z * ∑ i : Fin 2,
    (C z (b l)) i * fderiv ℝ (ψ : Plane → ℝ) z (b i)
  let F : Plane → ℝ := fun z ↦ metricDensity g p z *
    (∑ i : Fin 2, (C z (endomorphismConnectionCoordinate g p z (b i) (b l))) i) * ψ z
  have hbase {x : M} (hx : x ∈ e.source) : x ∈ τ.baseSet := by
    simpa only [e, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  have hP (z : Plane) (hz : z ∈ e.target) :
      metricDensity g p z * P (e.symm z) = A z := by
    have hv : X (e.symm z) = ψ z • coordinateFrame p l (e.symm z) := by
      rw [← τ.symmL_continuousLinearMapAt (R := ℝ) (hbase (e.map_target hz)) (X (e.symm z)),
        hXcoord z hz]
      exact map_smul _ _ _
    have hm := congrFun (chartEnergy_metric_mulVec g p hz (D (e.symm z))) l
    change (∑ k : Fin 2, metricComponent g p l k z *
      (τ.continuousLinearMapAt ℝ (e.symm z) (D (e.symm z))) k) =
        inner ℝ (D (e.symm z)) (coordinateFrame p l (e.symm z)) at hm
    dsimp only [P, A]
    rw [hv, real_inner_smul_right, ← hm]
    ring
  have hQ (z : Plane) (hz : z ∈ e.target) :
      metricDensity g p z * Q (e.symm z) = B z + F z := by
    have hconj (v : TangentSpace model (e.symm z)) :
        τ.continuousLinearMapAt ℝ (e.symm z) (U (e.symm z) v) =
          C z (τ.continuousLinearMapAt ℝ (e.symm z) v) := by
      change _ = τ.continuousLinearMapAt ℝ (e.symm z)
        (U (e.symm z) (τ.symmL ℝ (e.symm z)
          (τ.continuousLinearMapAt ℝ (e.symm z) v)))
      rw [τ.symmL_continuousLinearMapAt (R := ℝ) (hbase (e.map_target hz))]
    have hd (v : Plane) : fderiv ℝ ξ z v = fderiv ℝ (ψ : Plane → ℝ) z v • b l := by
      rw [show ξ = fun z ↦ ψ z • b l from rfl,
        fderiv_smul_const (ψ.contDiff.differentiable (by simp) z)]
      rfl
    have ht : Q (e.symm z) =
        (∑ i : Fin 2, (C z (b l)) i * fderiv ℝ (ψ : Plane → ℝ) z (b i)) +
          (∑ i : Fin 2, (C z (endomorphismConnectionCoordinate g p z (b i) (b l))) i) * ψ z := by
      dsimp only [Q]
      rw [trace_actual_coordinates p (e.map_target hz)]
      change (∑ i : Fin 2, (τ.continuousLinearMapAt ℝ (e.symm z)
        (U (e.symm z) (CovariantDerivative.leviCivitaConnection model M X (e.symm z)
          (τ.symmL ℝ (e.symm z) (b i))))) i) = _
      have hXd (v : Plane) : τ.continuousLinearMapAt ℝ (e.symm z)
          (CovariantDerivative.leviCivitaConnection model M X (e.symm z)
            (τ.symmL ℝ (e.symm z) v)) =
            fderiv ℝ ξ z v + endomorphismConnectionCoordinate g p z v (ξ z) :=
        hXderiv z hz v
      simp_rw [hconj, hXd, hd]
      dsimp only [ξ]
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _)
    rw [ht]
    dsimp only [B, F]
    ring
  have hPzero (x : M) (hx : x ∉ e.source) : P x = 0 := by
    dsimp only [P]
    rw [hXzero x hx, inner_zero_right]
  have hQzero (x : M) (hx : x ∉ e.source) : Q x = 0 := by
    have hxs : x ∉ tsupport (fun y : M ↦ ‖X y‖) := fun hs ↦ hx (hXs hs)
    have hnorm : (fun y : M ↦ ‖X y‖) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hxs
    have hzero : ∀ᶠ y in 𝓝 x, X y = (0 : TangentSpace model y) := by
      filter_upwards [hnorm] with y hy
      exact norm_eq_zero.mp hy
    have hcov : CovariantDerivative.leviCivitaConnection model M X x =
        CovariantDerivative.leviCivitaConnection model M 0 x :=
      (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (hX.mdifferentiableAt (by simp)) (mdifferentiableAt_zeroSection ..) Filter.univ_mem hzero
    dsimp only [Q]
    rw [hcov, (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.zero]
    simp
  have hvol : (riemannianVolume g).restrict e.source = metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hPc : Integrable P (metricChartVolume g p) := by
    rw [← hvol]
    exact hPi.restrict
  have hQc : Integrable Q (metricChartVolume g p) := by
    rw [← hvol]
    exact hQi.restrict
  obtain ⟨hAi, hPA⟩ := chart_integral_of_integrable g p P hPc
  obtain ⟨hBFi, hQBF⟩ := chart_integral_of_integrable g p Q hQc
  have hT : MeasurableSet e.target := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hPAe : (fun z ↦ metricDensity g p z * P (e.symm z)) =ᵐ[volume.restrict e.target] A := by
    filter_upwards [ae_restrict_mem hT] with z hz
    exact hP z hz
  have hQBFe : (fun z ↦ metricDensity g p z * Q (e.symm z)) =ᵐ[volume.restrict e.target]
      (fun z ↦ B z + F z) := by
    filter_upwards [ae_restrict_mem hT] with z hz
    exact hQ z hz
  have hAt : IntegrableOn A e.target volume := hAi.congr hPAe
  have hBFt : IntegrableOn (fun z ↦ B z + F z) e.target volume := hBFi.congr hQBFe
  have hBi : IntegrableOn B (Ω : Set Plane) volume := by
    have hc (i : Fin 2) : LocallyIntegrableOn
        (fun z ↦ metricDensity g p z * (C z (b l)) i) (Ω : Set Plane) volume :=
      (((EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Plane (b l))).locallyIntegrableOn_comp hU).continuousOn_mul
          ((metricDensity_pos_and_contDiffOn g p).2.continuousOn.mono hΩ) Ω.isOpen.isLocallyClosed
    have hi (i : Fin 2) : IntegrableOn (fun z ↦ metricDensity g p z * (C z (b l)) i *
        fderiv ℝ (ψ : Plane → ℝ) z (b i)) (Ω : Set Plane) volume := by
      let dψ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ (b i) ψ
      have hdψ (z : Plane) : dψ z = fderiv ℝ (ψ : Plane → ℝ) z (b i) := by
        simp only [dψ, TestFunction.lineDerivCLM_eq_fderivCLM,
          TestFunction.fderivCLM_apply, le_top, ite_true]
      simpa only [hdψ, smul_eq_mul, mul_comm] using (dψ.integrable_smul (hc i)).integrableOn
    simpa only [B, Fin.sum_univ_two, mul_add, mul_assoc, Pi.add_def] using (hi 0).add (hi 1)
  have hFi : IntegrableOn F (Ω : Set Plane) volume := by
    convert (hBFt.mono_set hΩ).sub hBi using 1
    ext z
    simp
  have hAz (z : Plane) (hz : z ∉ (Ω : Set Plane)) : A z = 0 := by
    simp only [A, ψ.zero_on_compl hz, Pi.zero_apply, mul_zero]
  have hBFz (z : Plane) (hz : z ∉ (Ω : Set Plane)) : B z + F z = 0 := by
    have hd : fderiv ℝ (ψ : Plane → ℝ) z = 0 :=
      (HasFDerivAt.of_notMem_tsupport ℝ (fun hs ↦ hz (ψ.tsupport_subset hs))).fderiv
    simp only [B, F, hd, zero_apply, mul_zero, Finset.sum_const_zero, ψ.zero_on_compl hz, Pi.zero_apply,
      add_zero]
  have hrestrict (f : Plane → ℝ) (hf : ∀ z, z ∉ (Ω : Set Plane) → f z = 0) :
      (∫ z in e.target, f z) = ∫ z in (Ω : Set Plane), f z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦
      hf z (fun h ↦ hz (hΩ h))), setIntegral_eq_integral_of_forall_compl_eq_zero hf]
  refine ⟨hAt.mono_set hΩ, hBi, hFi, ?_⟩
  have hPint : (∫ x, P x ∂riemannianVolume g) = ∫ z in (Ω : Set Plane), A z := by
    calc
      _ = ∫ x, P x ∂metricChartVolume g p := by
        rw [← hvol]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero hPzero).symm
      _ = ∫ z in e.target, A z := hPA.trans (integral_congr_ae hPAe)
      _ = _ := hrestrict A hAz
  have hQint : (∫ x, Q x ∂riemannianVolume g) =
      (∫ z in (Ω : Set Plane), B z) + ∫ z in (Ω : Set Plane), F z := by
    calc
      _ = ∫ x, Q x ∂metricChartVolume g p := by
        rw [← hvol]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero hQzero).symm
      _ = ∫ z in e.target, B z + F z := hQBF.trans (integral_congr_ae hQBFe)
      _ = ∫ z in (Ω : Set Plane), B z + F z := hrestrict _ hBFz
      _ = _ := integral_add hBi hFi
  change (∫ z in (Ω : Set Plane), A z) =
    -(∫ z in (Ω : Set Plane), B z) - ∫ z in (Ω : Set Plane), F z
  change (∫ x, P x ∂riemannianVolume g) = -(∫ x, Q x ∂riemannianVolume g) at hPQ
  rw [hPint, hQint] at hPQ
  linarith

end CriticalPoint
