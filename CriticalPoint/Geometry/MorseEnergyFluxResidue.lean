module

public import CriticalPoint.Geometry.ChartVectorField
public import CriticalPoint.Geometry.EnergyHessianCritical
public import CriticalPoint.Geometry.MetricDensityDeterminant
public import CriticalPoint.Geometry.SectionChartDerivative
public import CriticalPoint.Analysis.MetricCircleFluxIntegral
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The actual weighted energy-flux residue at a Morse critical point

All tangent geometry belongs to the original explicit smooth metric. The
positive-eigenvalue and regular-zero assumptions needed by logarithmic energy
arguments are not needed here: the eigenvalue is arbitrary and nondegeneracy
is imposed only on the actual Hessian at the chosen critical point. The signed
weight is globally continuous. A genuine fixed real model-space isometry into
Complex is used, never an isometric tangent chart.

On the true shifted target, smooth sections and the actual Hom-bundle metric
coordinates give the full nearby continuity needed for angular integrability.
The native recentered derivative and critical-energy Hessian identify the two
linear coefficients. An original-metric point ONB gives an actual normalization
map; the actual density theorem supplies its absolute determinant. The genuine
metric-circle theorem supplies angular L1 and the limit. The arbitrary-section
on-target formula identifies the literal densitized singular field, after which
actual determinant conjugacy cancels the normalization factor.

Source: Gu–Yau, critical-points.pdf, Proposition 2.2. This is the local outward
residue only, not global Stokes, punctured-domain orientation, the weighted
estimate, or either final theorem.
-/

open Bundle FiberBundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private def residueChartSection (p : M) (J : Plane ≃ₗᵢ[ℝ] ℂ)
    (X : ∀ q : M, TangentSpace model q) : ℂ → ℂ :=
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let z0 := extChartAt model p p
  fun z ↦ J ((τ (TotalSpace.mk' Plane ((extChartAt model p).symm (J.symm z + z0))
    (X ((extChartAt model p).symm (J.symm z + z0))))).2)

private theorem residueChartSection_zero (p : M) (J : Plane ≃ₗᵢ[ℝ] ℂ)
    (X : ∀ q : M, TangentSpace model q) (hX : X p = 0) :
    residueChartSection p J X 0 = 0 := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let z0 := extChartAt model p p
  let C : M → ℂ := fun q ↦ J ((τ (TotalSpace.mk' Plane q (X q))).2)
  have hp : p ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ p
  have hq0 : (extChartAt model p).symm z0 = p := extChartAt_to_inv (I := model) p
  have hc : C p = 0 := by
    dsimp only [C]
    rw [← τ.continuousLinearMapAt_apply_of_mem ℝ hp (X p), hX, map_zero, map_zero]
  change C ((extChartAt model p).symm (J.symm 0 + z0)) = 0
  simpa only [map_zero, zero_add] using (congrArg C hq0).trans hc

private def residueChartTarget (p : M) (J : Plane ≃ₗᵢ[ℝ] ℂ) : Set ℂ :=
  {z | J.symm z + extChartAt model p p ∈ (extChartAt model p).target}

omit [IsManifold model ∞ M] in
private theorem residueChartTarget_open_zero (p : M) (J : Plane ≃ₗᵢ[ℝ] ℂ) :
    IsOpen (residueChartTarget p J) ∧ (0 : ℂ) ∈ residueChartTarget p J := by
  constructor
  · exact (isOpen_extChartAt_target (I := model) p).preimage
      (J.symm.continuous.add continuous_const)
  · change J.symm 0 + extChartAt model p p ∈ (extChartAt model p).target
    simpa only [map_zero, zero_add] using mem_extChartAt_target (I := model) p

private theorem residueChartSection_continuousOn (p : M) (J : Plane ≃ₗᵢ[ℝ] ℂ)
    (X : ∀ q : M, TangentSpace model q)
    (hX : ContMDiff model model.tangent ∞ (fun q ↦ (X q : TangentBundle model M))) :
    ContinuousOn (residueChartSection p J X) (residueChartTarget p J) := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let F : ℂ → Plane := fun z ↦ J.symm z + extChartAt model p p
  have hbase : (extChartAt model p).source ⊆ τ.baseSet := by
    intro q hq
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hq
  have hcoord : ContinuousOn (fun q : M ↦ (τ (TotalSpace.mk' Plane q (X q))).2)
      (extChartAt model p).source :=
    (τ.continuousOn.comp hX.continuous.continuousOn
      (fun q hq ↦ τ.mem_source.mpr (hbase hq))).snd
  have hF : Continuous F := J.symm.continuous.add continuous_const
  have hi : ContinuousOn (fun z : ℂ ↦ (extChartAt model p).symm (F z))
      (residueChartTarget p J) :=
    (continuousOn_extChartAt_symm (I := model) p).comp hF.continuousOn (fun _ hz ↦ hz)
  have h := J.continuous.comp_continuousOn
    (hcoord.comp hi (fun _ hz ↦ (extChartAt model p).map_target hz))
  simpa only [residueChartSection, Function.comp_def, τ, F] using h

section Metric
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance residueMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (TangentSpace model : M → Type _) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private theorem residueChartSection_hasFDerivAt (p : M) (J : Plane ≃ₗᵢ[ℝ] ℂ)
    (X : ∀ q : M, TangentSpace model q)
    (hX : MDifferentiableAt model model.tangent (fun q ↦ (X q : TangentBundle model M)) p)
    (hzero : X p = 0) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let hp := FiberBundle.mem_baseSet_trivializationAt Plane (TangentSpace model : M → Type _) p
    let e := τ.continuousLinearEquivAt ℝ p hp
    HasFDerivAt (residueChartSection p J X)
      (J.toContinuousLinearEquiv.toContinuousLinearMap.comp ((e.toContinuousLinearMap.comp
        ((∇ X p).comp e.symm.toContinuousLinearMap)).comp J.symm.toContinuousLinearEquiv.toContinuousLinearMap)) 0 := by
  dsimp only
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let hp := FiberBundle.mem_baseSet_trivializationAt Plane (TangentSpace model : M → Type _) p
  let e := τ.continuousLinearEquivAt ℝ p hp
  let F : Plane → Plane := fun z ↦
    (τ (TotalSpace.mk' Plane ((extChartAt model p).symm (z + extChartAt model p p))
      (X ((extChartAt model p).symm (z + extChartAt model p p))))).2
  let L := e.toContinuousLinearMap.comp ((∇ X p).comp e.symm.toContinuousLinearMap)
  have h : HasFDerivAt F L 0 := hasFDerivAt_recentered_section_of_eq_zero X hX hzero
  have h' : HasFDerivAt F L (J.symm (0 : ℂ)) := by simpa only [map_zero] using h
  have hc := J.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp (0 : ℂ)
    (h'.comp (0 : ℂ) J.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
  simpa only [Function.comp_def, residueChartSection, F, L, e, hp, τ,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hc

private theorem residue_morse_gradient_data (p : M) (J : Plane ≃ₗᵢ[ℝ] ℂ)
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hp : p ∈ criticalSet u) (hH : Function.Bijective (hessian u p)) :
    ∃ A : ℂ ≃L[ℝ] ℂ,
      residueChartSection p J (gradient u) 0 = 0 ∧
      HasFDerivAt (residueChartSection p J (gradient u)) A.toContinuousLinearMap 0 ∧
      LinearMap.det A.toLinearMap = LinearMap.det (hessian u p).toLinearMap := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hb : p ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ p
  let e := (τ.continuousLinearEquivAt ℝ p hb).trans J.toContinuousLinearEquiv
  let H := ContinuousLinearEquiv.ofBijective (hessian u p)
    (LinearMap.ker_eq_bot.mpr hH.1) (LinearMap.range_eq_top.mpr hH.2)
  let A := e.symm.trans (H.trans e)
  have hg0 : gradient u p = 0 := (gradient_eq_zero_iff u p).mpr hp
  refine ⟨A, residueChartSection_zero p J (gradient u) hg0, ?_, ?_⟩
  · have h := residueChartSection_hasFDerivAt p J (gradient u)
      ((gradient_contMDiff u hu).mdifferentiableAt (by simp)) hg0
    dsimp only at h
    apply h.congr_fderiv
    ext v
    rfl
  · exact LinearMap.det_conj (hessian u p).toLinearMap e.toLinearEquiv

private theorem residue_energy_gradient_data (p : M) (J : Plane ≃ₗᵢ[ℝ] ℂ)
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) (hp : p ∈ criticalSet u) :
    let E : M → ℝ := fun q ↦ energy lam (u q) (gradient u q)
    residueChartSection p J (gradient E) 0 = 0 ∧
      HasFDerivAt (residueChartSection p J (gradient E))
        ((-2 * LinearMap.det (hessian u p).toLinearMap) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  dsimp only
  let E : M → ℝ := fun q ↦ energy lam (u q) (gradient u q)
  have hg0 : gradient u p = 0 := (gradient_eq_zero_iff u p).mpr hp
  have hE0 : gradient E p = 0 := by
    simp only [E, gradient_energy u hu.1, hg0, map_zero, smul_zero, add_zero]
  constructor
  · exact residueChartSection_zero p J (gradient E) hE0
  · have h := residueChartSection_hasFDerivAt p J (gradient E)
      ((gradient_contMDiff E (energy_contMDiff u hu.1 lam)).mdifferentiableAt (by simp)) hE0
    dsimp only at h
    apply h.congr_fderiv
    rw [show ∇ (gradient E) p =
        (-2 * LinearMap.det (hessian u p).toLinearMap) •
          ContinuousLinearMap.id ℝ (TangentSpace model p) from
      hessian_energy_at_critical u lam hu hp]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.apply_symm_apply]

end Metric

private theorem metric_frame_continuousOn (g : SmoothMetric M) (p : M) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    ContinuousOn (fun q : M ↦ (g.inner q).bilinearComp (τ.symmL ℝ q) (τ.symmL ℝ q))
      (extChartAt model p).source := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let ν := trivializationAt (Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q →L[ℝ] ℝ) p
  have hbase : (extChartAt model p).source ⊆ ν.baseSet := by
    intro q hq
    have hqτ : q ∈ τ.baseSet := by
      simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hq
    change q ∈ τ.baseSet ∩ (τ.baseSet ∩ Set.univ)
    exact ⟨hqτ, hqτ, Set.mem_univ q⟩
  have hcoord : ContinuousOn
      (fun q : M ↦ (ν (TotalSpace.mk' (Plane →L[ℝ] Plane →L[ℝ] ℝ) q (g.inner q))).2)
      (extChartAt model p).source := by
    exact (ν.continuousOn.comp g.contMDiff.continuous.continuousOn
      (fun q hq ↦ ν.mem_source.mpr (hbase hq))).snd
  apply hcoord.congr
  intro q hq
  have hqτ : q ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hq
  let μ := trivializationAt (Plane →L[ℝ] ℝ) (fun q : M ↦ TangentSpace model q →L[ℝ] ℝ) p
  have hqμ : q ∈ μ.baseSet := by
    change q ∈ τ.baseSet ∩ Set.univ
    exact ⟨hqτ, Set.mem_univ q⟩
  have hd (du : TangentSpace model q →L[ℝ] ℝ) :
      μ.linearMapAt ℝ q du = du.comp (τ.symmL ℝ q) := by
    rw [μ.linearMapAt_apply, ite_eq_left hqμ]
    ext w
    simp [μ, τ, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  ext v w
  change g.inner q (τ.symmL ℝ q v) (τ.symmL ℝ q w) =
    (μ.linearMapAt ℝ q (g.inner q (τ.symmL ℝ q v))) w
  rw [hd, ContinuousLinearMap.comp_apply]

private theorem residue_point_normalization (g : SmoothMetric M) (p : M)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    ∃ T : ℂ ≃L[ℝ] ℂ,
      (∀ v : ℂ, g.inner p (τ.symmL ℝ p (J.symm v)) (τ.symmL ℝ p (J.symm v)) = ‖T v‖ ^ 2) ∧
      metricDensity g p (extChartAt model p p) = |LinearMap.det T.toLinearMap| ∧
      0 < |LinearMap.det T.toLinearMap| := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hp : p ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ p
  let e := τ.continuousLinearEquivAt ℝ p hp
  have hdim : Module.finrank ℝ (TangentSpace model p) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model p) :=
    (stdOrthonormalBasis ℝ (TangentSpace model p)).reindex (finCongr hdim)
  let TP := e.symm.trans b.repr.toContinuousLinearEquiv
  let T := J.symm.toContinuousLinearEquiv.trans (TP.trans J.toContinuousLinearEquiv)
  have hframe (v : Plane) : e.symm v = τ.symmL ℝ p v :=
    congrArg (fun L : Plane →L[ℝ] TangentSpace model p ↦ L v)
      (τ.symm_continuousLinearEquivAt_eq' hp)
  have hnorm (v : Plane) : g.inner p (τ.symmL ℝ p v) (τ.symmL ℝ p v) = ‖TP v‖ ^ 2 := by
    change inner ℝ (τ.symmL ℝ p v) (τ.symmL ℝ p v) = _
    rw [real_inner_self_eq_norm_sq]
    change ‖τ.symmL ℝ p v‖ ^ 2 = ‖b.repr (e.symm v)‖ ^ 2
    rw [b.repr.norm_map, hframe]
  have hnormC (v : ℂ) :
      g.inner p (τ.symmL ℝ p (J.symm v)) (τ.symmL ℝ p (J.symm v)) = ‖T v‖ ^ 2 := by
    rw [hnorm]
    change ‖TP (J.symm v)‖ ^ 2 = ‖J (TP (J.symm v))‖ ^ 2
    rw [J.norm_map]
  have hq0 : (extChartAt model p).symm (extChartAt model p p) = p :=
    extChartAt_to_inv (I := model) p
  have hρ : metricDensity g p (extChartAt model p p) = |LinearMap.det TP.toLinearMap| := by
    apply metricDensity_eq_abs_det g p (mem_extChartAt_target (I := model) p) TP
    intro v
    let Q : M → ℝ := fun q ↦ g.inner q (τ.symmL ℝ q v) (τ.symmL ℝ q v)
    change Q ((extChartAt model p).symm (extChartAt model p p)) = ‖TP v‖ ^ 2
    exact (congrArg Q hq0).trans (hnorm v)
  have hdet : LinearMap.det T.toLinearMap = LinearMap.det TP.toLinearMap :=
    LinearMap.det_conj TP.toLinearMap J.toContinuousLinearEquiv.toLinearEquiv
  have hT : LinearMap.det T.toLinearMap ≠ 0 := T.toLinearEquiv.isUnit_det'.ne_zero
  exact ⟨T, hnormC, hρ.trans (congrArg abs hdet.symm), abs_pos.mpr hT⟩

/-! ## Actual chart metric and weighted density -/

private def residueChartMetric (g : SmoothMetric M) (p : M) (J : Plane ≃ₗᵢ[ℝ] ℂ) :
    ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  fun z ↦
    let q := (extChartAt model p).symm (J.symm z + extChartAt model p p)
    let L := (τ.symmL ℝ q).comp J.symm.toContinuousLinearEquiv.toContinuousLinearMap
    (g.inner q).bilinearComp L L

private def residueChartWeight (g : SmoothMetric M) (p : M) (J : Plane ≃ₗᵢ[ℝ] ℂ)
    (w : M → ℝ) : ℂ → ℝ :=
  fun z ↦ metricDensity g p (J.symm z + extChartAt model p p) *
    w ((extChartAt model p).symm (J.symm z + extChartAt model p p))

private theorem residueChartMetric_continuousOn (g : SmoothMetric M) (p : M)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) :
    ContinuousOn (residueChartMetric g p J) (residueChartTarget p J) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let F : ℂ → Plane := fun z ↦ J.symm z + extChartAt model p p
  let q : ℂ → M := fun z ↦ (extChartAt model p).symm (F z)
  let B : M → Plane →L[ℝ] Plane →L[ℝ] ℝ :=
    fun y ↦ (g.inner y).bilinearComp (τ.symmL ℝ y) (τ.symmL ℝ y)
  have hB : ContinuousOn B (extChartAt model p).source := metric_frame_continuousOn g p
  have hF : Continuous F := J.symm.continuous.add continuous_const
  have hq : ContinuousOn q (residueChartTarget p J) :=
    (continuousOn_extChartAt_symm (I := model) p).comp hF.continuousOn (fun _ hz ↦ hz)
  have hBc : ContinuousOn (fun z ↦ B (q z)) (residueChartTarget p J) :=
    hB.comp hq (fun _ hz ↦ (extChartAt model p).map_target hz)
  let j : ℂ →L[ℝ] Plane := J.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hj : ContinuousOn (fun _ : ℂ ↦ j) (residueChartTarget p J) := continuousOn_const
  have h₁ := hBc.clm_comp hj
  have h₂ := (ContinuousLinearMap.flipₗᵢ ℝ ℂ Plane ℝ).continuous.comp_continuousOn h₁
  have h₃ := h₂.clm_comp hj
  have h₄ := (ContinuousLinearMap.flipₗᵢ ℝ ℂ ℂ ℝ).continuous.comp_continuousOn h₃
  apply h₄.congr
  intro z _
  ext v w
  rfl

private theorem residueChartWeight_continuousOn (g : SmoothMetric M) (p : M)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) (w : M → ℝ) (hw : Continuous w) :
    ContinuousOn (residueChartWeight g p J w) (residueChartTarget p J) := by
  let F : ℂ → Plane := fun z ↦ J.symm z + extChartAt model p p
  have hF : Continuous F := J.symm.continuous.add continuous_const
  have hi : ContinuousOn (fun z ↦ (extChartAt model p).symm (F z))
      (residueChartTarget p J) :=
    (continuousOn_extChartAt_symm (I := model) p).comp hF.continuousOn (fun _ hz ↦ hz)
  exact ((metricDensity_pos_and_contDiffOn g p).2.continuousOn.comp hF.continuousOn
    (fun _ hz ↦ hz)).mul (hw.comp_continuousOn hi)

private theorem residueChartMetric_on_section (g : SmoothMetric M) (p : M)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) (X : ∀ q : M, TangentSpace model q) {z : ℂ}
    (hz : z ∈ residueChartTarget p J) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    residueChartMetric g p J z (residueChartSection p J X z) (residueChartSection p J X z) =
      ‖X ((extChartAt model p).symm (J.symm z + extChartAt model p p))‖ ^ 2 := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let q := (extChartAt model p).symm (J.symm z + extChartAt model p p)
  have hq : q ∈ τ.baseSet := by
    simpa only [q, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  have hJ : J.symm (residueChartSection p J X z) = τ.continuousLinearMapAt ℝ q (X q) := by
    change J.symm (J ((τ (TotalSpace.mk' Plane q (X q))).2)) = _
    rw [J.symm_apply_apply]
    exact (τ.continuousLinearMapAt_apply_of_mem ℝ hq (X q)).symm
  change g.inner q
    ((τ.symmL ℝ q) (J.symm.toContinuousLinearEquiv (residueChartSection p J X z)))
    ((τ.symmL ℝ q) (J.symm.toContinuousLinearEquiv (residueChartSection p J X z))) = ‖X q‖ ^ 2
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [hJ, τ.symmL_continuousLinearMapAt hq]
  exact real_inner_self_eq_norm_sq (X q)

private theorem residue_densitized_on_target (g : SmoothMetric M) (p : M)
    (X : ∀ q : M, TangentSpace model q) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    densitizedChartField g p X z = metricDensity g p z •
      (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z) (X ((extChartAt model p).symm z)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only [densitizedChartField]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

private theorem residue_densitized_flux (g : SmoothMetric M) (p : M)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) (Y Z : ∀ q : M, TangentSpace model q) (w : M → ℝ)
    (r : ℝ) (v : ℂ) {z : ℂ} (hz : z ∈ residueChartTarget p J) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    r * inner ℝ (J (densitizedChartField g p (fun q ↦ (w q / ‖Y q‖ ^ 2) • Z q)
        (J.symm z + extChartAt model p p))) v =
      residueChartWeight g p J w z * r * inner ℝ (residueChartSection p J Z z) v /
        residueChartMetric g p J z (residueChartSection p J Y z) (residueChartSection p J Y z) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let q := (extChartAt model p).symm (J.symm z + extChartAt model p p)
  have hq : q ∈ τ.baseSet := by
    simpa only [q, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  have hZ : residueChartSection p J Z z = J (τ.continuousLinearMapAt ℝ q (Z q)) := by
    change J ((τ (TotalSpace.mk' Plane q (Z q))).2) = _
    exact (congrArg J (τ.continuousLinearMapAt_apply_of_mem ℝ hq (Z q))).symm
  rw [residue_densitized_on_target g p _ hz, residueChartMetric_on_section g p J Y hz]
  change r * inner ℝ (J (metricDensity g p (J.symm z + extChartAt model p p) •
      τ.continuousLinearMapAt ℝ q ((w q / ‖Y q‖ ^ 2) • Z q))) v =
    (metricDensity g p (J.symm z + extChartAt model p p) * w q) * r *
      inner ℝ (residueChartSection p J Z z) v / ‖Y q‖ ^ 2
  rw [hZ]
  simp only [map_smul, real_inner_smul_left, div_eq_mul_inv]
  ring

/-- The actual densitized weighted energy field has the outward local residue
`−4π w(p) det(Hess u p)/|det(Hess u p)|`; its actual small-circle angular
integrability is a conclusion, not a premise. -/
public theorem tendsto_integral_energyFlux_at_critical
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI _residueMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsEigenfunction u lam)
    (p : M) (hp : p ∈ criticalSet u)
    (hH : letI _residueMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      Function.Bijective (hessian u p))
    (w : M → ℝ) (hw : Continuous w) (J : Plane ≃ₗᵢ[ℝ] ℂ) :
    letI _residueMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun q ↦ energy lam (u q) (gradient u q)
    let X : ∀ q : M, TangentSpace model q := fun q ↦ (w q / ‖gradient u q‖ ^ 2) • gradient E q
    let z0 := extChartAt model p p
    (∀ᶠ r : ℝ in 𝓝[>] 0, IntervalIntegrable (fun θ : ℝ ↦
      r * inner ℝ (J (densitizedChartField g p X
        (J.symm (r • Complex.exp (θ * Complex.I)) + z0))) (Complex.exp (θ * Complex.I)))
      volume 0 (2 * Real.pi)) ∧
      Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * inner ℝ (J (densitizedChartField g p X
          (J.symm (r • Complex.exp (θ * Complex.I)) + z0))) (Complex.exp (θ * Complex.I)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (-4 * Real.pi * w p * LinearMap.det (hessian u p).toLinearMap /
          |LinearMap.det (hessian u p).toLinearMap|)) := by
  let _residueMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  let E : M → ℝ := fun q ↦ energy lam (u q) (gradient u q)
  let X : ∀ q : M, TangentSpace model q := fun q ↦ (w q / ‖gradient u q‖ ^ 2) • gradient E q
  let z0 := extChartAt model p p
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let U := residueChartTarget p J
  let V := residueChartSection p J (gradient u)
  let W := residueChartSection p J (gradient E)
  let G := residueChartMetric g p J
  let κ := residueChartWeight g p J w
  let d := LinearMap.det (hessian u p).toLinearMap
  let unitCircle : ℝ → ℂ := fun θ ↦ Complex.exp (θ * Complex.I)
  let F : ℝ → ℝ → ℝ := fun r θ ↦
    r * inner ℝ (J (densitizedChartField g p X (J.symm (r • unitCircle θ) + z0))) (unitCircle θ)
  let f : ℝ → ℝ → ℝ := fun r θ ↦ κ (r • unitCircle θ) * r * inner ℝ (W (r • unitCircle θ)) (unitCircle θ) /
    G (r • unitCircle θ) (V (r • unitCircle θ)) (V (r • unitCircle θ))
  change (∀ᶠ r : ℝ in 𝓝[>] 0, IntervalIntegrable (F r) volume 0 (2 * Real.pi)) ∧
    Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F r θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (-4 * Real.pi * w p * d / |d|))
  obtain ⟨A, hV0, hV, hA⟩ := residue_morse_gradient_data p J u hu.1 hp hH
  obtain ⟨hW0, hW⟩ := residue_energy_gradient_data p J u lam hu hp
  obtain ⟨T, hT, hρT, hTpos⟩ := residue_point_normalization g p J
  have hq0 : (extChartAt model p).symm z0 = p := extChartAt_to_inv (I := model) p
  have hG0 (v : ℂ) : G 0 v v = ‖T v‖ ^ 2 := by
    let Q : M → ℝ := fun q ↦ g.inner q (τ.symmL ℝ q (J.symm v)) (τ.symmL ℝ q (J.symm v))
    have h0 : G 0 v v = Q ((extChartAt model p).symm z0) := by
      change Q ((extChartAt model p).symm (J.symm 0 + z0)) = Q ((extChartAt model p).symm z0)
      rw [map_zero, zero_add]
    exact h0.trans ((congrArg Q hq0).trans (hT v))
  have hκ0 : κ 0 = metricDensity g p z0 * w p := by
    change metricDensity g p (J.symm 0 + z0) *
      w ((extChartAt model p).symm (J.symm 0 + z0)) = _
    rw [map_zero, zero_add, hq0]
  obtain ⟨hU, h0⟩ := residueChartTarget_open_zero p J
  have hVc : ContinuousOn V U := residueChartSection_continuousOn p J (gradient u)
    (gradient_contMDiff u hu.1)
  have hWc : ContinuousOn W U := residueChartSection_continuousOn p J (gradient E)
    (gradient_contMDiff E (energy_contMDiff u hu.1 lam))
  have hGc : ContinuousOn G U := residueChartMetric_continuousOn g p J
  have hκc : ContinuousOn κ U := residueChartWeight_continuousOn g p J w hw
  obtain ⟨hL1, hLim⟩ := tendsto_integral_metric_circle_flux A T (-2 * d) G κ
    hU h0 hVc hWc hGc hκc hV hW hV0 hW0 hG0
  change (∀ᶠ r : ℝ in 𝓝[>] 0, IntervalIntegrable (f r) volume 0 (2 * Real.pi)) at hL1
  change Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), f r θ)
    (𝓝[>] (0 : ℝ)) (𝓝 (κ 0 * (-2 * d) * (2 * Real.pi / |LinearMap.det (A.trans T).toLinearMap|))) at hLim
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hrδ : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  have heq : F =ᶠ[𝓝[>] (0 : ℝ)] f := by
    filter_upwards [hrpos, hrδ] with r hr hrδ
    funext θ
    have hunitCircle : ‖unitCircle θ‖ = 1 := by simp [unitCircle, Complex.norm_exp]
    have hz : r • unitCircle θ ∈ U := by
      apply hball
      change dist (r • unitCircle θ) (0 : ℂ) < δ
      simpa only [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hunitCircle, mul_one] using hrδ
    exact residue_densitized_flux g p J (gradient u) (gradient E) w r (unitCircle θ) hz
  have hdet : LinearMap.det (A.trans T).toLinearMap = LinearMap.det T.toLinearMap * d := by
    rw [show (A.trans T).toLinearMap = T.toLinearMap.comp A.toLinearMap from rfl,
      LinearMap.det_comp, hA]
  have hd : d ≠ 0 := by
    have h := A.toLinearEquiv.isUnit_det'.ne_zero
    rwa [hA] at h
  have hvalue : κ 0 * (-2 * d) * (2 * Real.pi / |LinearMap.det (A.trans T).toLinearMap|) =
      -4 * Real.pi * w p * d / |d| := by
    rw [hκ0, hρT, hdet, abs_mul]
    have hTne : |LinearMap.det T.toLinearMap| ≠ 0 := hTpos.ne'
    have hdne : |d| ≠ 0 := abs_ne_zero.mpr hd
    field_simp [hTne, hdne]
    ring
  constructor
  · filter_upwards [hL1, heq] with r hr he
    exact he.symm ▸ hr
  · have hInt : (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), f r θ) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F r θ) := by
      filter_upwards [heq] with r hr
      rw [hr]
    simpa only [hvalue] using hLim.congr' hInt

end CriticalPoint
