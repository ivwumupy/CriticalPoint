module

public import CriticalPoint.Analysis.WeakLogEndSystem

public import CriticalPoint.Geometry.WeakProjectionSmoothTransfer
import CriticalPoint.Analysis.ChartSmoothRepresentatives
public import CriticalPoint.Analysis.SmoothProjectionDisk
import CriticalPoint.Analysis.PlaneComplexWeakChart
import CriticalPoint.Analysis.WeakProjectionComponents
import CriticalPoint.Geometry.IsothermalProjectionJet
import CriticalPoint.Geometry.IsothermalCoordinates

/-!
# Local Killing fields from genuine weak projection balances

On a nonempty relatively compact open canonical chart patch, an L1 scalar and
endomorphism have genuine L1 weak derivatives. Assume that the endomorphism is
almost everywhere a rank-one orthogonal projection for the original smooth
metric, that its image contains the metric gradient, and that its actual
Levi-Civita divergence is the negative projected gradient. Local O(m) bounds
for the squared weak gradient on strict integer scalar sublevels then yield
a nonzero local Killing field for that same metric.

Choose actual isothermal coordinates inside the canonical patch. Transport
both compact-test weak equations and truncated energy through their true
Plane-to-complex transition, including the conformal scalar shift and the
literal three-term tensor jet. The arbitrary-jet isothermal balance and the
weak projection component theorem give the coupled planar unit system.
`exists_nonempty_smooth_projection_disk` supplies smooth representatives on
a smaller disk; inverse tensor conjugation pulls them back to representatives
of the original scalar and tensor. Weak-derivative uniqueness transfers both
original balances, and the native smooth projection theorem constructs the
Killing field. In particular, the original gradient alignment is retained
through smoothing, and every metric-dependent construction uses exactly
`⟨g.toRiemannianMetric⟩`.

This assembles Gu–Yau, `critical-points.pdf`, Section 5, pp.16–20:
Propositions 5.1–5.2, Theorem 5.4 and the local Killing-field conclusion of
§5.3. The original-sequence construction of the weak data is separate.
-/

public section

open Bundle MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

local instance weakRigidityPlaneEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance weakRigidityPlaneEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance weakRigidityPlaneJetNormed : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance weakRigidityPlaneJetSpace : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance weakRigidityComplexEndNormed : NormedAddCommGroup (ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance weakRigidityComplexEndSpace : NormedSpace ℝ (ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedSpace
local instance weakRigidityForwardNormed : NormedAddCommGroup (Plane →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance weakRigidityForwardSpace : NormedSpace ℝ (Plane →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedSpace
local instance weakRigidityInverseNormed : NormedAddCommGroup (ℂ →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance weakRigidityInverseSpace : NormedSpace ℝ (ℂ →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance weakRigidityComplexJetNormed : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance weakRigidityComplexJetSpace : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedSpace

theorem weakRigidity_restrict_test
    {Ω U : TopologicalSpace.Opens Plane} (hU : U ≤ Ω)
    {f : Plane → ℝ} {k : Plane → Plane → ℝ}
    (hweak : ∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set Plane), f x * fderiv ℝ (ψ : Plane → ℝ) x a) =
        -(∫ x in (Ω : Set Plane), k x a * ψ x)) :
    ∀ (a : Plane) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set Plane), f x * fderiv ℝ (ψ : Plane → ℝ) x a) =
        -(∫ x in (U : Set Plane), k x a * ψ x) := by
  intro a ψ
  let ψΩ : TestFunction Ω ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hU⟩
  have hL (s : Set Plane) (hs : (U : Set Plane) ⊆ s) :
      (∫ x in s, f x * fderiv ℝ (ψ : Plane → ℝ) x a) =
        ∫ x : Plane, f x * fderiv ℝ (ψ : Plane → ℝ) x a := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hs (ψ.tsupport_subset h))),
      zero_apply, mul_zero]
  have hR (s : Set Plane) (hs : (U : Set Plane) ⊆ s) :
      (∫ x in s, k x a * ψ x) = ∫ x : Plane, k x a * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [ψ.zero_on_compl (fun h ↦ hx (hs h)), Pi.zero_apply, mul_zero]
  have h := hweak a ψΩ
  change (∫ x in (Ω : Set Plane), f x * fderiv ℝ (ψ : Plane → ℝ) x a) =
    -(∫ x in (Ω : Set Plane), k x a * ψ x) at h
  rwa [hL _ hU, hR _ hU, ← hL _ Subset.rfl, ← hR _ Subset.rfl] at h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

omit [IsManifold model ∞ M] in
private theorem weakRigidity_canonical_chart_eq (p : M) :
    extChartAt model p = (chartAt Plane p).toPartialEquiv := by
  simp [extChartAt, OpenPartialHomeomorph.extend, model]

private theorem weakRigidity_exists_transition
    (g : SmoothMetric M) (p : M) (Ω : TopologicalSpace.Opens Plane)
    (z₀ : Plane) (hz₀ : z₀ ∈ Ω)
    (htarget : (Ω : Set Plane) ⊆ (extChartAt model p).target) :
    ∃ (e : OpenPartialHomeomorph Plane ℂ) (σ : ℂ → ℝ),
      z₀ ∈ e.source ∧ e.source ⊆ (Ω : Set Plane) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ σ e.target ∧
      ∀ y ∈ e.target, ∀ a b : ℂ,
        let x := (extChartAt model p).symm (e.symm y)
        let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
        g.inner x (τ.symmL ℝ x (fderiv ℝ e.symm y a))
          (τ.symmL ℝ x (fderiv ℝ e.symm y b)) =
            Real.exp (2 * σ y) * inner ℝ a b := by
  let x₀ := (extChartAt model p).symm z₀
  obtain ⟨c, σ, hxc, hc, hci, hσ, hg⟩ := exists_isothermal_coordinates g x₀
  let e₀ := (chartAt Plane p).symm.trans c
  let e := e₀.restrOpen (Ω : Set Plane) Ω.isOpen
  have hesource : e.source ⊆ (Ω : Set Plane) := inter_subset_right
  have he₀ : ContDiffOn ℝ ∞ e₀ e₀.source :=
    (hc.comp (contMDiffOn_chart_symm.mono inter_subset_left) inter_subset_right).contDiffOn
  have hei₀ : ContDiffOn ℝ ∞ e₀.symm e₀.target :=
    (contMDiffOn_chart.comp (hci.mono inter_subset_left) inter_subset_right).contDiffOn
  have he : ContDiffOn ℝ ∞ e e.source := he₀.mono inter_subset_left
  have hei : ContDiffOn ℝ ∞ e.symm e.target := hei₀.mono inter_subset_left
  have hct : e.target ⊆ c.target := fun _ hy ↦ hy.1.1
  have hzsource : z₀ ∈ e.source := by
    refine ⟨⟨?_, ?_⟩, hz₀⟩
    · change z₀ ∈ (chartAt Plane p).target
      simpa only [weakRigidity_canonical_chart_eq] using htarget hz₀
    · change (chartAt Plane p).symm z₀ ∈ c.source
      simpa [x₀, weakRigidity_canonical_chart_eq] using hxc
  refine ⟨e, σ, hzsource, hesource, he, hei, hσ.mono hct, ?_⟩
  intro y hy a b
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hyc := hct hy
  have hx : c.symm y ∈ (chartAt Plane p).source := hy.1.2
  have hxy : (extChartAt model p).symm (e.symm y) = c.symm y := by
    change (extChartAt model p).symm ((chartAt Plane p) (c.symm y)) = _
    simpa [weakRigidity_canonical_chart_eq] using (chartAt Plane p).left_inv hx
  have hchart : ContMDiffAt model model ∞ (extChartAt model p) (c.symm y) :=
    (contMDiffOn_extChartAt (I := model) (n := ∞) (x := p)).contMDiffAt
      ((chartAt Plane p).open_source.mem_nhds hx)
  have hcinv : ContMDiffAt 𝓘(ℝ, ℂ) model ∞ c.symm y :=
    hci.contMDiffAt (c.open_target.mem_nhds hyc)
  have hinv : (e.symm : ℂ → Plane) = (extChartAt model p) ∘ c.symm := by
    rw [weakRigidity_canonical_chart_eq]
    rfl
  have hD (q : ℂ) :
      fderiv ℝ e.symm y q = τ.continuousLinearMapAt ℝ (c.symm y)
        (mfderiv 𝓘(ℝ, ℂ) model c.symm y ((NormedSpace.fromTangentSpace y).symm q)) := by
    have h := mfderiv_comp y (hchart.mdifferentiableAt (by simp))
      (hcinv.mdifferentiableAt (by simp))
    rw [← hinv, mfderiv_eq_fderiv] at h
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hx]
    exact congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace y).symm q)) h
  have hτ : c.symm y ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet] using hx
  change g.inner _ (τ.symmL ℝ _ _) (τ.symmL ℝ _ _) = _
  rw [hxy, hD a, hD b, τ.symmL_continuousLinearMapAt hτ,
    τ.symmL_continuousLinearMapAt hτ]
  exact hg y hyc a b

/-- Smooth isothermal transition centered at the chosen canonical coordinate.
Translation changes the argument of the conformal factor and preserves the metric formula. -/
theorem weakRigidity_exists_centered_transition
    (g : SmoothMetric M) (p : M) (Ω : TopologicalSpace.Opens Plane)
    (z₀ : Plane) (hz₀ : z₀ ∈ Ω)
    (htarget : (Ω : Set Plane) ⊆ (extChartAt model p).target) :
    ∃ (e : OpenPartialHomeomorph Plane ℂ) (σ : ℂ → ℝ),
      e z₀ = 0 ∧ z₀ ∈ e.source ∧ e.source ⊆ (Ω : Set Plane) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ σ e.target ∧
      ∀ y ∈ e.target, ∀ a b : ℂ,
        let x := (extChartAt model p).symm (e.symm y)
        let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
        g.inner x (τ.symmL ℝ x (fderiv ℝ e.symm y a))
          (τ.symmL ℝ x (fderiv ℝ e.symm y b)) =
            Real.exp (2 * σ y) * inner ℝ a b := by
  obtain ⟨c, σ, hc, hsrc, hf, hi, hσ, hg⟩ :=
    weakRigidity_exists_transition g p Ω z₀ hz₀ htarget
  let t := c z₀
  let e := c.transHomeomorph (Homeomorph.subRight t)
  have hinv : (e.symm : ℂ → Plane) = fun y ↦ c.symm (y + t) := rfl
  have hmap : MapsTo (fun y ↦ y + t) e.target c.target := fun _ h ↦ h
  refine ⟨e, fun y ↦ σ (y + t), sub_self _, hc, hsrc, hf.sub contDiffOn_const,
    hi.comp (contDiffOn_id.add contDiffOn_const) hmap,
    hσ.comp (contDiffOn_id.add contDiffOn_const) hmap, ?_⟩
  intro y hy a b
  have hd : fderiv ℝ e.symm y = fderiv ℝ c.symm (y + t) := by
    rw [hinv, fderiv_comp_add_right]
  dsimp only
  rw [hd]
  exact hg (y + t) (hmap hy) a b

/-- A smooth Euclidean chart change carries almost-everywhere properties
on its source to the corresponding properties on its target. -/
theorem ae_comp_symm_plane_complex_chart
    (e : OpenPartialHomeomorph Plane ℂ) (he : ContDiffOn ℝ ∞ e e.source)
    {P : Plane → Prop} (hP : ∀ᵐ x ∂volume.restrict e.source, P x) :
    ∀ᵐ y ∂volume.restrict e.target, P (e.symm y) := by
  let J : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let B := {x : Plane | x ∈ e.source ∧ ¬ P x}
  have hzero : volume B = 0 := by
    simpa only [B, not_imp] using ae_iff.mp ((ae_restrict_iff' e.open_source.measurableSet).mp hP)
  have hzeroC : volume (J.symm ⁻¹' B) = 0 :=
    le_antisymm ((J.symm.measurePreserving.measure_preimage_le _).trans_eq hzero) bot_le
  have hd : DifferentiableOn ℝ (fun z : ℂ ↦ e (J.symm z)) (J.symm ⁻¹' B) :=
    (he.differentiableOn (by simp)).comp
      J.symm.toContinuousLinearEquiv.differentiable.differentiableOn
      (fun _ hz ↦ hz.1)
  have himage : volume ((fun z : ℂ ↦ e (J.symm z)) '' (J.symm ⁻¹' B)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hzeroC
  apply (ae_restrict_iff' e.open_target.measurableSet).mpr
  apply ae_iff.mpr
  apply measure_mono_null _ himage
  intro y hy
  simp only [mem_ofPred_eq, not_imp] at hy
  refine ⟨J (e.symm y), ?_, ?_⟩
  · simpa only [mem_preimage, J.symm_apply_apply, B, mem_ofPred_eq] using
      And.intro (e.map_target hy.1) hy.2
  · simp only [J.symm_apply_apply, e.right_inv hy.1]

/-- Transport the weak projection system to an isothermal disk about the specified
point, retaining the original metric identity and the harmonic regular centers. -/
theorem exists_centered_weak_log_end_system
    (g : SmoothMetric M) (p : M) (Ω : TopologicalSpace.Opens Plane)
    (z₀ : Plane) (hz₀ : z₀ ∈ Ω)
    (htarget : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (v : Plane → ℝ) (G : Plane → Plane)
    (C : Plane → Plane →L[ℝ] Plane) (H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane)
    (hv : IntegrableOn v (Ω : Set Plane) volume)
    (hG : IntegrableOn G (Ω : Set Plane) volume)
    (hC : IntegrableOn C (Ω : Set Plane) volume)
    (hH : IntegrableOn H (Ω : Set Plane) volume)
    (hweakv : ∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), v z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), inner ℝ (G z) a * ψ z))
    (hweakC : ∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane)
        (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (C z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (H z a) * ψ z))
    (hfiber : ∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z)
    (halign : ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z))) =
        canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z)))
    (hbalance : ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      canonicalEndomorphismDivergence g p z (C z) (H z) =
        -(C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z)))))
    (henergy : ∀ (c : Plane) (r : ℝ), 0 < r → closedBall c r ⊆ (Ω : Set Plane) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun z ↦ ‖G z‖ ^ 2) (ball c r ∩ {z | |v z| < (m : ℝ)}) volume ∧
        (∫ z in ball c r ∩ {z | |v z| < (m : ℝ)}, ‖G z‖ ^ 2) ≤ K * (m : ℝ)) :
    ∃ (e : OpenPartialHomeomorph Plane ℂ) (σ : ℂ → ℝ) (ρ : ℝ) (a b : ℂ → ℝ),
      e z₀ = 0 ∧ z₀ ∈ e.source ∧ e.source ⊆ (Ω : Set Plane) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ σ e.target ∧
      (∀ y ∈ e.target, ∀ a b : ℂ,
        let x := (extChartAt model p).symm (e.symm y)
        let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
        g.inner x (τ.symmL ℝ x (fderiv ℝ e.symm y a))
          (τ.symmL ℝ x (fderiv ℝ e.symm y b)) =
            Real.exp (2 * σ y) * inner ℝ a b) ∧
      0 < ρ ∧ closedBall (e z₀) ρ ⊆ e.target ∧
      (let B := ball (e z₀) ρ
       {z ∈ B | ¬ IsRegularProjectionCenter B (fun y ↦ v (e.symm y) + σ y) a b z}.Finite) ∧
      (∃ Gw : ℂ → ℂ, WeakLogEndSystem ⟨ball (e z₀) ρ, isOpen_ball⟩
        (fun y ↦ v (e.symm y) + σ y) a b Gw σ) ∧
      ∀ᵐ y ∂volume.restrict (ball (e z₀) ρ),
        (fderiv ℝ e (e.symm y)).comp ((C (e.symm y)).comp (fderiv ℝ e.symm y)) =
          Complex.reCLM.smulRight (((1 + a y) / 2) • (1 : ℂ) + (b y / 2) • Complex.I) +
            Complex.imCLM.smulRight ((b y / 2) • (1 : ℂ) + ((1 - a y) / 2) • Complex.I) := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨e, σ, hzero, hzsource, hsource, he, hes, hσ, hg⟩ :=
    weakRigidity_exists_centered_transition g p Ω z₀ hz₀ htarget
  let c := e z₀
  have hc : c ∈ e.target := e.map_source hzsource
  obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.mp e.open_target c hc
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hclosed : closedBall c r ⊆ e.target :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεball
  let D : TopologicalSpace.Opens ℂ := ⟨ball c r, isOpen_ball⟩
  have hDt : (D : Set ℂ) ⊆ e.target := ball_subset_closedBall.trans hclosed
  obtain ⟨J, hw, hGw, hP, hJ, hjet, hww, hwP, hE⟩ :=
    weak_data_comp_plane_complex_chart e he hes v G C H
    (hv.mono_set hsource) (hG.mono_set hsource) (hC.mono_set hsource) (hH.mono_set hsource)
    (weakRigidity_restrict_test hsource hweakv) (fun ell ↦ weakRigidity_restrict_test hsource (hweakC ell))
    (fun d ρ hρ hρs ↦ henergy d ρ hρ (hρs.trans hsource)) σ hσ c r hr hclosed
  let P : ℂ → ℂ →L[ℝ] ℂ := fun y ↦
    (fderiv ℝ e (e.symm y)).comp ((C (e.symm y)).comp (fderiv ℝ e.symm y))
  let Gw : ℂ → ℂ := fun y ↦ (fderiv ℝ e.symm y).adjoint (G (e.symm y)) +
    (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ y)
  have hproj : ∀ᵐ y ∂volume.restrict (D : Set ℂ),
      (P y).comp (P y) = P y ∧ LinearMap.trace ℝ ℂ (P y).toLinearMap = 1 ∧
        (∀ q s : ℂ, inner ℝ (P y q) s = inner ℝ q (P y s)) ∧
        P y ((fderiv ℝ e.symm y).adjoint (G (e.symm y))) = (fderiv ℝ e.symm y).adjoint (G (e.symm y)) := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hDt
        (ae_comp_symm_plane_complex_chart e he (ae_restrict_of_ae_restrict_of_subset hsource hfiber)),
      ae_restrict_of_ae_restrict_of_subset hDt
        (ae_comp_symm_plane_complex_chart e he (ae_restrict_of_ae_restrict_of_subset hsource halign)),
      ae_restrict_of_ae_restrict_of_subset hDt
        (ae_comp_symm_plane_complex_chart e he (ae_restrict_of_ae_restrict_of_subset hsource hbalance))]
      with y hy hf ha hb
    have hj := isothermal_projection_jet_balance g p e (hsource.trans htarget)
      he hes σ hσ hg y (hDt hy) (C (e.symm y)) (H (e.symm y)) (G (e.symm y)) hf ha hb
    exact ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1⟩
  have hdiv : ∀ᵐ y ∂volume.restrict (D : Set ℂ),
      let b := Complex.orthonormalBasisOneI
      (∑ k : Fin 2, (∑ i : Fin 2, inner ℝ (b i) (J y (b i) (b k))) • b k) =
        -(((2 : ℝ) • P y - ContinuousLinearMap.id ℝ ℂ) (Gw y)) := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hDt
        (ae_comp_symm_plane_complex_chart e he (ae_restrict_of_ae_restrict_of_subset hsource hfiber)),
      ae_restrict_of_ae_restrict_of_subset hDt
        (ae_comp_symm_plane_complex_chart e he (ae_restrict_of_ae_restrict_of_subset hsource halign)),
      ae_restrict_of_ae_restrict_of_subset hDt
        (ae_comp_symm_plane_complex_chart e he (ae_restrict_of_ae_restrict_of_subset hsource hbalance))]
      with y hy hf ha hb
    have hj := isothermal_projection_jet_balance g p e (hsource.trans htarget)
      he hes σ hσ hg y (hDt hy) (C (e.symm y)) (H (e.symm y)) (G (e.symm y)) hf ha hb
    dsimp only
    simp_rw [hjet y hy]
    exact hj.2.2.2.2
  obtain ⟨a, b, ha, hb, hunit, hmatrix, hwa, hwb⟩ :=
    weak_projection_components_of_tensor_balance D P J Gw hP hJ hwP
      (hproj.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) hdiv
  let B := ball c (r / 2)
  let w := fun y ↦ v (e.symm y) + σ y
  let bad := {z ∈ B | ¬ IsRegularProjectionCenter B w a b z}
  have hsmall : closedBall c (r / 2) ⊆ (D : Set ℂ) := closedBall_subset_ball (half_lt_self hr)
  have hbad : bad.Finite := finite_irregular_projection_centers_on_ball
    hw hGw ha hb hunit hww hwa hwb hE (half_pos hr) hsmall
  have hsystem : WeakLogEndSystem D w a b Gw σ := by
    refine ⟨hw, hGw, ha, hb, hunit, hww, hwa, hwb, ?_⟩
    filter_upwards [hproj, hmatrix] with y h hm
    let Z := (fderiv ℝ e.symm y).adjoint (G (e.symm y))
    have hz : Gw y - (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ y) = Z :=
      add_sub_cancel_right ..
    dsimp only
    rw [hz]
    have hal : P y Z = Z := h.2.2.2
    rw [hm] at hal
    have hre := congrArg Complex.re hal
    have him := congrArg Complex.im hal
    simp [Complex.add_re, Complex.add_im] at hre him
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> linarith
  exact ⟨e, σ, r / 2, a, b, hzero, hzsource, hsource, he, hes, hσ, hg, half_pos hr,
    hsmall.trans hDt, hbad, ⟨Gw, hsystem.mono (ball_subset_closedBall.trans hsmall)⟩, ae_restrict_of_ae_restrict_of_subset
      (ball_subset_closedBall.trans hsmall) hmatrix⟩

/-- Isothermal disk, regular centers, and projection matrix of the weak solution. -/
theorem exists_isothermal_regular_centers_of_weak_coordinate_projection_balances
    (g : SmoothMetric M) (p : M) (Ω : TopologicalSpace.Opens Plane)
    (z₀ : Plane) (hz₀ : z₀ ∈ Ω)
    (htarget : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (v : Plane → ℝ) (G : Plane → Plane)
    (C : Plane → Plane →L[ℝ] Plane) (H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane)
    (hv : IntegrableOn v (Ω : Set Plane) volume)
    (hG : IntegrableOn G (Ω : Set Plane) volume)
    (hC : IntegrableOn C (Ω : Set Plane) volume)
    (hH : IntegrableOn H (Ω : Set Plane) volume)
    (hweakv : ∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), v z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), inner ℝ (G z) a * ψ z))
    (hweakC : ∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane)
        (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (C z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (H z a) * ψ z))
    (hfiber : ∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z)
    (halign : ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z))) =
        canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z)))
    (hbalance : ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      canonicalEndomorphismDivergence g p z (C z) (H z) =
        -(C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z)))))
    (henergy : ∀ (c : Plane) (r : ℝ), 0 < r → closedBall c r ⊆ (Ω : Set Plane) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun z ↦ ‖G z‖ ^ 2) (ball c r ∩ {z | |v z| < (m : ℝ)}) volume ∧
        (∫ z in ball c r ∩ {z | |v z| < (m : ℝ)}, ‖G z‖ ^ 2) ≤ K * (m : ℝ)) :
    ∃ (e : OpenPartialHomeomorph Plane ℂ) (σ : ℂ → ℝ) (ρ : ℝ) (a b : ℂ → ℝ),
      z₀ ∈ e.source ∧ e.source ⊆ (Ω : Set Plane) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ σ e.target ∧
      (∀ y ∈ e.target, ∀ a b : ℂ,
        let x := (extChartAt model p).symm (e.symm y)
        let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
        g.inner x (τ.symmL ℝ x (fderiv ℝ e.symm y a))
          (τ.symmL ℝ x (fderiv ℝ e.symm y b)) =
            Real.exp (2 * σ y) * inner ℝ a b) ∧
      0 < ρ ∧ closedBall (e z₀) ρ ⊆ e.target ∧
      (let B := ball (e z₀) ρ
       {z ∈ B | ¬ IsRegularProjectionCenter B (fun y ↦ v (e.symm y) + σ y) a b z}.Finite) ∧
      ∀ᵐ y ∂volume.restrict (ball (e z₀) ρ),
        (fderiv ℝ e (e.symm y)).comp ((C (e.symm y)).comp (fderiv ℝ e.symm y)) =
          Complex.reCLM.smulRight (((1 + a y) / 2) • (1 : ℂ) + (b y / 2) • Complex.I) +
            Complex.imCLM.smulRight ((b y / 2) • (1 : ℂ) + ((1 - a y) / 2) • Complex.I) := by
  obtain ⟨e, σ, r, a, b, _, hz, hs, he, hi, hσ, hg, hr, hd, hfin, _, hmatrix⟩ :=
    exists_centered_weak_log_end_system g p Ω z₀ hz₀ htarget v G C H hv hG hC hH
      hweakv hweakC hfiber halign hbalance henergy
  exact ⟨e, σ, r, a, b, hz, hs, he, hi, hσ, hg, hr, hd, hfin, hmatrix⟩

/-- On a neighborhood of any specified chart point, the same scalar and
endomorphism have smooth representatives locally off a finite set. -/
theorem exists_finite_irregular_set_of_weak_coordinate_projection_balances
    (g : SmoothMetric M) (p : M) (Ω : TopologicalSpace.Opens Plane)
    (z₀ : Plane) (hz₀ : z₀ ∈ Ω)
    (htarget : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (v : Plane → ℝ) (G : Plane → Plane)
    (C : Plane → Plane →L[ℝ] Plane) (H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane)
    (hv : IntegrableOn v (Ω : Set Plane) volume)
    (hG : IntegrableOn G (Ω : Set Plane) volume)
    (hC : IntegrableOn C (Ω : Set Plane) volume)
    (hH : IntegrableOn H (Ω : Set Plane) volume)
    (hweakv : ∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), v z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), inner ℝ (G z) a * ψ z))
    (hweakC : ∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane)
        (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (C z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (H z a) * ψ z))
    (hfiber : ∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z)
    (halign : ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z))) =
        canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z)))
    (hbalance : ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      canonicalEndomorphismDivergence g p z (C z) (H z) =
        -(C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z)))))
    (henergy : ∀ (c : Plane) (r : ℝ), 0 < r → closedBall c r ⊆ (Ω : Set Plane) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun z ↦ ‖G z‖ ^ 2) (ball c r ∩ {z | |v z| < (m : ℝ)}) volume ∧
        (∫ z in ball c r ∩ {z | |v z| < (m : ℝ)}, ‖G z‖ ^ 2) ≤ K * (m : ℝ)) :
    ∃ (V : Set Plane) (S : Set Plane), IsOpen V ∧ z₀ ∈ V ∧ V ⊆ Ω ∧ S.Finite ∧
      ∀ z ∈ V, z ∉ S → ∃ (U : TopologicalSpace.Opens Plane) (f : Plane → ℝ)
        (Chat : Plane → Plane →L[ℝ] Plane), z ∈ U ∧ U ≤ Ω ∧
        ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ Chat U ∧
        f =ᵐ[volume.restrict (U : Set Plane)] v ∧ Chat =ᵐ[volume.restrict (U : Set Plane)] C := by
  obtain ⟨e, σ, s₀, a, b, hzsource, hsource, he, hes, hσ, _, hr, hclosed, hbad, hmatrix⟩ :=
    exists_isothermal_regular_centers_of_weak_coordinate_projection_balances g p Ω z₀ hz₀ htarget
      v G C H hv hG hC hH hweakv hweakC hfiber halign hbalance henergy
  let c := e z₀
  let B := ball c s₀
  let w := fun y ↦ v (e.symm y) + σ y
  let bad := {z ∈ B | ¬ IsRegularProjectionCenter B w a b z}
  have hDt : B ⊆ e.target := ball_subset_closedBall.trans hclosed
  refine ⟨e.source ∩ e ⁻¹' B, e.symm '' bad, e.isOpen_inter_preimage isOpen_ball,
    ⟨hzsource, mem_ball_self hr⟩, inter_subset_left.trans hsource, hbad.image _, ?_⟩
  intro z hz hzs
  have hregular : IsRegularProjectionCenter B w a b (e z) := by
    by_contra hn
    exact hzs ⟨e z, ⟨hz.2, hn⟩, e.left_inv hz.1⟩
  obtain ⟨s, hs, hclosedB, W, α, β, _, hW, hα, hβ, hWae, hαae, hβae⟩ := hregular
  have hballD : ball (e z) s ⊆ B := ball_subset_closedBall.trans hclosedB
  let P : ℂ → ℂ →L[ℝ] ℂ := fun y ↦
    Complex.reCLM.smulRight (((1 + α y) / 2) • (1 : ℂ) + (β y / 2) • Complex.I) +
    Complex.imCLM.smulRight ((β y / 2) • (1 : ℂ) + ((1 - α y) / 2) • Complex.I)
  have hP : ContDiffOn ℝ ∞ P (ball (e z) s) := by
    apply ContDiffOn.add
    · exact contDiffOn_const.smulRight
        ((((contDiffOn_const.add hα).div_const 2).smul contDiffOn_const).add
          ((hβ.div_const 2).smul contDiffOn_const))
    · exact contDiffOn_const.smulRight
        (((hβ.div_const 2).smul contDiffOn_const).add
          (((contDiffOn_const.sub hα).div_const 2).smul contDiffOn_const))
  have hfhat : ContDiffOn ℝ ∞ (fun y ↦ W y - σ y) (ball (e z) s) :=
    hW.sub (hσ.mono (hballD.trans hDt))
  have hfhatEq : (fun y ↦ W y - σ y) =ᵐ[volume.restrict (ball (e z) s)]
      (fun y ↦ v (e.symm y)) := by
    filter_upwards [hWae] with y hy
    rw [hy, add_sub_cancel_right]
  have hPEq : P =ᵐ[volume.restrict (ball (e z) s)]
      (fun y ↦ (fderiv ℝ e (e.symm y)).comp ((C (e.symm y)).comp (fderiv ℝ e.symm y))) := by
    filter_upwards [hαae, hβae, ae_restrict_of_ae_restrict_of_subset hballD hmatrix]
      with y hyα hyβ hym
    dsimp only [P]
    rw [hyα, hyβ]
    exact hym.symm
  obtain ⟨hU, hUne, _hUcompact, _hUclosure, f, Chat, hf, hChat, hfeq, hChateq, _, _⟩ :=
    exists_smooth_representatives_of_conjugate_chart_ae e he hes isOpen_ball
      (nonempty_ball.mpr hs) (by rw [closure_ball (e z) hs.ne']; exact isCompact_closedBall (e z) s)
      (by rw [closure_ball (e z) hs.ne']; exact hclosedB.trans hDt)
      v C (fun y ↦ W y - σ y) P hfhat hP hfhatEq hPEq
  exact ⟨⟨_, hU⟩, f, Chat, ⟨hz.1, mem_ball_self hs⟩, inter_subset_left.trans hsource,
    hf, hChat, hfeq, hChateq⟩

/-- Genuine L1 coordinate weak derivatives, original-metric projection balances,
and local strict-sublevel energy produce a nonzero local Killing field for the
original smooth metric. -/
theorem hasLocalKillingField_of_weak_coordinate_projection_balances
    (g : SmoothMetric M) (p : M) (Ω : TopologicalSpace.Opens Plane)
    (hne : (Ω : Set Plane).Nonempty) (_hcompact : IsCompact (closure (Ω : Set Plane)))
    (htarget : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (v : Plane → ℝ) (G : Plane → Plane)
    (C : Plane → Plane →L[ℝ] Plane) (H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane)
    (hv : IntegrableOn v (Ω : Set Plane) volume)
    (hG : IntegrableOn G (Ω : Set Plane) volume)
    (hC : IntegrableOn C (Ω : Set Plane) volume)
    (hH : IntegrableOn H (Ω : Set Plane) volume)
    (hweakv : ∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), v z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), inner ℝ (G z) a * ψ z))
    (hweakC : ∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane)
        (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (C z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (H z a) * ψ z))
    (hfiber : ∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z)
    (halign : ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z))) =
        canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z)))
    (hbalance : ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      canonicalEndomorphismDivergence g p z (C z) (H z) =
        -(C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z)))))
    (henergy : ∀ (c : Plane) (r : ℝ), 0 < r → closedBall c r ⊆ (Ω : Set Plane) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun z ↦ ‖G z‖ ^ 2) (ball c r ∩ {z | |v z| < (m : ℝ)}) volume ∧
        (∫ z in ball c r ∩ {z | |v z| < (m : ℝ)}, ‖G z‖ ^ 2) ≤ K * (m : ℝ)) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    HasLocalKillingField (M := M) := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨V, S, hV, hzV, _, hS, hrep⟩ :=
    exists_finite_irregular_set_of_weak_coordinate_projection_balances g p Ω z₀ hz₀ htarget
      v G C H hv hG hC hH hweakv hweakC hfiber halign hbalance henergy
  obtain ⟨z, hz, hzs⟩ := ((infinite_of_mem_nhds z₀ (hV.mem_nhds hzV)).sdiff hS).nonempty
  obtain ⟨U, f, Chat, hzU, hUΩ, hf, hChat, hfeq, hChateq⟩ := hrep z hz hzs
  exact hasLocalKillingField_of_smooth_ae_weak_coordinate_balances g p ⟨z, hzU⟩
    (fun _ hz ↦ htarget (hUΩ hz)) v G C H
    ((hv.mono_set hUΩ).locallyIntegrableOn) ((hG.mono_set hUΩ).locallyIntegrableOn)
    ((hC.mono_set hUΩ).locallyIntegrableOn) ((hH.mono_set hUΩ).locallyIntegrableOn)
    (weakRigidity_restrict_test hUΩ hweakv) (fun ell ↦ weakRigidity_restrict_test hUΩ (hweakC ell))
    (ae_restrict_of_ae_restrict_of_subset hUΩ hfiber)
    (ae_restrict_of_ae_restrict_of_subset hUΩ halign)
    (ae_restrict_of_ae_restrict_of_subset hUΩ hbalance) f Chat hf hChat hfeq hChateq

end CriticalPoint
