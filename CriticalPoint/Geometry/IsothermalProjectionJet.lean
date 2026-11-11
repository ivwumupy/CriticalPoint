module

public import CriticalPoint.Geometry.IsothermalEndomorphismDivergence
public import CriticalPoint.Geometry.KillingFromCoordinateProjection
import CriticalPoint.Geometry.ChartEnergyPairing
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic

/-!
# Isothermal projection balances for arbitrary first jets

At a point in a genuine smooth Plane-to-complex transition, an arbitrary
original-metric projection `C`, tensor first jet `H`, and scalar covector
representative `G` satisfy the two canonical balances. Under the full bilinear
pullback identity for the original smooth metric, their literal conjugates
satisfy Euclidean projection membership, gradient alignment, and
`div₀(P,J) = -(2P-id)(Z + grad₀ σ)`. The contraction pairs the derivative
direction with the output, including for jets `H` that have no symmetry.

The inverse derivative identities and the original inverse-metric pairing
identify the transformed gradient. To transfer divergence, realize `C,H` by
the affine coordinate field `z ↦ C + H(z-x)` and lift it through the actual
Hom-bundle trivialization. This field is smooth near the chosen point and is
self-adjoint and trace one at that point. Compose the canonical chart with the
transition to obtain a genuine manifold chart, identify its tangent derivatives,
and differentiate the literal tensor conjugation. Comparing
`endomorphismDivergence_coordinate_formula` (which uses
`fderiv_endomorphismCoordinate`) with
`endomorphismDivergence_isothermal_pullback` gives the balance after cancelling
the positive conformal factor. All native operators use the exact original
metric instance.

Source: Gu–Yau, `critical-points.pdf`, Propositions 5.1–5.2, pp.16–17, using
the original projection balances of Propositions 4.4–4.5. This pointwise result
supplies the algebraic part of the weak isothermal transfer. It imposes no
smoothness on the rough tensor represented by `C,H`; only the auxiliary affine
realization is differentiated.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Bundle Filter Manifold Module Matrix Set
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
local notation "ℂm" => 𝓘(ℝ, ℂ)

private def jetLift (p : M) (C : Plane → Plane →L[ℝ] Plane)
    (x : M) : TangentSpace model x →L[ℝ] TangentSpace model x :=
  (trivializationAt (Plane →L[ℝ] Plane)
    (fun y : M ↦ TangentSpace model y →L[ℝ] TangentSpace model y) p).symmL ℝ x
      (C (extChartAt model p x))

private theorem jetLift_coordinate (p : M) (C : Plane → Plane →L[ℝ] Plane)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    endomorphismCoordinate p (jetLift p C) z = C z := by
  let T := trivializationAt (Plane →L[ℝ] Plane)
    (fun y : M ↦ TangentSpace model y →L[ℝ] TangentSpace model y) p
  let x := (extChartAt model p).symm z
  have hxT : x ∈ T.baseSet := by
    simpa only [T, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
      extChartAt_source, mem_inter_iff, and_self] using (extChartAt model p).map_target hz
  change (T ⟨x, T.symmL ℝ x (C (extChartAt model p x))⟩).2 = C z
  rw [T.symmL_apply hxT, T.apply_mk_symm hxT]
  exact congrArg C ((extChartAt model p).right_inv hz)

private theorem jetLift_contMDiffAt (p : M)
    (C : Plane → Plane →L[ℝ] Plane) {x : M}
    (hx : x ∈ (extChartAt model p).source)
    (hC : ContDiffAt ℝ ∞ C (extChartAt model p x)) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q)
        y (jetLift p C y)) x := by
  let T := trivializationAt (Plane →L[ℝ] Plane)
    (fun y : M ↦ TangentSpace model y →L[ℝ] TangentSpace model y) p
  have hxT : x ∈ T.baseSet := by
    simpa only [T, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
      extChartAt_source, mem_inter_iff, and_self] using hx
  rw [T.contMDiffAt_section_iff hxT]
  have heOn : ContMDiffOn model model ∞ (extChartAt model p) (extChartAt model p).source := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := model) (n := ∞) (x := p))
  have he := heOn.contMDiffAt ((isOpen_extChartAt_source (I := model) p).mem_nhds hx)
  apply (hC.contMDiffAt.comp x he).congr_of_eventuallyEq
  filter_upwards [T.open_baseSet.mem_nhds hxT] with y hy
  change (T ⟨y, T.symmL ℝ y (C (extChartAt model p y))⟩).2 = _
  rw [T.symmL_apply hy, T.apply_mk_symm hy]
  rfl

private theorem metricGradient_component (g : SmoothMetric M) (p : M) (z : Plane)
    (D : Plane →L[ℝ] ℝ) (i : Fin 2) :
    canonicalMetricGradient g p z D i =
      ∑ j : Fin 2, coordinateMetricInverse g p z i j * D (EuclideanSpace.single j 1) := by
  fin_cases i <;> simp [canonicalMetricGradient, PiLp.smul_apply]

private theorem metricGradient_pairing (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) (D : Plane →L[ℝ] ℝ) (a : Plane) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let L := (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
      ((extChartAt model p).symm z)
    inner ℝ (L (canonicalMetricGradient g p z D)) (L a) = D a := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  let L := τ.symmL ℝ x
  let Z := canonicalMetricGradient g p z D
  have hx : x ∈ τ.baseSet := by
    simpa only [x, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  have hforward (b : Plane) : τ.linearMapAt ℝ x (L b) = b :=
    τ.continuousLinearMapAt_symmL hx b
  have hmetric := chartEnergy_metric_mulVec g p hz (L Z)
  dsimp only at hmetric
  change Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z) *ᵥ
    (fun k ↦ (τ.linearMapAt ℝ x (L Z)) k) =
      (fun l ↦ inner ℝ (L Z) (coordinateFrame p l x)) at hmetric
  rw [hforward] at hmetric
  have hcoord : (fun k ↦ Z k) = coordinateMetricInverse g p z *ᵥ
      (fun j ↦ D (EuclideanSpace.single j 1)) := by
    funext k
    exact metricGradient_component g p z D k
  rw [hcoord, Matrix.mulVec_mulVec, metric_mul_coordinateMetricInverse g p hz,
    Matrix.one_mulVec] at hmetric
  have hb (j : Fin 2) : inner ℝ (L Z) (L (EuclideanSpace.single j 1)) =
      D (EuclideanSpace.single j 1) := (congrFun hmetric j).symm
  change inner ℝ (L Z) (L a) = D a
  have ha : a = ∑ j : Fin 2, a j • EuclideanSpace.single j 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr a).symm
  rw [ha]
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, hb, smul_eq_mul]

omit [IsManifold model ∞ M] in
private theorem jet_extChart_eq_chart (p : M) :
    extChartAt model p = (chartAt Plane p).toPartialEquiv := by
  simp [extChartAt, OpenPartialHomeomorph.extend, model]

private def jetChart (p : M) (e : OpenPartialHomeomorph Plane ℂ) :
    OpenPartialHomeomorph M ℂ := (chartAt Plane p).trans e

omit [IsManifold model ∞ M] in
private theorem jetChart_target (p : M) (e : OpenPartialHomeomorph Plane ℂ)
    (hsource : e.source ⊆ (extChartAt model p).target) :
    (jetChart p e).target = e.target := by
  ext z
  constructor
  · exact fun hz ↦ hz.1
  · intro hz
    refine ⟨hz, ?_⟩
    change e.symm z ∈ (chartAt Plane p).target
    simpa only [jet_extChart_eq_chart] using hsource (e.map_target hz)

private theorem jetChart_smooth (p : M) (e : OpenPartialHomeomorph Plane ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target) :
    ContMDiffOn model ℂm ∞ (jetChart p e) (jetChart p e).source ∧
      ContMDiffOn ℂm model ∞ (jetChart p e).symm (jetChart p e).target := by
  constructor
  · exact he.contMDiffOn.comp (contMDiffOn_chart.mono inter_subset_left) inter_subset_right
  · exact contMDiffOn_chart_symm.comp (hes.contMDiffOn.mono inter_subset_left) inter_subset_right

private theorem jetChart_backward (p : M) (e : OpenPartialHomeomorph Plane ℂ)
    (hsource : e.source ⊆ (extChartAt model p).target)
    (hes : ContDiffOn ℝ ∞ e.symm e.target) {z : ℂ} (hz : z ∈ e.target) (v : ℂ) :
    mfderiv ℂm model (jetChart p e).symm z ((NormedSpace.fromTangentSpace z).symm v) =
      (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((jetChart p e).symm z) (fderiv ℝ e.symm z v) := by
  have hx := hsource (e.map_target hz)
  have hi := (contMDiffOn_extChartAt_symm (I := model) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hx)
  have he := (hes.contDiffAt (e.open_target.mem_nhds hz)).contMDiffAt
  have hc : ((jetChart p e).symm : ℂ → M) = (extChartAt model p).symm ∘ e.symm := by
    rw [jet_extChart_eq_chart]
    rfl
  rw [hc, mfderiv_comp z (hi.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  have h := congrArg
    (fun L : Plane →L[ℝ] TangentSpace model ((extChartAt model p).symm (e.symm z)) ↦
      L (fderiv ℝ e.symm z v))
    (TangentBundle.symmL_trivializationAt (I := model)
      (by simpa only [extChartAt_source] using (extChartAt model p).map_target hx))
  change _ = mfderivWithin model model (extChartAt model p).symm (Set.range model)
    (extChartAt model p ((extChartAt model p).symm (e.symm z)))
    ((NormedSpace.fromTangentSpace (extChartAt model p ((extChartAt model p).symm (e.symm z)))).symm
      (fderiv ℝ e.symm z v)) at h
  rw [(extChartAt model p).right_inv hx] at h
  change mfderiv model model (extChartAt model p).symm (e.symm z)
    ((NormedSpace.fromTangentSpace (e.symm z)).symm (fderiv ℝ e.symm z v)) = _
  simpa [model] using h.symm

private theorem jetChart_forward (p : M) (e : OpenPartialHomeomorph Plane ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) {x : M} (hx : x ∈ (jetChart p e).source)
    (v : TangentSpace model x) :
    (NormedSpace.fromTangentSpace (jetChart p e x))
      (mfderiv model ℂm (jetChart p e) x v) =
      fderiv ℝ e (extChartAt model p x)
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ x v) := by
  have hchart : ContMDiffAt model model ∞ (extChartAt model p) x :=
    (contMDiffOn_extChartAt (I := model) (n := ∞) (x := p)).contMDiffAt
      ((chartAt Plane p).open_source.mem_nhds hx.1)
  have hex : extChartAt model p x ∈ e.source := by
    have h := hx.2
    change (chartAt Plane p) x ∈ e.source at h
    simpa only [jet_extChart_eq_chart, OpenPartialHomeomorph.coe_toPartialEquiv] using h
  have he' := (he.contDiffAt (e.open_source.mem_nhds hex)).contMDiffAt
  have hc : (jetChart p e : M → ℂ) = e ∘ extChartAt model p := by
    rw [jet_extChart_eq_chart]
    rfl
  rw [hc, mfderiv_comp x (he'.mdifferentiableAt (by simp))
    (hchart.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hx.1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rfl

private theorem jet_inverse_derivatives (e : OpenPartialHomeomorph Plane ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {y : ℂ} (hy : y ∈ e.target) :
    (fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y) = ContinuousLinearMap.id ℝ ℂ ∧
    (fderiv ℝ e.symm y).comp (fderiv ℝ e (e.symm y)) = ContinuousLinearMap.id ℝ Plane := by
  have hx := e.map_target hy
  have hd := (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hdi := (hes.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  constructor
  · have h : (e ∘ e.symm : ℂ → ℂ) =ᶠ[𝓝 y] id := by
      filter_upwards [e.open_target.mem_nhds hy] with z hz using e.right_inv hz
    rw [← fderiv_comp y hd hdi, h.fderiv_eq, fderiv_id]
  · have h : (e.symm ∘ e : Plane → Plane) =ᶠ[𝓝 (e.symm y)] id := by
      filter_upwards [e.open_source.mem_nhds hx] with z hz using e.left_inv hz
    have hdi' : DifferentiableAt ℝ e.symm (e (e.symm y)) := by rwa [e.right_inv hy]
    have hcomp := fderiv_comp (e.symm y) hdi' hd
    rw [e.right_inv hy, h.fderiv_eq, fderiv_id] at hcomp
    exact hcomp.symm

private theorem jet_coordinate (p : M) (e : OpenPartialHomeomorph Plane ℂ)
    (hsource : e.source ⊆ (extChartAt model p).target)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    {y : ℂ} (hy : y ∈ e.target) :
    isothermalEndomorphismCoordinate (jetChart p e) Q y =
      (fderiv ℝ e (e.symm y)).comp
        ((endomorphismCoordinate p Q (e.symm y)).comp (fderiv ℝ e.symm y)) := by
  have hyc : y ∈ (jetChart p e).target := by rwa [jetChart_target p e hsource]
  have hxy : extChartAt model p ((jetChart p e).symm y) = e.symm y := by
    simpa [jet_extChart_eq_chart, jetChart] using
      (extChartAt model p).right_inv (hsource (e.map_target hy))
  ext v
  change (NormedSpace.fromTangentSpace (jetChart p e ((jetChart p e).symm y)))
    (mfderiv model ℂm (jetChart p e) ((jetChart p e).symm y)
      (Q ((jetChart p e).symm y)
        (mfderiv ℂm model (jetChart p e).symm y ((NormedSpace.fromTangentSpace y).symm v)))) = _
  rw [jetChart_forward p e he ((jetChart p e).map_target hyc),
    jetChart_backward p e hsource hes hy, hxy]
  rfl
private theorem jet_native_constraints (g : SmoothMetric M) (p : M)
    (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    {z : Plane} (hz : z ∈ (extChartAt model p).target)
    (hfiber : endomorphismCoordinate p Q z ∈ chartProjectionFiber g p z) :
    let x := (extChartAt model p).symm z
    (∀ v w, g.inner x (Q x v) w = g.inner x v (Q x w)) ∧
      LinearMap.trace ℝ (TangentSpace model x) (Q x).toLinearMap = 1 := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let x := (extChartAt model p).symm z
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hxτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  let E := τ.continuousLinearEquivAt ℝ x hxτ
  have hE : (E : TangentSpace model x → Plane) = τ.continuousLinearMapAt ℝ x :=
    τ.coe_continuousLinearEquivAt_eq hxτ
  have hEi : (E.symm : Plane → TangentSpace model x) = τ.symmL ℝ x :=
    τ.symm_continuousLinearEquivAt_eq hxτ
  let C := endomorphismCoordinate p Q z
  have hC (a : Plane) : C a = E (Q x (E.symm a)) := by
    rw [hE, hEi]
    rfl
  have hc : C.comp C = C ∧ LinearMap.trace ℝ Plane C.toLinearMap = 1 ∧
      ∀ a b, inner ℝ (E.symm (C a)) (E.symm b) =
        inner ℝ (E.symm a) (E.symm (C b)) := by
    simpa only [chartProjectionFiber, Set.mem_ofPred_eq, hEi] using hfiber
  constructor
  · intro v w
    change inner ℝ (Q x v) w = inner ℝ v (Q x w)
    simpa only [hC, E.symm_apply_apply] using hc.2.2 (E v) (E w)
  · have hconj : E.toLinearEquiv.conj (Q x).toLinearMap = C.toLinearMap := by
      apply LinearMap.ext
      intro v
      exact (hC v).symm
    have h := congrArg (LinearMap.trace ℝ Plane) hconj
    rw [LinearMap.trace_conj', hc.2.1] at h
    exact h

private theorem jet_conjugate_derivative (e : OpenPartialHomeomorph Plane ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {y : ℂ} (hy : y ∈ e.target)
    (C : Plane →L[ℝ] Plane) (H : Plane →L[ℝ] Plane →L[ℝ] Plane) (q : ℂ) :
    let x := e.symm y
    let A := fderiv ℝ e x
    let B := fderiv ℝ e.symm y
    fderiv ℝ (fun z ↦ (fderiv ℝ e (e.symm z)).comp
      ((C + H (e.symm z - x)).comp (fderiv ℝ e.symm z))) y q =
      (fderiv ℝ (fderiv ℝ e) x (B q)).comp (C.comp B) +
      A.comp ((H (B q)).comp B) +
      A.comp (C.comp (fderiv ℝ (fderiv ℝ e.symm) y q)) := by
  have he' := he.contDiffAt (e.open_source.mem_nhds (e.map_target hy))
  have hes' := hes.contDiffAt (e.open_target.mem_nhds hy)
  have hde := (he'.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hdes := (hes'.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hdi := hes'.differentiableAt (by simp)
  have hF : HasFDerivAt (fun z : Plane ↦ C + H (z - e.symm y)) H (e.symm y) := by
    convert (H.hasFDerivAt.comp (e.symm y)
      ((hasFDerivAt_id (e.symm y)).sub_const (e.symm y))).const_add C using 1 <;> simp
  have hA := hde.hasFDerivAt.comp y hdi.hasFDerivAt
  have hC := hF.comp y hdi.hasFDerivAt
  have ht := hA.clm_comp (hC.clm_comp hdes.hasFDerivAt)
  dsimp only
  dsimp only [Function.comp_def] at ht
  rw [ht.fderiv]
  ext v
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    sub_self, map_zero, add_zero, map_add]
  abel

/-- The original metric projection and both canonical balances transfer to the
literal isothermal conjugate and its three-term first jet. The tensor jet is
arbitrary; no regularity of a rough tensor or transformed balance is assumed. -/
public theorem isothermal_projection_jet_balance (g : SmoothMetric M) (p : M)
    (e : OpenPartialHomeomorph Plane ℂ)
    (hsource : e.source ⊆ (extChartAt model p).target)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (σ : ℂ → ℝ) (hσ : ContDiffOn ℝ ∞ σ e.target)
    (hg : ∀ y ∈ e.target, ∀ a b : ℂ,
      let x := (extChartAt model p).symm (e.symm y)
      let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
      g.inner x (τ.symmL ℝ x (fderiv ℝ e.symm y a))
        (τ.symmL ℝ x (fderiv ℝ e.symm y b)) =
          Real.exp (2 * σ y) * inner ℝ a b)
    (y : ℂ) (hy : y ∈ e.target)
    (C : Plane →L[ℝ] Plane) (H : Plane →L[ℝ] Plane →L[ℝ] Plane) (G : Plane)
    (hfiber : C ∈ chartProjectionFiber g p (e.symm y))
    (halign : C (canonicalMetricGradient g p (e.symm y)
        (InnerProductSpace.toDual ℝ Plane G)) =
      canonicalMetricGradient g p (e.symm y) (InnerProductSpace.toDual ℝ Plane G))
    (hbalance : canonicalEndomorphismDivergence g p (e.symm y) C H =
      -(C (canonicalMetricGradient g p (e.symm y) (InnerProductSpace.toDual ℝ Plane G)))) :
    let x := e.symm y
    let A := fderiv ℝ e x
    let B := fderiv ℝ e.symm y
    let P := A.comp (C.comp B)
    let J : ℂ → ℂ →L[ℝ] ℂ := fun q ↦
      (fderiv ℝ (fderiv ℝ e) x (B q)).comp (C.comp B) +
      A.comp ((H (B q)).comp B) +
      A.comp (C.comp (fderiv ℝ (fderiv ℝ e.symm) y q))
    let Z := B.adjoint G
    let S := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ y)
    let b := Complex.orthonormalBasisOneI
    P.comp P = P ∧ LinearMap.trace ℝ ℂ P.toLinearMap = 1 ∧
      (∀ q r : ℂ, inner ℝ (P q) r = inner ℝ q (P r)) ∧ P Z = Z ∧
      (∑ k : Fin 2, (∑ i : Fin 2, inner ℝ (b i) (J (b i) (b k))) • b k) =
        -(((2 : ℝ) • P - ContinuousLinearMap.id ℝ ℂ) (Z + S)) := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let x := e.symm y
  let m := (extChartAt model p).symm x
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let A := fderiv ℝ e x
  let B := fderiv ℝ e.symm y
  let P := A.comp (C.comp B)
  let Z := B.adjoint G
  let S := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ y)
  let ρ := Real.exp (2 * σ y)
  let W := canonicalMetricGradient g p x (InnerProductSpace.toDual ℝ Plane G)
  have hx : x ∈ (extChartAt model p).target := hsource (e.map_target hy)
  have hm : m ∈ (extChartAt model p).source := (extChartAt model p).map_target hx
  have hmτ : m ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hm
  have hab := jet_inverse_derivatives e he hes hy
  have hAB (q : ℂ) : A (B q) = q := congrArg (fun L ↦ L q) hab.1
  have hBA (v : Plane) : B (A v) = v := congrArg (fun L ↦ L v) hab.2
  have hBP (q : ℂ) : B (P q) = C (B q) := by
    change B (A (C (B q))) = _
    exact hBA _
  have hC : C.comp C = C ∧ LinearMap.trace ℝ Plane C.toLinearMap = 1 ∧
      ∀ a b, inner ℝ (τ.symmL ℝ m (C a)) (τ.symmL ℝ m b) =
        inner ℝ (τ.symmL ℝ m a) (τ.symmL ℝ m (C b)) := hfiber
  have hmetric (q r : ℂ) :
      inner ℝ (τ.symmL ℝ m (B q)) (τ.symmL ℝ m (B r)) = ρ * inner ℝ q r :=
    hg y hy q r
  have hρ : ρ ≠ 0 := Real.exp_ne_zero _
  have hPid : P.comp P = P := by
    apply ContinuousLinearMap.ext
    intro q
    change A (C (B (P q))) = A (C (B q))
    rw [hBP]
    exact congrArg A (congrArg (fun L : Plane →L[ℝ] Plane ↦ L (B q)) hC.1)
  have hPtr : LinearMap.trace ℝ ℂ P.toLinearMap = 1 := by
    let E := ContinuousLinearEquiv.equivOfInverse' A B hab.1 hab.2
    have hconj : E.toLinearEquiv.conj C.toLinearMap = P.toLinearMap := by
      apply LinearMap.ext
      intro q
      rfl
    rw [← hconj, LinearMap.trace_conj', hC.2.1]
  have hPsym (q r : ℂ) : inner ℝ (P q) r = inner ℝ q (P r) := by
    apply mul_left_cancel₀ hρ
    rw [← hmetric, ← hmetric, hBP, hBP]
    exact hC.2.2 (B q) (B r)
  have hgrad : ρ • A W = Z := by
    apply ext_inner_right ℝ
    intro q
    rw [real_inner_smul_left, ← hmetric, hBA]
    rw [metricGradient_pairing g p hx]
    exact (B.adjoint_inner_left q G).symm
  have hPZ : P Z = Z := by
    rw [← hgrad, map_smul]
    change ρ • A (C (B (A W))) = ρ • A W
    rw [hBA, halign]
  refine ⟨hPid, hPtr, hPsym, hPZ, ?_⟩
  let F : Plane → Plane →L[ℝ] Plane := fun z ↦ C + H (z - x)
  let Q := jetLift p F
  let c := jetChart p e
  let K := isothermalEndomorphismCoordinate c Q
  have hF : ContDiff ℝ ∞ F :=
    contDiff_const.add (H.contDiff.comp (contDiff_id.sub contDiff_const))
  have hFD : HasFDerivAt F H x := by
    convert (H.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add C using 1 <;> simp [F]
  have hcoord : endomorphismCoordinate p Q =ᶠ[𝓝 x] F := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hx] with z hz
    exact jetLift_coordinate p F hz
  have hcoordval : endomorphismCoordinate p Q x = C := by
    rw [hcoord.eq_of_nhds]
    simp [F]
  have hcoordder : fderiv ℝ (endomorphismCoordinate p Q) x = H :=
    hcoord.fderiv_eq.trans hFD.fderiv
  have hQ : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun z ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) z (Q z)) m :=
    jetLift_contMDiffAt p F hm hF.contDiffAt
  have hQconstraints := jet_native_constraints g p Q hx (by rwa [hcoordval])
  have hc := jetChart_smooth p e he hes
  have hct : c.target = e.target := jetChart_target p e hsource
  have hyc : y ∈ c.target := by rwa [hct]
  have hσc : ContDiffOn ℝ ∞ σ c.target := by rwa [hct]
  have hgc : ∀ z ∈ c.target, ∀ v w : ℂ,
      g.inner (c.symm z)
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm v))
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm w)) =
          Real.exp (2 * σ z) * inner ℝ v w := by
    intro z hz v w
    have hze : z ∈ e.target := by rwa [← hct]
    rw [jetChart_backward p e hsource hes hze, jetChart_backward p e hsource hes hze]
    exact hg z hze v w
  have hIso := endomorphismDivergence_isothermal_pullback g c σ hc.1 hc.2 hσc hgc Q hyc
    hQ hQconstraints.1 hQconstraints.2
  have hcanon := endomorphismDivergence_coordinate_formula g p Q hx
    (hQ.mdifferentiableAt (by simp))
  rw [hcoordval, hcoordder, hbalance] at hcanon
  have hK : K =ᶠ[𝓝 y] (fun z ↦ (fderiv ℝ e (e.symm z)).comp
      ((C + H (e.symm z - x)).comp (fderiv ℝ e.symm z))) := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    dsimp only [K, c]
    rw [jet_coordinate p e hsource he hes Q hz]
    dsimp only [Q]
    rw [jetLift_coordinate p F (hsource (e.map_target hz))]
  have hKval : K y = P := by
    rw [hK.eq_of_nhds]
    simp only [x, sub_self, map_zero, add_zero]
    rfl
  have hKder (q : ℂ) : fderiv ℝ K y q =
      (fderiv ℝ (fderiv ℝ e) x (B q)).comp (C.comp B) +
      A.comp ((H (B q)).comp B) +
      A.comp (C.comp (fderiv ℝ (fderiv ℝ e.symm) y q)) := by
    rw [hK.fderiv_eq]
    exact jet_conjugate_derivative e he hes hy C H q
  have hIso' : endomorphismDivergence Q m =
      τ.symmL ℝ m (B (Real.exp (-2 * σ y) •
        (complexEndomorphismDivergence K y + ((2 : ℝ) • P - ContinuousLinearMap.id ℝ ℂ) S))) := by
    change endomorphismDivergence Q m = _ at hIso
    rw [jetChart_backward p e hsource hes hy] at hIso
    change endomorphismDivergence Q m = τ.symmL ℝ m (B (Real.exp (-2 * σ y) •
      (complexEndomorphismDivergence K y + ((2 : ℝ) • K y - ContinuousLinearMap.id ℝ ℂ) S))) at hIso
    rwa [hKval] at hIso
  have hdiv := congrArg (fun v ↦ A (τ.continuousLinearMapAt ℝ m v)) hIso'
  rw [hcanon, τ.continuousLinearMapAt_symmL hmτ, hAB, map_neg, halign] at hdiv
  have hexp : ρ * Real.exp (-2 * σ y) = 1 := by
    dsimp only [ρ]
    rw [← Real.exp_add, show 2 * σ y + -2 * σ y = 0 by ring, Real.exp_zero]
  have hsum : complexEndomorphismDivergence K y +
      ((2 : ℝ) • P - ContinuousLinearMap.id ℝ ℂ) S = -Z := by
    have h := congrArg (fun v : ℂ ↦ ρ • v) hdiv
    rw [smul_neg, hgrad, smul_smul, hexp, one_smul] at h
    exact h.symm
  have hdivfinal : complexEndomorphismDivergence K y =
      -(((2 : ℝ) • P - ContinuousLinearMap.id ℝ ℂ) (Z + S)) := by
    rw [map_add]
    have hZ : ((2 : ℝ) • P - ContinuousLinearMap.id ℝ ℂ) Z = Z := by
      simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, hPZ]
      module
    rw [hZ]
    exact eq_neg_of_add_eq_zero_left (by linear_combination hsum)
  change (∑ k : Fin 2, (∑ i : Fin 2, inner ℝ (Complex.orthonormalBasisOneI i)
    (((fderiv ℝ (fderiv ℝ e) x (B (Complex.orthonormalBasisOneI i))).comp (C.comp B) +
      A.comp ((H (B (Complex.orthonormalBasisOneI i))).comp B) +
      A.comp (C.comp (fderiv ℝ (fderiv ℝ e.symm) y (Complex.orthonormalBasisOneI i))))
        (Complex.orthonormalBasisOneI k))) • Complex.orthonormalBasisOneI k) = _
  simpa only [complexEndomorphismDivergence, hKder] using hdivfinal

end CriticalPoint
