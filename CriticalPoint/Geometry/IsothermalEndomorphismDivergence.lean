module

public import CriticalPoint.Geometry.IsothermalLaplacian
public import CriticalPoint.Geometry.EndomorphismDivergence
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Native endomorphism divergence in an actual isothermal chart

For an actual smooth chart of the original surface whose inverse pulls the
original metric back to `exp(2σ)` times the Euclidean metric, the native
Levi-Civita divergence of a smooth, metric-self-adjoint, trace-one tangent
endomorphism is the inverse-chart derivative applied to
`exp(-2σ) • (div₀ C + (2 C - I) grad₀ σ)`. Here `C` is the literal conjugate
by the actual chart derivatives. The manifold, tangent bundle, smooth metric
and connection are unchanged. The chart and conformal-factor hypotheses are
exactly those provided by `exists_isothermal_coordinates`; no canonical chart
is presumed isothermal.

`complexEndomorphismDivergence` contracts the derivative direction with the
output: its kth component is `∑ i, ∂ᵢ Cᵢₖ`. This is the convention of
`endomorphismDivergence`; for locally symmetric fields it also equals the row
divergence used for the projection in the source. The pointwise formula only
needs native Hom-bundle smoothness, self-adjointness and trace one at the
point where it is evaluated, so it applies in particular to every locally
smooth self-adjoint trace-one field on the chart.

Differentiate the two genuine partial inverse identities to obtain the tangent
basis transported from `1, I`. Express the coordinate coefficients through the
actual metric pairings to establish their differentiability. Native metric
compatibility and `endomorphismDerivative_apply`, together with
`covariantDerivative_isothermal_coordinateField`, compute their first jets.
The conformal-basis trace formula then computes the native derivative/output
contraction. Self-adjointness and trace one reduce the connection correction
to `(2 C - I) grad₀ σ`. Cancelling the positive conformal factor and testing
against the transported basis proves the tangent-vector equality.

Source: Gu–Yau, `critical-points.pdf`, Proposition 5.1, p. 16. This module proves
the smooth geometric formula needed for the subsequent weak-coordinate
transfer; it makes no weak-regularity or limit-passage assertion.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Bundle Set Filter Manifold VectorField Module
open scoped Manifold ContDiff Topology BigOperators

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
local notation "ℂm" => 𝓘(ℝ, ℂ)
local notation "ℝm" => 𝓘(ℝ, ℝ)

omit [IsManifold model ∞ M] in
private theorem tensor_chart_left_derivative
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) {x : M} (hx : x ∈ c.source) :
    (mfderiv ℂm model c.symm (c x)).comp (mfderiv model ℂm c x) =
      ContinuousLinearMap.id ℝ (TangentSpace model x) := by
  have hcx := c.map_source hx
  have hdf := ((hc x hx).contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdi := ((hci (c x) hcx).contMDiffAt (c.open_target.mem_nhds hcx)).mdifferentiableAt (by simp)
  have he : (c.symm ∘ c : M → M) =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact c.left_inv hy
  rw [← mfderiv_comp x hdi hdf, he.mfderiv_eq, mfderiv_id]
  ext v
  rfl

omit [IsManifold model ∞ M] in
private theorem tensor_chart_right_derivative
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) {z : ℂ} (hz : z ∈ c.target) :
    (mfderiv model ℂm c (c.symm z)).comp (mfderiv ℂm model c.symm z) =
      ContinuousLinearMap.id ℝ (TangentSpace ℂm z) := by
  have hcz := c.map_target hz
  have hdf := ((hc (c.symm z) hcz).contMDiffAt (c.open_source.mem_nhds hcz)).mdifferentiableAt (by simp)
  have hdi := ((hci z hz).contMDiffAt (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have he : (c ∘ c.symm : ℂ → ℂ) =ᶠ[𝓝 z] id := by
    filter_upwards [c.open_target.mem_nhds hz] with y hy
    exact c.right_inv hy
  rw [← mfderiv_comp z hdf hdi, he.mfderiv_eq, mfderiv_id]
  ext v
  rfl

private def tensor_chartDerivativeEquiv
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) {x : M} (hx : x ∈ c.source) :
    TangentSpace model x ≃L[ℝ] TangentSpace ℂm (c x) :=
  ContinuousLinearEquiv.equivOfInverse' (mfderiv model ℂm c x)
    (mfderiv ℂm model c.symm (c x))
    (by
      have h := tensor_chart_right_derivative c hc hci (c.map_source hx)
      rw [c.left_inv hx] at h
      exact h)
    (tensor_chart_left_derivative c hc hci hx)

private def tensor_isoConstant (v : ℂ) (z : ℂ) : TangentSpace ℂm z :=
  (NormedSpace.fromTangentSpace z).symm v

private def tensor_isoField (c : OpenPartialHomeomorph M ℂ) (v : ℂ) (x : M) : TangentSpace model x :=
  mpullback model ℂm c (tensor_isoConstant v) x

omit [IsManifold model ∞ M] in
private theorem tensor_isoField_eq_inverse_derivative
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) (v : ℂ) {x : M} (hx : x ∈ c.source) :
    tensor_isoField c v x = mfderiv ℂm model c.symm (c x) (tensor_isoConstant v (c x)) := by
  let e := tensor_chartDerivativeEquiv c hc hci hx
  have he : (e : TangentSpace model x →L[ℝ] TangentSpace ℂm (c x)) = mfderiv model ℂm c x := rfl
  rw [tensor_isoField, mpullback_apply, ← he, ContinuousLinearMap.inverse_equiv]
  rfl

private theorem tensor_isoConstant_smooth (v : ℂ) (z : ℂ) :
    ContMDiffAt ℂm (ℂm).tangent ∞ (fun y ↦ (tensor_isoConstant v y : TangentBundle ℂm ℂ)) z := by
  apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
  change ContDiffAt ℝ ∞ (fun _ : ℂ ↦ v) z
  exact contDiffAt_const

private theorem tensor_isoField_smooth
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) (v : ℂ) {x : M} (hx : x ∈ c.source) :
    ContMDiffAt model model.tangent ∞ (fun y ↦ (tensor_isoField c v y : TangentBundle model M)) x := by
  have hdf := (hc x hx).contMDiffAt (c.open_source.mem_nhds hx)
  have hinv : (mfderiv model ℂm c x).IsInvertible := ⟨tensor_chartDerivativeEquiv c hc hci hx, rfl⟩
  exact (tensor_isoConstant_smooth v (c x)).mpullback_vectorField_preimage hdf hinv (by simp)

private def chartForward (c : OpenPartialHomeomorph M ℂ) (x : M) :
    TangentSpace model x →L[ℝ] ℂ :=
  (NormedSpace.fromTangentSpace (c x)).toContinuousLinearMap.comp (mfderiv model ℂm c x)

private def chartBackward (c : OpenPartialHomeomorph M ℂ) (z : ℂ) :
    ℂ →L[ℝ] TangentSpace model (c.symm z) :=
  (mfderiv ℂm model c.symm z).comp (NormedSpace.fromTangentSpace z).symm.toContinuousLinearMap

/-- Literal conjugation by the derivatives of an actual complex chart and its inverse. -/
def isothermalEndomorphismCoordinate (c : OpenPartialHomeomorph M ℂ)
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ((NormedSpace.fromTangentSpace (c (c.symm z))).toContinuousLinearMap.comp
    (mfderiv model ℂm c (c.symm z))).comp
      ((Q (c.symm z)).comp ((mfderiv ℂm model c.symm z).comp
        (NormedSpace.fromTangentSpace z).symm.toContinuousLinearMap))

/-- Euclidean derivative/output contraction, with precisely the native divergence convention. -/
def complexEndomorphismDivergence (C : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) : ℂ :=
  ∑ k : Fin 2, (∑ i : Fin 2,
    inner ℝ (Complex.orthonormalBasisOneI i)
      (fderiv ℝ C z (Complex.orthonormalBasisOneI i) (Complex.orthonormalBasisOneI k))) •
        Complex.orthonormalBasisOneI k

omit [IsManifold model ∞ M] in
private theorem chartBackward_forward
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) {z : ℂ} (hz : z ∈ c.target)
    (v : TangentSpace model (c.symm z)) :
    chartBackward c z (chartForward c (c.symm z) v) = v := by
  have h := tensor_chart_left_derivative c hc hci (c.map_target hz)
  rw [c.right_inv hz] at h
  change mfderiv ℂm model c.symm z (mfderiv model ℂm c (c.symm z) v) = v
  exact congrArg (fun L => L v) h

omit [IsManifold model ∞ M] in
private theorem tensor_isoField_at_inverse
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) (v : ℂ) {z : ℂ} (hz : z ∈ c.target) :
    tensor_isoField c v (c.symm z) = chartBackward c z v := by
  rw [tensor_isoField_eq_inverse_derivative c hc hci v (c.map_target hz), c.right_inv hz]
  rfl

private theorem coordinate_pairing
    (g : SmoothMetric M) (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    (hg : ∀ z ∈ c.target, ∀ v w : ℂ,
      g.inner (c.symm z) (chartBackward c z v) (chartBackward c z w) =
        Real.exp (2 * σ z) * inner ℝ v w)
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    {z : ℂ} (hz : z ∈ c.target) (v w : ℂ) :
    g.inner (c.symm z) (Q (c.symm z) (tensor_isoField c v (c.symm z)))
      (tensor_isoField c w (c.symm z)) =
        Real.exp (2 * σ z) * inner ℝ (isothermalEndomorphismCoordinate c Q z v) w := by
  rw [tensor_isoField_at_inverse c hc hci v hz, tensor_isoField_at_inverse c hc hci w hz]
  have h := hg z hz (isothermalEndomorphismCoordinate c Q z v) w
  change g.inner (c.symm z)
    (chartBackward c z (chartForward c (c.symm z) (Q (c.symm z) (chartBackward c z v))))
      (chartBackward c z w) = _ at h
  rwa [chartBackward_forward c hc hci hz] at h

attribute [local instance] connectionCoordinatesMetricC1

private theorem endomorphism_basis_expansion (A : ℂ →L[ℝ] ℂ) :
    A = ∑ j : Fin 2, ∑ i : Fin 2,
      inner ℝ (Complex.orthonormalBasisOneI i) (A (Complex.orthonormalBasisOneI j)) •
        (innerSL ℝ (Complex.orthonormalBasisOneI j)).smulRight
          (Complex.orthonormalBasisOneI i) := by
  let b := Complex.orthonormalBasisOneI
  ext v
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_smul]
  change A v = ∑ j : Fin 2, ∑ i : Fin 2, (inner ℝ (b i) (A (b j)) * inner ℝ (b j) v) • b i
  simp_rw [mul_comm (inner ℝ _ (A _)), ← smul_smul, ← Finset.smul_sum, b.sum_repr']
  simp_rw [← map_smul]
  rw [← map_sum, b.sum_repr']

private theorem coordinate_differentiableAt
    (g : SmoothMetric M) (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    (hσ : ContDiffOn ℝ ∞ σ c.target)
    (hg : ∀ z ∈ c.target, ∀ v w : ℂ,
      g.inner (c.symm z) (chartBackward c z v) (chartBackward c z w) =
        Real.exp (2 * σ z) * inner ℝ v w)
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    {z : ℂ} (hz : z ∈ c.target)
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) y (Q y))
      (c.symm z)) :
    DifferentiableAt ℝ (isothermalEndomorphismCoordinate c Q) z := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hd (v : ℂ) := (tensor_isoField_smooth c hc hci v (c.map_target hz)).mdifferentiableAt
    (by simp)
  have hi := ((hci z hz).contMDiffAt (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hs := ((hσ z hz).contDiffAt (c.open_target.mem_nhds hz)).differentiableAt (by simp)
  have ha (v w : ℂ) : DifferentiableAt ℝ
      (fun t ↦ inner ℝ w (isothermalEndomorphismCoordinate c Q t v)) z := by
    have hpair := (hQ.clm_bundle_apply (hd v)).inner_bundle (hd w)
    have hnum := (hpair.comp z hi).differentiableAt
    have hdiv := hnum.mul ((hs.const_mul (-2)).exp)
    apply hdiv.congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds hz] with t ht
    change inner ℝ w (isothermalEndomorphismCoordinate c Q t v) =
      g.inner (c.symm t) (Q (c.symm t) (tensor_isoField c v (c.symm t)))
        (tensor_isoField c w (c.symm t)) * Real.exp (-2 * σ t)
    rw [coordinate_pairing g c σ hc hci hg Q ht v w]
    have he : Real.exp (2 * σ t) * Real.exp (-2 * σ t) = 1 := by
      rw [← Real.exp_add, show 2 * σ t + -2 * σ t = 0 by ring, Real.exp_zero]
    rw [mul_comm (Real.exp (2 * σ t)), mul_assoc, he, mul_one, real_inner_comm]
  have he : isothermalEndomorphismCoordinate c Q = fun t ↦
      ∑ j : Fin 2, ∑ i : Fin 2,
        inner ℝ (Complex.orthonormalBasisOneI i)
          (isothermalEndomorphismCoordinate c Q t (Complex.orthonormalBasisOneI j)) •
            (innerSL ℝ (Complex.orthonormalBasisOneI j)).smulRight
              (Complex.orthonormalBasisOneI i) :=
    funext fun t ↦ endomorphism_basis_expansion _
  rw [he]
  exact DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun i _ ↦
    (ha _ _).smul_const _

omit [IsManifold model ∞ M] in
private theorem tensor_inverse_scalar_first
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    {φ : M → ℝ} {z : ℂ} (hz : z ∈ c.target)
    (hφ : MDifferentiableAt model ℝm φ (c.symm z)) (v : ℂ) :
    fderiv ℝ (φ ∘ c.symm) z v = mvfderiv model φ (c.symm z) (tensor_isoField c v (c.symm z)) := by
  rw [tensor_isoField_at_inverse c hc hci v hz]
  have hdi := ((hci z hz).contMDiffAt (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have h := congrArg (fun L : TangentSpace ℂm z →L[ℝ] ℝ ↦ L (tensor_isoConstant v z))
    (mvfderiv_comp z hφ hdi)
  simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, tensor_isoConstant, chartBackward,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using h

private def conformalConnection (σ : ℂ → ℝ) (z a v : ℂ) : ℂ :=
  (fderiv ℝ σ z a) • v + (fderiv ℝ σ z v) • a -
    (inner ℝ a v) • (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ z)

private theorem derivative_pairing
    (g : SmoothMetric M) (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    (hσ : ContDiffOn ℝ ∞ σ c.target)
    (hg : ∀ z ∈ c.target, ∀ v w : ℂ,
      g.inner (c.symm z) (chartBackward c z v) (chartBackward c z w) =
        Real.exp (2 * σ z) * inner ℝ v w)
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    {z : ℂ} (hz : z ∈ c.target)
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) y (Q y))
      (c.symm z)) (a v w : ℂ) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let C := isothermalEndomorphismCoordinate c Q
    inner ℝ (endomorphismDerivative Q (c.symm z) (tensor_isoField c a (c.symm z))
      (tensor_isoField c v (c.symm z))) (tensor_isoField c w (c.symm z)) =
        Real.exp (2 * σ z) *
          (2 * fderiv ℝ σ z a * inner ℝ (C z v) w +
            inner ℝ (fderiv ℝ C z a v) w -
            inner ℝ (C z v) (conformalConnection σ z a w) -
            inner ℝ (C z (conformalConnection σ z a v)) w) := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let C := isothermalEndomorphismCoordinate c Q
  let Y := tensor_isoField c
  let φ : M → ℝ := fun y ↦ inner ℝ (Q y (Y v y)) (Y w y)
  have hd (b : ℂ) := (tensor_isoField_smooth c hc hci b (c.map_target hz)).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt model ℝm φ (c.symm z) :=
    (hQ.clm_bundle_apply (hd v)).inner_bundle (hd w)
  have hC := coordinate_differentiableAt g c σ hc hci hσ hg Q hz hQ
  have hs := ((hσ z hz).contDiffAt (c.open_target.mem_nhds hz)).differentiableAt (by simp)
  have he : φ ∘ c.symm =ᶠ[𝓝 z]
      (fun t ↦ Real.exp (2 * σ t) * inner ℝ (C t v) w) := by
    filter_upwards [c.open_target.mem_nhds hz] with t ht
    exact coordinate_pairing g c σ hc hci hg Q ht v w
  have hp : mvfderiv model φ (c.symm z) (Y a (c.symm z)) =
      Real.exp (2 * σ z) * (2 * fderiv ℝ σ z a * inner ℝ (C z v) w +
        inner ℝ (fderiv ℝ C z a v) w) := by
    rw [← tensor_inverse_scalar_first c hc hci hz hφ a, he.fderiv_eq,
      fderiv_fun_mul ((hs.const_mul 2).exp)
        ((hC.clm_apply (differentiableAt_const v)).inner ℝ (differentiableAt_const w))]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_inner_apply ℝ (hC.clm_apply (differentiableAt_const v))
      (differentiableAt_const w) a,
      fderiv_clm_apply hC (differentiableAt_const v), (hs.hasFDerivAt.const_mul 2).exp.fderiv]
    simp only [fderiv_const_apply, zero_apply, inner_zero_right, zero_add,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul]
    ring
  have hconn (b : ℂ) : CovariantDerivative.leviCivitaConnection model M (Y b)
      (c.symm z) (Y a (c.symm z)) = Y (conformalConnection σ z a b) (c.symm z) := by
    have h := covariantDerivative_isothermal_coordinateField g c σ hc hci hσ hg
      (c.map_target hz) a b
    change CovariantDerivative.leviCivitaConnection model M (Y b)
      (c.symm z) (Y a (c.symm z)) =
        Y (conformalConnection σ (c (c.symm z)) a b) (c.symm z) at h
    rwa [c.right_inv hz] at h
  have hm := (CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)).mvfderiv_inner_eq
    (Y a) (hQ.clm_bundle_apply (hd v)) (hd w)
  change mvfderiv model φ (c.symm z) (Y a (c.symm z)) =
    inner ℝ (CovariantDerivative.leviCivitaConnection model M (fun y ↦ Q y (Y v y))
      (c.symm z) (Y a (c.symm z))) (Y w (c.symm z)) +
    inner ℝ (Q (c.symm z) (Y v (c.symm z)))
      (CovariantDerivative.leviCivitaConnection model M (Y w) (c.symm z)
        (Y a (c.symm z))) at hm
  rw [hconn w] at hm
  have hpair1 := coordinate_pairing g c σ hc hci hg Q hz v (conformalConnection σ z a w)
  change inner ℝ (Q (c.symm z) (Y v (c.symm z)))
    (Y (conformalConnection σ z a w) (c.symm z)) = _ at hpair1
  rw [hpair1] at hm
  have hpair2 := coordinate_pairing g c σ hc hci hg Q hz (conformalConnection σ z a v) w
  change inner ℝ (Q (c.symm z) (Y (conformalConnection σ z a v) (c.symm z)))
    (Y w (c.symm z)) = _ at hpair2
  dsimp only
  rw [endomorphismDerivative_apply Q hQ (Y v) (hd v), hconn v, inner_sub_left, hpair2]
  change mvfderiv model φ (c.symm z) (Y a (c.symm z)) = _ at hm
  rw [hp] at hm
  dsimp only [C] at hm ⊢
  linarith

private theorem conformal_contraction
    (C : ℂ →L[ℝ] ℂ) (σ : ℂ → ℝ) (z v : ℂ)
    (hsym : ∀ a b : ℂ, inner ℝ (C a) b = inner ℝ a (C b))
    (htrace : (∑ i : Fin 2, inner ℝ (C (Complex.orthonormalBasisOneI i))
      (Complex.orthonormalBasisOneI i)) = 1) :
    (∑ i : Fin 2,
      (2 * fderiv ℝ σ z (Complex.orthonormalBasisOneI i) *
          inner ℝ (C v) (Complex.orthonormalBasisOneI i) -
        inner ℝ (C v) (conformalConnection σ z (Complex.orthonormalBasisOneI i)
          (Complex.orthonormalBasisOneI i)) -
        inner ℝ (C (conformalConnection σ z (Complex.orthonormalBasisOneI i) v))
          (Complex.orthonormalBasisOneI i))) =
      inner ℝ ((2 : ℝ) • C ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ z)) -
        (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ z)) v := by
  let b := Complex.orthonormalBasisOneI
  let S := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ z)
  have hs (a : ℂ) : fderiv ℝ σ z a = inner ℝ S a :=
    InnerProductSpace.toDual_symm_apply.symm
  have hsum (a d : ℂ) : (∑ i : Fin 2, inner ℝ a (b i) * inner ℝ d (b i)) = inner ℝ a d := by
    simpa only [real_inner_comm d] using b.sum_inner_mul_inner a d
  have hdiag (i : Fin 2) : inner ℝ (b i) (b i) = 1 := b.inner_eq_one i
  have hsym' (a d : ℂ) : inner ℝ (C a) d = inner ℝ (C d) a :=
    (hsym a d).trans (real_inner_comm _ _)
  simp only [conformalConnection, hs, inner_sub_right, inner_add_right, real_inner_smul_right,
    map_sub, map_add, map_smul, inner_sub_left, inner_add_left, real_inner_smul_left]
  change (∑ i : Fin 2, (2 * inner ℝ S (b i) * inner ℝ (C v) (b i) -
    (inner ℝ S (b i) * inner ℝ (C v) (b i) +
      inner ℝ S (b i) * inner ℝ (C v) (b i) - inner ℝ (b i) (b i) * inner ℝ (C v) S) -
    (inner ℝ S (b i) * inner ℝ (C v) (b i) +
      inner ℝ S v * inner ℝ (C (b i)) (b i) -
      inner ℝ (b i) v * inner ℝ (C S) (b i)))) =
      2 * inner ℝ (C S) v - inner ℝ S v
  have hlast : (∑ i : Fin 2, inner ℝ (b i) v * inner ℝ (C S) (b i)) = inner ℝ v (C S) := by
    calc
      _ = ∑ i : Fin 2, inner ℝ v (b i) * inner ℝ (C S) (b i) := by
        congr 1
        ext i
        rw [real_inner_comm (b i) v]
      _ = _ := hsum _ _
  simp only [hdiag, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_assoc (2 : ℝ), ← Finset.mul_sum, hsum, hlast]
  rw [htrace]
  simp only [Fin.sum_univ_two, mul_one]
  rw [real_inner_comm (C v) S, hsym' v S, real_inner_comm (C S) v]
  ring

private def tensor_isoFrame (c : OpenPartialHomeomorph M ℂ) (i : Fin 2) : ∀ x : M, TangentSpace model x :=
  tensor_isoField c (Complex.orthonormalBasisOneI i)

private def tensor_isoBasis (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) {x : M} (hx : x ∈ c.source) :
    Basis (Fin 2) ℝ (TangentSpace model x) :=
  Complex.orthonormalBasisOneI.toBasis.map
    (((NormedSpace.fromTangentSpace (c x)).symm.trans
      (tensor_chartDerivativeEquiv c hc hci hx).symm).toLinearEquiv)

omit [IsManifold model ∞ M] in
private theorem tensor_isoBasis_apply (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) {x : M} (hx : x ∈ c.source) (i : Fin 2) :
    tensor_isoBasis c hc hci hx i = tensor_isoFrame c i x := by
  rw [tensor_isoFrame, tensor_isoField_eq_inverse_derivative c hc hci _ hx]
  simp only [tensor_isoBasis, Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.trans_apply, OrthonormalBasis.coe_toBasis]
  rfl

private theorem tensor_conformal_basis_trace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (b : Basis (Fin 2) ℝ V) (L : V →ₗ[ℝ] V) (ρ : ℝ)
    (hb : ∀ i j : Fin 2, inner ℝ (b i) (b j) = if i = j then ρ else 0) :
    ρ * LinearMap.trace ℝ V L = ∑ i : Fin 2, inner ℝ (L (b i)) (b i) := by
  classical
  have hi (i : Fin 2) : inner ℝ (L (b i)) (b i) = ρ * b.repr (L (b i)) i := by
    conv_lhs => rw [← b.sum_repr (L (b i))]
    rw [sum_inner]
    simp_rw [real_inner_smul_left, hb]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
      ring
    · intro j _ hji
      rw [ite_eq_right hji, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Finset.mul_sum, hi]

/-- The actual tangent endomorphism divergence, pulled back from an isothermal
chart. The field is smooth at the point, self-adjoint for the original metric,
and has native trace one. -/
theorem endomorphismDivergence_isothermal_pullback
    (g : SmoothMetric M) (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    (hσ : ContDiffOn ℝ ∞ σ c.target)
    (hg : ∀ z ∈ c.target, ∀ v w : ℂ,
      g.inner (c.symm z)
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm v))
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm w)) =
          Real.exp (2 * σ z) * inner ℝ v w)
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    {z : ℂ} (hz : z ∈ c.target)
    (hQ : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) y (Q y))
      (c.symm z))
    (hQsym : ∀ v w : TangentSpace model (c.symm z),
      g.inner (c.symm z) (Q (c.symm z) v) w = g.inner (c.symm z) v (Q (c.symm z) w))
    (hQtrace : LinearMap.trace ℝ (TangentSpace model (c.symm z)) (Q (c.symm z)).toLinearMap = 1) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let C := isothermalEndomorphismCoordinate c Q
    endomorphismDivergence Q (c.symm z) =
      mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm
        (Real.exp (-2 * σ z) • (complexEndomorphismDivergence C z +
          ((2 : ℝ) • C z - ContinuousLinearMap.id ℝ ℂ)
            ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ z))))) := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let C := isothermalEndomorphismCoordinate c Q
  let Y := tensor_isoField c
  let b := Complex.orthonormalBasisOneI
  let ρ := Real.exp (2 * σ z)
  let S := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ z)
  have hρ : ρ ≠ 0 := Real.exp_ne_zero _
  have hY (v : ℂ) := tensor_isoField_at_inverse c hc hci v hz
  have hGram (v w : ℂ) : inner ℝ (Y v (c.symm z)) (Y w (c.symm z)) = ρ * inner ℝ v w := by
    rw [show Y v (c.symm z) = chartBackward c z v from hY v,
      show Y w (c.symm z) = chartBackward c z w from hY w]
    exact hg z hz v w
  let B := tensor_isoBasis c hc hci (c.map_target hz)
  have hB (i : Fin 2) : B i = Y (b i) (c.symm z) := tensor_isoBasis_apply c hc hci (c.map_target hz) i
  have hBGram (i j : Fin 2) : inner ℝ (B i) (B j) = if i = j then ρ else 0 := by
    rw [hB, hB, hGram, b.inner_eq_ite]
    split_ifs <;> simp
  have htrace (L : TangentSpace model (c.symm z) →ₗ[ℝ] TangentSpace model (c.symm z)) :
      ρ * LinearMap.trace ℝ (TangentSpace model (c.symm z)) L =
        ∑ i : Fin 2, inner ℝ (L (Y (b i) (c.symm z))) (Y (b i) (c.symm z)) := by
    simpa only [hB] using tensor_conformal_basis_trace B L ρ hBGram
  have hpair (v w : ℂ) : inner ℝ (Q (c.symm z) (Y v (c.symm z))) (Y w (c.symm z)) =
      ρ * inner ℝ (C z v) w := coordinate_pairing g c σ hc hci hg Q hz v w
  have hsym : ∀ v w : ℂ, inner ℝ (C z v) w = inner ℝ v (C z w) := by
    intro v w
    apply mul_left_cancel₀ hρ
    rw [← hpair v w, real_inner_comm (C z w) v, ← hpair w v]
    have h := hQsym (Y v (c.symm z)) (Y w (c.symm z))
    change inner ℝ (Q (c.symm z) (Y v (c.symm z))) (Y w (c.symm z)) =
      inner ℝ (Y v (c.symm z)) (Q (c.symm z) (Y w (c.symm z))) at h
    exact h.trans (real_inner_comm _ _)
  have htr : (∑ i : Fin 2, inner ℝ (C z (b i)) (b i)) = 1 := by
    have ht := htrace (Q (c.symm z)).toLinearMap
    simp only [ContinuousLinearMap.coe_coe, hpair, ← Finset.mul_sum, hQtrace] at ht
    exact mul_left_cancel₀ hρ ht.symm
  have hdiv (v : ℂ) : inner ℝ (endomorphismDivergence Q (c.symm z)) (Y v (c.symm z)) =
      (∑ i : Fin 2, inner ℝ (fderiv ℝ C z (b i) v) (b i)) +
        inner ℝ ((2 : ℝ) • C z S - S) v := by
    apply mul_left_cancel₀ hρ
    rw [inner_endomorphismDivergence, htrace]
    change (∑ i : Fin 2, inner ℝ (endomorphismDerivative Q (c.symm z)
      (Y (b i) (c.symm z)) (Y v (c.symm z))) (Y (b i) (c.symm z))) = _
    have hder (i : Fin 2) := derivative_pairing g c σ hc hci hσ hg Q hz
      (hQ.mdifferentiableAt (by simp)) (b i) v (b i)
    change ∀ i : Fin 2, inner ℝ (endomorphismDerivative Q (c.symm z)
      (Y (b i) (c.symm z)) (Y v (c.symm z))) (Y (b i) (c.symm z)) =
      ρ * (2 * fderiv ℝ σ z (b i) * inner ℝ (C z v) (b i) +
        inner ℝ (fderiv ℝ C z (b i) v) (b i) -
        inner ℝ (C z v) (conformalConnection σ z (b i) (b i)) -
        inner ℝ (C z (conformalConnection σ z (b i) v)) (b i)) at hder
    simp_rw [hder]
    change (∑ i : Fin 2, ρ * (2 * fderiv ℝ σ z (b i) * inner ℝ (C z v) (b i) +
      inner ℝ (fderiv ℝ C z (b i) v) (b i) -
      inner ℝ (C z v) (conformalConnection σ z (b i) (b i)) -
      inner ℝ (C z (conformalConnection σ z (b i) v)) (b i))) = _
    rw [← Finset.mul_sum]
    congr 1
    have he (i : Fin 2) :
        2 * fderiv ℝ σ z (b i) * inner ℝ (C z v) (b i) +
          inner ℝ (fderiv ℝ C z (b i) v) (b i) -
          inner ℝ (C z v) (conformalConnection σ z (b i) (b i)) -
          inner ℝ (C z (conformalConnection σ z (b i) v)) (b i) =
        inner ℝ (fderiv ℝ C z (b i) v) (b i) +
          (2 * fderiv ℝ σ z (b i) * inner ℝ (C z v) (b i) -
          inner ℝ (C z v) (conformalConnection σ z (b i) (b i)) -
          inner ℝ (C z (conformalConnection σ z (b i) v)) (b i)) := by ring
    simp_rw [he, Finset.sum_add_distrib]
    rw [conformal_contraction (C z) σ z v hsym htr]
  apply InnerProductSpace.ext_inner_right_basis B
  intro k
  rw [hB]
  change inner ℝ (endomorphismDivergence Q (c.symm z)) (Y (b k) (c.symm z)) =
    inner ℝ (chartBackward c z (Real.exp (-2 * σ z) •
      (complexEndomorphismDivergence C z + ((2 : ℝ) • C z - ContinuousLinearMap.id ℝ ℂ) S)))
        (Y (b k) (c.symm z))
  rw [← hY, hGram, hdiv]
  have he : ρ * Real.exp (-2 * σ z) = 1 := by
    dsimp only [ρ]
    rw [← Real.exp_add, show 2 * σ z + -2 * σ z = 0 by ring, Real.exp_zero]
  rw [real_inner_smul_left, ← mul_assoc, he, one_mul]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left]
  congr 1
  rw [complexEndomorphismDivergence, sum_inner]
  simp only [real_inner_smul_left]
  change (∑ i : Fin 2, inner ℝ (fderiv ℝ C z (b i) (b k)) (b i)) =
    ∑ j : Fin 2, (∑ i : Fin 2, inner ℝ (b i) (fderiv ℝ C z (b i) (b j))) * inner ℝ (b j) (b k)
  simp only [b.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _

end CriticalPoint
