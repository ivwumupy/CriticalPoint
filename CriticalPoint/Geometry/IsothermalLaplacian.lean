module

public import CriticalPoint.Geometry.LaplacianCoordinates
public import CriticalPoint.Geometry.Gradient
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The original metric Laplacian in actual isothermal coordinates

For an actual smooth local chart c from the original surface to the complex
plane, with a smooth inverse and the genuine full bilinear pullback metric
exp(2σ) times the Euclidean inner product, the native complex Laplacian of
u∘c.symm equals exp(2σ) times the original metric trace Laplacian of u at c.symm.
The original surface metric and manifold structure are unchanged. No canonical
chart is assumed isothermal and no transformation formula or PDE is supplied
as an assumption. The hypotheses are exactly the actual chart output used in
`Geometry.IsothermalCoordinates`.

This is the two-dimensional conformal Laplacian identity used for the scalar
unique-continuation argument underlying Gu–Yau, `critical-points.pdf`, Theorem
1.2, and for the local isothermal calculations in Section 5. It is proved from
the existing native Levi-Civita connection and trace definition of the original
surface Laplacian, not from a replacement coordinate operator.

Differentiate both actual partial inverse identities on their open germs.
Their true derivative equivalence pulls the constant complex orthonormal basis
back to a smooth commuting surface frame. The actual metric identity gives its
Gram matrix ρ times the identity. The native Koszul formula then shows the sum
of the two diagonal frame connection derivatives is zero: in dimension two the
conformal first-derivative terms cancel. The native Hessian directional-pairing
formula and an elementary conformal-basis trace identity express ρ times the
original trace Laplacian as the sum of the two second scalar frame derivatives.
Finally, actual first and second inverse-chart chain rules identify that sum
with the native complex Euclidean Laplacian. The cohesive full-connection
consequence uses the same actual frame and Koszul formula: differentiating
ρ along a constant-coordinate field gives 2ρ times the corresponding derivative
of σ. Pairing with the actual basis then yields the complete conformal connection
formula. Its statement uses literal native vector-field pullbacks, not an
inaccessible chosen frame. This supplies the connection terms needed when
transporting the original weak projection equation into the same coordinates.
No general metric naturality or atlas replacement is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Bundle Set Filter Manifold VectorField Module
open scoped Manifold ContDiff Topology BigOperators Laplacian

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

local notation "ℂm" => 𝓘(ℝ, ℂ)
local notation "ℝm" => 𝓘(ℝ, ℝ)

omit [IsManifold model ∞ M] in
theorem chart_left_derivative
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
private theorem chart_right_derivative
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

def chartDerivativeEquiv
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) {x : M} (hx : x ∈ c.source) :
    TangentSpace model x ≃L[ℝ] TangentSpace ℂm (c x) :=
  ContinuousLinearEquiv.equivOfInverse' (mfderiv model ℂm c x)
    (mfderiv ℂm model c.symm (c x))
    (by
      have h := chart_right_derivative c hc hci (c.map_source hx)
      rw [c.left_inv hx] at h
      exact h)
    (chart_left_derivative c hc hci hx)

private def isoConstant (v : ℂ) (z : ℂ) : TangentSpace ℂm z :=
  (NormedSpace.fromTangentSpace z).symm v

private def isoField (c : OpenPartialHomeomorph M ℂ) (v : ℂ) (x : M) : TangentSpace model x :=
  mpullback model ℂm c (isoConstant v) x

omit [IsManifold model ∞ M] in
private theorem isoField_eq_inverse_derivative
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) (v : ℂ) {x : M} (hx : x ∈ c.source) :
    isoField c v x = mfderiv ℂm model c.symm (c x) (isoConstant v (c x)) := by
  let e := chartDerivativeEquiv c hc hci hx
  have he : (e : TangentSpace model x →L[ℝ] TangentSpace ℂm (c x)) = mfderiv model ℂm c x := rfl
  rw [isoField, mpullback_apply, ← he, ContinuousLinearMap.inverse_equiv]
  rfl

private theorem isoConstant_smooth (v : ℂ) (z : ℂ) :
    ContMDiffAt ℂm (ℂm).tangent ∞ (fun y ↦ (isoConstant v y : TangentBundle ℂm ℂ)) z := by
  apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
  change ContDiffAt ℝ ∞ (fun _ : ℂ ↦ v) z
  exact contDiffAt_const

private theorem isoField_smooth
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) (v : ℂ) {x : M} (hx : x ∈ c.source) :
    ContMDiffAt model model.tangent ∞ (fun y ↦ (isoField c v y : TangentBundle model M)) x := by
  have hdf := (hc x hx).contMDiffAt (c.open_source.mem_nhds hx)
  have hinv : (mfderiv model ℂm c x).IsInvertible := ⟨chartDerivativeEquiv c hc hci hx, rfl⟩
  exact (isoConstant_smooth v (c x)).mpullback_vectorField_preimage hdf hinv (by simp)

private theorem isoField_bracket_zero
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source) (v w : ℂ) {x : M} (hx : x ∈ c.source) :
    mlieBracket model (isoField c v) (isoField c w) x = 0 := by
  let : IsManifold model (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hv := (isoConstant_smooth v (c x)).mdifferentiableAt (by simp)
  have hw := (isoConstant_smooth w (c x)).mdifferentiableAt (by simp)
  have hdf := (hc x hx).contMDiffAt (c.open_source.mem_nhds hx)
  change mlieBracket model (mpullback model ℂm c (isoConstant v))
    (mpullback model ℂm c (isoConstant w)) x = 0
  rw [← mpullback_mlieBracket hv hw hdf (by simp)]
  have he : mlieBracket ℂm (isoConstant v) (isoConstant w) = 0 := by
    funext z
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    change lieBracketWithin ℝ (fun _ : ℂ ↦ v) (fun _ : ℂ ↦ w) univ z = 0
    rw [lieBracketWithin_univ, lieBracket_eq]
    change fderiv ℝ (fun _ : ℂ ↦ w) z v - fderiv ℝ (fun _ : ℂ ↦ v) z w = 0
    rw [(hasFDerivAt_const w z).fderiv, (hasFDerivAt_const v z).fderiv]
    simp only [zero_apply, sub_self]
  simp only [he, mpullback_zero, Pi.zero_apply]

private def isoFrame (c : OpenPartialHomeomorph M ℂ) (i : Fin 2) : ∀ x : M, TangentSpace model x :=
  isoField c (Complex.orthonormalBasisOneI i)

private def isoBasis (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) {x : M} (hx : x ∈ c.source) :
    Basis (Fin 2) ℝ (TangentSpace model x) :=
  Complex.orthonormalBasisOneI.toBasis.map
    (((NormedSpace.fromTangentSpace (c x)).symm.trans
      (chartDerivativeEquiv c hc hci hx).symm).toLinearEquiv)

omit [IsManifold model ∞ M] in
private theorem isoBasis_apply (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) {x : M} (hx : x ∈ c.source) (i : Fin 2) :
    isoBasis c hc hci hx i = isoFrame c i x := by
  rw [isoFrame, isoField_eq_inverse_derivative c hc hci _ hx]
  simp only [isoBasis, Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.trans_apply, OrthonormalBasis.coe_toBasis]
  rfl

omit [IsManifold model ∞ M] in
private theorem mvfderiv_eq_of_eventuallyEq {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv model f x = mvfderiv model g x := by
  unfold mvfderiv
  rw [h.mfderiv_eq (I := model) (I' := ℝm)]
  rfl

attribute [local instance] connectionCoordinatesMetricC1

section Metric
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem isoFrame_connection_sum_zero
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    (ρ : M → ℝ) (hGram : ∀ x ∈ c.source, ∀ i j : Fin 2,
      inner ℝ (isoFrame c i x) (isoFrame c j x) = if i = j then ρ x else 0)
    {x : M} (hx : x ∈ c.source) :
    ∑ i : Fin 2, CovariantDerivative.leviCivitaConnection model M
      (isoFrame c i) x (isoFrame c i x) = 0 := by
  let Y := isoFrame c
  have hd (i : Fin 2) : MDifferentiableAt model model.tangent
      (fun y ↦ (Y i y : TangentBundle model M)) x :=
    (isoField_smooth c hc hci (Complex.orthonormalBasisOneI i) hx).mdifferentiableAt (by simp)
  have hb (i j : Fin 2) : mlieBracket model (Y i) (Y j) x = 0 :=
    isoField_bracket_zero c hc (Complex.orthonormalBasisOneI i) (Complex.orthonormalBasisOneI j) hx
  have hg (i j : Fin 2) (v : TangentSpace model x) :
      mvfderiv model (fun y ↦ inner ℝ (Y i y) (Y j y)) x v =
        if i = j then mvfderiv model ρ x v else 0 := by
    by_cases hij : i = j
    · have he : (fun y ↦ inner ℝ (Y i y) (Y j y)) =ᶠ[𝓝 x] ρ := by
        filter_upwards [c.open_source.mem_nhds hx] with y hy
        exact (hGram y hy i j).trans (ite_eq_left hij)
      rw [mvfderiv_eq_of_eventuallyEq he, ite_eq_left hij]
    · have he : (fun y ↦ inner ℝ (Y i y) (Y j y)) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [c.open_source.mem_nhds hx] with y hy
        exact (hGram y hy i j).trans (ite_eq_right hij)
      rw [mvfderiv_eq_of_eventuallyEq he, mvfderiv_const, ite_eq_right hij, zero_apply]
  have hk (i j : Fin 2) :
      inner ℝ (CovariantDerivative.leviCivitaConnection model M (Y i) x (Y i x)) (Y j x) =
        ((if i = j then mvfderiv model ρ x (Y i x) else 0) +
          (if j = i then mvfderiv model ρ x (Y i x) else 0) -
          mvfderiv model ρ x (Y j x)) / 2 := by
    have h := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection model (M := M)).apply_eq
      model (hd i) (hd i) (hd j)
    simpa only [hb, inner_zero_right, sub_zero, add_zero, hg, ite_eq_left rfl, ite_true] using h
  change (∑ i : Fin 2, CovariantDerivative.leviCivitaConnection model M (Y i) x (Y i x)) = 0
  apply InnerProductSpace.ext_inner_right_basis (isoBasis c hc hci hx)
  intro j
  rw [isoBasis_apply c hc hci hx j]
  change inner ℝ (∑ i : Fin 2, CovariantDerivative.leviCivitaConnection model M
    (Y i) x (Y i x)) (Y j x) = inner ℝ 0 (Y j x)
  simp only [sum_inner, inner_zero_left, hk]
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hj with rfl | rfl <;> norm_num [Fin.sum_univ_two] <;> ring

end Metric

omit [IsManifold model ∞ M] in
private theorem isoField_at_inverse
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) (v : ℂ) {z : ℂ} (hz : z ∈ c.target) :
    isoField c v (c.symm z) = mfderiv ℂm model c.symm z (isoConstant v z) := by
  rw [isoField_eq_inverse_derivative c hc hci v (c.map_target hz), c.right_inv hz]

omit [IsManifold model ∞ M] in
private theorem inverse_scalar_derivative
    (c : OpenPartialHomeomorph M ℂ)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    {φ : M → ℝ} {z : ℂ} (hz : z ∈ c.target)
    (hφ : MDifferentiableAt model ℝm φ (c.symm z)) (v : ℂ) :
    fderiv ℝ (φ ∘ c.symm) z v =
      mvfderiv model φ (c.symm z) (mfderiv ℂm model c.symm z (isoConstant v z)) := by
  have hdi := ((hci z hz).contMDiffAt (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have h := congrArg (fun L : TangentSpace ℂm z →L[ℝ] ℝ ↦ L (isoConstant v z))
    (mvfderiv_comp z hφ hdi)
  simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at h
  change fderiv ℝ (φ ∘ c.symm) z v = _ at h
  exact h

omit [IsManifold model ∞ M] in
private theorem inverse_scalar_first
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    {φ : M → ℝ} {z : ℂ} (hz : z ∈ c.target)
    (hφ : MDifferentiableAt model ℝm φ (c.symm z)) (v : ℂ) :
    fderiv ℝ (φ ∘ c.symm) z v = mvfderiv model φ (c.symm z) (isoField c v (c.symm z)) := by
  rw [isoField_at_inverse c hc hci v hz]
  exact inverse_scalar_derivative c hci hz hφ v

private theorem iterated_two_eq_second_directional {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ ∞ f z) (v : ℂ) :
    iteratedFDeriv ℝ 2 f z ![v, v] = fderiv ℝ (fun y ↦ fderiv ℝ f y v) z v := by
  rw [iteratedFDeriv_two_apply]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (by simp) : ContDiffAt ℝ ∞ (fderiv ℝ f) z).differentiableAt (by simp)
  rw [fderiv_clm_apply hdf (differentiableAt_const v), (hasFDerivAt_const v z).fderiv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.comp_zero,
    zero_add, ContinuousLinearMap.flip_apply]

section Second
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem inverse_scalar_second
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    (u : M → ℝ) (hu : ContMDiff model ℝm ∞ u)
    {z : ℂ} (hz : z ∈ c.target) (i : Fin 2) :
    iteratedFDeriv ℝ 2 (u ∘ c.symm) z
      ![Complex.orthonormalBasisOneI i, Complex.orthonormalBasisOneI i] =
        mvfderiv model (fun y ↦ mvfderiv model u y (isoFrame c i y)) (c.symm z)
          (isoFrame c i (c.symm z)) := by
  let v : ℂ := Complex.orthonormalBasisOneI i
  let φ : M → ℝ := fun y ↦ mvfderiv model u y (isoFrame c i y)
  have hY : ContMDiffAt model model.tangent ∞
      (fun y ↦ (isoFrame c i y : TangentBundle model M)) (c.symm z) :=
    isoField_smooth c hc hci v (c.map_target hz)
  have hφ : MDifferentiableAt model ℝm φ (c.symm z) := by
    have h := ((gradient_contMDiff u hu (c.symm z)).inner_bundle (IB := model) hY).mdifferentiableAt (by simp)
    have he : (fun y ↦ inner ℝ (gradient u y) (isoFrame c i y)) = φ := by
      funext y
      exact InnerProductSpace.toDual_symm_apply
    rwa [he] at h
  have huf : ContDiffAt ℝ ∞ (u ∘ c.symm) z :=
    (((hu.comp_contMDiffOn hci) z hz).contMDiffAt (c.open_target.mem_nhds hz)).contDiffAt
  rw [iterated_two_eq_second_directional huf]
  have he : (fun y ↦ fderiv ℝ (u ∘ c.symm) y v) =ᶠ[𝓝 z] (φ ∘ c.symm) := by
    filter_upwards [c.open_target.mem_nhds hz] with y hy
    exact inverse_scalar_first c hc hci hy ((hu (c.symm y)).mdifferentiableAt (by simp)) v
  change fderiv ℝ (fun y ↦ fderiv ℝ (u ∘ c.symm) y v) z v = _
  rw [he.fderiv_eq]
  exact inverse_scalar_first c hc hci hz hφ v

end Second

private theorem conformal_basis_trace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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

/-- The original surface trace Laplacian in any actual smooth isothermal chart
is the native Euclidean Laplacian multiplied by the reciprocal conformal factor. -/
theorem laplacian_isothermal_pullback
    (g : SmoothMetric M) (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    (_hσ : ContDiffOn ℝ ∞ σ c.target)
    (hg : ∀ z ∈ c.target, ∀ v w : ℂ,
      g.inner (c.symm z)
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm v))
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm w)) =
          Real.exp (2 * σ z) * inner ℝ v w)
    (u : M → ℝ) (hu : ContMDiff model ℝm ∞ u) {z : ℂ} (hz : z ∈ c.target) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    Laplacian.laplacian (u ∘ c.symm) z = Real.exp (2 * σ z) * laplacian u (c.symm z) := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let ρ : M → ℝ := fun x ↦ Real.exp (2 * σ (c x))
  have hGram : ∀ x ∈ c.source, ∀ i j : Fin 2,
      inner ℝ (isoFrame c i x) (isoFrame c j x) = if i = j then ρ x else 0 := by
    intro x hx i j
    have h := hg (c x) (c.map_source hx) (Complex.orthonormalBasisOneI i) (Complex.orthonormalBasisOneI j)
    rw [c.left_inv hx] at h
    have hraw : inner ℝ (isoFrame c i x) (isoFrame c j x) =
        Real.exp (2 * σ (c x)) * inner ℝ (Complex.orthonormalBasisOneI i) (Complex.orthonormalBasisOneI j) := by
      rw [isoFrame, isoFrame, isoField_eq_inverse_derivative c hc hci _ hx,
        isoField_eq_inverse_derivative c hc hci _ hx]
      exact h
    rw [hraw, OrthonormalBasis.inner_eq_ite]
    split_ifs <;> simp only [mul_one, mul_zero, ρ]
  let x := c.symm z
  have hx : x ∈ c.source := c.map_target hz
  have hconn := isoFrame_connection_sum_zero c hc hci ρ hGram hx
  have htrace := conformal_basis_trace (isoBasis c hc hci hx) (hessian u x).toLinearMap (ρ x)
    (fun i j ↦ by rw [isoBasis_apply c hc hci hx i, isoBasis_apply c hc hci hx j]; exact hGram x hx i j)
  have hH : (∑ i : Fin 2, inner ℝ (hessian u x (isoFrame c i x)) (isoFrame c i x)) =
      ∑ i : Fin 2, mvfderiv model (fun y ↦ mvfderiv model u y (isoFrame c i y)) x (isoFrame c i x) := by
    have hi (i : Fin 2) := hessian_pairing_directional u hu (isoFrame c i) (isoFrame c i)
      (isoField_smooth c hc hci (Complex.orthonormalBasisOneI i) hx)
    simp_rw [hi]
    rw [Finset.sum_sub_distrib, ← map_sum, hconn, map_zero, sub_zero]
  have hflat : Laplacian.laplacian (u ∘ c.symm) z =
      ∑ i : Fin 2, mvfderiv model (fun y ↦ mvfderiv model u y (isoFrame c i y)) x (isoFrame c i x) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ c.symm)
      Complex.orthonormalBasisOneI]
    exact Finset.sum_congr rfl (fun i _ ↦ inverse_scalar_second c hc hci u hu hz i)
  rw [hflat, ← hH]
  have he : ρ x = Real.exp (2 * σ z) := by dsimp only [ρ, x]; rw [c.right_inv hz]
  rw [← he]
  simpa only [isoBasis_apply, ContinuousLinearMap.coe_coe, laplacian, x] using htrace.symm

/-- The full native Levi-Civita derivative of the actual constant-coordinate
fields in an isothermal chart, with the original metric and literal pullback. -/
theorem covariantDerivative_isothermal_coordinateField
    (g : SmoothMetric M) (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    (hσ : ContDiffOn ℝ ∞ σ c.target)
    (hg : ∀ z ∈ c.target, ∀ v w : ℂ,
      g.inner (c.symm z)
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm v))
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm w)) =
          Real.exp (2 * σ z) * inner ℝ v w)
    {x : M} (hx : x ∈ c.source) (v w : ℂ) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let Y : ℂ → ∀ y : M, TangentSpace model y := fun a ↦
      mpullback model ℂm c (fun z ↦ (NormedSpace.fromTangentSpace z).symm a)
    CovariantDerivative.leviCivitaConnection model M (Y w) x (Y v x) =
      Y ((fderiv ℝ σ (c x) v) • w + (fderiv ℝ σ (c x) w) • v -
        (inner ℝ v w) • (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ (c x))) x := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let Y := isoField c
  let ρ : M → ℝ := fun y ↦ Real.exp (2 * σ (c y))
  let F : ℂ → ℝ := fun z ↦ Real.exp (2 * σ z)
  have hcx := c.map_source hx
  have hF : ContDiffOn ℝ ∞ F c.target := (contDiffOn_const.mul hσ).exp
  have hρ : ContMDiffOn model ℝm ∞ ρ c.source :=
    hF.contMDiffOn.comp hc (fun y hy ↦ c.map_source hy)
  have hρd := ((hρ x hx).contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hFder (a : ℂ) : fderiv ℝ F (c x) a = 2 * ρ x * fderiv ℝ σ (c x) a := by
    have hsd := ((hσ (c x) hcx).contDiffAt (c.open_target.mem_nhds hcx)).differentiableAt (by simp)
    have hd := (hsd.hasFDerivAt.const_mul 2).exp
    rw [hd.fderiv]
    simp only [smul_apply, smul_eq_mul, ρ]
    ring
  have hρY (a : ℂ) : mvfderiv model ρ x (Y a x) = 2 * ρ x * fderiv ℝ σ (c x) a := by
    have hi := inverse_scalar_first c hc hci hcx (by rw [c.left_inv hx]; exact hρd) a
    rw [c.left_inv hx] at hi
    have he : (ρ ∘ c.symm) =ᶠ[𝓝 (c x)] F := by
      filter_upwards [c.open_target.mem_nhds hcx] with z hz
      simp only [Function.comp_apply, ρ, F, c.right_inv hz]
    rw [he.fderiv_eq, hFder] at hi
    exact hi.symm
  have hGram (y : M) (hy : y ∈ c.source) (a b : ℂ) :
      inner ℝ (Y a y) (Y b y) = ρ y * inner ℝ a b := by
    have h := hg (c y) (c.map_source hy) a b
    rw [c.left_inv hy] at h
    change inner ℝ (isoField c a y) (isoField c b y) = _
    rw [isoField_eq_inverse_derivative c hc hci a hy, isoField_eq_inverse_derivative c hc hci b hy]
    exact h
  have hGramD (a b t : ℂ) :
      mvfderiv model (fun y ↦ inner ℝ (Y a y) (Y b y)) x (Y t x) =
        2 * ρ x * fderiv ℝ σ (c x) t * inner ℝ a b := by
    have he : (fun y ↦ inner ℝ (Y a y) (Y b y)) =ᶠ[𝓝 x]
        (ρ * fun _ ↦ inner ℝ a b) := by
      filter_upwards [c.open_source.mem_nhds hx] with y hy
      exact hGram y hy a b
    rw [mvfderiv_eq_of_eventuallyEq he,
      mvfderiv_mul hρd (mdifferentiableAt_const (I := model) (c := inner ℝ a b))]
    simp only [mvfderiv_const, smul_zero, zero_add]
    change inner ℝ a b * mvfderiv model ρ x (Y t x) = _
    rw [hρY]
    ring
  have hd (a : ℂ) : MDifferentiableAt model model.tangent
      (fun y ↦ (Y a y : TangentBundle model M)) x :=
    (isoField_smooth c hc hci a hx).mdifferentiableAt (by simp)
  have hb (a b : ℂ) : mlieBracket model (Y a) (Y b) x = 0 := isoField_bracket_zero c hc a b hx
  have hk (a : ℂ) :
      inner ℝ (CovariantDerivative.leviCivitaConnection model M (Y w) x (Y v x)) (Y a x) =
        ρ x * (fderiv ℝ σ (c x) v * inner ℝ w a +
          fderiv ℝ σ (c x) w * inner ℝ a v - fderiv ℝ σ (c x) a * inner ℝ v w) := by
    have h := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection model (M := M)).apply_eq
      model (hd v) (hd w) (hd a)
    simp only [hb, inner_zero_right, sub_zero, add_zero, hGramD] at h
    rw [h]
    ring
  change CovariantDerivative.leviCivitaConnection model M (Y w) x (Y v x) = _
  apply InnerProductSpace.ext_inner_right_basis (isoBasis c hc hci hx)
  intro i
  rw [isoBasis_apply c hc hci hx i]
  change inner ℝ (CovariantDerivative.leviCivitaConnection model M (Y w) x (Y v x))
    (Y (Complex.orthonormalBasisOneI i) x) = inner ℝ (Y _ x) (Y (Complex.orthonormalBasisOneI i) x)
  rw [hk, hGram x hx]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
    InnerProductSpace.toDual_symm_apply]
  rw [real_inner_comm (Complex.orthonormalBasisOneI i) v]
  ring


end CriticalPoint
