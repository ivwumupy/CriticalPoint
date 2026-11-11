module

public import CriticalPoint.Geometry.IsothermalLaplacian

/-! Vector components and smoothness in isothermal coordinates. -/

@[expose] public noncomputable section
open Bundle Filter Set VectorField
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
local notation "ℂm" => 𝓘(ℝ, ℂ)

def isothermalVectorComponent (c : OpenPartialHomeomorph M ℂ)
    (X : ∀ x : M, TangentSpace model x) (z : ℂ) : ℂ :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (c.symm z)))
    (mfderiv model ℂm c (c.symm z) (X (c.symm z)))

/-- Smooth vector components yield a smooth tangent field at the corresponding point. -/
theorem contMDiffAt_of_isothermalVectorComponent
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    (X : ∀ x : M, TangentSpace model x) {x : M} (hx : x ∈ c.source)
    (hF : ContDiffAt ℝ ∞ (isothermalVectorComponent c X) (c x)) :
    ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x := by
  let F (z : ℂ) : TangentSpace ℂm z := (NormedSpace.fromTangentSpace z).symm
    (isothermalVectorComponent c X z)
  have hsmooth : ContMDiffAt ℂm (ℂm).tangent ∞ (fun z ↦ (F z : TangentBundle ℂm ℂ)) (c x) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr hF
  let he := chartDerivativeEquiv c hc hci hx
  have hpb := hsmooth.mpullback_vectorField_preimage (hc.contMDiffAt (c.open_source.mem_nhds hx))
    (show (mfderiv model ℂm c x).IsInvertible from ⟨he, rfl⟩) (by simp)
  apply hpb.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  apply congrArg (fun v : TangentSpace model y ↦ (v : TangentBundle model M))
  let e := chartDerivativeEquiv c hc hci hy
  rw [mpullback_apply, ← show (e : TangentSpace model y →L[ℝ] TangentSpace ℂm (c y)) =
      mfderiv model ℂm c y from rfl, ContinuousLinearMap.inverse_equiv]
  have hv : F (c y) = e (X y) := by
    exact congrArg (fun t : M ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c t))
      (mfderiv model ℂm c t (X t))) (c.left_inv hy)
  rw [hv]
  exact (e.symm_apply_apply (X y)).symm

/-- The conformal factor converts intrinsic field length to coordinate length. -/
theorem norm_isothermalVectorComponent (g : SmoothMetric M) (c : OpenPartialHomeomorph M ℂ)
    (σ : ℂ → ℝ) (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    (hg : ∀ z ∈ c.target, ∀ a b : ℂ,
      g.inner (c.symm z) (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm a))
        (mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm b)) =
        Real.exp (2 * σ z) * inner ℝ a b)
    (X : ∀ x : M, TangentSpace model x) {z : ℂ} (hz : z ∈ c.target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ‖isothermalVectorComponent c X z‖ = Real.exp (-σ z) * ‖X (c.symm z)‖ := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let F := isothermalVectorComponent c X z
  have hi := chart_left_derivative c hc hci (c.map_target hz)
  rw [c.right_inv hz] at hi
  have hfield : mfderiv ℂm model c.symm z ((NormedSpace.fromTangentSpace z).symm F) =
      X (c.symm z) := DFunLike.congr_fun hi _
  have h := hg z hz F F
  rw [hfield] at h
  change inner ℝ (X (c.symm z)) (X (c.symm z)) = _ at h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, two_mul, Real.exp_add] at h
  rw [Real.exp_neg, inv_mul_eq_div, eq_div_iff (Real.exp_ne_zero _)]
  apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)).mp
  change (‖F‖ * Real.exp (σ z)) ^ 2 = _
  linarith only [h]

end CriticalPoint
