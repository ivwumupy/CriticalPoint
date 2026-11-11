module

public import CriticalPoint.Geometry.Gradient
public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import CriticalPoint.Geometry.RiemannianVolumePositive
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The actual smooth Dirichlet form with a mass term

For a compact Hausdorff smooth Borel surface and its given smooth metric `g`,
`dirichletForm g u v` is the integral of `u*v + ⟨grad u, grad v⟩` for the actual
Riemannian volume. Its domain is Mathlib's native space of smooth real maps.
The form is symmetric, real bilinear, and positive definite, and thus supplies
an actual native `InnerProductSpace.Core` for a later H1 completion.

Gradient linearity follows from the native manifold differential and the
unchanged Riesz equivalence belonging to `g`. Smooth bundle pairings provide
continuity and actual integrability before the integral is distributed. The
mass term is essential for definiteness: a nonzero smooth function is nonzero
somewhere, so the nonnegative integrand has positive integral by the already
proved full support of the actual Riemannian volume. No connectedness,
nonemptiness, global Green identity, or supplied integrability is required.

Source role: the standard Dirichlet-plus-mass form underlying the Hilbert/PDE
realization of the Laplacian needed for the spectral genericity input cited by
Gu–Yau, `critical-points.pdf`, Theorem 1.2. This module does not construct a
compact resolvent, prove eigenfunction regularity, or assert genericity.
-/

@[expose] public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

section GradientLinearity
variable [RiemannianBundle (TangentSpace model : M → Type _)]

private lemma dirichlet_gradient_add (u v : C^∞⟮model, M; ℝ⟯) (x : M) :
    gradient (u + v) x = gradient u x + gradient v x := by
  let e : TangentSpace model x ≃L[ℝ] StrongDual ℝ (TangentSpace model x) :=
    (InnerProductSpace.toDual ℝ (TangentSpace model x)).toContinuousLinearEquiv
  let du : StrongDual ℝ (TangentSpace model x) := mfderiv model 𝓘(ℝ, ℝ) u x
  let dv : StrongDual ℝ (TangentSpace model x) := mfderiv model 𝓘(ℝ, ℝ) v x
  let dsum : StrongDual ℝ (TangentSpace model x) := mfderiv model 𝓘(ℝ, ℝ) (u + v) x
  have hd : dsum = du + dv := by
    ext w
    change mvfderiv model (u + v) x w =
      mvfderiv model u x w + mvfderiv model v x w
    rw [ContMDiffMap.coe_add,
      mvfderiv_add (u.contMDiff.mdifferentiableAt (by simp))
        (v.contMDiff.mdifferentiableAt (by simp))]
    rfl
  change e.symm dsum = e.symm du + e.symm dv
  rw [hd]
  exact e.symm.map_add du dv

private lemma dirichlet_gradient_smul (r : ℝ) (u : C^∞⟮model, M; ℝ⟯) (x : M) :
    gradient (r • u) x = r • gradient u x := by
  have hd : mfderiv model 𝓘(ℝ, ℝ) (r • u) x =
      r • mfderiv model 𝓘(ℝ, ℝ) u x := by
    ext w
    change mvfderiv model (fun y ↦ r * u y) x w = r * mvfderiv model u x w
    rw [mvfderiv_fun_mul mdifferentiableAt_const
      (u.contMDiff.mdifferentiableAt (by simp)), mvfderiv_const]
    simp only [add_apply, smul_apply, zero_apply, smul_eq_mul, mul_zero, add_zero]
  simp only [gradient, hd]
  let e : TangentSpace model x ≃L[ℝ] StrongDual ℝ (TangentSpace model x) :=
    (InnerProductSpace.toDual ℝ (TangentSpace model x)).toContinuousLinearEquiv
  let du : StrongDual ℝ (TangentSpace model x) := mfderiv model 𝓘(ℝ, ℝ) u x
  change e.symm (r • du) = r • e.symm du
  exact e.symm.map_smul r du

end GradientLinearity

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The actual Dirichlet pairing plus the L2 mass pairing, on native smooth maps. -/
def dirichletForm (g : SmoothMetric M) (u v : C^∞⟮model, M; ℝ⟯) : ℝ :=
  letI _dirichletMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  ∫ x, u x * v x + inner ℝ (gradient u x) (gradient v x) ∂(riemannianVolume g)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma dirichlet_integrand_continuous (g : SmoothMetric M)
    (u v : C^∞⟮model, M; ℝ⟯) :
    letI _dirichletMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    Continuous (fun x ↦ u x * v x + inner ℝ (gradient u x) (gradient v x)) := by
  let _dirichletMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (u.contMDiff.mul v.contMDiff).continuous.add
    (((gradient_contMDiff u u.contMDiff).inner_bundle (IB := model)
      (gradient_contMDiff v v.contMDiff)).continuous)

/-- Genuine integrability of the defining actual metric integrand. -/
theorem dirichletForm_integrable (g : SmoothMetric M) (u v : C^∞⟮model, M; ℝ⟯) :
    letI _dirichletMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    Integrable (fun x ↦ u x * v x + inner ℝ (gradient u x) (gradient v x))
      (riemannianVolume g) := by
  let _dirichletMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (dirichlet_integrand_continuous g u v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Symmetry uses the same original metric on both gradient factors. -/
theorem dirichletForm_symm (g : SmoothMetric M) (u v : C^∞⟮model, M; ℝ⟯) :
    dirichletForm g u v = dirichletForm g v u := by
  let _dirichletMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    dsimp only
    rw [mul_comm, real_inner_comm]

/-- Additivity in the first smooth scalar argument. -/
theorem dirichletForm_add_left (g : SmoothMetric M) (u v w : C^∞⟮model, M; ℝ⟯) :
    dirichletForm g (u + v) w = dirichletForm g u w + dirichletForm g v w := by
  let _dirichletMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change (∫ x, (u + v) x * w x + inner ℝ (gradient (u + v) x) (gradient w x)
    ∂(riemannianVolume g)) = _
  calc
    _ = ∫ x, (u x * w x + inner ℝ (gradient u x) (gradient w x)) +
        (v x * w x + inner ℝ (gradient v x) (gradient w x)) ∂(riemannianVolume g) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x ↦ ?_
      dsimp only
      rw [dirichlet_gradient_add, inner_add_left]
      change (u x + v x) * w x +
        (inner ℝ (gradient u x) (gradient w x) + inner ℝ (gradient v x) (gradient w x)) = _
      ring
    _ = _ := integral_add (dirichletForm_integrable g u w) (dirichletForm_integrable g v w)

/-- Real homogeneity in the first smooth scalar argument. -/
theorem dirichletForm_smul_left (g : SmoothMetric M) (r : ℝ) (u v : C^∞⟮model, M; ℝ⟯) :
    dirichletForm g (r • u) v = r * dirichletForm g u v := by
  let _dirichletMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change (∫ x, (r • u) x * v x + inner ℝ (gradient (r • u) x) (gradient v x)
    ∂(riemannianVolume g)) = _
  calc
    _ = ∫ x, r * (u x * v x + inner ℝ (gradient u x) (gradient v x))
        ∂(riemannianVolume g) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x ↦ ?_
      dsimp only
      rw [dirichlet_gradient_smul, real_inner_smul_left]
      change (r * u x) * v x + r * inner ℝ (gradient u x) (gradient v x) = _
      ring
    _ = _ := integral_const_mul r _

/-- Additivity in the second argument. -/
theorem dirichletForm_add_right (g : SmoothMetric M) (u v w : C^∞⟮model, M; ℝ⟯) :
    dirichletForm g u (v + w) = dirichletForm g u v + dirichletForm g u w := by
  rw [dirichletForm_symm g u (v + w), dirichletForm_add_left,
    dirichletForm_symm g v u, dirichletForm_symm g w u]

/-- Real homogeneity in the second argument. -/
theorem dirichletForm_smul_right (g : SmoothMetric M) (r : ℝ) (u v : C^∞⟮model, M; ℝ⟯) :
    dirichletForm g u (r • v) = r * dirichletForm g u v := by
  rw [dirichletForm_symm g u (r • v), dirichletForm_smul_left, dirichletForm_symm g v u]

@[simp] theorem dirichletForm_zero_left (g : SmoothMetric M) (v : C^∞⟮model, M; ℝ⟯) :
    dirichletForm g 0 v = 0 := by
  simpa using dirichletForm_smul_left g 0 0 v

/-- Nonnegativity of the actual Dirichlet energy with mass. -/
theorem dirichletForm_nonneg (g : SmoothMetric M) (u : C^∞⟮model, M; ℝ⟯) :
    0 ≤ dirichletForm g u u := by
  let _dirichletMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply integral_nonneg
  intro x
  exact add_nonneg (mul_self_nonneg (u x)) real_inner_self_nonneg

/-- Positive definiteness of the genuine form, without extra analytic hypotheses. -/
theorem dirichletForm_pos_iff (g : SmoothMetric M) (u : C^∞⟮model, M; ℝ⟯) :
    0 < dirichletForm g u u ↔ u ≠ 0 := by
  let _dirichletMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  constructor
  · intro h hu
    rw [hu, dirichletForm_zero_left] at h
    exact lt_irrefl 0 h
  · intro hu
    have hpoint : ∃ x, u x ≠ 0 := by
      by_contra hn
      apply hu
      ext x
      exact not_not.mp fun hx ↦ hn ⟨x, hx⟩
    obtain ⟨x₀, hx₀⟩ := hpoint
    apply (dirichlet_integrand_continuous g u u).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _)
    · intro x
      exact add_nonneg (mul_self_nonneg (u x)) real_inner_self_nonneg
    · exact (add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx₀) real_inner_self_nonneg).ne'

/-- The actual positive form as a native inner-product core on smooth scalar maps.
The induced norm and its completion can therefore be built by Mathlib's standard APIs. -/
@[instance_reducible] def dirichletInnerProductCore (g : SmoothMetric M) :
    InnerProductSpace.Core ℝ C^∞⟮model, M; ℝ⟯ where
  inner := dirichletForm g
  conj_inner_symm u v := by
    change dirichletForm g v u = dirichletForm g u v
    exact dirichletForm_symm g v u
  re_inner_nonneg u := dirichletForm_nonneg g u
  add_left u v w := dirichletForm_add_left g u v w
  smul_left u v r := dirichletForm_smul_left g r u v
  definite u h := by
    by_contra hu
    exact ((dirichletForm_pos_iff g u).mpr hu).ne' h

end CriticalPoint
