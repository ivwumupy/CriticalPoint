module

public import CriticalPoint.Geometry.ConformalLaplacian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Smooth conformal metrics and pointwise Laplacian variation

`conformalMetric g ρ` constructs an actual smooth Riemannian metric with inner
product `ρ(x) * g.inner x`, for a smooth positive factor `ρ`. Its inner unit
balls are bounded in the original fiber topology: in the exact metric norm of
`g`, their elements satisfy `‖v‖² < ρ(x)⁻¹`. Scalar multiplication of smooth
bundle sections gives smoothness of the new metric. No auxiliary metric wrapper
or assumed metric data is used.

`expConformalMetric g φ t` specializes this construction to `exp(2*t*φ) g`,
and the parameter-zero metric equals `g` as an actual metric value. For every
smooth real function `u`, the pointwise negative geometric Laplacian along this
family has derivative `(-2*φ(x)) * (-Δ_g u(x))` at zero. The proved conformal
Laplacian formula reduces this to differentiating the real exponential; every
occurrence of the geometric Laplacian installs its exact metric bundle.

This is standard conformal Riemannian calculus, supplying the genuine operator
variation needed before eigenpair perturbation in the Uhlenbeck branch cited
by Gu–Yau, `critical-points.pdf`, p. 2. Each parameter yields a smooth metric;
continuity into the C-infinity metric topology is a separate result and is not
asserted here. No spectral branch, eigenvalue derivative, transversality, or
genericity conclusion is assumed or proved. Compactness is not needed.
-/

public section

open Bundle ContinuousLinearMap
open scoped Manifold ContDiff RealInnerProductSpace

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- Scale a smooth metric by a smooth positive function, preserving its fiber topology. -/
@[expose] noncomputable def conformalMetric (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x) : SmoothMetric M where
  inner x := ρ x • g.inner x
  symm x v w := by
    change ρ x * g.inner x v w = ρ x * g.inner x w v
    rw [g.symm]
  pos x v hv := by
    change 0 < ρ x * g.inner x v v
    exact mul_pos (hρpos x) (g.pos x v hv)
  isVonNBounded x := by
    let _conformalMetricBase :
        RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
    refine ⟨1 + (ρ x)⁻¹, ?_⟩
    intro v hv
    change ρ x * inner ℝ v v < 1 at hv
    rw [real_inner_self_eq_norm_sq] at hv
    have hsq : ‖v‖ ^ 2 < (ρ x)⁻¹ := by
      apply (mul_lt_mul_iff_right₀ (hρpos x)).mp
      simpa only [mul_inv_cancel₀ (hρpos x).ne'] using hv
    nlinarith [sq_nonneg (‖v‖ - 1), inv_pos.mpr (hρpos x)]
  contMDiff := hρ.smul_section g.contMDiff

/-- The new metric's inner product is exactly the prescribed conformal scaling. -/
@[simp] theorem conformalMetric_inner (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x)
    (x : M) (v w : TangentSpace model x) :
    (conformalMetric g ρ hρ hρpos).inner x v w = ρ x * g.inner x v w := rfl

omit [IsManifold model ∞ M] in
/-- Each exponential conformal factor is a smooth real function. -/
theorem expConformalFactor_contMDiff (φ : M → ℝ)
    (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (t : ℝ) :
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun x ↦ Real.exp (2 * t * φ x)) := by
  exact Real.contDiff_exp.contMDiff.comp
    (((2 * t) • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hφ)

/-- The actual smooth metric `exp(2*t*φ) g`, for each real parameter `t`. -/
@[expose] noncomputable def expConformalMetric (g : SmoothMetric M) (φ : M → ℝ)
    (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (t : ℝ) : SmoothMetric M :=
  conformalMetric g (fun x ↦ Real.exp (2 * t * φ x))
    (expConformalFactor_contMDiff φ hφ t) (fun x ↦ Real.exp_pos (2 * t * φ x))

@[simp] theorem expConformalMetric_inner (g : SmoothMetric M) (φ : M → ℝ)
    (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (t : ℝ) (x : M)
    (v w : TangentSpace model x) :
    (expConformalMetric g φ hφ t).inner x v w =
      Real.exp (2 * t * φ x) * g.inner x v w := rfl

/-- The conformal family starts at the given metric as an actual metric value. -/
@[simp] theorem expConformalMetric_zero (g : SmoothMetric M) (φ : M → ℝ)
    (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) : expConformalMetric g φ hφ 0 = g := by
  cases g
  simp only [expConformalMetric, conformalMetric, mul_zero, zero_mul, Real.exp_zero, one_smul]

/-- The first conformal variation of the actual negative surface Laplacian. -/
theorem hasDerivAt_neg_laplacian_expConformal (g : SmoothMetric M) (φ : M → ℝ)
    (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ)
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    HasDerivAt
      (fun t : ℝ ↦
        letI _conformalMetricVariation : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨(expConformalMetric g φ hφ t).toRiemannianMetric⟩;
        -laplacian u x)
      ((-2 * φ x) *
        (letI _conformalMetricBase :
            RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
          -laplacian u x)) 0 := by
  let a : ℝ :=
    letI _conformalMetricBase :
        RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    -laplacian u x
  have hfun :
      (fun t : ℝ ↦
        letI _conformalMetricVariation : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨(expConformalMetric g φ hφ t).toRiemannianMetric⟩;
        -laplacian u x) =
      fun t ↦ Real.exp (-(2 * t * φ x)) * a := by
    funext t
    have hΔ := laplacian_conformal g (expConformalMetric g φ hφ t)
      (fun y ↦ Real.exp (2 * t * φ y)) (expConformalFactor_contMDiff φ hφ t)
      (fun y ↦ Real.exp_pos (2 * t * φ y))
      (expConformalMetric_inner g φ hφ t) u hu x
    have hneg := congrArg Neg.neg hΔ
    simpa only [← mul_neg, ← Real.exp_neg] using hneg
  rw [hfun]
  have hd := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (φ x)).neg.exp.mul_const a
  simpa only [Pi.neg_apply, id_eq, mul_one, mul_zero, zero_mul, neg_zero, Real.exp_zero,
    one_mul, neg_mul, a] using hd

end CriticalPoint
