module

public import CriticalPoint.Analysis.PlanarNewtonianGradient
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.NormNum

/-!
# Anisotropic planar Newtonian gradient representation

For an actual invertible real continuous linear map `T` on the complex plane,
the operator `anisotropicLaplacian T f` is the contraction of the actual Hessian
of `f` with the two vectors `T 1` and `T I`. For compactly supported `C²` real
functions, this module proves Bochner integrability and the actual gradient
representation with the inverse-adjoint transformed Newtonian kernel and the
absolute real determinant factor. No fundamental-solution representation is
assumed.

Apply the proved isotropic formula to `f ∘ T` at `T.symm x`. The native iterated
Fréchet chain rule computes its Laplacian, and the Riesz/adjoint identity recovers
the original gradient. The genuine Haar-measure pushforward under `T` supplies
the reciprocal absolute determinant. All continuity, compact-support and Bochner
integrability transfers are proved from the original hypotheses.

This is the linear anisotropic primitive for coefficient freezing in the `L³`
source gradient estimate used after the tensor resolvent equation in Proposition
3.6 of the source paper. Factoring a positive coefficient operator, variable
coefficients, and the final tensor divergence estimate are separate results.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Laplacian RealInnerProductSpace Topology ContDiff
noncomputable section
namespace CriticalPoint

/-- The actual Hessian contraction with the two columns of the real linear map. -/
def anisotropicLaplacian (T : ℂ ≃L[ℝ] ℂ) (f : ℂ → ℝ) (y : ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ f) y (T 1) (T 1) +
    fderiv ℝ (fderiv ℝ f) y (T Complex.I) (T Complex.I)

private lemma laplacian_comp_linearEquiv {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (T : ℂ ≃L[ℝ] ℂ) (y : ℂ) : Δ (f ∘ T) y = anisotropicLaplacian T f (T y) := by
  have he : iteratedFDeriv ℝ 2 (f ∘ T) y =
      (iteratedFDeriv ℝ 2 f (T y)).compContinuousLinearMap (fun _ ↦ T.toContinuousLinearMap) :=
    T.toContinuousLinearMap.iteratedFDeriv_comp_right hf y (by norm_num : (2 : ℕ) ≤ (2 : ℕ∞ω))
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  change iteratedFDeriv ℝ 2 (f ∘ T) y ![1, 1] +
    iteratedFDeriv ℝ 2 (f ∘ T) y ![Complex.I, Complex.I] = _
  rw [he]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, iteratedFDeriv_two_apply]
  rfl

private lemma riesz_gradient_comp_linearEquiv {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (T : ℂ ≃L[ℝ] ℂ) (x : ℂ) :
    T.symm.toContinuousLinearMap.adjoint
      ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (f ∘ T) (T.symm x))) =
        (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ f x) := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply]
  rw [fderiv_comp (T.symm x) (hf.differentiable (by norm_num) _) T.differentiableAt]
  have he : fderiv ℝ (fun y ↦ T y) (T.symm x) = T.toContinuousLinearMap :=
    T.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [he]
  simp


private lemma linearEquiv_map_volume (T : ℂ ≃L[ℝ] ℂ) :
    Measure.map T (volume : Measure ℂ) =
      ENNReal.ofReal |T.toContinuousLinearMap.det|⁻¹ • volume := by
  have hn : T.toContinuousLinearMap.det ≠ 0 := T.toLinearEquiv.isUnit_det'.ne_zero
  simpa only [abs_inv, ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe] using
    Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) hn

private lemma linearEquiv_integrable_comp (T : ℂ ≃L[ℝ] ℂ) (F : ℂ → ℂ) :
    Integrable (F ∘ T) (volume : Measure ℂ) ↔ Integrable F volume := by
  have hn : T.toContinuousLinearMap.det ≠ 0 := T.toLinearEquiv.isUnit_det'.ne_zero
  have h := T.toHomeomorph.measurableEmbedding.integrable_map_iff (g := F) (μ := volume)
  change Integrable F (Measure.map T volume) ↔ Integrable (F ∘ T) volume at h
  rw [linearEquiv_map_volume] at h
  rw [integrable_smul_measure (by simp [hn]) ENNReal.ofReal_ne_top] at h
  exact h.symm

private lemma linearEquiv_integral_comp (T : ℂ ≃L[ℝ] ℂ) (F : ℂ → ℂ) :
    (∫ w : ℂ, F (T w)) = |T.toContinuousLinearMap.det|⁻¹ • ∫ y : ℂ, F y := by
  have h := integral_map_equiv (μ := (volume : Measure ℂ)) T.toHomeomorph.toMeasurableEquiv F
  change (∫ y : ℂ, F y ∂Measure.map T volume) = ∫ w : ℂ, F (T w) at h
  rw [linearEquiv_map_volume, integral_smul_measure] at h
  simpa only [ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))] using h.symm

/-- The unnormalized inverse-adjoint transform of the planar Newtonian gradient kernel. -/
def anisotropicNewtonianKernel (T : ℂ ≃L[ℝ] ℂ) (z : ℂ) : ℂ :=
  T.symm.toContinuousLinearMap.adjoint (planarNewtonianGradientKernel (T.symm z))

private lemma integrable_anisotropic_newtonian_kernel {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (T : ℂ ≃L[ℝ] ℂ) (x : ℂ) :
    Integrable (fun y : ℂ ↦ anisotropicLaplacian T f y • anisotropicNewtonianKernel T (x - y)) := by
  have hcomp : ContDiff ℝ 2 (f ∘ T) := hf.comp T.contDiff
  have hcompact : HasCompactSupport (f ∘ T) := hfc.comp_homeomorph T.toHomeomorph
  have hi := integrable_newtonian_laplacian_kernel hcomp hcompact (T.symm x)
  have hi' : Integrable (fun w : ℂ ↦ Δ (f ∘ T) w •
      planarNewtonianGradientKernel (T.symm x - w)) := by
    simpa only [planarNewtonianGradientKernel, smul_smul, mul_comm] using hi
  have ha := T.symm.toContinuousLinearMap.adjoint.integrable_comp hi'
  apply (linearEquiv_integrable_comp T _).mp
  convert ha using 1
  funext w
  simp only [Function.comp_apply, anisotropicNewtonianKernel,
    ← laplacian_comp_linearEquiv hf T w, map_sub, ContinuousLinearEquiv.symm_apply_apply,
    map_smul]


/- Pull back by `T`, apply the genuine isotropic representation, and then push
the actual Bochner integral forward with the real determinant Jacobian. -/
private lemma gradient_eq_anisotropic_kernel_integral {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (T : ℂ ≃L[ℝ] ℂ) (x : ℂ) :
    (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ f x) =
      (2 * Real.pi * |T.toContinuousLinearMap.det|)⁻¹ •
        ∫ y : ℂ, anisotropicLaplacian T f y • anisotropicNewtonianKernel T (x - y) := by
  have hcomp : ContDiff ℝ 2 (f ∘ T) := hf.comp T.contDiff
  have hcompact : HasCompactSupport (f ∘ T) := hfc.comp_homeomorph T.toHomeomorph
  have hi : Integrable (fun w : ℂ ↦ Δ (f ∘ T) w •
      planarNewtonianGradientKernel (T.symm x - w)) := by
    simpa only [planarNewtonianGradientKernel, smul_smul, mul_comm] using
      integrable_newtonian_laplacian_kernel hcomp hcompact (T.symm x)
  have hrep : (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (f ∘ T) (T.symm x)) =
      (2 * Real.pi)⁻¹ • ∫ w : ℂ, Δ (f ∘ T) w •
        planarNewtonianGradientKernel (T.symm x - w) := by
    simpa only [planarNewtonianGradientKernel, smul_smul, mul_comm] using
      gradient_eq_newtonian_laplacian_integral hcomp hcompact (T.symm x)
  have he := congrArg T.symm.toContinuousLinearMap.adjoint hrep
  rw [riesz_gradient_comp_linearEquiv hf T x, map_smul,
    ← T.symm.toContinuousLinearMap.adjoint.integral_comp_comm hi] at he
  have hkernel : (fun w : ℂ ↦ T.symm.toContinuousLinearMap.adjoint
      (Δ (f ∘ T) w • planarNewtonianGradientKernel (T.symm x - w))) =
      (fun w : ℂ ↦ anisotropicLaplacian T f (T w) •
        anisotropicNewtonianKernel T (x - T w)) := by
    funext w
    simp only [anisotropicNewtonianKernel, laplacian_comp_linearEquiv hf T w,
      map_sub, ContinuousLinearEquiv.symm_apply_apply, map_smul]
  rw [hkernel, linearEquiv_integral_comp T
    (fun y : ℂ ↦ anisotropicLaplacian T f y • anisotropicNewtonianKernel T (x - y))] at he
  simpa only [smul_smul, mul_inv_rev, mul_comm] using he

/-- Bochner integrability of the literal anisotropic Newtonian-Hessian integrand. -/
theorem integrable_anisotropic_newtonian_hessian_kernel {f : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (T : ℂ ≃L[ℝ] ℂ) (x : ℂ) :
    Integrable (fun y : ℂ ↦
      (fderiv ℝ (fderiv ℝ f) y (T 1) (T 1) +
        fderiv ℝ (fderiv ℝ f) y (T Complex.I) (T Complex.I)) •
      T.symm.toContinuousLinearMap.adjoint
        ((‖T.symm (x - y)‖ ^ 2)⁻¹ • T.symm (x - y))) := by
  simpa only [anisotropicLaplacian, anisotropicNewtonianKernel,
    planarNewtonianGradientKernel] using integrable_anisotropic_newtonian_kernel hf hfc T x

/-- The actual Riesz gradient of a compactly supported `C²` real function is the
integral of its literal anisotropic Hessian contraction against the literal
inverse-adjoint kernel, with the actual absolute real determinant factor. -/
theorem gradient_eq_anisotropic_newtonian_integral {f : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (T : ℂ ≃L[ℝ] ℂ) (x : ℂ) :
    (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ f x) =
      (2 * Real.pi * |T.toContinuousLinearMap.det|)⁻¹ • ∫ y : ℂ,
        (fderiv ℝ (fderiv ℝ f) y (T 1) (T 1) +
          fderiv ℝ (fderiv ℝ f) y (T Complex.I) (T Complex.I)) •
        T.symm.toContinuousLinearMap.adjoint
          ((‖T.symm (x - y)‖ ^ 2)⁻¹ • T.symm (x - y)) := by
  simpa only [anisotropicLaplacian, anisotropicNewtonianKernel,
    planarNewtonianGradientKernel] using gradient_eq_anisotropic_kernel_integral hf hfc T x

end CriticalPoint
