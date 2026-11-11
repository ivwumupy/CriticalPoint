module

public import CriticalPoint.Geometry.RiemannianDivergence
import CriticalPoint.Geometry.LaplacianSmoothness
import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Green's identity for the actual smooth metric

On a compact Hausdorff smooth Borel surface without boundary, two globally
smooth real functions have integrable gradient pairing and integrable product
of the first function with the second function's Laplacian. Their integrals
are negatives of one another. Every gradient, Levi-Civita trace, inner product,
and volume belongs to the same explicit smooth metric; no orientation,
connectedness, nonemptiness, or integrability hypothesis is added.

Smooth gradients, smooth bundle inner products, smoothness of the actual
Laplacian, and finite metric volume first give both genuine L1 facts. The
Levi-Civita Leibniz rule and the trace of a rank-one map identify the divergence
of `f • gradient u` with `f * laplacian u + inner (gradient f) (gradient u)`.
The proved global smooth divergence theorem and the guarded integral sum
then give Green's identity.

Source: the standard smooth integration-by-parts identity underlying Gu–Yau,
`critical-points.pdf`, §§2–4, with the paper's div-grad Laplacian convention.
This supplies actual geometric Dirichlet pairings and smooth source moments;
spectral realization and singular-field cutoff arguments remain separate.
-/

open Bundle MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

section Riemannian
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance greenIdentityMetricC1 :
    IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private theorem trace_mul_gradient (f u : M → ℝ)
    (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M
          (fun y ↦ f y • gradient u y) x).toLinearMap =
      f x * laplacian u x + inner ℝ (gradient f x) (gradient u x) := by
  have hdf := hf.mdifferentiableAt (x := x) (by simp)
  have hdgu := (gradient_contMDiff u hu).mdifferentiableAt (x := x) (by simp)
  change LinearMap.trace ℝ (TangentSpace model x)
    (CovariantDerivative.leviCivitaConnection model M (f • gradient u) x).toLinearMap = _
  rw [(CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.leibniz
    hdgu hdf]
  change LinearMap.trace ℝ (TangentSpace model x)
    (f x • (hessian u x).toLinearMap +
      (mvfderiv model f x).toLinearMap.smulRight (gradient u x)) = _
  simp only [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
  change f x * laplacian u x + mvfderiv model f x (gradient u x) = _
  have hdual : mvfderiv model f x (gradient u x) =
      inner ℝ (gradient f x) (gradient u x) := InnerProductSpace.toDual_symm_apply.symm
  rw [hdual]

end Riemannian

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Green's identity for the same explicit metric and its actual volume, including
both genuine integrability conclusions for the smooth scalar inputs. -/
public theorem integral_gradient_pairing_eq_neg_laplacian (g : SmoothMetric M)
    (f u : M → ℝ) (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) :
    letI _greenIdentityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    Integrable (fun x ↦ inner ℝ (gradient f x) (gradient u x)) (riemannianVolume g) ∧
      Integrable (fun x ↦ f x * laplacian u x) (riemannianVolume g) ∧
      (∫ x, inner ℝ (gradient f x) (gradient u x) ∂riemannianVolume g) =
        -(∫ x, f x * laplacian u x ∂riemannianVolume g) := by
  let _greenIdentityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  have hgf := gradient_contMDiff f hf
  have hgu := gradient_contMDiff u hu
  have hPairSmooth : ContMDiff model 𝓘(ℝ, ℝ) ∞
      (fun x ↦ inner ℝ (gradient f x) (gradient u x)) := hgf.inner_bundle hgu
  have hLapSmooth : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun x ↦ f x * laplacian u x) :=
    hf.mul (laplacian_contMDiff u hu)
  have hPairL1 : Integrable (fun x ↦ inner ℝ (gradient f x) (gradient u x))
      (riemannianVolume g) :=
    hPairSmooth.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLapL1 : Integrable (fun x ↦ f x * laplacian u x) (riemannianVolume g) :=
    hLapSmooth.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZero := (integral_trace_leviCivita_eq_zero g
    (fun x ↦ f x • gradient u x) (hf.smul_section hgu)).2
  have hSum : (∫ x, f x * laplacian u x ∂riemannianVolume g) +
      (∫ x, inner ℝ (gradient f x) (gradient u x) ∂riemannianVolume g) = 0 := by
    rw [← integral_add hLapL1 hPairL1]
    calc
      _ = ∫ x, LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M
            (fun y ↦ f y • gradient u y) x).toLinearMap ∂riemannianVolume g := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ (trace_mul_gradient f u hf hu x).symm
      _ = 0 := hZero
  exact ⟨hPairL1, hLapL1, eq_neg_of_add_eq_zero_right hSum⟩

end CriticalPoint
