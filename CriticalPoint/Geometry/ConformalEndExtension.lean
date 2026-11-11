module

public import CriticalPoint.Geometry.CylinderEnds
public import CriticalPoint.RevisedStatements
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
import Mathlib.Tactic

/-! Extension in complex coordinates at ends of punctured surfaces. -/

public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace CriticalPoint

/-- A differentiable right inverse of a conformal map between plane domains is
conformal. The inverse derivative has the reciprocal inner-product factor. -/
theorem isConformalMap_fderiv_of_right_inverse
    {f h : ℂ → ℂ} {y : ℂ} (hf : DifferentiableAt ℝ f (h y))
    (hh : DifferentiableAt ℝ h y) (hi : f ∘ h =ᶠ[𝓝 y] id)
    (hc : IsConformalMap (fderiv ℝ f (h y))) : IsConformalMap (fderiv ℝ h y) := by
  obtain ⟨a, ha, hinner⟩ := (isConformalMap_iff _).mp hc
  have hcomp := hi.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y hf hh, fderiv_id] at hcomp
  have hget (v : ℂ) : fderiv ℝ f (h y) (fderiv ℝ h y v) = v :=
    DFunLike.congr_fun hcomp v
  refine (isConformalMap_iff _).mpr ⟨a⁻¹, inv_pos.mpr ha, fun v w ↦ ?_⟩
  have hinner' := hinner (fderiv ℝ h y v) (fderiv ℝ h y w)
  rw [hget, hget] at hinner'
  rw [hinner', inv_mul_cancel_left₀ ha.ne']

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace Plane M] [ChartedSpace Plane N]

/-- Smoothness of a continuous map in a pair of smooth complex coordinates
gives manifold smoothness of the map at the chart center. -/
theorem contMDiffAt_of_complex_coordinates
    (c : OpenPartialHomeomorph M ℂ) (b : OpenPartialHomeomorph N ℂ)
    (F : M → N) {x : M} (hx : x ∈ c.source) (hy : F x ∈ b.source)
    (hc : ContMDiffAt model 𝓘(ℝ, ℂ) ∞ c x)
    (hb : ContMDiffAt 𝓘(ℝ, ℂ) model ∞ b.symm (b (F x)))
    (hF : ContinuousAt F x)
    (hcoord : ContDiffAt ℝ ∞ (b ∘ F ∘ c.symm) (c x)) :
    ContMDiffAt model model ∞ F x := by
  let h := b ∘ F ∘ c.symm
  have hb' : ContMDiffAt 𝓘(ℝ, ℂ) model ∞ b.symm (h (c x)) := by
    simpa only [h, Function.comp_apply, c.left_inv hx] using hb
  apply ((hb'.comp _ hcoord.contMDiffAt).comp _ hc).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx, hF (b.open_source.mem_nhds hy)] with z hz hz'
  change F z = b.symm (b (F (c.symm (c z))))
  rw [c.left_inv hz, b.left_inv hz']

/-- Removing a finite set preserves the germ of a diffeomorphism at each
point of its domain when extended continuously to the whole surface. -/
theorem contMDiffAt_of_punctured_diffeomorph
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (d : Diffeomorph model model U V ∞) (F : M → N)
    (hF : ∀ z : U, F z = (d z : N)) {x : M} (hx : x ∈ U) :
    ContMDiffAt model model ∞ F x := by
  have heq : F ∘ (Subtype.val : U → M) = (Subtype.val : V → N) ∘ d := funext hF
  apply (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).mp
  change ContMDiffAt model model ∞ (F ∘ (Subtype.val : U → M)) _
  rw [heq]
  exact (contMDiff_subtype_val.comp d.contMDiff) _

end CriticalPoint
