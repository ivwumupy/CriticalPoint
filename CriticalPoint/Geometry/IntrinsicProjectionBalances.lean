module

public import CriticalPoint.Geometry.WeakProjectionSmoothTransfer
public import CriticalPoint.Asymptotics.FiniteCriticalProjectionBalances
import Mathlib.Tactic

/-! Passage from weak chart balances to the intrinsic equations at a regular point. -/

public section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace CriticalPoint
noncomputable section
local instance intrinsicBalanceInstance1 : NormedAddCommGroup (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance intrinsicBalanceInstance2 : NormedSpace ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace
local instance intrinsicBalanceInstance3 : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance intrinsicBalanceInstance4 : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- The smooth scalar and endomorphism representatives satisfy the intrinsic
alignment and divergence equations at the center of a regular chart. -/
theorem intrinsic_balances_of_glued_chart (g : SmoothMetric M) (p : M)
    (f : M → ℝ) (P : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hf : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ f p)
    (hP : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) y (P y)) p)
    (Ω : TopologicalSpace.Opens Plane) (hp : extChartAt model p p ∈ Ω)
    (htarget : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (v : Plane → ℝ) (C : Plane → Plane →L[ℝ] Plane)
    (hbal : HasChartProjectionBalances g p Ω v C)
    (hsf : ContDiffOn ℝ ∞ (f ∘ (extChartAt model p).symm) Ω)
    (hsP : ContDiffOn ℝ ∞ (endomorphismCoordinate p P) Ω)
    (hv : f ∘ (extChartAt model p).symm =ᵐ[volume.restrict (Ω : Set Plane)] v)
    (hC : endomorphismCoordinate p P =ᵐ[volume.restrict (Ω : Set Plane)] C) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    P p (gradient f p) = gradient f p ∧ endomorphismDivergence P p = -(P p (gradient f p)) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨G,H,hvi,hGi,hCi,hHi,hwv,hwC,hfiber,halign,hdiv,_⟩ := hbal
  obtain ⟨_,ha,hb⟩ := pointwise_balances_of_smooth_ae_weak_coordinate_balances g p htarget
    v G C H hvi.locallyIntegrableOn hGi.locallyIntegrableOn hCi.locallyIntegrableOn
    hHi.locallyIntegrableOn hwv hwC hfiber halign hdiv _ _ hsf hsP hv hC
  let c := extChartAt model p
  let z := c p
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hz : z ∈ c.target := htarget hp
  have hinv : c.symm z = p := c.left_inv (mem_extChartAt_source p)
  have heq : chartScalarLocalization p f =ᶠ[𝓝 z] f ∘ c.symm := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
    dsimp only [chartScalarLocalization, Function.comp_apply]
    exact Subtype.val_injective.extend_apply _ _ ⟨w, hw⟩
  have hg := gradient_eq_canonicalMetricGradient g p f hz
    (hinv.symm ▸ hf.mdifferentiableAt (by simp))
  have hD := endomorphismDivergence_coordinate_formula g p P hz
    (hinv.symm ▸ hP.mdifferentiableAt (by simp))
  dsimp only at hg hD
  change τ.continuousLinearMapAt ℝ (c.symm z) (gradient f (c.symm z)) = _ at hg
  change τ.continuousLinearMapAt ℝ (c.symm z) (endomorphismDivergence P (c.symm z)) = _ at hD
  rw [hinv, heq.fderiv_eq] at hg
  rw [hinv] at hD
  have hbase : p ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hcomp (w : TangentSpace model p) :
      endomorphismCoordinate p P z (τ.continuousLinearMapAt ℝ p w) =
        τ.continuousLinearMapAt ℝ p (P p w) := by
    change τ.continuousLinearMapAt ℝ (c.symm z)
      (P (c.symm z) (τ.symmL ℝ (c.symm z) (τ.continuousLinearMapAt ℝ p w))) = _
    rw [hinv, τ.symmL_continuousLinearMapAt hbase]
  have ha' := ha z hp
  have hb' := hb z hp
  rw [← hg, hcomp] at ha' hb'
  refine ⟨?_, ?_⟩ <;> apply (τ.continuousLinearEquivAt ℝ p hbase).injective
  · simpa only [τ.coe_continuousLinearEquivAt_eq hbase] using ha'
  · rw [map_neg]
    simpa only [τ.coe_continuousLinearEquivAt_eq hbase] using hD.trans hb'

end
end CriticalPoint
