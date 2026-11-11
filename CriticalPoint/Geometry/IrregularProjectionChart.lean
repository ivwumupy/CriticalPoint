module

public import CriticalPoint.Asymptotics.RigidityWithoutRegularity
public import CriticalPoint.Geometry.WeakProjectionRigidity
import CriticalPoint.Analysis.ChartSmoothRepresentatives
import Mathlib.Tactic

/-! Transfer regularity at an isothermal center to the intrinsic weak limit. -/

public section
open Bundle MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- If the weak limit is singular at a surface point, its shifted logarithm and
projection components are singular at the corresponding isothermal center. -/
theorem not_isRegularProjectionCenter_of_not_isRegularProjectionPoint
    {v₀ : M → ℝ} {Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x}
    {x p : M} (hirr : ¬ IsRegularProjectionPoint v₀ Q x)
    (hx : x ∈ (extChartAt model p).source)
    {Ω : TopologicalSpace.Opens Plane} (htarget : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    {v : Plane → ℝ} {C : Plane → Plane →L[ℝ] Plane}
    (hv : EqOn v (v₀ ∘ (extChartAt model p).symm) Ω)
    (hC : C =ᵐ[volume.restrict (Ω : Set Plane)] endomorphismCoordinate p Q)
    (e : OpenPartialHomeomorph Plane ℂ) (σ a b : ℂ → ℝ)
    (hz : extChartAt model p x ∈ e.source) (hsource : e.source ⊆ (Ω : Set Plane))
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (hσ : ContDiffOn ℝ ∞ σ e.target) {B : Set ℂ} (hDt : B ⊆ e.target)
    (hmatrix : ∀ᵐ y ∂volume.restrict B,
      (fderiv ℝ e (e.symm y)).comp ((C (e.symm y)).comp (fderiv ℝ e.symm y)) =
        Complex.reCLM.smulRight (((1 + a y) / 2) • (1 : ℂ) + (b y / 2) • Complex.I) +
          Complex.imCLM.smulRight ((b y / 2) • (1 : ℂ) + ((1 - a y) / 2) • Complex.I)) :
    ¬ IsRegularProjectionCenter B (fun y ↦ v (e.symm y) + σ y) a b (e (extChartAt model p x)) := by
  let z := extChartAt model p x
  intro hregular
  obtain ⟨s, hs, hclosedB, W, α, β, _, hW, hα, hβ, hWae, hαae, hβae⟩ := hregular
  have hballD : ball (e z) s ⊆ B := ball_subset_closedBall.trans hclosedB
  let P : ℂ → ℂ →L[ℝ] ℂ := fun y ↦
    Complex.reCLM.smulRight (((1 + α y) / 2) • (1 : ℂ) + (β y / 2) • Complex.I) +
    Complex.imCLM.smulRight ((β y / 2) • (1 : ℂ) + ((1 - α y) / 2) • Complex.I)
  have hP : ContDiffOn ℝ ∞ P (ball (e z) s) := by
    apply ContDiffOn.add
    · exact contDiffOn_const.smulRight
        ((((contDiffOn_const.add hα).div_const 2).smul contDiffOn_const).add
          ((hβ.div_const 2).smul contDiffOn_const))
    · exact contDiffOn_const.smulRight
        (((hβ.div_const 2).smul contDiffOn_const).add
          (((contDiffOn_const.sub hα).div_const 2).smul contDiffOn_const))
  have hfhat : ContDiffOn ℝ ∞ (fun y ↦ W y - σ y) (ball (e z) s) :=
    hW.sub (hσ.mono (hballD.trans hDt))
  have hfhatEq : (fun y ↦ W y - σ y) =ᵐ[volume.restrict (ball (e z) s)]
      (fun y ↦ v (e.symm y)) := by
    filter_upwards [hWae] with y hy
    rw [hy, add_sub_cancel_right]
  have hPEq : P =ᵐ[volume.restrict (ball (e z) s)]
      (fun y ↦ (fderiv ℝ e (e.symm y)).comp ((C (e.symm y)).comp (fderiv ℝ e.symm y))) := by
    filter_upwards [hαae, hβae, ae_restrict_of_ae_restrict_of_subset hballD hmatrix]
      with y hyα hyβ hym
    dsimp only [P]
    rw [hyα, hyβ]
    exact hym.symm
  obtain ⟨hU, hUne, _hUcompact, _hUclosure, f, Chat, hf, hChat, hfeq, hChateq, _, _⟩ :=
    exists_smooth_representatives_of_conjugate_chart_ae e he hes isOpen_ball
      (nonempty_ball.mpr hs) (by rw [closure_ball (e z) hs.ne']; exact isCompact_closedBall (e z) s)
      (by rw [closure_ball (e z) hs.ne']; exact hclosedB.trans hDt)
      v C (fun y ↦ W y - σ y) P hfhat hP hfhatEq hPEq
  let U := e.source ∩ e ⁻¹' ball (e z) s
  have hsub : U ⊆ (Ω : Set Plane) := inter_subset_left.trans hsource
  apply hirr
  refine ⟨p, ⟨U, hU⟩, hx, ⟨hz, mem_ball_self hs⟩, hsub.trans htarget, f, Chat,
    hf, hChat, hfeq.trans ?_, hChateq.trans (ae_restrict_of_ae_restrict_of_subset hsub hC)⟩
  filter_upwards [ae_restrict_mem hU.measurableSet] with y hy using hv (hsub hy)

end CriticalPoint

