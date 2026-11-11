module

public import CriticalPoint.Geometry.ConformalEndExtension
public import CriticalPoint.Analysis.RemovableConformalMap
import Mathlib.Tactic

/-! Smooth extension of a conformal diffeomorphism over finitely many ends. -/

public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace CriticalPoint

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace Plane M] [ChartedSpace Plane N]

private theorem regular_chart_smooth
    (F : M → N) (c : PartialDiffeomorph model 𝓘(ℝ, ℂ) M ℂ ∞)
    (d : PartialDiffeomorph model 𝓘(ℝ, ℂ) N ℂ ∞) {z : ℂ}
    (hz : z ∈ c.target) (hd : F (c.symm z) ∈ d.source)
    (hf : ContMDiffAt model model ∞ F (c.symm z)) :
    ContDiffAt ℝ ∞ (d ∘ F ∘ c.symm) z := by
  exact (((d.contMDiffOn _ hd).contMDiffAt (d.open_source.mem_nhds hd)).comp z
    (hf.comp z ((c.symm.contMDiffOn _ hz).contMDiffAt (c.open_target.mem_nhds hz)))).contDiffAt

private theorem smooth_at_finite_end
    (U : Set M) (hU : Uᶜ.Finite) (F : M → N) (hF : Continuous F) (x : M)
    (hs : ∀ u ∈ U, ContMDiffAt model model ∞ F u)
    (c : PartialDiffeomorph model 𝓘(ℝ, ℂ) M ℂ ∞)
    (d : PartialDiffeomorph model 𝓘(ℝ, ℂ) N ℂ ∞)
    (hx : x ∈ c.source) (hy : F x ∈ d.source)
    (hconf : ∀ w ∈ c.target, c.symm w ∈ U → F (c.symm w) ∈ d.source →
      IsConformalMap (fderiv ℝ (d ∘ F ∘ c.symm) w)) :
    ContMDiffAt model model ∞ F x := by
  have hx' := c.map_source hx
  have hcont := c.symm.contMDiffOn.continuousOn.continuousAt (c.open_target.mem_nhds hx')
  have hcx : c.symm (c x) = x := c.left_inv hx
  have hdy : F (c.symm (c x)) ∈ d.source := by rw [hcx]; exact hy
  have hcomp : ContinuousAt (F ∘ c.symm) (c x) := hF.continuousAt.comp hcont
  have he := hcomp (d.open_source.mem_nhds hdy)
  let E := (c '' Uᶜ) \ {c x}
  have havoid := ((hU.image c).sdiff (t := {c x})).isClosed.compl_mem_nhds
    (show c x ∉ E by simp [E])
  have hfc : ContinuousAt (d ∘ F ∘ c.symm) (c x) :=
    ContinuousAt.comp (f := F ∘ c.symm) (g := (d : N → ℂ))
      (d.contMDiffOn.continuousOn.continuousAt (d.open_source.mem_nhds hdy)) hcomp
  have hl := contDiffAt_of_conformal_punctured_nhds (f := d ∘ F ∘ c.symm) hfc (by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (c.open_target.mem_nhds hx'),
      mem_nhdsWithin_of_mem_nhds he, mem_nhdsWithin_of_mem_nhds havoid,
      (self_mem_nhdsWithin : {c x}ᶜ ∈ 𝓝[≠] (c x))] with w hw hwd hwe hwne
    have hwU : c.symm w ∈ U := by
      by_contra h
      exact hwe ⟨⟨c.symm w, h, c.right_inv hw⟩, hwne⟩
    exact ⟨(regular_chart_smooth F c d hw hwd (hs _ hwU)).of_le (by simp),
      hconf w hw hwU hwd⟩)
  exact contMDiffAt_of_complex_coordinates c.toOpenPartialHomeomorph d.toOpenPartialHomeomorph
    F hx hy ((c.contMDiffOn _ hx).contMDiffAt (c.open_source.mem_nhds hx))
    ((d.symm.contMDiffOn _ (d.map_source hy)).contMDiffAt (d.open_target.mem_nhds (d.map_source hy)))
    hF.continuousAt hl

/-- A homeomorphism of surfaces that is a diffeomorphism off finitely many
points extends as a diffeomorphism if its derivative in the indicated smooth
complex coordinates is conformal at the ordinary points. -/
theorem diffeomorph_of_conformal_finite_ends
    (F : M ≃ₜ N) (U : Set M) (hU : Uᶜ.Finite)
    (hs : ∀ x ∈ U, ContMDiffAt model model ∞ F x ∧
      ContMDiffAt model model ∞ F.symm (F x))
    (hcharts : ∀ x : M, ∃ (c : PartialDiffeomorph model 𝓘(ℝ, ℂ) M ℂ ∞)
        (d : PartialDiffeomorph model 𝓘(ℝ, ℂ) N ℂ ∞),
      x ∈ c.source ∧ F x ∈ d.source ∧
      ∀ w ∈ c.target, c.symm w ∈ U → F (c.symm w) ∈ d.source →
        IsConformalMap (fderiv ℝ (d ∘ F ∘ c.symm) w)) :
    ∃ G : Diffeomorph model model M N ∞, (G : M → N) = F := by
  let V := F.symm ⁻¹' U
  have hV : Vᶜ.Finite := hU.preimage F.symm.injective.injOn
  have hback (y : N) (hy : y ∈ V) : ContMDiffAt model model ∞ F.symm y := by
    simpa only [F.apply_symm_apply] using (hs (F.symm y) hy).2
  refine ⟨{ toEquiv := F.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }, rfl⟩
  · intro x
    obtain ⟨c, d, hx, hy, h⟩ := hcharts x
    exact smooth_at_finite_end U hU F F.continuous x (fun a ha ↦ (hs a ha).1) c d hx hy h
  · intro y
    obtain ⟨c, d, hx, hy, h⟩ := hcharts (F.symm y)
    rw [F.apply_symm_apply] at hy
    refine smooth_at_finite_end V hV F.symm F.symm.continuous y hback d c hy hx ?_
    intro z hz hu hc
    let u := F.symm (d.symm z)
    have hFu : F u = d.symm z := F.apply_symm_apply _
    have hcu : c.symm (c u) = u := c.left_inv hc
    have hd' : F (c.symm (c u)) ∈ d.source := by rw [hcu, hFu]; exact d.map_target hz
    have hdF : ContMDiffAt model model ∞ F (c.symm (c u)) := by rw [hcu]; exact (hs u hu).1
    have hinv := regular_chart_smooth F.symm d c hz hc (hback _ hu)
    have hfor := regular_chart_smooth F c d (c.map_source hc) hd' hdF
    have hconf := h (c u) (c.map_source hc) (by rw [hcu]; exact hu) hd'
    apply isConformalMap_fderiv_of_right_inverse (f := d ∘ F ∘ c.symm)
      (h := c ∘ F.symm ∘ d.symm) (hfor.differentiableAt (by simp))
      (hinv.differentiableAt (by simp)) _ hconf
    have hdc := d.symm.contMDiffOn.continuousOn.continuousAt (d.open_target.mem_nhds hz)
    have hU' := (F.symm.continuous.continuousAt.comp hdc) (c.open_source.mem_nhds hc)
    filter_upwards [hU', d.open_target.mem_nhds hz] with w hw hw'
    have hc' : c.symm (c (F.symm (d.symm w))) = F.symm (d.symm w) := c.left_inv hw
    have hd' : d (d.symm w) = w := d.right_inv hw'
    change d (F (c.symm (c (F.symm (d.symm w))))) = w
    rw [hc', F.apply_symm_apply, hd']

end CriticalPoint
