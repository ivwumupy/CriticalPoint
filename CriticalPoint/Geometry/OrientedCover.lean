module

public import CriticalPoint.RevisedStatements
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-! Orientation of deck transformations in the Euclidean covering of §5.4. -/

public section
open Filter Set
open scoped Manifold ContDiff Topology

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  {p : Plane → M}

private theorem chart_localDiffeomorphAt {c : OpenPartialHomeomorph M Plane}
    (hc : c ∈ IsManifold.maximalAtlas model ∞ M) {m : M} (hm : m ∈ c.source) :
    IsLocalDiffeomorphAt model model ∞ c m := by
  let C : PartialDiffeomorph model model M Plane ∞ :=
    { c.toPartialEquiv with
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hc
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hc }
  exact C.isLocalDiffeomorphAt model model ∞ hm

private theorem coord_det_ne_zero {F : Plane → Plane} {x : Plane}
    (h : IsLocalDiffeomorphAt model model ∞ F x) :
    (fderiv ℝ F x).toLinearMap.det ≠ 0 := by
  let e := h.mfderivToContinuousLinearEquiv (by simp)
  have he : (mfderiv model model F x).toLinearMap.det ≠ 0 := e.toLinearEquiv.isUnit_det'.ne_zero
  rwa [mfderiv_eq_fderiv] at he

/-- The determinant of a deck transformation of an oriented plane covering is
positive. The sign of the covering projection in an oriented chart is locally
constant on the plane, hence equal at the two lifts of each base point. -/
theorem det_fderiv_pos_of_oriented_deck (hor : SurfaceOrientable M)
    (hp : IsLocalDiffeomorph model model ∞ p) {f : Plane → Plane}
    (hf : Differentiable ℝ f) (hdeck : ∀ x, p (f x) = p x) (x : Plane) :
    0 < (fderiv ℝ f x).toLinearMap.det := by
  classical
  obtain ⟨A, hA, hcover, htrans⟩ := hor
  choose c hc hsource using fun z : Plane ↦ hcover (p z)
  let J (d : OpenPartialHomeomorph M Plane) (z : Plane) :=
    (fderiv ℝ (d ∘ p) z).toLinearMap.det
  have hlocal (d) (hd : d ∈ A) (z : Plane) (hz : p z ∈ d.source) :
      IsLocalDiffeomorphAt model model ∞ (d ∘ p) z :=
    (hp z).comp model Plane (chart_localDiffeomorphAt (hA hd) hz)
  have hsign (d) (hd : d ∈ A) (z : Plane) (hz : p z ∈ d.source) :
      0 < J (c z) z ↔ 0 < J d z := by
    let e := c z
    have he : p z ∈ e.source := hsource z
    have htrans' : DifferentiableAt ℝ (d ∘ e.symm) (e (p z)) := by
      have hd' := contMDiffAt_of_mem_maximalAtlas (hA hd) hz
      have he' := contMDiffAt_symm_of_mem_maximalAtlas (hA (hc z)) (e.map_source he)
      rw [← e.left_inv he] at hd'
      exact (hd'.comp _ he').contDiffAt.differentiableAt (by simp)
    have heq : (d ∘ e.symm) ∘ (e ∘ p) =ᶠ[𝓝 z] d ∘ p := by
      filter_upwards [(hp.isLocalHomeomorph.continuous.continuousAt
        (e.open_source.mem_nhds he))] with y hy
      simp only [Function.comp_apply, e.left_inv hy]
    have hchain := heq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp (g := d ∘ e.symm) (f := e ∘ p) z htrans'
      ((hlocal e (hc z) z he).contMDiffAt.contDiffAt.differentiableAt
      (by simp))] at hchain
    have hdet := congrArg (fun L : Plane →L[ℝ] Plane ↦ L.toLinearMap.det) hchain
    change ((fderiv ℝ (d ∘ e.symm) (e (p z))).toLinearMap.comp
      (fderiv ℝ (e ∘ p) z).toLinearMap).det = J d z at hdet
    rw [LinearMap.det_comp] at hdet
    rw [← hdet, mul_pos_iff_of_pos_left (htrans e (hc z) d hd (p z) ⟨he,hz⟩)]
  let pos (z : Plane) : Prop := 0 < J (c z) z
  have hconst : IsLocallyConstant pos := by
    apply (IsLocallyConstant.iff_eventually_eq pos).mpr
    intro z
    let d := c z
    have hs := hlocal d (hc z) z (hsource z)
    have hne : J d z ≠ 0 := coord_det_ne_zero hs
    have hcon : ContinuousAt (J d) z :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        (hs.contMDiffAt.contDiffAt.continuousAt_fderiv (by simp))
    have hnb := hp.isLocalHomeomorph.continuous.continuousAt
      (d.open_source.mem_nhds (hsource z))
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · filter_upwards [hnb, hcon.eventually_lt continuousAt_const hneg] with y hy hy'
      exact propext ((hsign d (hc z) y hy).trans (iff_of_false hy'.not_gt hneg.not_gt))
    · filter_upwards [hnb, continuousAt_const.eventually_lt hcon hpos] with y hy hy'
      exact propext ((hsign d (hc z) y hy).trans (iff_of_true hy' hpos))
  let d := c x
  have hfx : p (f x) ∈ d.source := hdeck x ▸ hsource x
  have heq : ((d ∘ p) ∘ f) = d ∘ p := funext fun z ↦ congrArg d (hdeck z)
  have hchain := congrArg (fun F : Plane → Plane ↦ fderiv ℝ F x) heq
  change fderiv ℝ ((d ∘ p) ∘ f) x = fderiv ℝ (d ∘ p) x at hchain
  rw [fderiv_comp _ ((hlocal d (hc x) _ hfx).contMDiffAt.contDiffAt.differentiableAt
    (by simp)) (hf x)] at hchain
  have hdet := congrArg (fun L : Plane →L[ℝ] Plane ↦ L.toLinearMap.det) hchain
  change ((fderiv ℝ (d ∘ p) (f x)).toLinearMap.comp
    (fderiv ℝ f x).toLinearMap).det = J d x at hdet
  rw [LinearMap.det_comp] at hdet
  change J d (f x) * _ = J d x at hdet
  have hiff : 0 < J d x ↔ 0 < J d (f x) :=
    (Iff.of_eq (hconst.apply_eq_of_preconnectedSpace x (f x))).trans
      (hsign d (hc x) (f x) hfx)
  have hne := coord_det_ne_zero (hlocal d (hc x) x (hsource x))
  change J d x ≠ 0 at hne
  by_cases h : 0 < J d x
  · exact pos_of_mul_pos_right (hdet.symm ▸ h) (le_of_lt (hiff.mp h))
  · have hn : J d x < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
    exact pos_of_mul_neg_right (hdet.symm ▸ hn) (le_of_not_gt (mt hiff.mpr h))

end CriticalPoint
