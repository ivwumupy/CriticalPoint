module

public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-! Smoothness across an isolated end in conformal coordinates. -/

public section
open Complex Filter Metric Set
open scoped ComplexConjugate ContDiff Topology
namespace CriticalPoint

private theorem conformal_ratio {D : ℂ →L[ℝ] ℂ} (h : IsConformalMap D) :
    D 1 ≠ 0 ∧ (D I / D 1 = I ∨ D I / D 1 = -I) := by
  have h1 : D 1 ≠ 0 := fun he ↦ one_ne_zero (h.injective (he.trans D.map_zero.symm))
  refine ⟨h1, ?_⟩
  rcases h.is_complex_or_conj_linear with ⟨L, hL⟩ | ⟨L, hL⟩
  · left
    rw [div_eq_iff h1, ← hL]
    change L I = I * L 1
    simpa using L.map_smul I (1 : ℂ)
  · right
    have hv (z : ℂ) : D z = L (conj z) := by
      have he := DFunLike.congr_fun hL (conj z)
      simpa using he.symm
    rw [div_eq_iff h1, hv, hv, Complex.conj_I, map_neg, map_one (starRingEnd ℂ)]
    have he : L I = I * L 1 := by simpa using L.map_smul I (1 : ℂ)
    rw [he, neg_mul]

private theorem punctured_ball_preconnected (p : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball p r \ {p}) := by
  let e := OpenPartialHomeomorph.univBall p r
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source p r
  have ht : e.target = ball p r := OpenPartialHomeomorph.univBall_target p hr
  have h₀ : e 0 = p := OpenPartialHomeomorph.univBall_apply_zero p r
  have h := (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected.image e
    (OpenPartialHomeomorph.continuous_univBall p r).continuousOn
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    have hy := e.right_inv (ht ▸ hx)
    exact ⟨e.symm x, fun he ↦ hn ((he ▸ hy).symm.trans h₀), hy⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨ht ▸ e.map_source (hs ▸ mem_univ _), fun he ↦
      hy (e.injOn (hs ▸ mem_univ _) (hs ▸ mem_univ _) (he.trans h₀.symm))⟩

/-- A continuous complex-valued map which is smooth with conformal derivative
in a punctured neighborhood is smooth at the puncture. The conformal maps may
reverse orientation. -/
theorem contDiffAt_of_conformal_punctured_nhds {f : ℂ → ℂ} {p : ℂ}
    (hc : ContinuousAt f p) (hf : ∀ᶠ z in 𝓝[≠] p,
      ContDiffAt ℝ 1 f z ∧ IsConformalMap (fderiv ℝ f z)) :
    ContDiffAt ℝ ∞ f p := by
  obtain ⟨r, hr, hball⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball _).mem_iff.mp hf
  let U := ball p r \ {p}
  let D := fderiv ℝ f
  let q (z : ℂ) := D z I / D z 1
  have hw (z : ℂ) (hz : z ∈ U) := hball hz
  have hq : ContinuousOn q U := by
    intro z hz
    have H := (hw z hz).1.continuousAt_fderiv (by simp)
    exact ((H.clm_apply continuousAt_const).div (H.clm_apply continuousAt_const)
      (conformal_ratio (hw z hz).2).1).continuousWithinAt
  have him := (punctured_ball_preconnected p hr).image q hq
  have hsub : q '' U ⊆ ({I} : Set ℂ) ∪ {-I} := by
    rintro _ ⟨z, hz, rfl⟩
    exact (conformal_ratio (hw z hz).2).2
  have hdis : q '' U ∩ (({I} : Set ℂ) ∩ {-I}) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨_, (rfl : z = I), h⟩
    have h' := congrArg Complex.im (show I = -I from h)
    norm_num at h'
  have hU : U ∈ 𝓝[≠] p := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr))
      self_mem_nhdsWithin
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp him _ _ isClosed_singleton
    isClosed_singleton hsub hdis with h | h
  · have hhol : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ f z := by
      filter_upwards [hU] with z hz
      refine differentiableAt_complex_iff_differentiableAt_real.mpr
        ⟨(hw z hz).1.differentiableAt (by simp), ?_⟩
      exact (div_eq_iff (conformal_ratio (hw z hz).2).1).mp (h ⟨z, hz, rfl⟩)
    exact ((Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      hhol hc).contDiffAt).restrict_scalars ℝ
  · have hhol : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ (conj ∘ f) z := by
      filter_upwards [hU] with z hz
      have hdf := (hw z hz).1.differentiableAt (by simp)
      have he := (div_eq_iff (conformal_ratio (hw z hz).2).1).mp (h ⟨z, hz, rfl⟩)
      change fderiv ℝ f z I = -I * fderiv ℝ f z 1 at he
      refine differentiableAt_complex_iff_differentiableAt_real.mpr
        ⟨conjCLE.differentiableAt.comp z hdf, ?_⟩
      change (fderiv ℝ (conjCLE ∘ f) z) I = I • (fderiv ℝ (conjCLE ∘ f) z) 1
      rw [fderiv_comp _ conjCLE.differentiableAt hdf, conjCLE.fderiv]
      change conj (fderiv ℝ f z I) = I * conj (fderiv ℝ f z 1)
      simp [he]
    have hs : ContDiffAt ℝ ∞ (conj ∘ f) p :=
      ((Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hhol
        (continuous_conj.continuousAt.comp hc)).contDiffAt).restrict_scalars ℝ
    simpa only [Function.comp_def, Complex.conjCLE_apply, Complex.conj_conj] using
      conjCLE.contDiff.contDiffAt.comp p hs

end CriticalPoint
