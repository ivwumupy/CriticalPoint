module

public import CriticalPoint.Geometry.KillingRemovable
public import CriticalPoint.Defs
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Separation.Connected

/-! Removal of isolated points of a conformal parametrization of surfaces. -/

public section
open Complex Filter Set Metric
open scoped Topology ContDiff ComplexConjugate
namespace CriticalPoint

private theorem punctured_disk_preconnected (p : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball p r \ {p}) := by
  let c := OpenPartialHomeomorph.univBall p r
  have hs : c.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : c.target = ball p r := OpenPartialHomeomorph.univBall_target _ hr
  have hi : Function.Injective c := fun _ _ h ↦ c.injOn (hs ▸ trivial) (hs ▸ trivial) h
  have hfin := (finite_singleton p).preimage hi.injOn
  have hrank : 1 < Module.rank ℝ ℂ := by rw [← Module.finrank_eq_rank]; norm_num
  have h := (hfin.countable.isConnected_compl_of_one_lt_rank hrank).isPreconnected.image c
    (OpenPartialHomeomorph.continuous_univBall p r).continuousOn
  convert h using 1
  have hR : range c = ball p r := by
    rw [← ht, ← c.image_source_eq_target, hs, image_univ]
  ext y
  constructor
  · rintro ⟨hy, hp⟩
    obtain ⟨x, rfl⟩ := hR.symm ▸ hy
    exact ⟨x, hp, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hR ▸ mem_range_self x, hx⟩

/-- A continuous extension over the center of a punctured disk of a smooth
conformal map is smooth there, for either choice of local orientation. -/
theorem contDiffAt_of_conformal_punctured_disk {f : ℂ → ℂ} {p : ℂ} {r : ℝ}
    (hr : 0 < r) (hcont : ContinuousAt f p)
    (hs : ContDiffOn ℝ 1 f (ball p r \ {p}))
    (hf : ∀ z ∈ ball p r \ {p}, IsConformalMap (fderiv ℝ f z)) :
    ContDiffAt ℝ ∞ f p := by
  let U := ball p r \ {p}
  have hopen : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  let D := fderiv ℝ f
  have hDI (z : ℂ) (hz : z ∈ U) : D z I = I * D z 1 ∨ D z I = -(I * D z 1) := by
    rcases (hf z hz).is_complex_or_conj_linear with ⟨L,hL⟩ | ⟨L,hL⟩
    · left
      change fderiv ℝ f z I = I * fderiv ℝ f z 1
      rw [← hL]
      simpa using L.map_smul I (1 : ℂ)
    · right
      have h₁ := DFunLike.congr_fun hL (1 : ℂ)
      have hI := DFunLike.congr_fun hL I
      simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_one, conj_I, map_neg] at h₁ hI
      have h := L.map_smul I (1 : ℂ)
      simp only [smul_eq_mul, mul_one] at h
      change fderiv ℝ f z I = -(I * fderiv ℝ f z 1)
      rw [← h₁, ← h]
      simpa using (congrArg Neg.neg hI).symm
  have hn (z : ℂ) (hz : z ∈ U) : D z 1 ≠ 0 := by
    obtain ⟨c, hc, L, he⟩ := hf z hz
    change fderiv ℝ f z 1 ≠ 0
    rw [he]
    change c • L 1 ≠ 0
    exact smul_ne_zero hc (by simpa using L.injective.ne (one_ne_zero : (1 : ℂ) ≠ 0))
  let F (z : ℂ) := D z I / D z 1
  have hcD (u : ℂ) : ContinuousOn (fun z ↦ D z u) U := by
    intro z hz
    exact ((hs.contDiffAt (hopen.mem_nhds hz)).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const |>.continuousWithinAt
  have hrange : F '' U ⊆ {I, -I} := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hDI z hz with h | h
    · exact Or.inl (by simp [F, h, hn z hz])
    · exact Or.inr ((div_eq_iff (hn z hz)).mpr (by simpa using h))
  have hconn := (punctured_disk_preconnected p hr).image F ((hcD I).div (hcD 1) hn)
  have hsub : (F '' U).Subsingleton := by
    by_contra hs'
    exact (hconn.infinite_of_nontrivial (not_subsingleton_iff.mp hs'))
      (((finite_singleton (-I)).insert I).subset hrange)
  have hex : (∀ z ∈ U, F z = I) ∨ ∀ z ∈ U, F z = -I := by
    by_cases h : ∃ z ∈ U, F z = I
    · obtain ⟨z, hz, he⟩ := h
      exact Or.inl fun w hw ↦ (hsub (mem_image_of_mem _ hw) (mem_image_of_mem _ hz)).trans he
    · exact Or.inr fun z hz ↦ (hrange (mem_image_of_mem _ hz)).resolve_left (fun h' ↦ h ⟨z,hz,h'⟩)
  have hcr (z : ℂ) (hz : z ∈ U) (w : ℂ) (h : F z = w) : D z I = w * D z 1 :=
    (div_eq_iff (hn z hz)).mp h
  have hrem {g : ℂ → ℂ} (h₁ : ContinuousAt g p) (h₂ : DifferentiableOn ℂ g U) :
      ContDiffAt ℝ ∞ g p := by
    have hall := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds p hr)).mp ⟨h₂,h₁⟩
    exact ((hall.contDiffOn isOpen_ball).restrict_scalars ℝ).contDiffAt (ball_mem_nhds p hr)
  rcases hex with h | h
  · apply hrem hcont
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    exact differentiableAt_complex_iff_differentiableAt_real.mpr
      ⟨(hs.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp), hcr z hz I (h z hz)⟩
  · have hanti : ContDiffAt ℝ ∞ (conj ∘ f) p := by
      apply hrem (continuous_conj.continuousAt.comp hcont)
      intro z hz
      have hd := (hs.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
      apply DifferentiableAt.differentiableWithinAt
      apply differentiableAt_complex_iff_differentiableAt_real.mpr
      refine ⟨conjCLE.differentiableAt.comp _ hd, ?_⟩
      change fderiv ℝ (conjCLE ∘ f) z I = I • fderiv ℝ (conjCLE ∘ f) z 1
      rw [fderiv_comp _ conjCLE.differentiableAt hd, conjCLE.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
        smul_eq_mul]
      change conj (D z I) = I * conj (D z 1)
      rw [hcr z hz (-I) (h z hz), map_mul, map_neg, conj_I, neg_neg]
    simpa [Function.comp_def] using conjCLE.contDiff.contDiffAt.comp p hanti

open scoped Manifold

/-- Remove a puncture in smooth complex coordinates on two real surfaces.
The coordinate changes only need their smoothness at the two centers. -/
theorem contMDiffAt_of_punctured_conformal_chart {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace Plane M] [ChartedSpace Plane N]
    {f : M → N} {x : M} (hf : ContinuousAt f x)
    (c : OpenPartialHomeomorph M ℂ) (d : OpenPartialHomeomorph N ℂ)
    (hx : x ∈ c.source) (hy : f x ∈ d.source)
    (hc : ContMDiffAt model 𝓘(ℝ, ℂ) ∞ c x)
    (hd : ContMDiffAt 𝓘(ℝ, ℂ) model ∞ d.symm (d (f x)))
    {r : ℝ} (hr : 0 < r)
    (hs : ContDiffOn ℝ 1 (d ∘ f ∘ c.symm) (ball (c x) r \ {c x}))
    (hconf : ∀ z ∈ ball (c x) r \ {c x}, IsConformalMap (fderiv ℝ (d ∘ f ∘ c.symm) z)) :
    ContMDiffAt model model ∞ f x := by
  let F := d ∘ f ∘ c.symm
  have h₀ : ContinuousAt F (c x) := by
    have hh := (d.continuousAt hy).comp hf
    rw [← c.left_inv hx] at hh
    exact hh.comp (c.continuousAt_symm (c.map_source hx))
  have hF := (contDiffAt_of_conformal_punctured_disk hr h₀ hs hconf).contMDiffAt
  have hval : F (c x) = d (f x) := by simp [F, c.left_inv hx]
  rw [← hval] at hd
  apply (hd.comp x (hF.comp x hc)).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx, hf (d.open_source.mem_nhds hy)] with m hm hm'
  simp only [Function.comp_apply, F, c.left_inv hm, d.left_inv hm']

end CriticalPoint
