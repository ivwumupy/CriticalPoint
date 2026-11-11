module

public import CriticalPoint.Analysis.WeakLogEndSystem
import CriticalPoint.Analysis.PlanarDivergenceMollification
import CriticalPoint.Analysis.MollifierL2Convergence
import CriticalPoint.Analysis.PlanarWirtingerEnergy
import CriticalPoint.Analysis.PlanarWeakGradientL2Closure
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic

/-! Compactly supported weak solutions of the planar Wirtinger equation with
square-integrable forcing have square-integrable gradients. -/

public section
noncomputable section
open MeasureTheory Set Metric ContinuousLinearMap Filter
open scoped Convolution Topology ContDiff
namespace CriticalPoint

private theorem compact_L2_integrable {u : ℂ → ℝ} (hu : MemLp u 2 volume)
    (hc : HasCompactSupport u) : Integrable u := by
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport u)).mp
  exact (hu.locallyIntegrable (by norm_num)).integrableOn_isCompact hc

private noncomputable abbrev smoothingRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem smoothingRadius_pos (n : ℕ) : 0 < smoothingRadius n := by
  dsimp only [smoothingRadius]
  positivity

private noncomputable def smoothingBump (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨smoothingRadius n / 2, smoothingRadius n, half_pos (smoothingRadius_pos n),
    half_lt_self (smoothingRadius_pos n)⟩

private noncomputable abbrev κ (n : ℕ) : ℂ → ℝ := (smoothingBump n).normed volume

private noncomputable abbrev smooth (u : ℂ → ℝ) (n : ℕ) := u ⋆[lsmul ℝ ℝ, volume] κ n

private theorem smooth_regular {u : ℂ → ℝ} (hu : MemLp u 2 volume) (n : ℕ) :
    ContDiff ℝ ∞ (smooth u n) :=
  (smoothingBump n).hasCompactSupport_normed.contDiff_convolution_right _
    (hu.locallyIntegrable (by norm_num)) (smoothingBump n).contDiff_normed

private theorem smooth_compact {u : ℂ → ℝ} (hc : HasCompactSupport u) (n : ℕ) :
    HasCompactSupport (smooth u n) :=
  hc.convolution _ (smoothingBump n).hasCompactSupport_normed

private theorem smooth_memLp {u : ℂ → ℝ} (hu : MemLp u 2 volume)
    (hc : HasCompactSupport u) (n : ℕ) : MemLp (smooth u n) 2 volume :=
  (smooth_regular hu n).continuous.memLp_of_hasCompactSupport (smooth_compact hc n)

private theorem smooth_tendsto {u : ℂ → ℝ} (hu : MemLp u 2 volume)
    (hc : HasCompactSupport u) : Tendsto (fun n ↦ eLpNorm (smooth u n - u) 2 volume)
      atTop (𝓝 0) := by
  have he (n : ℕ) : smooth u n = κ n ⋆[lsmul ℝ ℝ, volume] u :=
    convolution_symm (lsmul ℝ ℝ) (by ext; simp)
  simp_rw [he]
  apply tendsto_eLpNorm_convolution_two_of_compact (compact_L2_integrable hu hc) hu
    (fun n ↦ ((smoothingBump n).contDiff_normed (n := ⊤)).continuous)
    (fun n ↦ (smoothingBump n).hasCompactSupport_normed)
    (fun n ↦ (smoothingBump n).nonneg_normed)
    (fun n ↦ (smoothingBump n).integral_normed)
    (fun n ↦ (smoothingBump n).tsupport_normed_eq.le) smoothingRadius_pos
    tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  exact he n ▸ smooth_memLp hu hc n

private theorem smooth_sq_bound {u : ℂ → ℝ} (hu : MemLp u 2 volume) (hc : HasCompactSupport u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∫ z, (smooth u n z)^2 ≤ B := by
  let v (n : ℕ) := (smooth_memLp hu hc n).toLp (smooth u n)
  have ht : Tendsto v atTop (𝓝 (hu.toLp u)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr (smooth_tendsto hu hc)
  let B := inner ℝ (hu.toLp u) (hu.toLp u) + 1
  refine ⟨B, add_nonneg real_inner_self_nonneg zero_le_one, ?_⟩
  have hb : ∀ᶠ n in atTop, inner ℝ (v n) (v n) < B :=
    (ht.inner (𝕜 := ℝ) ht).eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hb] with n hn
  apply le_trans _ hn.le
  apply Eq.le
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(smooth_memLp hu hc n).coeFn_toLp] with z hz
  change _ = inner ℝ ((smooth_memLp hu hc n).toLp _ z) ((smooth_memLp hu hc n).toLp _ z)
  simp [hz, sq]

private theorem smooth_row {f g s : ℂ → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hc : HasCompactSupport f) (hd : HasCompactSupport g)
    (hrow : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤,
      (∫ y, f y * fderiv ℝ (ψ : ℂ → ℝ) y 1 + g y * fderiv ℝ (ψ : ℂ → ℝ) y Complex.I) =
        -(∫ y, s y * ψ y)) (n : ℕ) (z : ℂ) :
    fderiv ℝ (smooth f n) z 1 + fderiv ℝ (smooth g n) z Complex.I = smooth s n z :=
  planar_divergence_convolution (compact_L2_integrable hf hc) (compact_L2_integrable hg hd) hrow
    (smoothingBump n).contDiff_normed (smoothingBump n).hasCompactSupport_normed z

private theorem smooth_negative_row {f g t : ℂ → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hc : HasCompactSupport f) (hd : HasCompactSupport g)
    (hrow : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤,
      (∫ y, g y * fderiv ℝ (ψ : ℂ → ℝ) y 1 - f y * fderiv ℝ (ψ : ℂ → ℝ) y Complex.I) =
        -(∫ y, t y * ψ y)) (n : ℕ) (z : ℂ) :
    fderiv ℝ (smooth g n) z 1 - fderiv ℝ (smooth f n) z Complex.I = smooth t n z := by
  have h := smooth_row hg hf.neg hd hc.neg (s := t)
    (fun ψ ↦ by simpa only [Pi.neg_apply, neg_mul, sub_eq_add_neg] using hrow ψ) n z
  have he : smooth (-f) n = -smooth f n := by
    funext x
    simp [smooth, convolution_lsmul, integral_neg]
  simpa only [he, fderiv_neg, neg_apply, sub_eq_add_neg] using h

/-- Ellipticity of the two distributional Wirtinger rows on the plane.
Mollification preserves both rows. Their square integrals therefore control
all the directional derivatives, uniformly as the mollifier shrinks. -/
theorem exists_weak_gradients_of_planar_wirtinger {f g s t : ℂ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hs : MemLp s 2 volume) (ht : MemLp t 2 volume)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hsc : HasCompactSupport s) (htc : HasCompactSupport t)
    (hrow₁ : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤,
      (∫ y, f y * fderiv ℝ (ψ : ℂ → ℝ) y 1 + g y * fderiv ℝ (ψ : ℂ → ℝ) y Complex.I) =
        -(∫ y, s y * ψ y))
    (hrow₂ : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤,
      (∫ y, g y * fderiv ℝ (ψ : ℂ → ℝ) y 1 - f y * fderiv ℝ (ψ : ℂ → ℝ) y Complex.I) =
        -(∫ y, t y * ψ y)) :
    ∃ A B : ℂ → ℂ, MemLp A 2 volume ∧ MemLp B 2 volume ∧
      HasLogEndWeakGradient ⊤ f A ∧ HasLogEndWeakGradient ⊤ g B := by
  obtain ⟨C, _, hC⟩ := smooth_sq_bound hs hsc
  obtain ⟨D, _, hD⟩ := smooth_sq_bound ht htc
  have hb (v : ℂ) : ∀ᶠ n in atTop,
      (∫ z, (fderiv ℝ (smooth f n) z v)^2) ≤ (C + D) * ‖v‖^2 ∧
      (∫ z, (fderiv ℝ (smooth g n) z v)^2) ≤ (C + D) * ‖v‖^2 := by
    filter_upwards [hC,hD] with n hn hm
    have H := integral_directional_sq_le_wirtinger_energy (smooth_regular hf n)
      (smooth_regular hg n) (smooth_compact hfc n) (smooth_compact hgc n) v
    dsimp only at H
    simp_rw [smooth_row hf hg hfc hgc hrow₁, smooth_negative_row hf hg hfc hgc hrow₂] at H
    have h := (mul_le_mul_of_nonneg_left (add_le_add hn hm) (sq_nonneg ‖v‖)).trans_eq
      (mul_comm _ _)
    exact ⟨H.1.trans h, H.2.trans h⟩
  obtain ⟨A, hA, ha⟩ := exists_planar_weak_gradient_of_L2_limit (smooth_regular hf)
    (smooth_compact hfc) hf (smooth_tendsto hf hfc) (fun v ↦ (hb v).mono (fun _ h ↦ h.1))
  obtain ⟨B, hB, hbg⟩ := exists_planar_weak_gradient_of_L2_limit (smooth_regular hg)
    (smooth_compact hgc) hg (smooth_tendsto hg hgc) (fun v ↦ (hb v).mono (fun _ h ↦ h.2))
  exact ⟨A, B, hA, hB, ha, hbg⟩

end CriticalPoint
