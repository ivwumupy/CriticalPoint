module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Complex.Basic

/-!
# Finite-order freezing of smooth planar coefficients

For a smooth coefficient A on an open planar neighborhood of p, shrinking-ball
rescaling z ↦ A(p+r z) tends uniformly to the frozen value A(p) on the closed
unit ball, and every fixed finite collection of its positive-order derivatives
tends uniformly to zero. The principal theorem supplies one positive radius
threshold working for every smaller positive radius and every order up to N.

This is the coefficient part of the quantitative freezing argument in the local
isothermal-coordinate construction of Section 5 of the source paper. It supplies
uniform small coefficient data for interior elliptic estimates, without assuming
an elliptic solution, regularity, or a noncritical first derivative.

The proof applies the native iterated derivative chain rule on open sets. Each
order k acquires the factor |r|^k. Continuity bounds finitely many derivatives
near p; choosing r below the neighborhood radius and ε divided by their common
bound makes all positive orders uniformly small on the fixed unit ball.
-/

@[expose] public noncomputable section
open Set Metric
open scoped ContDiff Topology

namespace CriticalPoint

private theorem norm_iteratedFDeriv_centered_rescale
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set ℂ} (hU : IsOpen U) {A : ℂ → F}
    (hA : ContDiffOn ℝ ∞ A U) (p : ℂ) (r : ℝ) {z : ℂ}
    (hz : p + r • z ∈ U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y ↦ A (p + r • y)) z‖ ≤
      ‖iteratedFDeriv ℝ k A (p + r • z)‖ * |r| ^ k := by
  let V : Set ℂ := (fun y ↦ p + y) ⁻¹' U
  let L : ℂ →L[ℝ] ℂ := r • ContinuousLinearMap.id ℝ ℂ
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hpre : IsOpen (L ⁻¹' V) := hV.preimage L.continuous
  have hAV : ContDiffOn ℝ ∞ (fun y ↦ A (p + y)) V :=
    hA.comp (contDiffOn_const.add contDiffOn_id) (fun _ hy ↦ hy)
  have hAL : ContDiffOn ℝ ∞ (fun y ↦ A (p + r • y)) (L ⁻¹' V) :=
    hAV.comp L.contDiff.contDiffOn (fun _ hy ↦ hy)
  have heq := L.iteratedFDerivWithin_comp_right hAV hV.uniqueDiffOn hpre.uniqueDiffOn
    (x := z) hz (i := k) (by simp)
  change iteratedFDerivWithin ℝ k (fun y ↦ A (p + r • y)) (L ⁻¹' V) z =
    (iteratedFDerivWithin ℝ k (fun y ↦ A (p + y)) V (L z)).compContinuousLinearMap
      (fun _ ↦ L) at heq
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (n := k) hpre.uniqueDiffOn
      (((hAL z hz).contDiffAt (hpre.mem_nhds hz)).of_le (by simp)) hz,
    iteratedFDerivWithin_eq_iteratedFDeriv (n := k) hV.uniqueDiffOn
      (((hAV (L z) hz).contDiffAt (hV.mem_nhds hz)).of_le (by simp)) hz] at heq
  have hn := (iteratedFDeriv ℝ k (fun y ↦ A (p + y)) (L z)).norm_compContinuousLinearMap_le
    (fun _ : Fin k ↦ L)
  rw [← heq] at hn
  simpa only [L, smul_apply, ContinuousLinearMap.id_apply,
    iteratedFDeriv_comp_add_left, norm_smul, Real.norm_eq_abs,
    ContinuousLinearMap.norm_id, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hn

/-- On any fixed set mapped uniformly into a shrinking neighborhood of a point,
all positive-order derivatives of the normalized wavelength coefficient decay.
The constant normalizers may vary with the center. -/
theorem tendstoUniformlyOn_wavelength_jet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗᵢ[ℝ] ℂ)
    {V : Set ℂ} (hV : IsOpen V) {p : ℂ} (hp : p ∈ V)
    {A : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A V)
    {a : ℕ → ℂ} {r c : ℕ → ℝ} {c₀ : ℝ}
    (hr : Filter.Tendsto r Filter.atTop (𝓝 0)) (hc : Filter.Tendsto c Filter.atTop (𝓝 c₀))
    {K : Set E} (himage : ∀ δ > 0, ∀ᶠ j in Filter.atTop, ∀ x ∈ K,
      a j + r j • e x ∈ Metric.ball p δ) (k : ℕ) (hk : k ≠ 0) :
    TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ k (fun x : E ↦ c j * A (a j + r j • e x)))
      (fun _ ↦ 0) Filter.atTop K := by
  let B := ‖iteratedFDeriv ℝ k A p‖ + 1
  have hcont := ((hA p hp).contDiffAt (hV.mem_nhds hp)).continuousAt_iteratedFDeriv
    (k := k) (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hV.mem_nhds hp) (hcont.norm.eventually (gt_mem_nhds
      (show ‖iteratedFDeriv ℝ k A p‖ < B by dsimp [B]; linarith))))
  have hbound : Filter.Tendsto (fun j ↦ |c j| * (B * |r j| ^ k)) Filter.atTop (𝓝 0) := by
    simpa [zero_pow hk] using hc.abs.mul (Filter.Tendsto.const_mul B (hr.abs.pow k))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [himage δ hδ, hbound.eventually (gt_mem_nhds hε)] with j hj hsmall x hx
  obtain ⟨hmem, hB⟩ := hball (hj x hx)
  let f : ℂ → ℝ := fun y ↦ A (a j + r j • y)
  have hf : ContDiffAt ℝ ∞ (f ∘ e) x := by
    change ContDiffAt ℝ ∞ (A ∘ (fun y : E ↦ a j + r j • e y)) x
    exact ((hA _ hmem).contDiffAt (hV.mem_nhds hmem)).comp x
      ((contDiff_const (c := a j)).add (e.toContinuousLinearEquiv.contDiff.const_smul (r j))).contDiffAt
  rw [dist_eq_norm, zero_sub, norm_neg]
  change ‖iteratedFDeriv ℝ k (fun y ↦ c j • (f ∘ e) y) x‖ < ε
  rw [iteratedFDeriv_const_smul_apply' (hf.of_le (by simp)), norm_smul, Real.norm_eq_abs,
    e.norm_iteratedFDeriv_comp_right]
  exact (mul_le_mul_of_nonneg_left ((norm_iteratedFDeriv_centered_rescale hV hA _ _ hmem k).trans
    (mul_le_mul_of_nonneg_right hB.le (pow_nonneg (abs_nonneg _) _))) (abs_nonneg _)).trans_lt hsmall

/-- Every finite positive-order derivative of a smooth local coefficient becomes
uniformly small on a fixed unit ball after shrinking-ball rescaling. -/
theorem exists_centered_rescale_small_finite_jet
    {U : Set ℂ} (hU : IsOpen U) {p : ℂ} (hp : p ∈ U)
    {A : ℂ → (ℂ →L[ℝ] ℂ)} (hA : ContDiffOn ℝ ∞ A U)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∀ z ∈ closedBall (0 : ℂ) 1, p + r • z ∈ U ∧ ‖A (p + r • z) - A p‖ ≤ ε) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ z ∈ closedBall (0 : ℂ) 1,
        ‖iteratedFDeriv ℝ k (fun y ↦ A (p + r • y)) z‖ ≤ ε := by
  let M : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k A p‖
  have hM : 0 < M := by dsimp only [M]; positivity
  have hjet : ∀ᶠ y in 𝓝 p, ∀ k ∈ Finset.range (N + 1),
      ‖iteratedFDeriv ℝ k A y‖ ≤ M := by
    apply (Filter.eventually_all_finset _).mpr
    intro k hk
    have hc := ((hA p hp).contDiffAt (hU.mem_nhds hp)).continuousAt_iteratedFDeriv
      (k := k) (by simp)
    have hkp : ‖iteratedFDeriv ℝ k A p‖ < M := by
      have hs : ‖iteratedFDeriv ℝ k A p‖ ≤
          ∑ j ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ j A p‖ :=
        Finset.single_le_sum (f := fun j ↦ ‖iteratedFDeriv ℝ j A p‖)
          (fun j _ ↦ norm_nonneg _) hk
      dsimp only [M]
      linarith
    exact (hc.norm.eventually (gt_mem_nhds hkp)).mono fun y hy ↦ hy.le
  have hosc : ∀ᶠ y in 𝓝 p, ‖A y - A p‖ ≤ ε := by
    have hc := ((hA p hp).contDiffAt (hU.mem_nhds hp)).continuousAt
    exact (hc.tendsto.eventually (Metric.ball_mem_nhds (A p) hε)).mono fun y hy ↦
      (show ‖A y - A p‖ < ε from by simpa only [Metric.mem_ball, dist_eq_norm] using hy).le
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hp) (Filter.inter_mem hosc hjet))
  let r₀ : ℝ := min (δ / 2) (min 1 (ε / M))
  have hr₀ : 0 < r₀ := lt_min (half_pos hδ) (lt_min zero_lt_one (div_pos hε hM))
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr hrr
  have hrδ : r < δ := lt_of_le_of_lt (hrr.trans (min_le_left _ _)) (half_lt_self hδ)
  have hr1 : r ≤ 1 := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrε : r * M ≤ ε := (le_div_iff₀ hM).mp
    (hrr.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hzball (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : p + r • z ∈ ball p δ := by
    have hzn : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hzn hr.le).trans_lt (by simpa using hrδ)
  constructor
  · intro z hz
    exact ⟨(hball (hzball z hz)).1, (hball (hzball z hz)).2.1⟩
  · intro k hk hkN z hz
    have hkn : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)
    have hD := (hball (hzball z hz)).2.2 k hkn
    have hpow : r ^ k ≤ r := by
      simpa only [pow_one] using pow_le_pow_of_le_one hr.le hr1 hk
    calc
      ‖iteratedFDeriv ℝ k (fun y ↦ A (p + r • y)) z‖ ≤
          ‖iteratedFDeriv ℝ k A (p + r • z)‖ * |r| ^ k :=
        norm_iteratedFDeriv_centered_rescale hU hA p r (hball (hzball z hz)).1 k
      _ ≤ M * r := by rw [abs_of_pos hr]; gcongr
      _ ≤ ε := by simpa only [mul_comm] using hrε

end CriticalPoint
