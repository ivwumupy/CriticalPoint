module

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
public import CriticalPoint.Analysis.LipschitzC1Mollification
public import CriticalPoint.Analysis.PiecewiseC1LipschitzExtension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smooth approximation of finite C1 interval pieces

A real function that is C1 on each of finitely many nondegenerate closed intervals
admits globally smooth approximations on any compact set contained in the interior
of their union. One constant bounds both the values and first derivatives there,
and both converge pointwise everywhere, including at interval endpoints. The
limiting derivative is Lean's totalized `deriv`, also at nondifferentiable corners.
This supplies the scalar approximation for the continuous piecewise C1 weights
in Gu–Yau, `critical-points.pdf`, Proposition 2.2, equation (2.6), pp. 3–4.

First apply `exists_lipschitz_extension_piecewiseC1` to extend the interval pieces,
then `exists_contDiff_approximation_lipschitz` to smooth that extension without
increasing its Lipschitz constant. Equality with the original function on a
neighborhood of the compact set transfers its values and derivatives. Away from
the finite set of endpoints, the original function is C1, giving derivative
convergence there. Compactness and the uniform smoothing error bound the values.

For each endpoint `a` in the compact set, add a rescaled compact smooth profile
`(deriv F a - deriv (g n) a) / (n + 1) * ψ ((n + 1) * (t - a))`, where `ψ` has
value zero and derivative one at zero. These corrections have uniformly bounded
derivatives and values tending uniformly to zero. At each center they correct
the derivative exactly once the other supports have shrunk away; at every other
fixed point their derivatives eventually vanish. No regularity of `F` outside
the union, or differentiability at corners, is required.
-/

public section

open Filter Set Function
open scoped Topology ContDiff BigOperators NNReal

namespace CriticalPoint

private theorem exists_correction_profile :
    ∃ (ψ : ℝ → ℝ) (D : ℝ), 0 ≤ D ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x, ‖ψ x‖ ≤ D) ∧ (∀ x, ‖deriv ψ x‖ ≤ D) ∧
      ψ 0 = 0 ∧ deriv ψ 0 = 1 ∧
      (∀ x, 2 < ‖x‖ → deriv ψ x = 0) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let ψ : ℝ → ℝ := fun x ↦ x * φ x
  have hc : ContDiff ℝ ∞ ψ := contDiff_id.mul φ.contDiff
  have hs : HasCompactSupport ψ := φ.hasCompactSupport.mul_left
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc.continuous
  obtain ⟨C', hC'⟩ := hs.deriv.exists_bound_of_continuous (hc.continuous_deriv (by simp))
  refine ⟨ψ, max 0 (max C C'), le_max_left _ _, hc,
    fun x ↦ (hC x).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun x ↦ (hC' x).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_, ?_, ?_⟩
  · simp [ψ]
  · have hφ : φ 0 = 1 := φ.one_of_mem_closedBall (by simp [φ])
    simpa [ψ, hφ, Pi.mul_def, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).mul ((φ.contDiff : ContDiff ℝ ∞ φ).differentiable (by simp)).differentiableAt.hasDerivAt).deriv
  · intro x hx
    apply deriv_of_notMem_tsupport
    intro h
    have : x ∈ tsupport (φ : ℝ → ℝ) := tsupport_mul_subset_right h
    rw [φ.tsupport_eq] at this
    have : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall, φ] using this
    exact (not_le_of_gt hx) this

private theorem correction_scaling_eventually {x a : ℝ} (h : x ≠ a) :
    ∀ᶠ n : ℕ in atTop, 2 < ‖((n : ℝ) + 1) * (x - a)‖ := by
  have hp : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have ht : Tendsto (fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds hp)] with n hn
  have hnpos : 0 < (n : ℝ) + 1 := by positivity
  rw [norm_mul, Real.norm_of_nonneg hnpos.le]
  have : 2 / ((n : ℝ) + 1) < ‖x - a‖ := by simpa [div_eq_mul_inv] using hn
  have := (div_lt_iff₀ hnpos).mp this
  nlinarith

private theorem finite_derivative_correction
    (K : Set ℝ) (F d : ℝ → ℝ) (S : Finset ℝ) (hSK : (S : Set ℝ) ⊆ K)
    (g : ℕ → ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ n, ContDiff ℝ ∞ (g n))
    (hb : ∀ n t, t ∈ K → ‖g n t‖ ≤ B ∧ ‖deriv (g n) t‖ ≤ B)
    (hv : ∀ t ∈ K, Tendsto (fun n ↦ g n t) atTop (𝓝 (F t)))
    (hd : ∀ t ∈ K, t ∉ S → Tendsto (fun n ↦ deriv (g n) t) atTop (𝓝 (d t))) :
    ∃ (f : ℕ → ℝ → ℝ) (B' : ℝ), 0 ≤ B' ∧
      (∀ n, ContDiff ℝ ∞ (f n)) ∧
      (∀ n t, t ∈ K → ‖f n t‖ ≤ B' ∧ ‖deriv (f n) t‖ ≤ B') ∧
      (∀ t ∈ K, Tendsto (fun n ↦ f n t) atTop (𝓝 (F t))) ∧
      (∀ t ∈ K, Tendsto (fun n ↦ deriv (f n) t) atTop (𝓝 (d t))) := by
  classical
  obtain ⟨ψ, D, hD, hψ, hψb, hψdb, hψ0, hψd0, hψout⟩ := exists_correction_profile
  let q : ℕ → ℝ → ℝ := fun n a ↦ d a - deriv (g n) a
  let z : ℕ → ℝ → ℝ → ℝ := fun n a x ↦
    q n a / ((n : ℝ) + 1) * ψ (((n : ℝ) + 1) * (x - a))
  let f : ℕ → ℝ → ℝ := fun n x ↦ g n x + ∑ a ∈ S, z n a x
  let C : ℝ := ∑ a ∈ S, (‖d a‖ + B) * D
  have hC : 0 ≤ C := Finset.sum_nonneg fun a _ ↦ mul_nonneg (by positivity) hD
  have hq (n : ℕ) (a : ℝ) (ha : a ∈ S) : ‖q n a‖ ≤ ‖d a‖ + B :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (hb n a (hSK ha)).2)
  have hnp (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have hz (n : ℕ) (a : ℝ) : ContDiff ℝ ∞ (z n a) :=
    contDiff_const.mul (hψ.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hzd (n : ℕ) (a x : ℝ) :
      deriv (z n a) x = q n a * deriv ψ (((n : ℝ) + 1) * (x - a)) := by
    have h := (((hψ.differentiable (by simp)).differentiableAt.hasDerivAt).comp x
      (((hasDerivAt_id x).sub_const a).const_mul ((n : ℝ) + 1))).const_mul
        (q n a / ((n : ℝ) + 1))
    convert h.deriv using 1 <;> dsimp [z, Function.comp_def]
    field_simp
  have hzb (n : ℕ) (a x : ℝ) (ha : a ∈ S) :
      ‖z n a x‖ ≤ ((‖d a‖ + B) * D) / ((n : ℝ) + 1) := by
    simp only [z, norm_mul, norm_div, Real.norm_of_nonneg (hnp n).le]
    calc
      _ ≤ ((‖d a‖ + B) / ((n : ℝ) + 1)) * D :=
        mul_le_mul (div_le_div_of_nonneg_right (hq n a ha) (hnp n).le) (hψb _)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hzdb (n : ℕ) (a x : ℝ) (ha : a ∈ S) :
      ‖deriv (z n a) x‖ ≤ (‖d a‖ + B) * D := by
    rw [hzd, norm_mul]
    exact mul_le_mul (hq n a ha) (hψdb _) (norm_nonneg _) (by positivity)
  have hsum (n : ℕ) (x : ℝ) : ‖∑ a ∈ S, z n a x‖ ≤ C / ((n : ℝ) + 1) := by
    calc
      _ ≤ ∑ a ∈ S, ‖z n a x‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ S, ((‖d a‖ + B) * D) / ((n : ℝ) + 1) :=
        Finset.sum_le_sum fun a ha ↦ hzb n a x ha
      _ = _ := by rw [← Finset.sum_div]
  have hfd (n : ℕ) (x : ℝ) :
      deriv (f n) x = deriv (g n) x + ∑ a ∈ S, deriv (z n a) x := by
    exact ((hg n).differentiable (by simp) x |>.hasDerivAt.add
      (HasDerivAt.fun_sum fun a _ ↦ (hz n a).differentiable (by simp) x |>.hasDerivAt)).deriv
  have hsumlim (x : ℝ) : Tendsto (fun n ↦ ∑ a ∈ S, z n a x) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ hsum n x)
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have hzero (x : ℝ) : ∀ᶠ n : ℕ in atTop,
      ∀ a ∈ S, a ≠ x → deriv (z n a) x = 0 := by
    apply (eventually_all_finite S.finite_toSet).mpr
    intro a ha
    by_cases hax : a = x
    · exact Eventually.of_forall fun _ h ↦ (h hax).elim
    · filter_upwards [correction_scaling_eventually (Ne.symm hax)] with n hn _
      rw [hzd, hψout _ hn, mul_zero]
  refine ⟨f, B + C, add_nonneg hB hC, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hg n).add (ContDiff.sum fun a _ ↦ hz n a)
  · intro n x hx
    constructor
    · calc
        ‖f n x‖ ≤ ‖g n x‖ + ‖∑ a ∈ S, z n a x‖ := norm_add_le _ _
        _ ≤ B + C / ((n : ℝ) + 1) := add_le_add (hb n x hx).1 (hsum n x)
        _ ≤ B + C := add_le_add le_rfl (div_le_self hC (by have := Nat.cast_nonneg (α := ℝ) n; linarith))
    · rw [hfd]
      calc
        _ ≤ ‖deriv (g n) x‖ + ‖∑ a ∈ S, deriv (z n a) x‖ := norm_add_le _ _
        _ ≤ B + ∑ a ∈ S, ‖deriv (z n a) x‖ :=
          add_le_add (hb n x hx).2 (norm_sum_le _ _)
        _ ≤ B + C := add_le_add le_rfl (Finset.sum_le_sum fun a ha ↦ hzdb n a x ha)
  · intro x hx
    simpa only [add_zero] using (hv x hx).add (hsumlim x)
  · intro x hx
    by_cases hxS : x ∈ S
    · apply tendsto_const_nhds.congr'
      filter_upwards [hzero x] with n hn
      rw [hfd, Finset.sum_eq_single x (fun a ha hax ↦ hn a ha hax)
        (fun h ↦ (h hxS).elim), hzd]
      simp [q, hψd0]
    · apply (hd x hx hxS).congr'
      filter_upwards [hzero x] with n hn
      rw [hfd, Finset.sum_eq_zero, add_zero]
      intro a ha
      exact hn a ha (fun h ↦ hxS (h ▸ ha))

/-- Smooth approximation of finitely many C1 interval pieces, uniformly bounded
in value and derivative on a compact subset of their union's interior, with
pointwise convergence of both at every point, including the endpoints. -/
theorem exists_contDiff_approximation_piecewiseC1
    (F : ℝ → ℝ) (K : Set ℝ) (hK : IsCompact K)
    (P : Finset (ℝ × ℝ))
    (hP : ∀ p ∈ P, p.1 < p.2 ∧ ContDiffOn ℝ 1 F (Icc p.1 p.2))
    (hcover : K ⊆ interior (⋃ p ∈ P, Icc p.1 p.2)) :
    ∃ (f : ℕ → ℝ → ℝ) (B : ℝ), 0 ≤ B ∧
      (∀ n, ContDiff ℝ ∞ (f n)) ∧
      (∀ n t, t ∈ K → ‖f n t‖ ≤ B ∧ ‖deriv (f n) t‖ ≤ B) ∧
      (∀ t ∈ K, Tendsto (fun n ↦ f n t) atTop (𝓝 (F t))) ∧
      (∀ t ∈ K, Tendsto (fun n ↦ deriv (f n) t) atTop (𝓝 (deriv F t))) := by
  classical
  obtain ⟨G, L, hG, hGF⟩ := exists_lipschitz_extension_piecewiseC1 F P hP
  obtain ⟨g, hg, hglip, hgb, hgd⟩ := exists_contDiff_approximation_lipschitz G L hG
  let S : Finset ℝ := (P.image Prod.fst ∪ P.image Prod.snd).filter (· ∈ K)
  have hSK : (S : Set ℝ) ⊆ K := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hEq (x : ℝ) (hx : x ∈ K) : G =ᶠ[𝓝 x] F :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp (hcover hx)) hGF
  have hC1 (x : ℝ) (hx : x ∈ K) (hxS : x ∉ S) : ContDiffAt ℝ 1 G x := by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (interior_subset (hcover hx))
    have hxa : p.1 ≠ x := by
      intro h
      apply hxS
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨p, hp, h⟩), hx⟩
    have hxb : x ≠ p.2 := by
      intro h
      apply hxS
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, hp, h.symm⟩), hx⟩
    exact ((hP p hp).2.contDiffAt (Icc_mem_nhds (lt_of_le_of_ne hxp.1 hxa)
      (lt_of_le_of_ne hxp.2 hxb))).congr_of_eventuallyEq (hEq x hx)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hG.continuous.continuousOn
  let B : ℝ := max A 0 + L
  have hB : 0 ≤ B := add_nonneg (le_max_right _ _) L.coe_nonneg
  apply finite_derivative_correction K F (deriv F) S hSK g B hB hg
  · intro n x hx
    constructor
    · have herr : ‖g n x - G x‖ ≤ L := (hgb n x).trans
        (div_le_self L.coe_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith))
      calc
        ‖g n x‖ ≤ ‖G x‖ + ‖g n x - G x‖ := by
          simpa only [add_sub_cancel] using norm_add_le (G x) (g n x - G x)
        _ ≤ max A 0 + L := add_le_add ((hA x hx).trans (le_max_left _ _)) herr
    · exact (norm_deriv_le_of_lipschitz (hglip n)).trans
        (le_add_of_nonneg_left (le_max_right _ _))
  · intro x hx
    have hlim : Tendsto (fun n ↦ g n x - G x) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n ↦ hgb n x)
      simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (L : ℝ)
    have : Tendsto (fun n ↦ g n x) atTop (𝓝 (G x)) := by
      simpa only [sub_add_cancel, zero_add] using hlim.add_const (G x)
    rwa [(hEq x hx).eq_of_nhds] at this
  · intro x hx hxS
    rw [← (hEq x hx).deriv_eq]
    exact hgd x (hC1 x hx hxS)

end CriticalPoint
