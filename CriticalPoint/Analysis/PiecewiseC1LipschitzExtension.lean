module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lipschitz extension from finitely many C1 intervals

A real function that is C1 on each of finitely many nondegenerate closed intervals
has a globally Lipschitz extension agreeing with it on their union. Intervals may
overlap or have gaps; no regularity is required outside the union. This supplies
the extension step for smooth approximation of the continuous piecewise C1 weights
in Gu–Yau, `critical-points.pdf`, Proposition 2.2, Eq. (2.6), pp. 3–4.

`ContDiffOn.exists_lipschitzOnWith` gives a bound on each compact convex interval.
We bound ordered pairs of points in any two pieces using a shared intermediate
point when available, or the endpoint value difference divided by the positive
gap otherwise. A finite maximum over interval pairs bounds the whole union,
including disconnected unions. Finally `LipschitzOnWith.extend_real` extends this
bound to the real line. The empty family is covered by the same construction.
-/

public section

open Set
open scoped NNReal

namespace CriticalPoint

private theorem exists_ordered_interval_bound
    (F : ℝ → ℝ) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {K L : ℝ≥0} (hI : LipschitzOnWith K F (Icc a b))
    (hJ : LipschitzOnWith L F (Icc c d)) :
    ∃ C : ℝ≥0, ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, x ≤ y →
      dist (F x) (F y) ≤ C * dist x y := by
  by_cases hgap : b < c
  · let D : ℝ≥0 := nndist (F b) (F c) / nndist b c
    refine ⟨K + D + L, ?_⟩
    intro x hx y hy hxy
    have hb : b ∈ Icc x y := ⟨hx.2, hgap.le.trans hy.1⟩
    have hc : c ∈ Icc x y := ⟨hx.2.trans hgap.le, hy.1⟩
    have hxb : dist x b ≤ dist x y :=
      Real.dist_le_of_mem_uIcc left_mem_uIcc (Icc_subset_uIcc hb)
    have hcy : dist c y ≤ dist x y :=
      Real.dist_le_of_mem_uIcc (Icc_subset_uIcc hc) right_mem_uIcc
    have hbc : dist b c ≤ dist x y :=
      Real.dist_le_of_mem_uIcc (Icc_subset_uIcc hb) (Icc_subset_uIcc hc)
    have hbridge : dist (F b) (F c) ≤ (D : ℝ) * dist x y := by
      calc
        _ = (D : ℝ) * dist b c := by
          dsimp [D]
          rw [div_mul_cancel₀ _ (dist_ne_zero.mpr hgap.ne)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hbc D.coe_nonneg
    calc
      dist (F x) (F y) ≤ dist (F x) (F b) + dist (F b) (F c) +
          dist (F c) (F y) := dist_triangle4 _ _ _ _
      _ ≤ (K : ℝ) * dist x b + (D : ℝ) * dist x y + (L : ℝ) * dist c y :=
        add_le_add (add_le_add (hI.dist_le_mul x hx b ⟨hab, le_rfl⟩) hbridge)
          (hJ.dist_le_mul c ⟨le_rfl, hcd⟩ y hy)
      _ ≤ (K : ℝ) * dist x y + (D : ℝ) * dist x y + (L : ℝ) * dist x y := by
        gcongr
      _ = _ := by simp only [NNReal.coe_add]; ring
  · have hcb : c ≤ b := le_of_not_gt hgap
    refine ⟨K + L, ?_⟩
    intro x hx y hy hxy
    let z := max x c
    have hzI : z ∈ Icc a b :=
      ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hcb⟩
    have hzJ : z ∈ Icc c d :=
      ⟨le_max_right _ _, max_le (hxy.trans hy.2) hcd⟩
    have hz : z ∈ Icc x y := ⟨le_max_left _ _, max_le hxy hy.1⟩
    have hxz : dist x z ≤ dist x y :=
      Real.dist_le_of_mem_uIcc left_mem_uIcc (Icc_subset_uIcc hz)
    have hzy : dist z y ≤ dist x y :=
      Real.dist_le_of_mem_uIcc (Icc_subset_uIcc hz) right_mem_uIcc
    calc
      dist (F x) (F y) ≤ dist (F x) (F z) + dist (F z) (F y) := dist_triangle _ _ _
      _ ≤ (K : ℝ) * dist x z + (L : ℝ) * dist z y :=
        add_le_add (hI.dist_le_mul x hx z hzI) (hJ.dist_le_mul z hzJ y hy)
      _ ≤ (K : ℝ) * dist x y + (L : ℝ) * dist x y := by gcongr
      _ = _ := by simp only [NNReal.coe_add]; ring

/-- A function that is C1 on finitely many nondegenerate closed real intervals
has a globally Lipschitz extension agreeing with it on their union. The intervals
may overlap or have gaps, and no regularity is assumed outside the union. -/
theorem exists_lipschitz_extension_piecewiseC1
    (F : ℝ → ℝ) (P : Finset (ℝ × ℝ))
    (hP : ∀ p ∈ P, p.1 < p.2 ∧ ContDiffOn ℝ 1 F (Icc p.1 p.2)) :
    ∃ (G : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L G ∧
      EqOn G F (⋃ p ∈ P, Icc p.1 p.2) := by
  classical
  have hpieces (p : P) : ∃ K, LipschitzOnWith K F (Icc p.val.1 p.val.2) :=
    (hP p.val p.property).2.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
  choose K hK using hpieces
  have hpairs (p q : P) := exists_ordered_interval_bound F
    (hP p.val p.property).1.le (hP q.val q.property).1.le (hK p) (hK q)
  choose C hC using hpairs
  let L : ℝ≥0 := Finset.univ.sup fun p : P ↦ Finset.univ.sup (C p)
  have hCL (p q : P) : C p q ≤ L :=
    (Finset.le_sup (Finset.mem_univ q)).trans
      (Finset.le_sup (f := fun p : P ↦ Finset.univ.sup (C p)) (Finset.mem_univ p))
  have hbound (x : ℝ) (hx : x ∈ ⋃ p ∈ P, Icc p.1 p.2)
      (y : ℝ) (hy : y ∈ ⋃ p ∈ P, Icc p.1 p.2) (hxy : x ≤ y) :
      dist (F x) (F y) ≤ (L : ℝ) * dist x y := by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp hy
    exact (hC ⟨p, hp⟩ ⟨q, hq⟩ x hxp y hyq hxy).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hCL ⟨p, hp⟩ ⟨q, hq⟩))
        dist_nonneg)
  have hLip : LipschitzOnWith L F (⋃ p ∈ P, Icc p.1 p.2) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · exact hbound x hx y hy hxy
    · simpa only [dist_comm] using hbound y hy x hx hyx
  obtain ⟨G, hG, hGF⟩ := hLip.extend_real
  exact ⟨G, L, hG, hGF.symm⟩

end CriticalPoint
