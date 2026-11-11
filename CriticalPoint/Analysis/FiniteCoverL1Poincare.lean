module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Connected finite-open-cover L1 Poincare transfer

On a connected space with a finite full-support Borel measure, a finite open
cover transfers local L1 bounds about arbitrary local constants to one global
bound about the actual integral mean. The resulting positive constant is
chosen before the integrable function, its nonnegative energy, and all local
anchors. The cover sets need not themselves be connected.

The integral triangle inequality bounds the difference of two local anchors
by the sum of their local errors divided by the positive measure of their
nonempty open overlap. Native connectedness of the covering union supplies
finite overlap chains. Summing the resulting anchor bounds over the finite
cover controls global oscillation about one anchor. Its replacement by the
actual mean costs a factor of two. Integrability is established before every
integral comparison; the global mean is not supplied as an independent datum.

This standard local-to-global argument is the connectedness step in Gu–Yau's
surface Poincare estimate, `critical-points.pdf`, Eq. (2.10). Geometric consumers
must separately prove the local inequalities for the actual metric and volume.
No global Poincare inequality or graph-connectivity certificate is assumed.
-/

public section

open Set MeasureTheory
open scoped Topology

namespace CriticalPoint

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Recentring at the mean costs at most twice the deviation from any constant. -/
theorem finiteCover_mean_change (f : X → ℝ) (hf : Integrable f μ)
    (hvol : 0 < μ.real univ) (c : ℝ) :
    (∫ x, |f x - (∫ y, f y ∂μ) / μ.real univ| ∂μ) ≤
      2 * (∫ x, |f x - c| ∂μ) := by
  let V := μ.real univ
  let m := (∫ y, f y ∂μ) / V
  have hc : Integrable (fun _ : X ↦ c) μ := integrable_const c
  have hosc : Integrable (fun x ↦ |f x - c|) μ := (hf.sub hc).abs
  have hm : Integrable (fun _ : X ↦ m) μ := integrable_const m
  have hdiff : V * |c - m| ≤ ∫ x, |f x - c| ∂μ := by
    have hn := norm_integral_le_integral_norm (μ := μ) (fun x ↦ f x - c)
    have heq : ∫ x, f x - c ∂μ = V * (m - c) := by
      rw [integral_sub hf hc, integral_const, smul_eq_mul]
      dsimp [m, V]
      field_simp [hvol.ne']
    rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos hvol, abs_sub_comm m c] at hn
    simpa only [Real.norm_eq_abs] using hn
  calc
    (∫ x, |f x - (∫ y, f y ∂μ) / μ.real univ| ∂μ) = ∫ x, |f x - m| ∂μ := rfl
    _ ≤ ∫ x, |f x - c| + |c - m| ∂μ :=
      integral_mono (hf.sub hm).abs (hosc.add (integrable_const _))
        (fun x ↦ abs_sub_le (f x) c m)
    _ = (∫ x, |f x - c| ∂μ) + V * |c - m| := by
      rw [integral_add hosc (integrable_const _), integral_const, smul_eq_mul]
    _ ≤ 2 * (∫ x, |f x - c| ∂μ) := by linarith

private theorem finiteCover_overlap_bound {U V : Set X} (hU : MeasurableSet U)
    (hV : MeasurableSet V) (f : X → ℝ) (hf : Integrable f μ) (a b : ℝ) :
    μ.real (U ∩ V) * |a - b| ≤
      (∫ x in U, |f x - a| ∂μ) + ∫ x in V, |f x - b| ∂μ := by
  have ha : Integrable (fun x ↦ |f x - a|) μ := (hf.sub (integrable_const a)).abs
  have hb : Integrable (fun x ↦ |f x - b|) μ := (hf.sub (integrable_const b)).abs
  have hleft : (∫ x in U ∩ V, |f x - a| ∂μ) ≤ ∫ x in U, |f x - a| ∂μ :=
    setIntegral_mono_set ha.integrableOn (Filter.Eventually.of_forall (fun x ↦ abs_nonneg _))
      (Filter.Eventually.of_forall inter_subset_left)
  have hright : (∫ x in U ∩ V, |f x - b| ∂μ) ≤ ∫ x in V, |f x - b| ∂μ :=
    setIntegral_mono_set hb.integrableOn (Filter.Eventually.of_forall (fun x ↦ abs_nonneg _))
      (Filter.Eventually.of_forall inter_subset_right)
  calc
    μ.real (U ∩ V) * |a - b| = ∫ _ in U ∩ V, |a - b| ∂μ := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in U ∩ V, |f x - a| + |f x - b| ∂μ := by
      refine setIntegral_mono_on (integrable_const _).integrableOn
        (ha.add hb).integrableOn (hU.inter hV) ?_
      intro x _hx
      simpa only [abs_sub_comm a (f x)] using abs_sub_le a (f x) b
    _ = (∫ x in U ∩ V, |f x - a| ∂μ) + ∫ x in U ∩ V, |f x - b| ∂μ :=
      integral_add ha.integrableOn hb.integrableOn
    _ ≤ (∫ x in U, |f x - a| ∂μ) + ∫ x in V, |f x - b| ∂μ :=
      add_le_add hleft hright

omit [IsFiniteMeasure μ] in
private theorem finiteCover_integral_le_sum {ι : Type*} [Fintype ι]
    (U : ι → Set X) (hU : ∀ i, MeasurableSet (U i)) (hcover : ⋃ i, U i = univ)
    (f : X → ℝ) (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂μ) ≤ ∑ i, ∫ x in U i, f x ∂μ := by
  classical
  have hind (i : ι) : Integrable ((U i).indicator f) μ := hf.indicator (hU i)
  calc
    (∫ x, f x ∂μ) ≤ ∫ x, ∑ i, (U i).indicator f x ∂μ := by
      apply integral_mono hf (integrable_finsetSum _ (fun i _ ↦ hind i))
      intro x
      obtain ⟨i, hi⟩ : ∃ i, x ∈ U i := by
        simpa only [← hcover, mem_iUnion] using (mem_univ x)
      calc
        f x = (U i).indicator f x := (indicator_of_mem hi f).symm
        _ ≤ ∑ j, (U j).indicator f x :=
          Finset.single_le_sum (fun j _ ↦ indicator_nonneg (fun y _ ↦ hf0 y) x)
            (Finset.mem_univ i)
    _ = ∑ i, ∫ x in U i, f x ∂μ := by
      rw [integral_finsetSum Finset.univ (fun i _ ↦ hind i)]
      exact Finset.sum_congr rfl (fun i _ ↦ integral_indicator (hU i))

variable [TopologicalSpace X] [BorelSpace X] [ConnectedSpace X] [μ.IsOpenPosMeasure]

/-- A finite open cover of a connected full-support finite measure space transfers
local L1 estimates to a uniform estimate about the actual global mean. -/
theorem exists_finiteCover_l1_poincare_constant {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hUne : ∀ i, (U i).Nonempty)
    (hcover : ⋃ i, U i = univ) (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : X → ℝ), Integrable f μ →
      ∀ (E : ℝ), 0 ≤ E → ∀ (c : ι → ℝ),
        (∀ i, (∫ x in U i, |f x - c i| ∂μ) ≤ A i * E) →
        (∫ x, |f x - (∫ y, f y ∂μ) / μ.real univ| ∂μ) ≤ C * E := by
  classical
  have hconn : IsPreconnected (⋃ i, U i) := hcover.symm ▸ isPreconnected_univ
  have hpath (i j : ι) : Relation.TransGen (fun a b ↦ (U a ∩ U b).Nonempty) i j :=
    hconn.transGen_of_iUnion hU i j (hUne i) (hUne j)
  have hedge (i j : ι) (hij : (U i ∩ U j).Nonempty) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : X → ℝ), Integrable f μ →
        ∀ (E : ℝ), 0 ≤ E → ∀ (c : ι → ℝ),
          (∀ k, (∫ x in U k, |f x - c k| ∂μ) ≤ A k * E) →
          |c i - c j| ≤ B * E := by
    let V := μ.real (U i ∩ U j)
    have hV : 0 < V := ENNReal.toReal_pos
      (((hU i).inter (hU j)).measure_ne_zero μ hij) (measure_ne_top μ _)
    refine ⟨(A i + A j) / V, div_nonneg (add_nonneg (hA i) (hA j)) hV.le, ?_⟩
    intro f hf E _hE c hc
    have hb := finiteCover_overlap_bound μ (hU i).measurableSet (hU j).measurableSet
      f hf (c i) (c j)
    have hbound : V * |c i - c j| ≤ (A i + A j) * E :=
      hb.trans ((add_le_add (hc i) (hc j)).trans_eq (add_mul _ _ _).symm)
    calc
      |c i - c j| ≤ ((A i + A j) * E) / V :=
        (le_div_iff₀ hV).mpr (by nlinarith)
      _ = (A i + A j) / V * E := by ring
  have hchain {i j : ι} (hij : Relation.TransGen (fun a b ↦ (U a ∩ U b).Nonempty) i j) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : X → ℝ), Integrable f μ →
        ∀ (E : ℝ), 0 ≤ E → ∀ (c : ι → ℝ),
          (∀ k, (∫ x in U k, |f x - c k| ∂μ) ≤ A k * E) →
          |c i - c j| ≤ B * E := by
    induction hij using Relation.TransGen.trans_induction_on with
    | single hij => exact hedge _ _ hij
    | @trans i j k _hij _hjk hi hj =>
      obtain ⟨B, hB, hBi⟩ := hi
      obtain ⟨D, hD, hDj⟩ := hj
      refine ⟨B + D, add_nonneg hB hD, ?_⟩
      intro f hf E hE c hc
      calc
        |c i - c k| ≤ |c i - c j| + |c j - c k| := abs_sub_le _ _ _
        _ ≤ B * E + D * E := add_le_add (hBi f hf E hE c hc) (hDj f hf E hE c hc)
        _ = (B + D) * E := (add_mul _ _ _).symm
  let i₀ : ι := Classical.choice inferInstance
  choose B hB hBc using (fun i ↦ hchain (hpath i i₀))
  let K : ℝ := ∑ i, (A i + μ.real (U i) * B i)
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ ↦ add_nonneg (hA i)
    (mul_nonneg measureReal_nonneg (hB i)))
  refine ⟨2 * K + 1, by positivity, ?_⟩
  intro f hf E hE c hc
  have hosc (a : ℝ) : Integrable (fun x ↦ |f x - a|) μ :=
    (hf.sub (integrable_const a)).abs
  have hlocal (i : ι) : (∫ x in U i, |f x - c i₀| ∂μ) ≤
      (A i + μ.real (U i) * B i) * E := by
    calc
      (∫ x in U i, |f x - c i₀| ∂μ) ≤
          ∫ x in U i, |f x - c i| + |c i - c i₀| ∂μ :=
        setIntegral_mono_on (hosc _).integrableOn
          ((hosc _).add (integrable_const _)).integrableOn (hU i).measurableSet
          (fun x _ ↦ abs_sub_le _ _ _)
      _ = (∫ x in U i, |f x - c i| ∂μ) + μ.real (U i) * |c i - c i₀| := by
        rw [integral_add (hosc _).integrableOn (integrable_const _).integrableOn,
          setIntegral_const, smul_eq_mul]
      _ ≤ A i * E + μ.real (U i) * (B i * E) :=
        add_le_add (hc i) (mul_le_mul_of_nonneg_left (hBc i f hf E hE c hc)
          measureReal_nonneg)
      _ = (A i + μ.real (U i) * B i) * E := by ring
  have hanchor : (∫ x, |f x - c i₀| ∂μ) ≤ K * E := by
    calc
      (∫ x, |f x - c i₀| ∂μ) ≤ ∑ i, ∫ x in U i, |f x - c i₀| ∂μ :=
        finiteCover_integral_le_sum μ U (fun i ↦ (hU i).measurableSet) hcover _
          (hosc _) (fun x ↦ abs_nonneg _)
      _ ≤ ∑ i, (A i + μ.real (U i) * B i) * E := Finset.sum_le_sum (fun i _ ↦ hlocal i)
      _ = K * E := (Finset.sum_mul _ _ _).symm
  have hvol : 0 < μ.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero μ univ_nonempty) (measure_ne_top μ _)
  calc
    (∫ x, |f x - (∫ y, f y ∂μ) / μ.real univ| ∂μ) ≤
        2 * (∫ x, |f x - c i₀| ∂μ) := finiteCover_mean_change μ f hf hvol (c i₀)
    _ ≤ 2 * (K * E) := mul_le_mul_of_nonneg_left hanchor (by norm_num)
    _ ≤ (2 * K + 1) * E := by nlinarith

end CriticalPoint
