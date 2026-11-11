module

public import CriticalPoint.Geometry.MetricChartVolumeTransition
import Mathlib.Order.Disjointed

/-!
# The unique actual global Riemannian volume

On a compact Hausdorff smooth surface with its given Borel structure and actual
smooth metric, there exists a unique measure whose restriction to every actual
chart source is the actual coordinate-density chart measure. The exposed
`riemannianVolume g` is selected from this proved existence, not supplied as data.
No new measurable-space or global measure-space instance is installed.

Compactness gives a finite cover by the genuine chart sources, enumerated by
`Fin n`. Native disjointification gives measurable pieces subordinate to those
sources, pairwise disjoint and still covering the surface. The construction is
the finite-indexed sum of the actual chart measures restricted to these pieces.
Restriction to any chart commutes with that sum. The proved actual overlap
compatibility replaces each summand by the corresponding restriction of this
chart's own measure; the disjoint cover reassembles it, and actual chart-source
concentration removes its final source restriction. Native measure extensionality
on the derived finite cover proves uniqueness, hence independence of cover/order.

All finite-index APIs include `Fin 0`; no nonempty or connectedness premise is
needed. Neither a cover, partition, compatibility law nor measure is assumed.
The exact metric, Borel structure and chart-density normalization are retained.

Source: standard finite-cover gluing of Riemannian coordinate measures, providing
Gu–Yau's global geometric integration measure. Total finiteness, positivity on
open sets and spectral realization are separate results, not asserted here.
-/

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal Function

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma exists_fin_chartCover [CompactSpace M] :
    ∃ n : ℕ, ∃ c : Fin n → M, (⋃ i, (extChartAt model (c i)).source) = univ := by
  classical
  have hcover : (univ : Set M) ⊆ ⋃ p : M, (extChartAt model p).source := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M ↦ (extChartAt model p).source)
    (fun p ↦ isOpen_extChartAt_source (I := model) p) hcover
  let c : Fin (Fintype.card s) → M := fun i ↦ (Fintype.equivFin s).symm i
  refine ⟨_, c, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨a, hax⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨ha, hxa⟩ := mem_iUnion.mp hax
  refine mem_iUnion.mpr ⟨(Fintype.equivFin s) ⟨a, ha⟩, ?_⟩
  simpa only [c, Equiv.symm_apply_apply] using hxa

variable [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]

private lemma chartVolume_restrict_source (g : SmoothMetric M) (p : M) :
    (metricChartVolume g p).restrict (extChartAt model p).source = metricChartVolume g p := by
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS,
    metricChartVolume_apply g p (hS.inter (isOpen_extChartAt_source (I := model) p).measurableSet),
    metricChartVolume_apply g p hS]
  simp only [inter_assoc, inter_self]

/-- There is a unique actual Borel measure whose chart restrictions are the actual metric volumes. -/
theorem existsUnique_riemannianVolume [CompactSpace M] [T2Space M] (g : SmoothMetric M) :
    ∃! μ : Measure M, ∀ p : M,
      μ.restrict (extChartAt model p).source = metricChartVolume g p := by
  classical
  obtain ⟨n, c, hcover⟩ := exists_fin_chartCover (M := M)
  let U : Fin n → Set M := fun i ↦ (extChartAt model (c i)).source
  let D : Fin n → Set M := disjointed U
  have hU : ∀ i, MeasurableSet (U i) := fun i ↦
    (isOpen_extChartAt_source (I := model) (c i)).measurableSet
  have hD : ∀ i, MeasurableSet (D i) := by
    intro i
    dsimp only [D]
    rw [disjointed_eq_inter_compl]
    exact (hU i).inter (.iInter fun j ↦ .iInter fun _ ↦ (hU j).compl)
  have hDsub : ∀ i, D i ⊆ U i := disjointed_subset U
  have hDdisj : Pairwise (Disjoint on D) := disjoint_disjointed U
  have hDcover : (⋃ i, D i) = univ := (iUnion_disjointed (f := U)).trans hcover
  let μ : Measure M := Measure.sum fun i : Fin n ↦ (metricChartVolume g (c i)).restrict (D i)
  have hμ : ∀ p : M, μ.restrict (extChartAt model p).source = metricChartVolume g p := by
    intro p
    have hp : MeasurableSet (extChartAt model p).source :=
      (isOpen_extChartAt_source (I := model) p).measurableSet
    calc
      μ.restrict (extChartAt model p).source =
          Measure.sum (fun i : Fin n ↦ ((metricChartVolume g (c i)).restrict (D i)).restrict
            (extChartAt model p).source) := Measure.restrict_sum _ hp
      _ = Measure.sum (fun i : Fin n ↦ ((metricChartVolume g p).restrict (D i)).restrict
          (extChartAt model p).source) := by
        apply congrArg Measure.sum
        funext i
        rw [Measure.restrict_restrict hp, Measure.restrict_restrict hp]
        have hsub : (extChartAt model p).source ∩ D i ⊆
            (extChartAt model (c i)).source ∩ (extChartAt model p).source :=
          fun x hx ↦ ⟨hDsub i hx.2, hx.1⟩
        simpa only [Measure.restrict_restrict_of_subset hsub] using
          congrArg (fun ν : Measure M ↦ ν.restrict ((extChartAt model p).source ∩ D i))
            (metricChartVolume_restrict_overlap g (c i) p)
      _ = (Measure.sum fun i : Fin n ↦ (metricChartVolume g p).restrict (D i)).restrict
          (extChartAt model p).source := (Measure.restrict_sum _ hp).symm
      _ = (metricChartVolume g p).restrict (extChartAt model p).source := by
        rw [← Measure.restrict_iUnion hDdisj hD, hDcover, Measure.restrict_univ]
      _ = metricChartVolume g p := chartVolume_restrict_source g p
  refine ⟨μ, hμ, ?_⟩
  intro ν hν
  exact Measure.ext_of_iUnion_eq_univ hcover fun i ↦ (hν (c i)).trans (hμ (c i)).symm

/-- The canonical global measure selected from the proved actual chart-volume characterization. -/
@[expose] noncomputable def riemannianVolume [CompactSpace M] [T2Space M]
    (g : SmoothMetric M) : Measure M :=
  Classical.choose (existsUnique_riemannianVolume g).exists

end CriticalPoint
