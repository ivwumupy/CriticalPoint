module

public import CriticalPoint.Analysis.ChartWeakGradientGlobalization
import CriticalPoint.Geometry.ChartPartitionOfUnity
import Mathlib.Tactic

/-!
# Global weak gradients from chart cutoffs

On a compact Hausdorff smooth Borel surface with its original smooth metric,
a measurable L3/2 scalar has a Borel tangent weak gradient if every smooth
cutoff supported in a true chart has a Euclidean L3/2 weak gradient after
`chartScalarLocalization`. The constructed gradient has metric norm in L3/2
for `riemannianVolume g`. Its weak identity tests the actual Levi-Civita
divergence against every smooth tangent field and includes both integrability
guards. All metric constructions use literally `⟨g.toRiemannianMetric⟩`.

Choose a finite smooth partition subordinate to the true chart sources.
Each partition member times the scalar remains measurable and in L3/2, so
`exists_global_weak_gradient_of_chart_localization` supplies its gradient.
Add these tangent sections. A finite cover by bundle trivializations proves
that their sum is Borel; the metric triangle inequality proves its L3/2 bound.
Sum the guarded weak identities and use the partition's pointwise sum of one
to recover the original scalar. No nonemptiness assumption is needed.

Source: the coordinate identification of Sobolev gradients in Gu–Yau,
`critical-points.pdf`, Proposition 4.1, p. 12. This constructs the common
limit's initial L3/2 derivative; the all-exponent convergence is assembled
separately from this theorem and the tangent Lp weak-limit results.
-/

public section
open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff ENNReal Topology BigOperators
noncomputable section
namespace CriticalPoint.SurfaceGlobalWeakGradient

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

omit [T2Space M] in
private theorem measurable_of_chart_restrictions {Z : Type*} [MeasurableSpace Z]
    (f : M → Z) (hf : ∀ p : M,
      Measurable (fun x : (trivializationAt Plane (TangentSpace model : M → Type _) p).baseSet
        ↦ f x)) : Measurable f := by
  let S : M → Set M := fun p ↦
    (trivializationAt Plane (TangentSpace model : M → Type _) p).baseSet
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover S
    (fun p ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).open_baseSet)
    (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt Plane
        (TangentSpace model : M → Type _) x⟩)
  intro s hs
  have he : f ⁻¹' s = ⋃ p ∈ t, (S p ∩ f ⁻¹' s) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      exact mem_iUnion₂.mpr ⟨p, hp, hxp, hx⟩
    · intro x hx
      obtain ⟨p, _, _, hxs⟩ := mem_iUnion₂.mp hx
      exact hxs
  rw [he]
  apply t.measurableSet_biUnion
  intro p _
  have himage :=
    ((trivializationAt Plane (TangentSpace model : M → Type _) p).open_baseSet.measurableSet).subtype_image
      (hf p hs)
  convert himage using 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
    exists_eq_right]
  tauto

omit [T2Space M] in
private theorem measurable_tangent_sum {n : ℕ}
    (G : Fin n → ∀ x : M, TangentSpace model x)
    (hG : ∀ i, @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (G i x : TangentBundle model M))) :
    @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ TotalSpace.mk' Plane x (∑ i, G i x)) := by
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  apply measurable_of_chart_restrictions
  intro p
  let e := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hc (i : Fin n) : Measurable (fun x : e.baseSet ↦
      (e (G i x : TangentBundle model M)).2) := by
    have hsource : ∀ x : e.baseSet, (G i x : TangentBundle model M) ∈ e.source :=
      fun x ↦ e.mem_source.mpr x.property
    exact (e.continuousOn.domRestrict.measurable.comp
      (((hG i).comp measurable_subtype_coe).subtype_mk (h := hsource))).snd
  have hsum : Measurable (fun x : e.baseSet ↦
      (e (TotalSpace.mk' Plane x (∑ i, G i x))).2) := by
    convert Finset.measurable_sum Finset.univ (fun i _ ↦ hc i) using 1
    funext x
    simpa only [e.coe_linearMapAt_of_mem x.property] using
      map_sum (e.linearMapAt ℝ x) (fun i ↦ G i x) Finset.univ
  have hR : Continuous (fun q : e.baseSet × Plane ↦
      TotalSpace.mk' Plane q.1.1 (e.symm q.1.1 q.2)) :=
    e.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q ↦ ⟨q.1.2, mem_univ q.2⟩)
  have hm := hR.measurable.comp (measurable_id.prodMk hsum)
  convert hm using 1
  funext x
  change TotalSpace.mk' Plane x.1 (∑ i, G i x.1) =
    TotalSpace.mk' Plane x.1
      (e.symm x.1 (e (TotalSpace.mk' Plane x.1 (∑ i, G i x.1))).2)
  rw [Trivialization.symm_apply_apply_mk e x.2]

omit [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem measurable_tangent_norm (g : SmoothMetric M)
    (G : ∀ x : M, TangentSpace model x)
    (hG : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (G x : TangentBundle model M))) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    Measurable (fun x ↦ ‖G x‖) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  have _continuous : IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _) :=
    inferInstanceAs (let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _))
  have hi : Continuous (fun w : TangentBundle model M ↦ inner ℝ w.2 w.2) :=
    continuous_id.inner_bundle continuous_id
  have hn : Continuous (fun w : TangentBundle model M ↦ ‖w.2‖) := by
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using hi.sqrt
  exact hn.measurable.comp hG

private theorem memLp_tangent_sum (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    ∀ {n : ℕ} (G : Fin n → ∀ x : M, TangentSpace model x),
      (∀ i, @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (G i x : TangentBundle model M))) →
      (∀ i, MemLp (fun x ↦ ‖G i x‖) (3 / 2) (riemannianVolume g)) →
      MemLp (fun x ↦ ‖∑ i, G i x‖) (3 / 2) (riemannianVolume g) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro n G hG hLp
  have hm := measurable_tangent_norm g (fun x ↦ ∑ i, G i x) (measurable_tangent_sum G hG)
  have hs : MemLp (fun x ↦ ∑ i, ‖G i x‖) (3 / 2) (riemannianVolume g) :=
    memLp_finsetSum _ (fun i _ ↦ hLp i)
  apply hs.mono' hm.aestronglyMeasurable
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs, abs_norm] using
    norm_sum_le Finset.univ (fun i ↦ G i x)

end CriticalPoint.SurfaceGlobalWeakGradient

namespace CriticalPoint
open SurfaceGlobalWeakGradient

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- Genuine Euclidean weak gradients of every smooth chart cutoff give a Borel
metric L3/2 weak gradient of the original scalar, with both integrability guards
for the weak identity against every smooth tangent test. -/
theorem exists_global_weak_gradient_of_local_cutoffs (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    ∀ (v : M → ℝ), Measurable v → MemLp v (3 / 2) (riemannianVolume g) →
      (∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ χ →
        tsupport χ ⊆ (extChartAt model p).source →
        ∃ H : Plane → Plane, MemLp H (3 / 2) volume ∧
          ∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
            (∫ z, chartScalarLocalization p (fun x ↦ χ x * v x) z *
              fderiv ℝ (ψ : Plane → ℝ) z a) = -(∫ z, inner ℝ (H z) a * ψ z)) →
      ∃ G : ∀ x : M, TangentSpace model x,
        @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
          (fun x ↦ (G x : TangentBundle model M)) ∧
        MemLp (fun x ↦ ‖G x‖) (3 / 2) (riemannianVolume g) ∧
        ∀ X : ∀ x : M, TangentSpace model x,
          ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
          Integrable (fun x ↦ v x * LinearMap.trace ℝ (TangentSpace model x)
            (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap)
            (riemannianVolume g) ∧
          Integrable (fun x ↦ inner ℝ (G x) (X x)) (riemannianVolume g) ∧
          (∫ x, v x * LinearMap.trace ℝ (TangentSpace model x)
            (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
            ∂riemannianVolume g) = -(∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro v hv hvLp hlocal
  obtain ⟨n, p, χ, hχ, _, hc, hs, hsum⟩ := exists_finite_chart_partition (M := M)
  have hχLp (i : Fin n) : MemLp (fun x ↦ χ i x * v x) (3 / 2) (riemannianVolume g) :=
    ((hχ i).continuous.memLp_top_of_hasCompactSupport (μ := riemannianVolume g) (hc i)).mul hvLp
  choose G hG hGLp hweak using fun i : Fin n ↦
    exists_global_weak_gradient_of_chart_localization g (p i) (fun x ↦ χ i x * v x)
      ((hχ i).continuous.measurable.mul hv) (hχLp i) (tsupport_mul_subset_left.trans (hs i)) (hlocal (p i) (χ i) (hχ i) (hs i))
  refine ⟨fun x ↦ ∑ i, G i x, measurable_tangent_sum G hG, memLp_tangent_sum g G hG hGLp, ?_⟩
  intro X hX
  let d : M → ℝ := fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
    (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
  have hLi (i : Fin n) : Integrable (fun x ↦ χ i x * v x * d x) (riemannianVolume g) :=
    (hweak i X hX).1
  have hRi (i : Fin n) : Integrable (fun x ↦ inner ℝ (G i x) (X x)) (riemannianVolume g) :=
    (hweak i X hX).2.1
  have heqL (x : M) : (∑ i, χ i x * v x * d x) = v x * d x := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, hsum, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [heqL] using integrable_finsetSum Finset.univ (fun i _ ↦ hLi i)
  · simpa only [sum_inner] using integrable_finsetSum Finset.univ (fun i _ ↦ hRi i)
  · calc
      (∫ x, v x * d x ∂riemannianVolume g) =
          ∫ x, ∑ i, χ i x * v x * d x ∂riemannianVolume g := by simp only [heqL]
      _ = ∑ i, ∫ x, χ i x * v x * d x ∂riemannianVolume g :=
        integral_finsetSum Finset.univ (fun i _ ↦ hLi i)
      _ = ∑ i, -(∫ x, inner ℝ (G i x) (X x) ∂riemannianVolume g) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (hweak i X hX).2.2
      _ = -(∫ x, inner ℝ (∑ i, G i x) (X x) ∂riemannianVolume g) := by
        rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ (fun i _ ↦ hRi i)]
        simp only [sum_inner]

end CriticalPoint
