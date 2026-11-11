module

public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import CriticalPoint.Geometry.ChartPartitionOfUnity
import CriticalPoint.Geometry.MetricChartUniformBounds
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Smooth density for actual tangent sections in every finite Lq space

On a compact Hausdorff smooth Borel surface with its given smooth metric, every
Borel tangent section whose metric norm belongs to Lq, for any real q ≥ 1, has
a globally smooth tangent approximation with arbitrarily small Lq metric error.
The manifold, Borel structure, literal bundle instance `⟨g.toRiemannianMetric⟩`,
and `riemannianVolume g` are the original data. No spanning frame or density
hypothesis is imposed, and the empty surface is included.

Choose a finite smooth partition subordinate to the actual charts. Restrict each
true tangent coordinate map to the closed support of its cutoff and extend it
by zero on the surface. The coordinate map is Borel measurable; the compact
chart lower metric bound puts it in the original-volume Lq space with values
in Plane. Continuous-map Lq density and native manifold smooth approximation
supply smooth Plane-valued approximants on the same surface. Reconstruct through
the same tangent trivialization and multiply by the original cutoff. Native
section smoothness and support gluing make these actual global smooth tangent
fields. The compact upper metric bound controls each reconstructed error by a
scalar Lq error. The partition identity and finite-sum triangle inequality then
give strict total error below ε, using the local tolerance ε/(n+1).

The Borel error norm is justified separately: finite trivializations give second
countability of the actual tangent bundle, and the continuous metric pairing on
the fiberwise product bundle is measurable for Borel sections. Its quadratic
identity gives measurability of the metric norm of their difference.

Source: the standard smooth-test density ingredient for the weak Sobolev limits
in Gu–Yau, `critical-points.pdf`, Proposition 4.1, p. 12. The duality-and-density
argument at the top of the same page also uses this type of approximation.
This module proves tangent density, not weak convergence or a dual norm bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal
public section
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private theorem tangent_secondCountable : SecondCountableTopology (TangentBundle model M) := by
  classical
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact Plane M
  let e (p : M) := trivializationAt Plane (TangentSpace model : M → Type _) p
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p ↦ (e p).baseSet)
    (fun p ↦ (e p).open_baseSet) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt Plane (TangentSpace model) x⟩)
  let U (p : t) : Set (TangentBundle model M) := (e p.1).source
  let (p : t) : SecondCountableTopology (U p) :=
    (e p.1).toOpenPartialHomeomorph.toHomeomorphSourceTarget.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun p ↦ (e p.1).open_source)
  apply eq_univ_of_forall
  intro v
  obtain ⟨p, hp, hv⟩ := mem_iUnion₂.mp (ht (mem_univ v.1))
  exact mem_iUnion.mpr ⟨⟨p, hp⟩, (e p).mem_source.mpr hv⟩

omit [BorelSpace M] [T2Space M] in
private theorem measurable_pairing (g : SmoothMetric M)
    (X Y : ∀ x : M, TangentSpace model x)
    (hX : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (X x : TangentBundle model M)))
    (hY : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (Y x : TangentBundle model M))) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    Measurable (fun x ↦ inner ℝ (X x) (Y x)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have _continuous : IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _) :=
    inferInstanceAs (let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _))
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact Plane M
  let : SecondCountableTopology (TangentBundle model M) := tangent_secondCountable
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  let P := TotalSpace (Plane × Plane)
    ((TangentSpace model : M → Type _) ×ᵇ (TangentSpace model : M → Type _))
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  have hd := FiberBundle.Prod.isInducing_diag Plane
    (TangentSpace model : M → Type _) Plane (TangentSpace model : M → Type _)
  have hm : Measurable (fun x ↦ (⟨x, X x, Y x⟩ : P)) := by
    change @Measurable M P _ (borel P) _
    rw [show borel P = (borel (TangentBundle model M × TangentBundle model M)).comap
      (fun w : P ↦ ((⟨w.1, w.2.1⟩ : TangentBundle model M),
        (⟨w.1, w.2.2⟩ : TangentBundle model M))) from borel_comap]
    rw [← BorelSpace.measurable_eq (α := TangentBundle model M × TangentBundle model M)]
    exact measurable_comap_iff.mpr (hX.prodMk hY)
  have hc : Continuous (fun w : P ↦ inner ℝ w.2.1 w.2.2) :=
    hd.continuous.fst.inner_bundle hd.continuous.snd
  exact hc.measurable.comp hm

private theorem vector_approx (g : SmoothMetric M) (q : ℝ) (hq : 1 ≤ q)
    (f : M → Plane) (hf : MemLp f (ENNReal.ofReal q) (riemannianVolume g))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : C^∞⟮model, M; model, Plane⟯,
      eLpNorm (f - (u : M → Plane)) (ENNReal.ofReal q) (riemannianVolume g) < ENNReal.ofReal ε := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact Plane M
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
  have hs : DenseRange (fun u : C^∞⟮model, M; model, Plane⟯ ↦ (u : C(M, Plane))) := by
    rw [Metric.denseRange_iff]
    intro f δ hδ
    obtain ⟨u, hu, -⟩ := f.continuous.exists_contMDiff_approx model (⊤ : ℕ∞)
      (ε := fun _ ↦ δ) continuous_const (fun _ ↦ hδ)
    refine ⟨u, (ContinuousMap.dist_lt_iff hδ).mpr ?_⟩
    intro x
    simpa only [ContinuousMap.coe_apply, dist_comm] using hu x
  have hdC : DenseRange
      (ContinuousMap.toLp (ENNReal.ofReal q) (riemannianVolume g) ℝ : C(M, Plane) →L[ℝ]
        Lp Plane (ENNReal.ofReal q) (riemannianVolume g)) :=
    ContinuousMap.toLp_denseRange Plane (riemannianVolume g) ℝ ENNReal.ofReal_ne_top
  have hd : DenseRange (fun u : C^∞⟮model, M; model, Plane⟯ ↦
      ContinuousMap.toLp (ENNReal.ofReal q) (riemannianVolume g) ℝ (u : C(M, Plane))) :=
    hdC.comp hs (ContinuousMap.toLp (ENNReal.ofReal q) (riemannianVolume g) ℝ).continuous
  obtain ⟨u, hu⟩ := hd.exists_dist_lt (hf.toLp f) hε
  let hum : MemLp u (ENNReal.ofReal q) (riemannianVolume g) :=
    (u : C(M, Plane)).memLp (riemannianVolume g) ℝ
  have heq : hum.toLp u = ContinuousMap.toLp (ENNReal.ofReal q) (riemannianVolume g) ℝ
      (u : C(M, Plane)) := by
    apply Lp.ext
    exact hum.coeFn_toLp.trans ((u : C(M, Plane)).coeFn_toLp (riemannianVolume g)).symm
  have hdist : dist (hf.toLp f) (hum.toLp u) < ε := by rwa [heq]
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp] at hdist
  refine ⟨u, ?_⟩
  rw [← ENNReal.ofReal_toReal (hf.sub hum).eLpNorm_ne_top]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hdist

omit [BorelSpace M] [T2Space M] in
private theorem measurable_error (g : SmoothMetric M)
    (X Y : ∀ x : M, TangentSpace model x)
    (hX : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (X x : TangentBundle model M)))
    (hY : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (Y x : TangentBundle model M))) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    Measurable (fun x ↦ ‖X x - Y x‖) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hm := (((measurable_pairing g X X hX hX).sub
    (measurable_pairing g Y X hY hX)).sub
    ((measurable_pairing g X Y hX hY).sub
      (measurable_pairing g Y Y hY hY))).sqrt
  have hh : Measurable (fun x ↦ Real.sqrt (inner ℝ (X x - Y x) (X x - Y x))) := by
    simpa only [inner_sub_left, inner_sub_right, Pi.sub_apply] using hm
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using hh

omit [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem measurable_coordinate (g : SmoothMetric M) (p : M)
    (X : ∀ x : M, TangentSpace model x)
    (hX : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (X x : TangentBundle model M))) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    Measurable (fun x ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ x (X x)) := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hm : Measurable (τ.source.piecewise (fun v ↦ (τ v).2) (fun _ ↦ (0 : Plane))) :=
    τ.continuousOn.snd.measurable_piecewise continuousOn_const τ.open_source.measurableSet
  convert hm.comp hX using 1
  funext x
  simp only [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    Function.comp_apply, Set.piecewise, Trivialization.mem_source]
  rfl

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem smooth_cutoff_reconstruction (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (extChartAt model p).source)
    (u : M → Plane) (hu : ContMDiff model model ∞ u) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    ContMDiff model model.tangent ∞ (fun x ↦
      TotalSpace.mk' Plane x (χ x •
        (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ x (u x))) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  apply hχ.contMDiffOn.smul_section_of_tsupport (isOpen_extChartAt_source p) hs
  intro x hx
  have hxτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  apply ContMDiffAt.contMDiffWithinAt
  apply (τ.contMDiffAt_section_iff (IB := model) (n := ∞) hxτ).mpr
  apply (hu x).congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hxτ] with y hy
  rw [τ.symmL_apply hy]
  exact congrArg Prod.snd (τ.apply_mk_symm hy (u y))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem compact_coordinate_bounds (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ (extChartAt model p).source) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ x ∈ tsupport χ,
      (∀ v : TangentSpace model x, ‖τ.continuousLinearMapAt ℝ x v‖ ≤ A * ‖v‖) ∧
      (∀ v : Plane, ‖τ.symmL ℝ x v‖ ≤ B * ‖v‖) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let e := extChartAt model p
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let K := e '' tsupport χ
  have hK : IsCompact K := hc.image_of_continuousOn
    ((continuousOn_extChartAt (I := model) p).mono hs)
  have hKT : K ⊆ e.target := by
    rintro z ⟨x, hx, rfl⟩
    exact e.map_source (hs hx)
  obtain ⟨c, C, hc0, hcC, hbounds⟩ := exists_metricChart_uniformBounds g p K hK hKT
  have hC : 0 < C := hc0.trans_le hcC
  refine ⟨(Real.sqrt c)⁻¹, Real.sqrt C, inv_pos.mpr (Real.sqrt_pos.mpr hc0),
    Real.sqrt_pos.mpr hC, ?_⟩
  intro x hx
  have hxτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hs hx
  have hb := (hbounds (e x) ⟨x, hx, rfl⟩).2.2
  change ∀ v, c * ‖v‖ ^ 2 ≤ g.inner (e.symm (e x))
    (τ.symmL ℝ (e.symm (e x)) v) (τ.symmL ℝ (e.symm (e x)) v) ∧
    g.inner (e.symm (e x)) (τ.symmL ℝ (e.symm (e x)) v)
      (τ.symmL ℝ (e.symm (e x)) v) ≤ C * ‖v‖ ^ 2 at hb
  rw [e.left_inv (hs hx)] at hb
  have hsq (v : Plane) : c * ‖v‖ ^ 2 ≤ ‖τ.symmL ℝ x v‖ ^ 2 ∧
      ‖τ.symmL ℝ x v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
    have hv := hb v
    change c * ‖v‖ ^ 2 ≤ inner ℝ (τ.symmL ℝ x v) (τ.symmL ℝ x v) ∧
      inner ℝ (τ.symmL ℝ x v) (τ.symmL ℝ x v) ≤ C * ‖v‖ ^ 2 at hv
    simpa only [real_inner_self_eq_norm_sq] using hv
  constructor
  · intro v
    have hh := (hsq (τ.continuousLinearMapAt ℝ x v)).1
    rw [τ.symmL_continuousLinearMapAt hxτ] at hh
    have hh' : Real.sqrt c * ‖τ.continuousLinearMapAt ℝ x v‖ ≤ ‖v‖ := by
      apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (norm_nonneg _)).mp
      simpa only [mul_pow, Real.sq_sqrt hc0.le] using hh
    exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc0)).mpr hh'
  · intro v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    simpa only [mul_pow, Real.sq_sqrt hC.le] using (hsq v).2

private theorem localized_approx (g : SmoothMetric M) (q : ℝ) (hq : 1 ≤ q)
    (p : M) (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ (extChartAt model p).source)
    (X : ∀ x : M, TangentSpace model x)
    (hX : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (X x : TangentBundle model M))) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    MemLp (fun x ↦ ‖X x‖) (ENNReal.ofReal q) (riemannianVolume g) →
    ∀ ε : ℝ, 0 < ε → ∃ (Y : ∀ x : M, TangentSpace model x) (r : M → ℝ),
      ContMDiff model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M)) ∧
      (∀ x, 0 ≤ r x) ∧
      eLpNorm r (ENNReal.ofReal q) (riemannianVolume g) ≤ ENNReal.ofReal ε ∧
      ∀ x, ‖χ x • X x - Y x‖ ≤ r x := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro hXp ε hε
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let f : M → Plane := (tsupport χ).indicator (fun x ↦ τ.continuousLinearMapAt ℝ x (X x))
  have hfm : Measurable f := (measurable_coordinate g p X hX).indicator
    (isClosed_tsupport χ).measurableSet
  obtain ⟨A, B, hA, hB, hb⟩ := compact_coordinate_bounds g p χ hc hs
  have hf : MemLp f (ENNReal.ofReal q) (riemannianVolume g) := by
    apply (hXp.const_smul A).mono' hfm.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖f x‖ ≤ A * ‖X x‖
    by_cases hx : x ∈ tsupport χ
    · rw [show f x = τ.continuousLinearMapAt ℝ x (X x) from Set.indicator_of_mem hx _]
      exact (hb x hx).1 (X x)
    · rw [show f x = 0 from Set.indicator_of_notMem hx _, norm_zero]
      exact mul_nonneg hA.le (norm_nonneg _)
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hχ.continuous.continuousOn
  let C : ℝ := (|D| + 1) * B
  have hC : 0 < C := mul_pos (by positivity) hB
  have hχB (x : M) : ‖χ x‖ * B ≤ C := by
    apply mul_le_mul_of_nonneg_right _ hB.le
    exact (hD x (mem_univ x)).trans ((le_abs_self D).trans (by linarith))
  obtain ⟨u, hu⟩ := vector_approx g q hq f hf (div_pos hε hC)
  let Y : ∀ x : M, TangentSpace model x := fun x ↦ χ x • τ.symmL ℝ x (u x)
  let r : M → ℝ := fun x ↦ C * ‖f x - u x‖
  have hY : ContMDiff model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M)) :=
    smooth_cutoff_reconstruction g p χ hχ hs u u.contMDiff
  have hum : MemLp u (ENNReal.ofReal q) (riemannianVolume g) :=
    (u : C(M, Plane)).memLp (riemannianVolume g) ℝ
  have hr : eLpNorm r (ENNReal.ofReal q) (riemannianVolume g) ≤ ENNReal.ofReal ε := by
    have heq : eLpNorm r (ENNReal.ofReal q) (riemannianVolume g) =
        ENNReal.ofReal C * eLpNorm (f - (u : M → Plane))
          (ENNReal.ofReal q) (riemannianVolume g) := by
      change eLpNorm (C • (fun x ↦ ‖f x - u x‖)) _ _ = _
      rw [eLpNorm_const_smul]
      rw [show ‖C‖ₑ = ENNReal.ofReal C by rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos hC]]
      congr 1
      simpa only [Pi.sub_apply] using
        eLpNorm_norm (f - (u : M → Plane)) (hf.sub hum).aestronglyMeasurable
    rw [heq]
    calc
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (ε / C) := by gcongr
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_mul hC.le, mul_div_cancel₀ _ hC.ne']
  refine ⟨Y, r, hY, fun x ↦ mul_nonneg hC.le (norm_nonneg _), hr, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport χ
  · have hxτ : x ∈ τ.baseSet := by
      simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hs hx
    have hfX : τ.symmL ℝ x (f x) = X x := by
      rw [show f x = τ.continuousLinearMapAt ℝ x (X x) from Set.indicator_of_mem hx _]
      exact τ.symmL_continuousLinearMapAt hxτ _
    calc
      ‖χ x • X x - Y x‖ = ‖χ x‖ * ‖τ.symmL ℝ x (f x - u x)‖ := by
        simp only [Y, ← smul_sub, norm_smul, map_sub, hfX]
      _ ≤ ‖χ x‖ * (B * ‖f x - u x‖) :=
        mul_le_mul_of_nonneg_left ((hb x hx).2 _) (norm_nonneg _)
      _ ≤ C * ‖f x - u x‖ := by rw [← mul_assoc]; gcongr; exact hχB x
  · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp only [Y, hχ0, zero_smul, sub_self, norm_zero]
    exact mul_nonneg hC.le (norm_nonneg _)

/-- Smooth tangent sections are dense in every finite `Lq` space, `q ≥ 1`,
for the original smooth metric and its Riemannian volume. -/
theorem exists_smooth_tangent_Lp_approx (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    ∀ (q : ℝ), 1 ≤ q → ∀ X : ∀ x : M, TangentSpace model x,
      @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (X x : TangentBundle model M)) →
      MemLp (fun x ↦ ‖X x‖) (ENNReal.ofReal q) (riemannianVolume g) →
      ∀ ε : ℝ, 0 < ε → ∃ Y : ∀ x : M, TangentSpace model x,
        ContMDiff model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M)) ∧
        eLpNorm (fun x ↦ ‖X x - Y x‖) (ENNReal.ofReal q)
          (riemannianVolume g) < ENNReal.ofReal ε := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  intro q hq X hX hXp ε hε
  have hqE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  obtain ⟨n, p, χ, hχ, _, hc, hs, hsum⟩ := exists_finite_chart_partition (M := M)
  let δ : ℝ := ε / (n + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hlocal (i : Fin n) := localized_approx g q hq (p i) (χ i) (hχ i)
    (hc i) (hs i) X hX hXp δ hδ
  choose Y r hY _hr0 hr herr using hlocal
  let Z : ∀ x : M, TangentSpace model x := fun x ↦ ∑ i, Y i x
  have hZ : ContMDiff model model.tangent ∞ (fun x ↦ (Z x : TangentBundle model M)) :=
    ContMDiff.sum_section (fun i _ ↦ hY i)
  refine ⟨Z, hZ, ?_⟩
  have hm : AEStronglyMeasurable (fun x ↦ ‖X x - Z x‖) (riemannianVolume g) :=
    (measurable_error g X Z hX hZ.continuous.measurable).aestronglyMeasurable
  have hpoint (x : M) : ‖X x - Z x‖ ≤ ∑ i, r i x := by
    have heq : X x - Z x = ∑ i, (χ i x • X x - Y i x) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
    rw [heq]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ ↦ herr i x))
  calc
    eLpNorm (fun x ↦ ‖X x - Z x‖) (ENNReal.ofReal q) (riemannianVolume g) ≤
        eLpNorm (∑ i, r i) (ENNReal.ofReal q) (riemannianVolume g) := by
      apply eLpNorm_mono_real hm
      intro x
      simpa only [norm_norm, Finset.sum_apply] using hpoint x
    _ ≤ ∑ i, eLpNorm (r i) (ENNReal.ofReal q) (riemannianVolume g) := eLpNorm_sum_le hqE
    _ ≤ ∑ i : Fin n, ENNReal.ofReal δ := Finset.sum_le_sum (fun i _ ↦ hr i)
    _ = ENNReal.ofReal ((n : ℝ) * δ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    _ < ENNReal.ofReal ε := by
      apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
      have hcancel : ((n : ℝ) + 1) * δ = ε := by
        dsimp only [δ]
        exact mul_div_cancel₀ _ (by positivity)
      nlinarith

end CriticalPoint
