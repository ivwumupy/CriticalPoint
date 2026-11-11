module

public import CriticalPoint.Spectral.TracefreeVariationalSolver
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Tauto

/-!
# Actual L2 fields as data for the native tracefree variational problem

On a compact Hausdorff smooth Borel surface with fixed smooth metric, actual
chart-measurable endomorphism and tangent fields with scalar L2 Hilbert–Schmidt
and tangent norms define bounded functionals on the smooth mass and divergence
pairing spaces. Their canonical Riesz projections into the native completions
preserve the literal smooth integral pairings and have norms bounded by the
original fields' L2 norms. The projections are uniquely determined by those
pairings. The Hilbert–Schmidt norm is proved independent of the chosen actual
metric orthonormal basis; its scalar L2 measurability is an explicit hypothesis.

The principal theorem gives a unique native H1 solution to the original-data
integral equation against every actual smooth tracefree test, proves the
equivalent equation for all completed H1 tests, and bounds every solution by one
positive metric-only constant times the original data norms. It applies the
proved native variational theorem after constructing the genuine field lifts.
No solution, coercivity, estimate, or regularity premise is supplied.

Chart measurability uses the canonical tangent and Hom trivializations on their
actual base sets. A finite chart cover reconstructs Borel measurability of the
actual section, without adding a global dependent measurable instance. For the
mass contraction with a symmetric smooth test V, the invariant equality to
trace(V composed with A) proves scalar measurability in operator coordinates;
there is no measurability assumption on an arbitrarily chosen orthonormal frame.
The tangent pairing is continuous on the actual bundle before composition with
the measurable section. Finite-dimensional Cauchy–Schwarz and genuine L2 Holder
prove integrability and the exact component bound. Extension along the dense
native smooth inclusion and Riesz give the projected data; density also extends
the true variational identity from smooth tests to all native H1 tests.

The actual tangent field G is not identified with the smooth-divergence range
completion. Only its canonical projected pairing datum belongs to that space.
The solution remains a native H1 completion element: actual measurable tensor
realization, mass injectivity, local elliptic regularity, and the later L1-to-Lp
remainder correction require separate results.

Source: Gu–Yau, `critical-points.pdf`, Theorem 3.6, equation (3.3) and its H1
bound, with the actual A,G from Proposition 3.5 as intended input.
-/

@[expose] public section

open Bundle MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

section GenericMeasurability
variable {B F : Type*} {E : B → Type*}
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [CompactSpace B]
  [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [∀ x, Nonempty (E x)]

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [∀ x, Nonempty (E x)] in
private lemma measurable_of_finite_chart_restrictions {Z : Type*} [MeasurableSpace Z]
    (σ : B → Z) (hσ : ∀ p : B,
      Measurable (fun x : (trivializationAt F E p).baseSet ↦ σ x)) : Measurable σ := by
  let S : B → Set B := fun p ↦ (trivializationAt F E p).baseSet
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover S
    (fun p ↦ (trivializationAt F E p).open_baseSet) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt F E x⟩)
  intro s hs
  have he : σ ⁻¹' s = ⋃ p ∈ t, (S p ∩ σ ⁻¹' s) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      exact Set.mem_iUnion₂.mpr ⟨p, hp, hxp, hx⟩
    · intro x hx
      obtain ⟨p, _, _, hxs⟩ := Set.mem_iUnion₂.mp hx
      exact hxs
  rw [he]
  apply t.measurableSet_biUnion
  intro p _
  have hpre := hσ p hs
  have himage := ((trivializationAt F E p).open_baseSet.measurableSet).subtype_image hpre
  convert himage using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists, exists_and_right,
    exists_eq_right]
  tauto

/-- Chart-local measurability of an actual section, without a dependent measurable instance. -/
def SectionChartMeasurable (σ : ∀ x : B, E x) : Prop :=
  ∀ p : B, Measurable (fun x : (trivializationAt F E p).baseSet ↦
    ((trivializationAt F E p) (TotalSpace.mk' F x.1 (σ x.1))).2)

private lemma measurable_section_of_chart {σ : ∀ x : B, E x}
    (hσ : SectionChartMeasurable (F := F) σ) :
    @Measurable B (TotalSpace F E) _ (borel (TotalSpace F E))
      (fun x ↦ TotalSpace.mk' F x (σ x)) := by
  let _measurable : MeasurableSpace (TotalSpace F E) := borel _
  let _borel : BorelSpace (TotalSpace F E) := ⟨rfl⟩
  apply measurable_of_finite_chart_restrictions (F := F) (E := E)
  intro p
  let e := trivializationAt F E p
  have hR : Continuous (fun q : e.baseSet × F ↦
      TotalSpace.mk' F q.1.1 (e.symm q.1.1 q.2)) :=
    e.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q ↦ ⟨q.1.2, Set.mem_univ q.2⟩)
  have hm := hR.measurable.comp (measurable_id.prodMk (hσ p))
  convert hm using 1
  funext x
  change TotalSpace.mk' F x.1 (σ x.1) =
    TotalSpace.mk' F x.1 (e.symm x.1 (e (TotalSpace.mk' F x.1 (σ x.1))).2)
  rw [Trivialization.symm_apply_apply_mk e x.2]

end GenericMeasurability

section ActualPairings
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

private def modelTrace : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.trace ℝ Plane A.toLinearMap
      map_add' := fun A B ↦ (LinearMap.trace ℝ Plane).map_add A.toLinearMap B.toLinearMap
      map_smul' := fun a A ↦ (LinearMap.trace ℝ Plane).map_smul a A.toLinearMap }

private lemma measurable_trace_comp
    (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (V : TracefreeSmooth g) :
    Measurable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      ((V.1 x).comp (A x)).toLinearMap) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply measurable_of_finite_chart_restrictions
    (F := Plane →L[ℝ] Plane)
    (E := fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x)
  intro p
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
  let t := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hVc : Continuous (fun x : e.baseSet ↦ (e (TotalSpace.mk' (Plane →L[ℝ] Plane) x.1 (V.1 x.1))).2) :=
    (e.continuousOn.comp_continuous (V.1.contMDiff.continuous.comp continuous_subtype_val)
      (fun x ↦ e.mem_source.mpr x.2)).snd
  have hcomp : Measurable (fun x : e.baseSet ↦
      (e (TotalSpace.mk' (Plane →L[ℝ] Plane) x.1 (V.1 x.1))).2.comp
        (e (TotalSpace.mk' (Plane →L[ℝ] Plane) x.1 (A x.1))).2) :=
    ((continuous_fst.clm_comp continuous_snd).measurable.comp (hVc.measurable.prodMk (hA p)))
  have hm := modelTrace.continuous.measurable.comp hcomp
  convert hm using 1
  funext x
  have hx : x.1 ∈ t.baseSet := x.2.1
  change LinearMap.trace ℝ (TangentSpace model x.1) ((V.1 x.1).comp (A x.1)).toLinearMap =
    LinearMap.trace ℝ Plane
      ((ContinuousLinearMap.inCoordinates Plane (TangentSpace model : M → Type _)
        Plane (TangentSpace model : M → Type _) p x.1 p x.1 (V.1 x.1)).comp
      (ContinuousLinearMap.inCoordinates Plane (TangentSpace model : M → Type _)
        Plane (TangentSpace model : M → Type _) p x.1 p x.1 (A x.1))).toLinearMap
  rw [ContinuousLinearMap.inCoordinates_eq hx hx, ContinuousLinearMap.inCoordinates_eq hx hx]
  have hcancel := (t.continuousLinearEquivAt ℝ x.1 hx).symm_apply_apply
  have heq :
      ((t.continuousLinearEquivAt ℝ x.1 hx).toContinuousLinearMap.comp
        ((V.1 x.1).comp (t.continuousLinearEquivAt ℝ x.1 hx).symm.toContinuousLinearMap)).comp
      ((t.continuousLinearEquivAt ℝ x.1 hx).toContinuousLinearMap.comp
        ((A x.1).comp (t.continuousLinearEquivAt ℝ x.1 hx).symm.toContinuousLinearMap)) =
      (t.continuousLinearEquivAt ℝ x.1 hx).toContinuousLinearMap.comp
        (((V.1 x.1).comp (A x.1)).comp (t.continuousLinearEquivAt ℝ x.1 hx).symm.toContinuousLinearMap) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hcancel]
  rw [heq]
  simpa only [LinearEquiv.conj_apply, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.comp_assoc, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    ContinuousLinearEquiv.toLinearEquiv_symm] using
    (LinearMap.trace_conj' ((V.1 x.1).comp (A x.1)).toLinearMap
      (t.continuousLinearEquivAt ℝ x.1 hx).toLinearEquiv).symm

private lemma measurable_tangent_pairing (g : SmoothMetric M)
    (G : ∀ x : M, TangentSpace model x)
    (hG : SectionChartMeasurable (F := Plane) G)
    (Z : ∀ x : M, TangentSpace model x)
    (hZ : Continuous (fun x ↦ (Z x : TangentBundle model M))) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    Measurable (fun x ↦ inner ℝ (G x) (Z x)) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _measurable : MeasurableSpace (TangentBundle model M) := borel _
  let _borel : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  have _continuous : IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _) :=
    inferInstanceAs (let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _))
  have hf : Continuous (fun w : TangentBundle model M ↦ inner ℝ w.2 (Z w.1)) :=
    continuous_id.inner_bundle (hZ.comp (FiberBundle.continuous_proj Plane
      (TangentSpace model : M → Type _)))
  exact hf.measurable.comp (measurable_section_of_chart hG)

end ActualPairings


private lemma l2_pairing_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f a b : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hab : ∀ x, |f x| ≤ |a x| * |b x|) :
    Integrable f μ ∧ |∫ x, f x ∂μ| ≤
      ‖ha.toLp a‖ * ‖hb.toLp b‖ := by
  have habL : Integrable (fun x ↦ |a x| * |b x|) μ := by
    have h := ha.norm.integrable_mul hb.norm
    change Integrable (fun x ↦ ‖a x‖ * ‖b x‖) μ at h
    simpa only [Real.norm_eq_abs] using h
  have hfi : Integrable f μ := habL.mono' hf (Filter.Eventually.of_forall (by
    intro x
    simpa only [Real.norm_eq_abs] using hab x))
  refine ⟨hfi, ?_⟩
  have hinner : (∫ x, |a x| * |b x| ∂μ) =
      inner ℝ (ha.norm.toLp (fun x ↦ ‖a x‖)) (hb.norm.toLp (fun x ↦ ‖b x‖)) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.norm.coeFn_toLp, hb.norm.coeFn_toLp] with x hax hbx
    rw [hax, hbx]
    simp only [Real.norm_eq_abs, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorma : ‖ha.norm.toLp (fun x ↦ ‖a x‖)‖ = ‖ha.toLp a‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm a ha.aestronglyMeasurable]
  have hnormb : ‖hb.norm.toLp (fun x ↦ ‖b x‖)‖ = ‖hb.toLp b‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm b hb.aestronglyMeasurable]
  calc
    |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, |a x| * |b x| ∂μ := integral_mono hfi.abs habL hab
    _ ≤ _ := by rw [hinner, ← hnorma, ← hnormb]; exact real_inner_le_norm _ _

private lemma sum_inner_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : Fin 2 → E) : |∑ i, inner ℝ (a i) (b i)| ≤
      Real.sqrt (∑ i, ‖a i‖ ^ 2) * Real.sqrt (∑ i, ‖b i‖ ^ 2) := by
  let av : PiLp 2 (fun _ : Fin 2 ↦ E) := WithLp.toLp 2 a
  let bv : PiLp 2 (fun _ : Fin 2 ↦ E) := WithLp.toLp 2 b
  have han : ‖av‖ = Real.sqrt (∑ i, ‖a i‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg av), PiLp.norm_sq_eq_of_L2]
  have hbn : ‖bv‖ = Real.sqrt (∑ i, ‖b i‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg bv), PiLp.norm_sq_eq_of_L2]
  rw [← han, ← hbn]
  exact norm_inner_le_norm (𝕜 := ℝ) av bv


section ActualL2
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The intrinsic metric Hilbert–Schmidt norm of an actual tangent endomorphism. -/
def tracefreeFieldMassNorm (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) : ℝ :=
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  Real.sqrt (∑ i, ‖A x (tracefreeBasis g x i)‖ ^ 2)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The actual Hilbert–Schmidt norm is independent of the chosen metric orthonormal basis. -/
theorem tracefreeFieldMassNorm_eq_basis (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x),
      tracefreeFieldMassNorm g A x = Real.sqrt (∑ i, ‖A x (b i)‖ ^ 2) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro b
  have hs : ∀ c : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x),
      ∑ i, ‖A x (c i)‖ ^ 2 =
        LinearMap.trace ℝ (TangentSpace model x) ((A x).adjoint.comp (A x)).toLinearMap := by
    intro c
    rw [LinearMap.trace_eq_sum_inner _ c]
    apply Finset.sum_congr rfl
    intro i _
    change ‖A x (c i)‖ ^ 2 = inner ℝ (c i) ((A x).adjoint (A x (c i)))
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  change Real.sqrt (∑ i, ‖A x (tracefreeBasis g x i)‖ ^ 2) = _
  rw [hs (tracefreeBasis g x), hs b]

/-- The actual metric norm of a tangent field. -/
def tracefreeFieldTangentNorm (g : SmoothMetric M)
    (G : ∀ x : M, TangentSpace model x) (x : M) : ℝ :=
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ‖G x‖

/-- Literal Hilbert–Schmidt pairing with the actual smooth test tensor. -/
def tracefreeFieldMassPair (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (V : TracefreeSmooth g) (x : M) : ℝ :=
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∑ i, inner ℝ (A x (tracefreeBasis g x i)) (V.1 x (tracefreeBasis g x i))

/-- Literal metric pairing with the actual smooth divergence. -/
def tracefreeFieldDivergencePair (g : SmoothMetric M)
    (G : ∀ x : M, TangentSpace model x) (V : TracefreeSmooth g) (x : M) : ℝ :=
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  inner ℝ (G x) (endomorphismDivergence V.1 x)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma actual_mass_eq_trace (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (V : TracefreeSmooth g) (x : M) : tracefreeFieldMassPair g A V x =
      LinearMap.trace ℝ (TangentSpace model x) ((V.1 x).comp (A x)).toLinearMap := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [LinearMap.trace_eq_sum_inner _ (tracefreeBasis g x)]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (A x _) (V.1 x _) = inner ℝ _ (V.1 x (A x _))
  rw [← V.selfAdjoint g]
  exact real_inner_comm _ _

omit [T2Space M] in
private lemma actual_mass_measurable (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (V : TracefreeSmooth g) : Measurable (tracefreeFieldMassPair g A V) := by
  have he := funext (actual_mass_eq_trace g A V)
  rw [he]
  exact measurable_trace_comp g A hA V

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma smooth_mass_continuous (g : SmoothMetric M) (V : TracefreeSmooth g) :
    Continuous (tracefreeFieldMassPair g V.1 V) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [funext (actual_mass_eq_trace g V.1 V)]
  rw [continuous_iff_continuousAt]
  intro p
  let t := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hp : p ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ p
  let C : M → Plane →L[ℝ] Plane := fun x ↦ ContinuousLinearMap.inCoordinates
    Plane (TangentSpace model : M → Type _) Plane (TangentSpace model : M → Type _)
    p x p x (V.1 x)
  have hC : ContinuousAt C p := ((contMDiffAt_hom_bundle _).mp (V.1.contMDiff p)).2.continuousAt
  have htr : ContinuousAt (fun x ↦ modelTrace ((C x).comp (C x))) p :=
    modelTrace.continuous.continuousAt.comp (hC.clm_comp hC)
  apply htr.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hp] with x hx
  dsimp only [C, modelTrace]
  rw [ContinuousLinearMap.inCoordinates_eq hx hx]
  have heq :
      ((t.continuousLinearEquivAt ℝ x hx).toContinuousLinearMap.comp
        ((V.1 x).comp (t.continuousLinearEquivAt ℝ x hx).symm.toContinuousLinearMap)).comp
      ((t.continuousLinearEquivAt ℝ x hx).toContinuousLinearMap.comp
        ((V.1 x).comp (t.continuousLinearEquivAt ℝ x hx).symm.toContinuousLinearMap)) =
      (t.continuousLinearEquivAt ℝ x hx).toContinuousLinearMap.comp
        (((V.1 x).comp (V.1 x)).comp (t.continuousLinearEquivAt ℝ x hx).symm.toContinuousLinearMap) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [heq]
  change LinearMap.trace ℝ (TangentSpace model x) ((V.1 x).comp (V.1 x)).toLinearMap =
    LinearMap.trace ℝ Plane
      ((t.continuousLinearEquivAt ℝ x hx).toContinuousLinearMap.comp
        (((V.1 x).comp (V.1 x)).comp
          (t.continuousLinearEquivAt ℝ x hx).symm.toContinuousLinearMap)).toLinearMap
  simpa only [LinearEquiv.conj_apply, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.comp_assoc, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    ContinuousLinearEquiv.toLinearEquiv_symm] using
    (LinearMap.trace_conj' ((V.1 x).comp (V.1 x)).toLinearMap
      (t.continuousLinearEquivAt ℝ x hx).toLinearEquiv).symm

private lemma smooth_component_l2 (g : SmoothMetric M) (p : TracefreePairingPart)
    (V : TracefreeSmooth g) (hp : p = .mass ∨ p = .divergence) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ h : MemLp (if p = .mass then tracefreeFieldMassNorm g V.1 else
        tracefreeFieldTangentNorm g (endomorphismDivergence V.1)) 2 (riemannianVolume g),
      ‖h.toLp _‖ = ‖tracefreeSmoothToCompletion g p V‖ := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let f : M → ℝ := if p = .mass then tracefreeFieldMassNorm g V.1 else
    tracefreeFieldTangentNorm g (endomorphismDivergence V.1)
  have hfc : Continuous f := by
    rcases hp with rfl | rfl
    · have he : f = fun x ↦ Real.sqrt (tracefreeFieldMassPair g V.1 V x) := by
        funext x
        simp only [f, ite_eq_left rfl, tracefreeFieldMassNorm, tracefreeFieldMassPair,
          real_inner_self_eq_norm_sq]
      rw [he]
      exact (smooth_mass_continuous g V).sqrt
    · have hc : ContMDiff model model.tangent ∞
          (fun x ↦ (endomorphismDivergence V.1 x : TangentBundle model M)) :=
        fun x ↦ endomorphismDivergence_contMDiffAt V.1 (V.1.contMDiff x)
      have hc' := hc.inner_bundle hc
      have he : f = fun x ↦ Real.sqrt (inner ℝ (endomorphismDivergence V.1 x)
          (endomorphismDivergence V.1 x)) := by
        funext x
        simp [f, tracefreeFieldTangentNorm, Real.sqrt_sq]
      rw [he]
      exact hc'.continuous.sqrt
  have hf : MemLp f 2 (riemannianVolume g) :=
    hfc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hf, ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖hf.toLp f‖ ^ 2 = inner ℝ (hf.toLp f) (hf.toLp f) := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ x, (f x) ^ 2 ∂riemannianVolume g := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    _ = tracefreePair g p V V := by
      unfold tracefreePair
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      rcases hp with rfl | rfl
      · simp only [f, ite_eq_left rfl, tracefreeFieldMassNorm, tracefreeIntegrand,
          tracefreeMassIntegrand, real_inner_self_eq_norm_sq]
        exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      · simp [f, tracefreeFieldTangentNorm, tracefreeIntegrand, tracefreeDivergenceIntegrand]
    _ = ‖tracefreeSmoothToCompletion g p V‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, tracefreeSmoothToCompletion_inner]

private lemma actual_mass_pair_bound (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hL : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g))
    (V : TracefreeSmooth g) :
    Integrable (tracefreeFieldMassPair g A V) (riemannianVolume g) ∧
    |∫ x, tracefreeFieldMassPair g A V x ∂riemannianVolume g| ≤
      ‖hL.toLp _‖ * ‖tracefreeSmoothToCompletion g .mass V‖ := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hV, hn⟩ := smooth_component_l2 g .mass V (Or.inl rfl)
  change MemLp (tracefreeFieldMassNorm g V.1) 2 (riemannianVolume g) at hV
  change ‖hV.toLp (tracefreeFieldMassNorm g V.1)‖ = ‖tracefreeSmoothToCompletion g .mass V‖ at hn
  have h := l2_pairing_bound (actual_mass_measurable g A hA V).aestronglyMeasurable hL hV
    (fun x ↦ (sum_inner_bound
      (fun i ↦ A x (tracefreeBasis g x i)) (fun i ↦ V.1 x (tracefreeBasis g x i))).trans_eq (by
        simp only [tracefreeFieldMassNorm, abs_of_nonneg (Real.sqrt_nonneg _)]))
  rw [hn] at h
  exact h

private lemma actual_div_pair_bound (g : SmoothMetric M)
    (G : ∀ x : M, TangentSpace model x)
    (hG : SectionChartMeasurable (F := Plane) G)
    (hL : MemLp (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g))
    (V : TracefreeSmooth g) :
    Integrable (tracefreeFieldDivergencePair g G V) (riemannianVolume g) ∧
    |∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g| ≤
      ‖hL.toLp _‖ * ‖tracefreeSmoothToCompletion g .divergence V‖ := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hV, hn⟩ := smooth_component_l2 g .divergence V (Or.inr rfl)
  change MemLp (tracefreeFieldTangentNorm g (endomorphismDivergence V.1)) 2
    (riemannianVolume g) at hV
  change ‖hV.toLp (tracefreeFieldTangentNorm g (endomorphismDivergence V.1))‖ =
    ‖tracefreeSmoothToCompletion g .divergence V‖ at hn
  have hc : ContMDiff model model.tangent ∞
      (fun x ↦ (endomorphismDivergence V.1 x : TangentBundle model M)) :=
    fun x ↦ endomorphismDivergence_contMDiffAt V.1 (V.1.contMDiff x)
  have hm := measurable_tangent_pairing g G hG _ hc.continuous
  have h := l2_pairing_bound hm.aestronglyMeasurable hL hV (by
    intro x
    simpa only [tracefreeFieldTangentNorm, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
      using norm_inner_le_norm (𝕜 := ℝ) (G x) (endomorphismDivergence V.1 x))
  rw [hn] at h
  exact h

section SmoothDivergenceLinearity
variable (g : SmoothMetric M)
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]
local instance : IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
local notation "∇" => CovariantDerivative.leviCivitaConnection model M

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma actual_derivative_add (U V : TracefreeSmooth g) (x : M) :
    endomorphismDerivative (fun y ↦ U.1 y + V.1 y) x =
      endomorphismDerivative U.1 x + endomorphismDerivative V.1 x := by
  ext v w
  let Z : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane w
  have hZ := FiberBundle.contMDiffAt_extend (k := ∞) model Plane w
  have hUZ := (U.1.contMDiff x).clm_bundle_apply hZ
  have hVZ := (V.1.contMDiff x).clm_bundle_apply hZ
  have hsum : (fun y ↦ (U.1 y + V.1 y) (Z y)) =
      (fun y ↦ U.1 y (Z y)) + (fun y ↦ V.1 y (Z y)) := rfl
  have hsumD := endomorphismDerivative_apply (fun y ↦ U.1 y + V.1 y)
    (((U.1.contMDiff x).add_section (V.1.contMDiff x)).mdifferentiableAt (by simp)) Z
    (hZ.mdifferentiableAt (by simp)) v
  have huD := endomorphismDerivative_apply U.1
    ((U.1.contMDiff x).mdifferentiableAt (by simp)) Z (hZ.mdifferentiableAt (by simp)) v
  have hvD := endomorphismDerivative_apply V.1
    ((V.1.contMDiff x).mdifferentiableAt (by simp)) Z (hZ.mdifferentiableAt (by simp)) v
  simp only [Z, FiberBundle.extend_apply_self] at hsumD huD hvD
  rw [hsum, (∇).isCovariantDerivativeOnUniv.add
    (hUZ.mdifferentiableAt (by simp)) (hVZ.mdifferentiableAt (by simp))] at hsumD
  simpa only [Pi.add_apply, add_apply, sub_add_sub_comm, huD, hvD] using hsumD

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma actual_derivative_smul (U : TracefreeSmooth g) (r : ℝ) (x : M) :
    endomorphismDerivative (fun y ↦ r • U.1 y) x = r • endomorphismDerivative U.1 x := by
  ext v w
  let Z : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane w
  have hZ := FiberBundle.contMDiffAt_extend (k := ∞) model Plane w
  have hUZ := (U.1.contMDiff x).clm_bundle_apply hZ
  have hsum : (fun y ↦ (r • U.1 y) (Z y)) = r • (fun y ↦ U.1 y (Z y)) := rfl
  have hd := endomorphismDerivative_apply (fun y ↦ r • U.1 y)
    (((U.1.contMDiff x).const_smul_section).mdifferentiableAt (by simp)) Z
    (hZ.mdifferentiableAt (by simp)) v
  have huD := endomorphismDerivative_apply U.1
    ((U.1.contMDiff x).mdifferentiableAt (by simp)) Z (hZ.mdifferentiableAt (by simp)) v
  simp only [Z, FiberBundle.extend_apply_self] at hd huD
  rw [hsum, (∇).isCovariantDerivativeOnUniv.smul_const r
    (hUZ.mdifferentiableAt (by simp))] at hd
  simpa only [Pi.smul_apply, smul_apply, smul_sub, huD] using hd

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma actual_divergence_add (U V : TracefreeSmooth g) (x : M) :
    endomorphismDivergence (U + V).1 x =
      endomorphismDivergence U.1 x + endomorphismDivergence V.1 x := by
  apply ext_inner_right ℝ
  intro v
  change inner ℝ (endomorphismDivergence (fun y ↦ U.1 y + V.1 y) x) v = _
  rw [inner_endomorphismDivergence, inner_add_left, inner_endomorphismDivergence,
    inner_endomorphismDivergence, actual_derivative_add g U V]
  simp only [ContinuousLinearMap.flip_add, add_apply,
    ContinuousLinearMap.toLinearMap_add, map_add]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma actual_divergence_smul (U : TracefreeSmooth g) (r : ℝ) (x : M) :
    endomorphismDivergence (r • U).1 x = r • endomorphismDivergence U.1 x := by
  apply ext_inner_right ℝ
  intro v
  change inner ℝ (endomorphismDivergence (fun y ↦ r • U.1 y) x) v = _
  rw [inner_endomorphismDivergence, real_inner_smul_left, inner_endomorphismDivergence,
    actual_derivative_smul g U]
  simp only [ContinuousLinearMap.flip_smul, smul_apply,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

end SmoothDivergenceLinearity

private def massFieldLinearFunctional (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hL : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g)) : TracefreeSmooth g →ₗ[ℝ] ℝ where
  toFun V := ∫ x, tracefreeFieldMassPair g A V x ∂riemannianVolume g
  map_add' U V := by
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    change (∫ x, tracefreeFieldMassPair g A (U + V) x ∂riemannianVolume g) = _
    have he : tracefreeFieldMassPair g A (U + V) =
        fun x ↦ tracefreeFieldMassPair g A U x + tracefreeFieldMassPair g A V x := by
      funext x
      simp only [tracefreeFieldMassPair, Submodule.coe_add, ContMDiffSection.coe_add,
        Pi.add_apply, add_apply, inner_add_right, Finset.sum_add_distrib]
    rw [he, integral_add (actual_mass_pair_bound g A hA hL U).1 (actual_mass_pair_bound g A hA hL V).1]
  map_smul' r V := by
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    change (∫ x, tracefreeFieldMassPair g A (r • V) x ∂riemannianVolume g) = _
    have he : tracefreeFieldMassPair g A (r • V) =
        fun x ↦ r * tracefreeFieldMassPair g A V x := by
      funext x
      simp only [tracefreeFieldMassPair, Submodule.coe_smul, ContMDiffSection.coe_smul,
        Pi.smul_apply, smul_apply, inner_smul_right, ← Finset.mul_sum]
    rw [he, integral_const_mul]
    rfl

private def divFieldLinearFunctional (g : SmoothMetric M)
    (G : ∀ x : M, TangentSpace model x)
    (hG : SectionChartMeasurable (F := Plane) G)
    (hL : MemLp (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g)) : TracefreeSmooth g →ₗ[ℝ] ℝ where
  toFun V := ∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g
  map_add' U V := by
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    change (∫ x, tracefreeFieldDivergencePair g G (U + V) x ∂riemannianVolume g) = _
    have he : tracefreeFieldDivergencePair g G (U + V) =
        fun x ↦ tracefreeFieldDivergencePair g G U x + tracefreeFieldDivergencePair g G V x := by
      funext x
      simp only [tracefreeFieldDivergencePair, actual_divergence_add g U V, inner_add_right]
    rw [he, integral_add (actual_div_pair_bound g G hG hL U).1 (actual_div_pair_bound g G hG hL V).1]
  map_smul' r V := by
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    change (∫ x, tracefreeFieldDivergencePair g G (r • V) x ∂riemannianVolume g) = _
    have he : tracefreeFieldDivergencePair g G (r • V) =
        fun x ↦ r * tracefreeFieldDivergencePair g G V x := by
      funext x
      simp only [tracefreeFieldDivergencePair, actual_divergence_smul g V r, inner_smul_right]
    rw [he, integral_const_mul]
    rfl

private def fieldFunctionalProjection (g : SmoothMetric M) (p : TracefreePairingPart)
    (f : TracefreeSmooth g →ₗ[ℝ] ℝ) : TracefreeCompletion g p :=
  (InnerProductSpace.toDual ℝ (TracefreeCompletion g p)).symm
    (f.extendOfNorm (tracefreeSmoothToCompletion g p))

private lemma field_projection_pair (g : SmoothMetric M) (p : TracefreePairingPart)
    (f : TracefreeSmooth g →ₗ[ℝ] ℝ) {C : ℝ}
    (hf : ∀ V, ‖f V‖ ≤ C * ‖tracefreeSmoothToCompletion g p V‖) (V : TracefreeSmooth g) :
    inner ℝ (fieldFunctionalProjection g p f) (tracefreeSmoothToCompletion g p V) = f V := by
  rw [fieldFunctionalProjection, InnerProductSpace.toDual_symm_apply]
  exact LinearMap.extendOfNorm_eq (tracefreeSmoothToCompletion_denseRange g p) ⟨C, hf⟩ V

private lemma field_projection_norm (g : SmoothMetric M) (p : TracefreePairingPart)
    (f : TracefreeSmooth g →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ V, ‖f V‖ ≤ C * ‖tracefreeSmoothToCompletion g p V‖) :
    ‖fieldFunctionalProjection g p f‖ ≤ C := by
  unfold fieldFunctionalProjection
  rw [(InnerProductSpace.toDual ℝ (TracefreeCompletion g p)).symm.norm_map]
  exact LinearMap.opNorm_extendOfNorm_le (tracefreeSmoothToCompletion_denseRange g p) hC hf

/-- The canonical Riesz projection of actual L2 tensor data into the native mass completion.
It preserves the literal pairings with all actual smooth tracefree tests. -/
@[no_expose] def tracefreeFieldMassData (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hL : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g)) : TracefreeCompletion g .mass :=
  fieldFunctionalProjection g .mass (massFieldLinearFunctional g A hA hL)

/-- The canonical Riesz projection of actual tangent L2 data into the native
smooth-divergence range completion. No identification of the actual field with
an element of that completion is made. -/
@[no_expose] def tracefreeFieldDivergenceData (g : SmoothMetric M)
    (G : ∀ x : M, TangentSpace model x)
    (hG : SectionChartMeasurable (F := Plane) G)
    (hL : MemLp (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g)) :
    TracefreeCompletion g .divergence :=
  fieldFunctionalProjection g .divergence (divFieldLinearFunctional g G hG hL)

private lemma mass_projection_pair (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hL : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g)) (V : TracefreeSmooth g) :
    inner ℝ (tracefreeFieldMassData g A hA hL) (tracefreeSmoothToCompletion g .mass V) =
      ∫ x, tracefreeFieldMassPair g A V x ∂riemannianVolume g := by
  apply field_projection_pair g .mass (massFieldLinearFunctional g A hA hL)
  intro W
  exact (actual_mass_pair_bound g A hA hL W).2

private lemma div_projection_pair (g : SmoothMetric M)
    (G : ∀ x : M, TangentSpace model x)
    (hG : SectionChartMeasurable (F := Plane) G)
    (hL : MemLp (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g)) (V : TracefreeSmooth g) :
    inner ℝ (tracefreeFieldDivergenceData g G hG hL) (tracefreeSmoothToCompletion g .divergence V) =
      ∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g := by
  apply field_projection_pair g .divergence (divFieldLinearFunctional g G hG hL)
  intro W
  exact (actual_div_pair_bound g G hG hL W).2

private lemma mass_projection_norm (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hL : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g)) :
    ‖tracefreeFieldMassData g A hA hL‖ ≤ ‖hL.toLp _‖ := by
  apply field_projection_norm g .mass (massFieldLinearFunctional g A hA hL) (norm_nonneg _)
  intro W
  exact (actual_mass_pair_bound g A hA hL W).2

private lemma div_projection_norm (g : SmoothMetric M)
    (G : ∀ x : M, TangentSpace model x)
    (hG : SectionChartMeasurable (F := Plane) G)
    (hL : MemLp (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g)) :
    ‖tracefreeFieldDivergenceData g G hG hL‖ ≤ ‖hL.toLp _‖ := by
  apply field_projection_norm g .divergence (divFieldLinearFunctional g G hG hL) (norm_nonneg _)
  intro W
  exact (actual_div_pair_bound g G hG hL W).2

private lemma projection_unique_of_smooth_pairings (g : SmoothMetric M)
    (p : TracefreePairingPart) {Z W : TracefreeCompletion g p}
    (h : ∀ V : TracefreeSmooth g, inner ℝ Z (tracefreeSmoothToCompletion g p V) =
      inner ℝ W (tracefreeSmoothToCompletion g p V)) : Z = W := by
  apply ext_inner_right ℝ
  intro Y
  exact (tracefreeSmoothToCompletion_denseRange g p).induction
    (by rintro _ ⟨V, rfl⟩; exact h V)
    (isClosed_eq (innerSL ℝ Z).continuous (innerSL ℝ W).continuous) Y

/-- The literal actual-data equation is equivalent to the native completed
variational equation. Density is used only for the test argument. -/
private lemma field_equation_iff (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (G : ∀ x : M, TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hG : SectionChartMeasurable (F := Plane) G)
    (hLA : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g))
    (hLG : MemLp (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g))
    (B : TracefreeH1 g) :
    (∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g B (tracefreeSmoothToCompletion g .h1 V) =
        (∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g) +
        (∫ x, tracefreeFieldMassPair g A V x ∂riemannianVolume g)) ↔
    ∀ V : TracefreeH1 g, tracefreeH1DivergenceForm g B V =
      inner ℝ (tracefreeFieldDivergenceData g G hG hLG) (tracefreeH1Divergence g V) +
      inner ℝ (tracefreeFieldMassData g A hA hLA) (tracefreeH1Mass g V) := by
  have hs : ∀ V : TracefreeSmooth g,
      inner ℝ (tracefreeFieldDivergenceData g G hG hLG)
          (tracefreeH1Divergence g (tracefreeSmoothToCompletion g .h1 V)) +
        inner ℝ (tracefreeFieldMassData g A hA hLA)
          (tracefreeH1Mass g (tracefreeSmoothToCompletion g .h1 V)) =
      (∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g) +
        (∫ x, tracefreeFieldMassPair g A V x ∂riemannianVolume g) := by
    intro V
    rw [tracefreeH1ToComponent_smooth, tracefreeH1ToComponent_smooth,
      div_projection_pair g G hG hLG, mass_projection_pair g A hA hLA]
  constructor
  · intro h V
    exact (tracefreeSmoothToCompletion_denseRange g .h1).induction
      (by rintro _ ⟨W, rfl⟩; rw [hs W]; exact h W)
      (isClosed_eq (tracefreeH1DivergenceForm g B).continuous
        (((innerSL ℝ _).continuous.comp (tracefreeH1Divergence g).continuous).add
          ((innerSL ℝ _).continuous.comp (tracefreeH1Mass g).continuous))) V
  · intro h V
    rw [h, hs V]

/-- Actual chart-measurable L2 tensor and tangent data determine canonical native
Riesz data, preserve the literal smooth integral pairings, and admit a unique
native H1 variational solution with a metric-only bound in the actual data norms. -/
theorem exists_unique_tracefreeFieldSolution (g : SmoothMetric M) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
      (G : ∀ x : M, TangentSpace model x)
      (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
      (hG : SectionChartMeasurable (F := Plane) G)
      (hLA : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g))
      (hLG : MemLp (tracefreeFieldTangentNorm g G) 2 (riemannianVolume g)),
      let Am := tracefreeFieldMassData g A hA hLA
      let Gm := tracefreeFieldDivergenceData g G hG hLG
      (∀ V : TracefreeSmooth g,
        Integrable (tracefreeFieldMassPair g A V) (riemannianVolume g) ∧
        Integrable (tracefreeFieldDivergencePair g G V) (riemannianVolume g) ∧
        inner ℝ Am (tracefreeSmoothToCompletion g .mass V) =
          ∫ x, tracefreeFieldMassPair g A V x ∂riemannianVolume g ∧
        inner ℝ Gm (tracefreeSmoothToCompletion g .divergence V) =
          ∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g) ∧
      ‖Am‖ ≤ ‖hLA.toLp _‖ ∧ ‖Gm‖ ≤ ‖hLG.toLp _‖ ∧
      (∀ Z : TracefreeCompletion g .mass,
        (∀ V : TracefreeSmooth g, inner ℝ Z (tracefreeSmoothToCompletion g .mass V) =
          ∫ x, tracefreeFieldMassPair g A V x ∂riemannianVolume g) → Z = Am) ∧
      (∀ Z : TracefreeCompletion g .divergence,
        (∀ V : TracefreeSmooth g, inner ℝ Z (tracefreeSmoothToCompletion g .divergence V) =
          ∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g) → Z = Gm) ∧
      (∃! B : TracefreeH1 g, ∀ V : TracefreeSmooth g,
        tracefreeH1DivergenceForm g B (tracefreeSmoothToCompletion g .h1 V) =
          (∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g) +
          (∫ x, tracefreeFieldMassPair g A V x ∂riemannianVolume g)) ∧
      ∀ B : TracefreeH1 g,
        (∀ V : TracefreeSmooth g,
          tracefreeH1DivergenceForm g B (tracefreeSmoothToCompletion g .h1 V) =
            (∫ x, tracefreeFieldDivergencePair g G V x ∂riemannianVolume g) +
            (∫ x, tracefreeFieldMassPair g A V x ∂riemannianVolume g)) →
        ‖B‖ ≤ C * (‖hLA.toLp _‖ + ‖hLG.toLp _‖) ∧
        ∀ V : TracefreeH1 g, tracefreeH1DivergenceForm g B V =
          inner ℝ Gm (tracefreeH1Divergence g V) + inner ℝ Am (tracefreeH1Mass g V) := by
  obtain ⟨C, hC, hsolve⟩ := exists_unique_tracefreeVariationalSolution g
  refine ⟨C, hC, ?_⟩
  intro A G hA hG hLA hLG
  dsimp only
  have hm := mass_projection_norm g A hA hLA
  have hd := div_projection_norm g G hG hLG
  refine ⟨?_, hm, hd, ?_, ?_, ?_, ?_⟩
  · intro V
    exact ⟨(actual_mass_pair_bound g A hA hLA V).1, (actual_div_pair_bound g G hG hLG V).1,
      mass_projection_pair g A hA hLA V, div_projection_pair g G hG hLG V⟩
  · intro Z hZ
    apply projection_unique_of_smooth_pairings g .mass
    intro V
    rw [hZ V, mass_projection_pair g A hA hLA V]
  · intro Z hZ
    apply projection_unique_of_smooth_pairings g .divergence
    intro V
    rw [hZ V, div_projection_pair g G hG hLG V]
  · obtain ⟨B, hB, huniq⟩ := (hsolve (tracefreeFieldMassData g A hA hLA)
      (tracefreeFieldDivergenceData g G hG hLG)).1
    refine ⟨B, (field_equation_iff g A G hA hG hLA hLG B).mpr hB, ?_⟩
    intro X hX
    exact huniq X ((field_equation_iff g A G hA hG hLA hLG X).mp hX)
  · intro B hB
    have hnative := (field_equation_iff g A G hA hG hLA hLG B).mp hB
    refine ⟨?_, hnative⟩
    exact ((hsolve (tracefreeFieldMassData g A hA hLA)
      (tracefreeFieldDivergenceData g G hG hLG)).2 B hnative).trans
      (mul_le_mul_of_nonneg_left (add_le_add hm hd) (le_of_lt hC))

end ActualL2
end CriticalPoint
