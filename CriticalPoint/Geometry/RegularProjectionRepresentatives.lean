module

public import CriticalPoint.Asymptotics.RigidityWithoutRegularity
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import CriticalPoint.Geometry.RiemannianVolumePositive
import CriticalPoint.Geometry.EndomorphismTraceSmoothness
import Mathlib.Topology.Compactness.Lindelof

/-! Gluing the smooth representatives on the regular set in Proposition 5.5. -/

public section

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private abbrev EndFiber (x : M) := TangentSpace model x →L[ℝ] TangentSpace model x
private abbrev EndModel := Plane →L[ℝ] Plane

private theorem regular_ae_chart_to_surface (g : SmoothMetric M) (p : M)
    (U : TopologicalSpace.Opens Plane) (P : M → Prop)
    (hP : ∀ᵐ z ∂(volume : Measure Plane).restrict U, P ((extChartAt model p).symm z)) :
    ∀ᵐ x ∂(riemannianVolume g).restrict
      ((extChartAt model p).source ∩ (extChartAt model p) ⁻¹' (U : Set Plane)), P x := by
  let e := extChartAt model p
  let T : Set Plane := e.target
  let O : Set M := e.source ∩ e ⁻¹' (U : Set Plane)
  let ν := ((volume : Measure Plane).restrict T).withDensity
    (fun z ↦ ENNReal.ofReal (metricDensity g p z))
  have hT : MeasurableSet T := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hsrc : IsOpen e.source := isOpen_extChartAt_source (I := model) p
  have hO : IsOpen O := (continuousOn_extChartAt (I := model) p).isOpen_inter_preimage hsrc U.isOpen
  have hν : ∀ᵐ z ∂ν, z ∈ (U : Set Plane) → P (e.symm z) :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).mp hP))
  have hSub := (ae_restrict_iff_subtype hT).mp (ae_restrict_of_ae (s := T) hν)
  have hInv : MeasurableEmbedding (fun z : T ↦ e.symm z) := by
    let h : e.target ≃ₜ e.source :=
      { e.symm.toEquiv with
        continuous_toFun := (continuousOn_extChartAt_symm (I := model) p).domRestrict.subtype_mk _
        continuous_invFun := (continuousOn_extChartAt (I := model) p).domRestrict.subtype_mk _ }
    exact (MeasurableEmbedding.subtype_coe hsrc.measurableSet).comp h.measurableEmbedding
  have hChart : ∀ᵐ x ∂metricChartVolume g p, x ∈ O → P x := by
    change ∀ᵐ x ∂(ν.comap (Subtype.val : T → Plane)).map (fun z : T ↦ e.symm z),
      x ∈ O → P x
    apply hInv.ae_map_iff.mpr
    filter_upwards [hSub] with z hz hzO
    apply hz
    have hzU := hzO.2
    change e (e.symm z) ∈ (U : Set Plane) at hzU
    rwa [e.right_inv z.property] at hzU
  have hvol : (riemannianVolume g).restrict e.source = metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  rw [← hvol] at hChart
  have h := (ae_restrict_iff' hO.measurableSet).mpr hChart
  rwa [Measure.restrict_restrict_of_subset (show O ⊆ e.source from inter_subset_left)] at h

/-- Intrinsic smooth representatives of a regular projection point. -/
theorem isRegularProjectionPoint_exists_intrinsic (g : SmoothMetric M) {v : M → ℝ}
    {Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x} {x : M}
    (hx : IsRegularProjectionPoint v Q x) :
    ∃ O : TopologicalSpace.Opens M, x ∈ O ∧
      ∃ (f : M → ℝ) (P : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x),
        ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f O ∧
        ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
          (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
            (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (P y)) O ∧
        f =ᵐ[(riemannianVolume g).restrict O] v ∧
        (∀ᵐ y ∂(riemannianVolume g).restrict O, P y = Q y) := by
  obtain ⟨p, U, hxs, hxU, hUt, f, C, hf, hC, hfv, hCQ⟩ := hx
  let e := extChartAt model p
  let O : Set M := e.source ∩ e ⁻¹' (U : Set Plane)
  have hs : IsOpen e.source := isOpen_extChartAt_source (I := model) p
  have hO : IsOpen O := (continuousOn_extChartAt (I := model) p).isOpen_inter_preimage hs U.isOpen
  let τ := trivializationAt EndModel (EndFiber (M := M)) p
  let P (y : M) := τ.symmL ℝ y (C (e y))
  have hbase : τ.baseSet = e.source := by
    simp only [τ, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
      e, extChartAt_source, inter_self]
  have heOn : ContMDiffOn model model ∞ e e.source := by
    simpa only [e, extChartAt_source] using
      (contMDiffOn_extChartAt (I := model) (n := ∞) (x := p))
  refine ⟨⟨O, hO⟩, ⟨hxs, hxU⟩, f ∘ e, P, ?_, ?_, ?_, ?_⟩
  · exact (contMDiffOn_iff_contDiffOn.mpr hf).comp (heOn.mono inter_subset_left)
      (fun _ hy ↦ hy.2)
  · intro y hy
    have hy' : y ∈ O := hy
    have hb : y ∈ τ.baseSet := hbase ▸ hy'.1
    apply ContMDiffAt.contMDiffWithinAt
    rw [τ.contMDiffAt_section_iff hb]
    have h₁ := (hC (e y) hy'.2).contDiffAt (U.isOpen.mem_nhds hy'.2)
    apply (h₁.contMDiffAt.comp y (heOn.contMDiffAt (hs.mem_nhds hy'.1))).congr_of_eventuallyEq
    filter_upwards [τ.open_baseSet.mem_nhds hb] with z hz
    change (τ ⟨z, τ.symmL ℝ z (C (e z))⟩).2 = _
    rw [τ.symmL_apply hz, τ.apply_mk_symm hz]
    rfl
  · apply regular_ae_chart_to_surface g p U
    filter_upwards [hfv, ae_restrict_mem U.isOpen.measurableSet] with z hz hzU
    change f (e (e.symm z)) = v (e.symm z)
    rwa [e.right_inv (hUt hzU)]
  · apply regular_ae_chart_to_surface g p U
    filter_upwards [hCQ, ae_restrict_mem U.isOpen.measurableSet] with z hz hzU
    have hzt := hUt hzU
    have hzbase : e.symm z ∈ τ.baseSet := hbase ▸ e.map_target hzt
    change τ.symmL ℝ (e.symm z) (C (e (e.symm z))) = _
    rw [e.right_inv hzt, hz]
    have hcoord := congrArg Prod.snd
      (hom_trivializationAt_apply (RingHom.id ℝ) p
        (⟨e.symm z, Q (e.symm z)⟩ : TotalSpace EndModel EndFiber))
    rw [show endomorphismCoordinate p Q z = (τ ⟨e.symm z, Q (e.symm z)⟩).2 from hcoord.symm]
    rw [← τ.continuousLinearMapAt_apply_of_mem ℝ hzbase]
    exact τ.symmL_continuousLinearMapAt hzbase _

private abbrev endSection (P : ∀ x : M, EndFiber x) (x : M) :
    TotalSpace EndModel (EndFiber (M := M)) :=
  ⟨x, P x⟩

private theorem endSection_eqOn_of_ae (g : SmoothMetric M)
    {O : Set M} (hO : IsOpen O) {P Q : ∀ x : M, EndFiber x}
    (hP : ContinuousOn (endSection P) O) (hQ : ContinuousOn (endSection Q) O)
    (heq : ∀ᵐ x ∂(riemannianVolume g).restrict O, P x = Q x) :
    ∀ x ∈ O, P x = Q x := by
  intro x hx
  let τ := trivializationAt EndModel (EndFiber (M := M)) x
  have hbase : x ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let V := O ∩ τ.baseSet
  have hV : IsOpen V := hO.inter τ.open_baseSet
  have hc (A : ∀ y : M, EndFiber y) (hA : ContinuousOn (endSection A) O) :
      ContinuousOn (fun y ↦ (τ (endSection A y)).2) V :=
    (τ.continuousOn.comp (hA.mono inter_subset_left)
      (fun _ hy ↦ τ.mem_source.mpr hy.2)).snd
  have hv : (fun y ↦ (τ (endSection P y)).2) =ᵐ[(riemannianVolume g).restrict V]
      (fun y ↦ (τ (endSection Q y)).2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (show V ⊆ O from inter_subset_left) heq] with y hy
    simp only [endSection, hy]
  have h := (riemannianVolume g).eqOn_open_of_ae_eq hv hV (hc P hP) (hc Q hQ) ⟨hx, hbase⟩
  change (τ ⟨x, P x⟩).2 = (τ ⟨x, Q x⟩).2 at h
  rw [← τ.continuousLinearMapAt_apply_of_mem ℝ hbase,
    ← τ.continuousLinearMapAt_apply_of_mem ℝ hbase] at h
  exact (τ.symmL_continuousLinearMapAt hbase (P x)).symm.trans
    ((congrArg (τ.symmL ℝ x) h).trans (τ.symmL_continuousLinearMapAt hbase (Q x)))

/-- On an open set of regular points, the local representatives define a
single smooth scalar function and a single smooth tangent endomorphism. -/
theorem exists_smooth_projection_representatives_on (g : SmoothMetric M)
    {v : M → ℝ} {Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x}
    {R : Set M} (hR : IsOpen R) (hregular : ∀ x ∈ R, IsRegularProjectionPoint v Q x) :
    ∃ (f : M → ℝ) (P : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x),
      ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f R ∧
      ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
        (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
          (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (P y)) R ∧
      f =ᵐ[(riemannianVolume g).restrict R] v ∧
      (∀ᵐ y ∂(riemannianVolume g).restrict R, P y = Q y) := by
  classical
  have hlocal (x : R) := isRegularProjectionPoint_exists_intrinsic g (hregular x x.property)
  choose U hx f P hf hP hfv hPQ using hlocal
  have hfov (p q : R) : EqOn (f p) (f q) ((U p : Set M) ∩ U q) := by
    let V : Set M := (U p : Set M) ∩ U q
    have hp : f p =ᵐ[(riemannianVolume g).restrict V] v :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hfv p)
    have hq : f q =ᵐ[(riemannianVolume g).restrict V] v :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hfv q)
    exact (riemannianVolume g).eqOn_open_of_ae_eq (hp.trans hq.symm)
      ((U p).isOpen.inter (U q).isOpen)
      ((hf p).continuousOn.mono inter_subset_left)
      ((hf q).continuousOn.mono inter_subset_right)
  have hPov (p q : R) : ∀ x ∈ (U p : Set M) ∩ U q, P p x = P q x := by
    let V : Set M := (U p : Set M) ∩ U q
    have hp : ∀ᵐ x ∂(riemannianVolume g).restrict V, P p x = Q x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hPQ p)
    have hq : ∀ᵐ x ∂(riemannianVolume g).restrict V, P q x = Q x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hPQ q)
    apply endSection_eqOn_of_ae g ((U p).isOpen.inter (U q).isOpen)
      ((hP p).continuousOn.mono inter_subset_left)
      ((hP q).continuousOn.mono inter_subset_right)
    filter_upwards [hp, hq] with x h₁ h₂
    exact h₁.trans h₂.symm
  let f₀ (x : M) := if h : x ∈ R then f ⟨x, h⟩ x else v x
  let P₀ (x : M) := if h : x ∈ R then P ⟨x, h⟩ x else Q x
  have hf₀ (p : R) : EqOn f₀ (f p) ((U p : Set M) ∩ R) := by
    intro x hy
    simp only [f₀, dite_eq_left hy.2]
    exact hfov ⟨x, hy.2⟩ p ⟨hx ⟨x, hy.2⟩, hy.1⟩
  have hP₀ (p : R) : ∀ x ∈ (U p : Set M) ∩ R, P₀ x = P p x := by
    intro x hy
    simp only [P₀, dite_eq_left hy.2]
    exact hPov ⟨x, hy.2⟩ p x ⟨hx ⟨x, hy.2⟩, hy.1⟩
  refine ⟨f₀, P₀, ?_, ?_, ?_⟩
  · intro x hxR
    let p : R := ⟨x, hxR⟩
    have hOpen := (U p).isOpen.inter hR
    have hC := ((hf p).mono inter_subset_left).congr (hf₀ p)
    exact (hC.contMDiffAt (hOpen.mem_nhds ⟨hx p, hxR⟩)).contMDiffWithinAt
  · intro x hxR
    let p : R := ⟨x, hxR⟩
    have hOpen := (U p).isOpen.inter hR
    have hC := ((hP p).mono inter_subset_left).congr
      (fun x hx ↦ congrArg (fun a : EndFiber x ↦ (⟨x, a⟩ : TotalSpace EndModel EndFiber))
        (hP₀ p x hx))
    exact (hC.contMDiffAt (hOpen.mem_nhds ⟨hx p, hxR⟩)).contMDiffWithinAt
  · let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact Plane M
    let O (p : R) := (U p : Set M) ∩ R
    have hcover : R ⊆ ⋃ p : R, O p := by
      intro x hxR
      exact mem_iUnion.mpr ⟨⟨x, hxR⟩, hx ⟨x, hxR⟩, hxR⟩
    obtain ⟨s, hsc, hs⟩ := TopologicalSpace.isOpen_iUnion_countable O
      (fun p ↦ (U p).isOpen.inter hR)
    have hfull : (⋃ p ∈ s, O p) = R :=
      hs.trans (Subset.antisymm (iUnion_subset fun p ↦ inter_subset_right) hcover)
    rw [← hfull]
    have h (p : R) : ∀ᵐ x ∂(riemannianVolume g).restrict (O p),
        f₀ x = v x ∧ P₀ x = Q x := by
      have hp : O p ⊆ U p := inter_subset_left
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hp (hfv p),
        ae_restrict_of_ae_restrict_of_subset hp (hPQ p),
        ae_restrict_mem ((U p).isOpen.inter hR).measurableSet] with x h₁ h₂ hx
      exact ⟨(hf₀ p hx).trans h₁, (hP₀ p x hx).trans h₂⟩
    have ha := (ae_restrict_biUnion_iff O hsc
      (fun x ↦ f₀ x = v x ∧ P₀ x = Q x)).mpr (fun p _ ↦ h p)
    exact ⟨ha.mono fun _ h ↦ h.1, ha.mono fun _ h ↦ h.2⟩

/-- A smooth representative of almost-everywhere orthogonal projections
of trace one is an orthogonal projection of trace one at each regular point. -/
theorem projection_identities_on_of_ae (g : SmoothMetric M)
    (P : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    {R : Set M} (hR : IsOpen R)
    (hP : ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (P y)) R) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ᵐ x ∂(riemannianVolume g).restrict R, (P x).adjoint = P x ∧ (P x).comp (P x) = P x ∧
      LinearMap.trace ℝ (TangentSpace model x) (P x).toLinearMap = 1) →
    ∀ x ∈ R, (P x).adjoint = P x ∧ (P x).comp (P x) = P x ∧
      LinearMap.trace ℝ (TangentSpace model x) (P x).toLinearMap = 1 := by
  let _ : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hae x hx
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hxb : x ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let U := R ∩ τ.baseSet
  have hU : IsOpen U := hR.inter τ.open_baseSet
  have hxU : x ∈ U := ⟨hx, hxb⟩
  have ha := ae_restrict_of_ae_restrict_of_subset (show U ⊆ R from inter_subset_left) hae
  have hs (v : Plane) : ContMDiffOn model model.tangent ∞
      (fun y ↦ (τ.symmL ℝ y v : TangentBundle model M)) U := by
    intro y hy
    have hconst : ContMDiffAt model (model.prod 𝓘(ℝ, Plane)) ∞
        (fun z ↦ TotalSpace.mk' Plane (E := fun _ : M ↦ Plane) z v) y := by
      rw [contMDiffAt_section]
      exact contMDiffAt_const
    exact ((τ.contMDiffAt_symmL (n := ∞) hy.2).clm_bundle_apply hconst).contMDiffWithinAt
  have hp (v : Plane) : ContMDiffOn model model.tangent ∞
      (fun y ↦ (P y (τ.symmL ℝ y v) : TangentBundle model M)) U :=
    (hP.mono inter_subset_left).clm_bundle_apply (hs v)
  refine ⟨?_, ?_, ?_⟩
  · rw [← ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro a b
    obtain ⟨v, rfl⟩ := (τ.continuousLinearEquivAt ℝ x hxb).symm.surjective a
    obtain ⟨w, rfl⟩ := (τ.continuousLinearEquivAt ℝ x hxb).symm.surjective b
    rw [τ.symm_continuousLinearEquivAt_eq hxb]
    have heq : (fun y ↦ inner ℝ (P y (τ.symmL ℝ y v)) (τ.symmL ℝ y w)) =ᵐ[
        (riemannianVolume g).restrict U]
        (fun y ↦ inner ℝ (τ.symmL ℝ y v) (P y (τ.symmL ℝ y w))) := by
      filter_upwards [ha] with y hy
      exact (congrArg (fun L : TangentSpace model y →L[ℝ] TangentSpace model y ↦
        inner ℝ (L (τ.symmL ℝ y v)) (τ.symmL ℝ y w)) hy.1).symm.trans
          ((P y).adjoint_inner_left (τ.symmL ℝ y w) (τ.symmL ℝ y v))
    exact (riemannianVolume g).eqOn_open_of_ae_eq heq hU
      (((hp v).inner_bundle (IB := model) (hs w)).continuousOn)
      (((hs v).inner_bundle (IB := model) (hp w)).continuousOn) hxU
  · apply ContinuousLinearMap.ext
    intro a
    obtain ⟨v, rfl⟩ := (τ.continuousLinearEquivAt ℝ x hxb).symm.surjective a
    rw [τ.symm_continuousLinearEquivAt_eq hxb]
    apply ext_inner_right ℝ
    intro b
    obtain ⟨w, rfl⟩ := (τ.continuousLinearEquivAt ℝ x hxb).symm.surjective b
    rw [τ.symm_continuousLinearEquivAt_eq hxb]
    have hpp := (hP.mono (show U ⊆ R from inter_subset_left)).clm_bundle_apply (hp v)
    have heq : (fun y ↦ inner ℝ (P y (P y (τ.symmL ℝ y v))) (τ.symmL ℝ y w)) =ᵐ[
        (riemannianVolume g).restrict U]
        (fun y ↦ inner ℝ (P y (τ.symmL ℝ y v)) (τ.symmL ℝ y w)) := by
      filter_upwards [ha] with y hy
      exact congrArg (fun d : TangentSpace model y →L[ℝ] TangentSpace model y ↦
        inner ℝ (d (τ.symmL ℝ y v)) (τ.symmL ℝ y w)) hy.2.1
    exact (riemannianVolume g).eqOn_open_of_ae_eq heq hU
      ((hpp.inner_bundle (IB := model) (hs w)).continuousOn)
      (((hp v).inner_bundle (IB := model) (hs w)).continuousOn) hxU
  · have htrace : ContinuousOn (fun y ↦
        LinearMap.trace ℝ (TangentSpace model y) (P y).toLinearMap) R := by
      intro y hy
      exact (contMDiffAt_trace_endomorphism P (hP.contMDiffAt (hR.mem_nhds hy))).continuousAt.continuousWithinAt
    exact (riemannianVolume g).eqOn_open_of_ae_eq (hae.mono fun _ hy ↦ hy.2.2)
      hR htrace continuousOn_const hx

/-- Representatives of the limit from a bounded-critical sequence. They are
smooth on the complement of the same finite singular set and represent the
original fields almost everywhere on the entire surface. -/
theorem exists_glued_projection_of_bounded_sequence [ConnectedSpace M]
    (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∃ (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ), Tendsto lam atTop atTop ∧
      ∀ j, IsEigenfunction (u j) (lam j) ∧ (criticalSet (u j)).encard ≤ N) →
    ∃ (v : M → ℝ) (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
      (f : M → ℝ) (P : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x),
      let D := {x | ¬ IsRegularProjectionPoint v Q x}
      D.Finite ∧
      ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f Dᶜ ∧
      ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
        (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
          (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (P y)) Dᶜ ∧
      f =ᵐ[riemannianVolume g] v ∧
      (∀ᵐ y ∂riemannianVolume g, P y = Q y) ∧
      (∀ x ∈ Dᶜ, (P x).adjoint = P x ∧ (P x).comp (P x) = P x ∧
        LinearMap.trace ℝ (TangentSpace model x) (P x).toLinearMap = 1) ∧
      ∀ p : M, ∃ Ω : TopologicalSpace.Opens Plane,
        extChartAt model p p ∈ Ω ∧ IsCompact (closure (Ω : Set Plane)) ∧
        closure (Ω : Set Plane) ⊆ (extChartAt model p).target ∧
        ∃ (V : Plane → ℝ) (C : Plane → Plane →L[ℝ] Plane),
          EqOn V (v ∘ (extChartAt model p).symm) Ω ∧
          C =ᵐ[volume.restrict (Ω : Set Plane)] endomorphismCoordinate p Q ∧
          HasChartProjectionBalances g p Ω V C := by
  let _ : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hseq
  obtain ⟨v, Q, _, _, hproj, hD, hcharts⟩ :=
    exists_projection_smooth_off_finite_of_bounded_sequence g hseq
  let D := {x | ¬ IsRegularProjectionPoint v Q x}
  have hR : IsOpen Dᶜ := hD.isClosed.isOpen_compl
  obtain ⟨f, P, hf, hP, hfv, hPQ⟩ := exists_smooth_projection_representatives_on g hR
    (fun x hx ↦ not_not.mp hx)
  have hμ : (riemannianVolume g).restrict Dᶜ = riemannianVolume g :=
    Measure.restrict_eq_self_of_ae_mem (hD.countable.ae_notMem (riemannianVolume g))
  rw [hμ] at hfv hPQ
  have hprojP : ∀ᵐ x ∂riemannianVolume g, (P x).adjoint = P x ∧ (P x).comp (P x) = P x ∧
      LinearMap.trace ℝ (TangentSpace model x) (P x).toLinearMap = 1 := by
    filter_upwards [hPQ, hproj] with x heq h
    simpa only [heq] using h
  exact ⟨v, Q, f, P, hD, hf, hP, hfv, hPQ,
    projection_identities_on_of_ae g P hR hP (ae_restrict_of_ae hprojP), hcharts⟩

end CriticalPoint
