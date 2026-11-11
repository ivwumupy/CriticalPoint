module

public import CriticalPoint.Geometry.FiniteCriticalLorentzianBound
public import CriticalPoint.Asymptotics.FiniteCriticalSequenceNormalization
public import CriticalPoint.Asymptotics.FiniteCriticalProjectionBalances
import CriticalPoint.Geometry.WeakProjectionRigidity

/-!
# Rigidity from a finite critical-count sequence

A divergent eigenfunction sequence with a common finite critical-point bound
forces a nonzero local Killing field for its original smooth metric. Neither
Morse nondegeneracy nor regularity of the zero level is assumed.

Finite critical-point flux estimates yield uniform regularized logarithmic
bounds. A positive tail can therefore be normalized by the actual logarithmic
mean. The finite-singularity scalar and tensor limits satisfy both genuine weak
projection balances and the truncated-energy estimate; the existing local
weak-to-smooth rigidity argument constructs the Killing field.
-/

public section

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]

/-- A regular point has smooth representatives for both global fields in
a single surface chart on a neighborhood of the point. -/
@[expose] def IsRegularProjectionPoint (v : M → ℝ)
    (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) : Prop :=
  ∃ (p : M) (U : TopologicalSpace.Opens Plane), x ∈ (extChartAt model p).source ∧
    extChartAt model p x ∈ U ∧ (U : Set Plane) ⊆ (extChartAt model p).target ∧
    ∃ (f : Plane → ℝ) (P : Plane → Plane →L[ℝ] Plane),
      ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ P U ∧
      f =ᵐ[volume.restrict (U : Set Plane)] (v ∘ (extChartAt model p).symm) ∧
      P =ᵐ[volume.restrict (U : Set Plane)] endomorphismCoordinate p Q

/-- Finite-singular-set part of Proposition 5.5. The weak chart balances and
the smooth representatives away from the finite singular set belong to the
same global scalar and rank-one endomorphism. -/
theorem exists_projection_smooth_off_finite_of_bounded_sequence
    [MeasurableSpace M] [BorelSpace M] (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∃ (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ), Tendsto lam atTop atTop ∧
      ∀ j, IsEigenfunction (u j) (lam j) ∧ (criticalSet (u j)).encard ≤ N) →
    ∃ (v : M → ℝ) (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x),
      Measurable v ∧ SectionChartMeasurable (F := Plane →L[ℝ] Plane) Q ∧
      (∀ᵐ x ∂riemannianVolume g, (Q x).adjoint = Q x ∧ (Q x).comp (Q x) = Q x ∧
        LinearMap.trace ℝ (TangentSpace model x) (Q x).toLinearMap = 1) ∧
      {x | ¬ IsRegularProjectionPoint v Q x}.Finite ∧
      ∀ p : M, ∃ Ω : TopologicalSpace.Opens Plane,
        extChartAt model p p ∈ Ω ∧ IsCompact (closure (Ω : Set Plane)) ∧
        closure (Ω : Set Plane) ⊆ (extChartAt model p).target ∧
        ∃ (V : Plane → ℝ) (C : Plane → Plane →L[ℝ] Plane),
          EqOn V (v ∘ (extChartAt model p).symm) Ω ∧
          C =ᵐ[volume.restrict (Ω : Set Plane)] endomorphismCoordinate p Q ∧
          HasChartProjectionBalances g p Ω V C := by
  classical
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hseq
  obtain ⟨N, u, lam, hlam, hdata⟩ := hseq
  obtain ⟨C₀, hC₀, hbound⟩ := exists_uniform_finite_critical_regularized_lorentzian_bound g N
  obtain ⟨w, nu, hnu, hw⟩ := exists_normalized_finite_critical_sequence_of_regularized_bounds
    g N C₀ hC₀ u lam hlam hdata
      (fun j hj ↦ hbound (u j) (lam j) (hdata j).1 hj.le (hdata j).2)
  obtain ⟨v, Q, hvm, hQm, hproj, hcharts⟩ :=
    exists_global_finite_critical_weak_projection_balances
      g C₀ hC₀ w nu hnu (fun j ↦ (hw j).2.1) (fun j ↦ (hw j).1)
      (fun j ↦ finite_of_encard_le_coe (hw j).2.2.1)
      (fun j ↦ (hw j).2.2.2.2)
      (fun j ↦ hbound (w j) (nu j) (hw j).2.1
        (zero_le_one.trans (hw j).1) (hw j).2.2.1)
  refine ⟨v, Q, hvm, hQm, hproj, ?_, hcharts⟩
  let D := {x | ¬ IsRegularProjectionPoint v Q x}
  have hlocal (p : M) : ∃ O : Set M, O ∈ 𝓝 p ∧ (D ∩ O).Finite := by
    obtain ⟨Ω, hp, _, htarget, V, C, hVeq, hCeq, G, H, hV, hG, hC, hH,
      hwV, hwC, hfib, halign, hdiv, henergy⟩ := hcharts p
    let e := extChartAt model p
    have ht : (Ω : Set Plane) ⊆ e.target := subset_closure.trans htarget
    obtain ⟨W, S, hW, hpW, _, hS, hrep⟩ :=
      exists_finite_irregular_set_of_weak_coordinate_projection_balances g p Ω (e p) hp ht
        V G C H hV hG hC hH hwV hwC hfib halign hdiv henergy
    let O := e.source ∩ e ⁻¹' W
    have ho : IsOpen O := (continuousOn_extChartAt (I := model) p).isOpen_inter_preimage
      (by simpa only [extChartAt_source] using (chartAt Plane p).open_source) hW
    refine ⟨O, ho.mem_nhds ⟨mem_extChartAt_source p, hpW⟩, (hS.image e.symm).subset ?_⟩
    intro x hx
    have hxO : x ∈ e.source ∧ e x ∈ W := hx.2
    by_contra hn
    have hnot : e x ∉ S := fun h ↦ hn ⟨e x, h, e.left_inv hxO.1⟩
    obtain ⟨U, f, P, hxU, hU, hf, hP, hfeq, hPeq⟩ := hrep (e x) hxO.2 hnot
    apply hx.1
    refine ⟨p, U, hxO.1, hxU, fun _ hz ↦ ht (hU hz), f, P, hf, hP, hfeq.trans ?_,
      hPeq.trans (ae_restrict_of_ae_restrict_of_subset hU hCeq)⟩
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz using hVeq (hU hz)
  choose O hO hfin using hlocal
  obtain ⟨t, hcover⟩ := CompactSpace.elim_nhds_subcover O hO
  apply (t.finite_toSet.biUnion (fun p _ ↦ hfin p)).subset
  intro x hx
  have hxcover : x ∈ ⋃ p ∈ t, O p := by rw [hcover]; exact mem_univ x
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxcover
  exact mem_iUnion₂.mpr ⟨p, hp, hx, hxp⟩

/-- Theorem 1.1 with both regularity assumptions removed. Initial eigenvalues
need not be positive; the proof takes a positive tail internally. -/
theorem metric_has_rigidity_of_finite_critical_sequence (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    (∃ (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
      Tendsto lam atTop atTop ∧
      ∀ j, IsEigenfunction (u j) (lam j) ∧ (criticalSet (u j)).encard ≤ N) →
      HasLocalKillingField (M := M) := by
  let finiteRigidityMeasurable : MeasurableSpace M := borel M
  let finiteRigidityBorel : BorelSpace M := ⟨rfl⟩
  let finiteRigidityMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro hseq
  obtain ⟨_, _, _, _, _, _, hcharts⟩ :=
    exists_projection_smooth_off_finite_of_bounded_sequence g hseq
  let p : M := Classical.choice inferInstance
  obtain ⟨Ω, hp, hcompact, htarget, v, C, _, _, G, H, hv, hG, hC, hH,
    hweakv, hweakC, hfiber, halign, hbalance, henergy⟩ := hcharts p
  exact hasLocalKillingField_of_weak_coordinate_projection_balances g p Ω
    ⟨_, hp⟩ hcompact (fun _ hz ↦ htarget (subset_closure hz)) v G C H hv hG hC hH
    hweakv hweakC hfiber halign hbalance henergy

end CriticalPoint
