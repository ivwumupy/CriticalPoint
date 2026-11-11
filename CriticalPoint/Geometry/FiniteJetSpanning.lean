module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import CriticalPoint.Geometry.ChartScalarLocalizationDerivative
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finite simultaneous spanning of smooth response first jets

Let a finite family of real-linear maps send an arbitrary real vector space to
native smooth scalars on a compact surface. If every response map realizes every
value and tangent covector at every point, one finite list of directions retains
this surjectivity at every point for each family member. The coefficients may
depend on the family member and point; the list of directions is common. No
topology on the direction space, metric, measure, separation property, connectedness,
or nonemptiness assumption is needed.

For each family member and point, lift a basis of the coordinate first-jet space.
Transport the actual tangent covector using the inverse tangent trivialization.
The chart chain rule identifies it with the genuine derivative of inverse-chart
composition, so these coordinate jets vary continuously. Linear independence
persists nearby. The chart's linear equivalence transports independence and
dimension back to the native jet space, giving local spanning. Compact finite
subcovers and the finite family produce a single finite list; span inclusion
and the finite linear-combination map give the required surjectivity.

This is the finite-direction compactness reduction for the Uhlenbeck genericity
input cited in Gu–Yau, `critical-points.pdf`, p. 2. The spectral density application
supplies the actual linear response maps and their pointwise surjectivity.
-/

@[expose] public section

open Bundle Filter Function Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  {E : Type*} [AddCommGroup E] [Module ℝ E]

private abbrev CoordinateJet := ℝ × (Plane →L[ℝ] ℝ)
private abbrev JetIndex := Fin (Module.finrank ℝ CoordinateJet)

private def responseJet (R : E →ₗ[ℝ] C^∞⟮model, M; ℝ⟯) (q : M) :
    E →ₗ[ℝ] ℝ × (TangentSpace model q →L[ℝ] ℝ) where
  toFun e := ((R e) q, mvfderiv model (R e : M → ℝ) q)
  map_add' e f := by
    apply Prod.ext
    · simp
    · simp only [map_add, ContMDiffMap.coe_add, Prod.snd_add]
      exact mvfderiv_add ((R e).contMDiff.mdifferentiable (by simp) q)
        ((R f).contMDiff.mdifferentiable (by simp) q)
  map_smul' a e := by
    apply Prod.ext
    · simp
    · simp only [map_smul, ContMDiffMap.coe_smul, RingHom.id_apply]
      change mvfderiv model (a • (R e : M → ℝ)) q =
        a • mvfderiv model (R e : M → ℝ) q
      have h := mvfderiv_smul (I := model) (x := q)
        (a := fun _ : M ↦ a) mdifferentiableAt_const
        ((R e).contMDiff.mdifferentiable (by simp) q)
      simpa only [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero,
        Pi.smul_def, Pi.smul_def'] using h

private def jetTransport (p q : M) :
    (ℝ × (TangentSpace model q →L[ℝ] ℝ)) →ₗ[ℝ] CoordinateJet where
  toFun v := (v.1, v.2.comp
    ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ q))
  map_add' v w := by ext <;> simp
  map_smul' a v := by ext <;> simp

private theorem jetTransport_bijective (p : M) {q : M}
    (hq : q ∈ (extChartAt model p).source) :
    Function.Bijective (jetTransport p q) := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hq' : q ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hq
  let t := τ.continuousLinearEquivAt ℝ q hq'
  have ht : τ.symmL ℝ q = t.symm.toContinuousLinearMap :=
    (τ.symm_continuousLinearEquivAt_eq' hq').symm
  constructor
  · intro v w hvw
    have hval := congrArg Prod.fst hvw
    have hder := congrArg Prod.snd hvw
    apply Prod.ext (show v.1 = w.1 from hval)
    ext x
    have hx := congrArg (fun L : Plane →L[ℝ] ℝ ↦ L (t x)) hder
    change v.2 (τ.symmL ℝ q (t x)) = w.2 (τ.symmL ℝ q (t x)) at hx
    simpa only [ht, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      using hx
  · intro v
    refine ⟨(v.1, v.2.comp t.toContinuousLinearMap), ?_⟩
    apply Prod.ext
    · rfl
    · ext x
      change v.2 (t (τ.symmL ℝ q x)) = v.2 x
      simp only [ht, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

private def coordinateResponseJet (R : E →ₗ[ℝ] C^∞⟮model, M; ℝ⟯) (p q : M) :
    E →ₗ[ℝ] CoordinateJet :=
  (jetTransport p q).comp (responseJet R q)

private theorem chart_differential_eq (u : M → ℝ) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z)) :
    fderiv ℝ (u ∘ (extChartAt model p).symm) z =
      (mvfderiv model u ((extChartAt model p).symm z)).comp
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
          ((extChartAt model p).symm z)) := by
  have heq : chartScalarLocalization p u =ᶠ[𝓝 z] u ∘ (extChartAt model p).symm := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
    dsimp only [chartScalarLocalization, Function.comp_apply]
    exact Subtype.val_injective.extend_apply _ _ ⟨w, hw⟩
  rw [← heq.fderiv_eq]
  exact (hasFDerivAt_chartScalarLocalization p u hz hu).fderiv

private theorem coordinateResponseJet_continuousAt
    (R : E →ₗ[ℝ] C^∞⟮model, M; ℝ⟯) (p : M) (e : E) :
    ContinuousAt (fun q ↦ coordinateResponseJet R p q e) p := by
  let c := extChartAt model p
  have hp : c p ∈ c.target := mem_extChartAt_target p
  have hc := (contMDiffOn_extChartAt_symm (I := model) (n := ∞) p (c p) hp).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hp)
  have hu : ContDiffAt ℝ ∞ ((R e : M → ℝ) ∘ c.symm) (c p) :=
    (((R e).contMDiff _).comp (c p) hc).contDiffAt
  have hjet := hu.continuousAt.prodMk (hu.continuousAt_fderiv (by simp))
  have hchart : ContinuousAt c p :=
    (continuousOn_extChartAt (I := model) p).continuousAt
      ((isOpen_extChartAt_source (I := model) p).mem_nhds (mem_extChartAt_source p))
  have heq : (fun q ↦ coordinateResponseJet R p q e) =ᶠ[𝓝 p]
      (fun q ↦ ((R e) (c.symm (c q)), fderiv ℝ ((R e : M → ℝ) ∘ c.symm) (c q))) := by
    filter_upwards [(isOpen_extChartAt_source (I := model) p).mem_nhds
      (mem_extChartAt_source p)] with q hq
    rw [chart_differential_eq _ p (c.map_source hq)
      ((R e).contMDiff.mdifferentiable (by simp) _), c.left_inv hq]
    rfl
  exact (hjet.comp hchart).congr heq.symm

private theorem exists_local_firstJet_spanning
    (R : E →ₗ[ℝ] C^∞⟮model, M; ℝ⟯) (p : M)
    (hR : Function.Surjective (responseJet R p)) :
    ∃ e : JetIndex → E, ∀ᶠ q in 𝓝 p,
      Submodule.span ℝ (Set.range (fun i ↦ responseJet R q (e i))) = ⊤ := by
  classical
  let b := Module.finBasis ℝ CoordinateJet
  have hs : Function.Surjective (coordinateResponseJet R p p) :=
    (jetTransport_bijective p (mem_extChartAt_source p)).2.comp hR
  choose e he using fun i : JetIndex ↦ hs (b i)
  have hli : LinearIndependent ℝ (fun i ↦ coordinateResponseJet R p p (e i)) := by
    simpa only [he] using b.linearIndependent
  have hc : ContinuousAt (fun q i ↦ coordinateResponseJet R p q (e i)) p :=
    continuousAt_pi.mpr fun i ↦ coordinateResponseJet_continuousAt R p (e i)
  refine ⟨e, ?_⟩
  filter_upwards [hc.tendsto.eventually hli.eventually,
    (isOpen_extChartAt_source (I := model) p).mem_nhds (mem_extChartAt_source p)] with q hq hsource
  exact (LinearIndependent.of_comp (jetTransport p q) hq).span_eq_top_of_card_eq_finrank'
    (by simpa only [JetIndex, Fintype.card_fin] using
      (LinearEquiv.ofBijective (jetTransport p q)
        (jetTransport_bijective p hsource)).finrank_eq.symm)

/-- One finite list of directions spans the actual first jet at every point,
separately for every member of a finite family of smooth linear responses. -/
theorem exists_finite_simultaneous_firstJet_spanning [CompactSpace M]
    {J : Type*} [Finite J] (R : J → E →ₗ[ℝ] C^∞⟮model, M; ℝ⟯)
    (hR : ∀ (j : J) (p : M), Function.Surjective
      (fun e : E ↦ ((R j e) p, mvfderiv model (R j e : M → ℝ) p))) :
    ∃ (n : ℕ) (e : Fin n → E), ∀ (j : J) (p : M),
      Function.Surjective (fun a : Fin n → ℝ ↦
        ((R j (∑ i, a i • e i)) p,
          mvfderiv model (R j (∑ i, a i • e i) : M → ℝ) p)) := by
  classical
  let := Fintype.ofFinite J
  choose e he using fun j p ↦ exists_local_firstJet_spanning (R j) p (hR j p)
  let U (j : J) (p : M) : Set M :=
    {q | Submodule.span ℝ (Set.range (fun i ↦ responseJet (R j) q (e j p i))) = ⊤}
  have hU (j : J) (p : M) : U j p ∈ 𝓝 p := he j p
  choose S hS using fun j ↦ finite_cover_nhds (hU j)
  let K := Σ j : J, (S j) × JetIndex
  let : Fintype K := Fintype.ofFinite K
  let t : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let d (k : K) : E := e k.1 k.2.1 k.2.2
  refine ⟨Fintype.card K, d ∘ t, ?_⟩
  intro j q
  have hcover : q ∈ ⋃ p ∈ S j, U j p := by rw [hS j]; trivial
  obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.mp hcover
  have hspan : Submodule.span ℝ
      (Set.range (fun i ↦ responseJet (R j) q ((d ∘ t) i))) = ⊤ := by
    apply top_unique
    rw [← hqp]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    refine ⟨t.symm ⟨j, ⟨p, hp⟩, i⟩, ?_⟩
    change responseJet (R j) q (d (t (t.symm ⟨j, ⟨p, hp⟩, i⟩))) = _
    rw [t.apply_symm_apply]
  have hs := (span_range_eq_top_iff_surjective_fintypeLinearCombination ℝ
    (fun i ↦ responseJet (R j) q ((d ∘ t) i))).mp hspan
  intro v
  obtain ⟨a, ha⟩ := hs v
  refine ⟨a, ?_⟩
  change responseJet (R j) q (∑ i, a i • (d ∘ t) i) = v
  simpa only [map_sum, map_smul, Fintype.linearCombination_apply] using ha

end CriticalPoint
