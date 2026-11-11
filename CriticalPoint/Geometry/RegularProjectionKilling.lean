module

public import CriticalPoint.Geometry.GluedBalanceChart
public import CriticalPoint.Geometry.IntrinsicProjectionBalances
public import CriticalPoint.RevisedStatements

/-! The normalized fields of Proposition 5.4 for the limits of the original sequence. -/

public section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The same glued representatives admit normalized Killing fields throughout their
regular locus. The kernel and normalization refer to the representatives on all of it. -/
theorem normalized_killing_on_glued_regular_locus (g : SmoothMetric M) {R : Set M}
    (hR : IsOpen R) {v f : M → ℝ}
    {Q P : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x}
    (hf : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f R)
    (hP : ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (P y)) R)
    (hfv : f =ᵐ[riemannianVolume g] v) (hPQ : ∀ᵐ y ∂riemannianVolume g, P y = Q y)
    (hcharts : ∀ p ∈ R, ∃ Ω : TopologicalSpace.Opens Plane,
      extChartAt model p p ∈ Ω ∧ (Ω : Set Plane) ⊆ (extChartAt model p).target ∧
      ∃ (V : Plane → ℝ) (C : Plane → Plane →L[ℝ] Plane),
        EqOn V (v ∘ (extChartAt model p).symm) Ω ∧
        C =ᵐ[volume.restrict (Ω : Set Plane)] endomorphismCoordinate p Q ∧
        HasChartProjectionBalances g p Ω V C) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ x ∈ R, (P x).adjoint = P x ∧ (P x).comp (P x) = P x ∧
      LinearMap.trace ℝ (TangentSpace model x) (P x).toLinearMap = 1) →
    ∀ p ∈ R, ∃ (U : Set M) (X : ∀ y : M, TangentSpace model y),
      IsOpen U ∧ p ∈ U ∧ U ⊆ R ∧ IsKillingOn X U ∧
      ∀ y ∈ U, P y (X y) = 0 ∧ ‖X y‖ = Real.exp (-f y) ∧ mvfderiv model f y (X y) = 0 := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hproj
  have hbal (p : M) (hp : p ∈ R) :
      P p (gradient f p) = gradient f p ∧ endomorphismDivergence P p = -(P p (gradient f p)) := by
    obtain ⟨Ω, hpΩ, hΩ, V, C, hV, hC, hb⟩ := hcharts p hp
    obtain ⟨U, hpU, hUΩ, _, hsf, hsP, hv', hC', hb'⟩ :=
      exists_glued_balance_chart g p hR hp hf hP hfv hPQ hpΩ hΩ hV hC hb
    exact intrinsic_balances_of_glued_chart g p f P (hf.contMDiffAt (hR.mem_nhds hp))
      (hP.contMDiffAt (hR.mem_nhds hp)) U hpU (fun _ h ↦ hΩ (hUΩ h)) V C hb' hsf hsP hv' hC'
  intro p hp
  apply exists_normalized_killing_of_projection_balances hR hp P f hP hf
  · intro y hy
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (ContinuousLinearMap.isSelfAdjoint_iff'.mpr (hproj y hy).1)
  · intro y hy z
    exact congrArg (fun A : TangentSpace model y →L[ℝ] TangentSpace model y ↦ A z) (hproj y hy).2.1
  · exact fun y hy ↦ (hproj y hy).2.2
  · exact fun y hy ↦ (hbal y hy).1
  · exact fun y hy ↦ (hbal y hy).2

/-- A bounded critical sequence yields one finite exceptional set, smooth representatives
on its complement, and the normalized fields on a neighborhood of every regular point. -/
theorem exists_regular_killing_of_bounded_sequence [ConnectedSpace M] (g : SmoothMetric M)
    (hs : HasFiniteCriticalSequence g) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (v : M → ℝ) (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
      (f : M → ℝ) (P : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x),
      let D := {x | ¬ IsRegularProjectionPoint v Q x}
      D.Finite ∧ ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f Dᶜ ∧
      ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
        (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
          (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (P y)) Dᶜ ∧
      f =ᵐ[riemannianVolume g] v ∧ (∀ᵐ y ∂riemannianVolume g, P y = Q y) ∧
      (∀ x ∈ Dᶜ, LinearMap.trace ℝ (TangentSpace model x) (P x).toLinearMap = 1) ∧
      ∀ p ∈ Dᶜ, ∃ (U : Set M) (X : ∀ y : M, TangentSpace model y),
        IsOpen U ∧ p ∈ U ∧ U ⊆ Dᶜ ∧ IsKillingOn X U ∧
        ∀ y ∈ U, P y (X y) = 0 ∧ ‖X y‖ = Real.exp (-f y) ∧ mvfderiv model f y (X y) = 0 := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨v, Q, f, P, hD, hf, hP, hfv, hPQ, hproj, hcharts⟩ :=
    exists_glued_projection_of_bounded_sequence g hs
  refine ⟨v, Q, f, P, hD, hf, hP, hfv, hPQ, fun x hx ↦ (hproj x hx).2.2, ?_⟩
  apply normalized_killing_on_glued_regular_locus g hD.isClosed.isOpen_compl hf hP hfv hPQ _ hproj
  intro p _
  obtain ⟨Ω, hp, _, hΩ, h⟩ := hcharts p
  exact ⟨Ω, hp, subset_closure.trans hΩ, h⟩

end CriticalPoint
