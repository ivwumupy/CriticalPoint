module

public import CriticalPoint.Geometry.NormalizedKillingDescent
import CriticalPoint.Geometry.IsothermalCoordinates
import CriticalPoint.Geometry.KillingRemovable
import CriticalPoint.Geometry.IsothermalVectorComponent
import CriticalPoint.Geometry.IsothermalKillingHolomorphic
import CriticalPoint.Geometry.CylinderEnds
import Mathlib.Tactic

/-! Removal of finite singularities of a surface Killing field. -/

public section
open Bundle Set Filter Function
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [T2Space M]

omit [T2Space M] in
private theorem isKillingOn_congr_open
    [RiemannianBundle (TangentSpace model : M → Type _)]
    [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]
    {X Y : ∀ x : M, TangentSpace model x} {U : Set M}
    (hU : IsOpen U) (hK : IsKillingOn X U) (heq : ∀ x ∈ U, Y x = X x) :
    IsKillingOn Y U := by
  let : IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hY := hK.1.congr (fun x hx ↦ congrArg (fun v : TangentSpace model x ↦
    (v : TangentBundle model M)) (heq x hx))
  refine ⟨hY, fun x hx ↦ ?_⟩
  have hcov := (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOn
    (s := Set.univ)
  have h := hcov.congr_of_eventuallyEq
    ((hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    ((hK.1.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    univ_mem (Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy ↦ heq y hy))
  rw [h]
  exact hK.2 x hx

omit [ChartedSpace Plane M] [IsManifold model ∞ M] in
/-- A component holomorphic off a finite set is smooth at an isolated point at
which its inserted value is zero and its norm tends to zero. -/
private theorem component_smooth_at {c : OpenPartialHomeomorph M ℂ} {p : M}
    (hp : p ∈ c.source) {D : Set M} (hD : D.Finite)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (c.target ∩ c.symm ⁻¹' Dᶜ))
    (h0 : F (c p) = 0) (hn : Tendsto (fun z ↦ ‖F z‖) (𝓝[≠] c p) (𝓝 0)) :
    ContDiffAt ℝ ∞ F (c p) := by
  let V := c.target ∩ c.symm ⁻¹' (D \ {p})ᶜ
  have hV : IsOpen V := c.symm.isOpen_inter_preimage
    (hD.sdiff (t := {p})).isClosed.isOpen_compl
  have hcp : c p ∈ V := ⟨c.map_source hp, by simp [c.left_inv hp]⟩
  have hsub : V \ {c p} ⊆ c.target ∩ c.symm ⁻¹' Dᶜ := by
    rintro z ⟨⟨hzt, hzc⟩, hzp⟩
    refine ⟨hzt, fun hzD ↦ hzc ⟨hzD, ?_⟩⟩
    intro hz
    exact hzp ((c.right_inv hzt).symm.trans (congrArg c hz))
  have hC : ContinuousAt F (c p) := continuousAt_iff_punctured_nhds.mpr (by
    rw [h0]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hn)
  have hall := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (hV.mem_nhds hcp)).mp ⟨hF.mono hsub, hC⟩
  exact ((hall.contDiffOn hV).restrict_scalars ℝ).contDiffAt (hV.mem_nhds hcp)

omit [ChartedSpace Plane M] [IsManifold model ∞ M] [T2Space M] in
private theorem component_tendsto_zero {c : OpenPartialHomeomorph M ℂ} {p : M}
    (hp : p ∈ c.source) {σ : ℂ → ℝ} (hσ : ContinuousAt σ (c p))
    {X : M → ℝ} (hX : Tendsto X (𝓝[≠] p) (𝓝 0))
    {F : ℂ → ℂ} (hF : ∀ z ∈ c.target, ‖F z‖ = Real.exp (-σ z) * X (c.symm z)) :
    Tendsto (fun z ↦ ‖F z‖) (𝓝[≠] c p) (𝓝 0) := by
  have hct := c.map_source hp
  have hi : Tendsto c.symm (𝓝[≠] c p) (𝓝[≠] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (c.continuousAt_symm hct).tendsto
      rw [c.left_inv hp] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (c.open_target.mem_nhds hct),
        self_mem_nhdsWithin] with z hz hzp
      intro he
      exact hzp ((c.right_inv hz).symm.trans (congrArg c he))
  have ht := ((Real.continuous_exp.continuousAt.comp hσ.neg).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {c p}ᶜ))).mul (hX.comp hi)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (c.open_target.mem_nhds hct)] with z hz
  exact (hF z hz).symm

/-- A surface Killing field whose length tends to zero at finitely many omitted
points extends to a smooth global Killing field, vanishing at those points. -/
theorem exists_killing_extension_across_finite (g : SmoothMetric M) {D : Set M}
    (hD : D.Finite) (X : ∀ x : M, TangentSpace model x) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsKillingOn X Dᶜ → (∀ p ∈ D, Tendsto (fun x ↦ ‖X x‖) (𝓝[Dᶜ] p) (𝓝 0)) →
    ∃ Y : ∀ x : M, TangentSpace model x, IsKillingOn Y univ ∧
      (∀ x ∈ Dᶜ, Y x = X x) ∧ ∀ x ∈ D, Y x = 0 := by
  classical
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hX hlim
  let Y (x : M) : TangentSpace model x := if x ∈ D then 0 else X x
  have hy (x : M) (hx : x ∈ Dᶜ) : Y x = X x := ite_eq_right hx
  have hy0 (x : M) (hx : x ∈ D) : Y x = 0 := ite_eq_left hx
  have hO := hD.isClosed.isOpen_compl
  have hY := isKillingOn_congr_open hO hX hy
  refine ⟨Y, isKillingOn_univ_of_dense (dense_compl_finite_on_surface hD) Y ?_ hY, hy, hy0⟩
  intro p
  by_cases hp : p ∈ D
  · obtain ⟨c, σ, hcp, hc, hci, hσ, hg⟩ := exists_isothermal_coordinates g p
    apply contMDiffAt_of_isothermalVectorComponent c hc hci Y hcp
    apply component_smooth_at hcp hD
    · intro z hz
      exact (isothermal_killing_differentiableAt g c σ hc hci hσ hg Y hO hY
        hz.1 hz.2).differentiableWithinAt
    · apply norm_eq_zero.mp
      have hn := norm_isothermalVectorComponent g c σ hc hci hg Y (c.map_source hcp)
      have hz : Y (c.symm (c p)) = 0 := hy0 _ (by rw [c.left_inv hcp]; exact hp)
      simpa only [hz, norm_zero, mul_zero] using hn
    · apply component_tendsto_zero (X := fun y ↦ ‖Y y‖) hcp
        (hσ.continuousOn.continuousAt (c.open_target.mem_nhds (c.map_source hcp))) _
        (fun z hz ↦ norm_isothermalVectorComponent g c σ hc hci hg Y hz)
      have hnear : ∀ᶠ x in 𝓝[≠] p, x ∈ Dᶜ := by
        have hn : p ∈ (D \ {p})ᶜ := by simp
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((hD.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds hn)] with x hxp hx
        exact fun h ↦ hx ⟨h, hxp⟩
      have hfilter : 𝓝[≠] p ≤ 𝓝[Dᶜ] p := le_inf nhdsWithin_le_nhds
        (Filter.le_principal_iff.mpr hnear)
      apply ((hlim p hp).mono_left hfilter).congr'
      exact hnear.mono (fun x hx ↦ congrArg norm (hy x hx).symm)
  · exact hY.1.contMDiffAt (hO.mem_nhds hp)

end CriticalPoint
