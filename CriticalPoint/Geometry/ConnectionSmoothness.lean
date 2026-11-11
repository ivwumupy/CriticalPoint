module

public import CriticalPoint.Geometry.Musical
import CriticalPoint.Geometry.LieBracket
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smoothness of Levi-Civita differentiation

The actual Levi-Civita derivative of two smooth vector fields is a smooth
section of the tangent bundle. The pointwise result `leviCivita_contMDiffAt`
implies both the global theorem `leviCivita_contMDiff` and the open-set version
`leviCivita_contMDiffOn`. All three use the exact Riemannian bundle instance
from `Geometry.Surface`; no connection regularity is an extra hypothesis.

To prove the pointwise result, first lower the derivative's index with the
metric. In a tangent-bundle trivialization, smoothness of this covector field
is detected by its scalar evaluations on constant-frame sections, because the
model fiber is finite dimensional. The Koszul formula expresses each evaluation
using smooth inner products, directional derivatives and Lie brackets. The
smooth musical inverse from `Geometry.Musical` then recovers the vector field.

Pointwise C∞ regularity need not hold throughout a single neighborhood. The
proof only uses eventual C¹ regularity to identify the Koszul expression near
the point; smoothness of that expression is proved at the point itself. Thus
the local theorem requires neither global smoothness nor a smooth extension
of the fields outside the specified open set.

This supplies the regularity of Mathlib's Koszul construction needed for the
Riemannian calculus in Gu–Yau, `critical-points.pdf`, §2. The construction and
Koszul identity are Mathlib's `CovariantDerivative.leviCivitaConnection` and
`CovariantDerivative.leviCivitaConnection_apply_inner`.
-/

@[expose] public section

open Bundle ContinuousLinearMap Filter Set VectorField
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

local instance connectionSmoothManifoldMin : IsManifold model (minSmoothness ℝ 2) M := by
  simpa using (inferInstance : IsManifold model 2 M)

local instance connectionSmoothManifoldSucc : IsManifold model (∞ + 1) M := by
  simpa using (inferInstance : IsManifold model ∞ M)

omit [IsManifold model ∞ M] in
private lemma contMDiffAt_covector_of_apply {L : M → Plane →L[ℝ] ℝ} {x : M}
    (h : ∀ v, ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (fun y ↦ L y v) x) :
    ContMDiffAt model 𝓘(ℝ, Plane →L[ℝ] ℝ) ∞ L x := by
  let e₁ : Plane ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let e₂ := (e₁.arrowCongr (1 : ℝ ≃L[ℝ] ℝ)).trans (ContinuousLinearEquiv.piRing (Fin 2))
  have hs : ContMDiffAt model 𝓘(ℝ, Fin 2 → ℝ) ∞ (fun y ↦ e₂ (L y)) x := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    exact h _
  have hf := e₂.symm.contDiff.contMDiff.contMDiffAt.comp x hs
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hf

private lemma contMDiffAt_constantFrame {x₀ x : M} (v : Plane)
    (hx : x ∈ (trivializationAt Plane (TangentSpace model : M → Type _) x₀).baseSet) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ ((trivializationAt Plane (TangentSpace model : M → Type _) x₀).symmL ℝ y v :
        TangentBundle model M)) x := by
  let e := trivializationAt Plane (TangentSpace model : M → Type _) x₀
  rw [e.contMDiffAt_section_iff hx]
  apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  change (e ⟨y, e.symmL ℝ y v⟩).2 = v
  rw [e.symmL_apply hy]
  exact congrArg Prod.snd (e.apply_mk_symm hy v)

private lemma covector_contMDiffAt_of_frame
    (η : ∀ y : M, TangentSpace model y →L[ℝ] ℝ) {x : M}
    (h : ∀ v : Plane, ContMDiffAt model 𝓘(ℝ, ℝ) ∞
      (fun y ↦ η y ((trivializationAt Plane (TangentSpace model : M → Type _) x).symmL ℝ y v)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] ℝ) y (η y)) x := by
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_covector_of_apply
  intro v
  convert h v using 1
  funext y
  simp [inCoordinates]

variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance connectionSmoothMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private lemma leviCivita_dual_contMDiffAt
    (X Y : ∀ x : M, TangentSpace model x) {x : M}
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] ℝ) y
        (innerSL ℝ (CovariantDerivative.leviCivitaConnection model M Y y (X y)))) x := by
  apply covector_contMDiffAt_of_frame
  intro v
  let e := trivializationAt Plane (TangentSpace model : M → Type _) x
  let Z : ∀ y : M, TangentSpace model y := fun y ↦ e.symmL ℝ y v
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x :=
    contMDiffAt_constantFrame v hx
  have h₁ := directional_contMDiffAt (hY.inner_bundle hZ) hX
  have h₂ := directional_contMDiffAt (hZ.inner_bundle hX) hY
  have h₃ := directional_contMDiffAt (hX.inner_bundle hY) hZ
  have hXZ := hX.mlieBracket_vectorField hZ (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞)) (by simp)
  have hYX := hY.mlieBracket_vectorField hX (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞)) (by simp)
  have hZY := hZ.mlieBracket_vectorField hY (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞)) (by simp)
  have h₄ := hY.inner_bundle hXZ
  have h₅ := hZ.inner_bundle hYX
  have h₆ := hX.inner_bundle hZY
  have hs := (((((h₁.add h₂).sub h₃).sub h₄).sub h₅).add h₆).div_const 2
  apply hs.congr_of_eventuallyEq
  -- Koszul needs only first derivatives on this neighborhood, not eventual C∞.
  have hX₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt model model.tangent 1
      (fun z ↦ (X z : TangentBundle model M)) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hX.of_le (by simp))
  have hY₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt model model.tangent 1
      (fun z ↦ (Y z : TangentBundle model M)) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hY.of_le (by simp))
  filter_upwards [e.open_baseSet.mem_nhds hx, hX₁, hY₁] with y hy hXy hYy
  exact CovariantDerivative.leviCivitaConnection_apply_inner model
    (hXy.mdifferentiableAt one_ne_zero) (hYy.mdifferentiableAt one_ne_zero)
    ((contMDiffAt_constantFrame v hy).mdifferentiableAt (by simp))

/-- Levi-Civita differentiation preserves smoothness at a point. -/
theorem leviCivita_contMDiffAt
    (X Y : ∀ x : M, TangentSpace model x) {x : M}
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x) :
    ContMDiffAt model model.tangent ∞ (fun y ↦
      (CovariantDerivative.leviCivitaConnection model M Y y (X y) : TangentBundle model M)) x := by
  have h := (innerSL_inverse_contMDiff (M := M) x).clm_bundle_apply
    (leviCivita_dual_contMDiffAt X Y hX hY)
  convert h using 1
  funext y
  apply TotalSpace.ext
  · rfl
  · apply heq_of_eq
    let e : TangentSpace model y ≃L[ℝ] (TangentSpace model y →L[ℝ] ℝ) :=
      (InnerProductSpace.toDual ℝ (TangentSpace model y)).toContinuousLinearEquiv
    change _ = (e : TangentSpace model y →L[ℝ] (TangentSpace model y →L[ℝ] ℝ)).inverse (e _)
    rw [inverse_equiv]
    exact (e.symm_apply_apply _).symm

/-- The actual Levi-Civita derivative of two smooth fields is a smooth section. -/
theorem leviCivita_contMDiff
    (X Y : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)))
    (hY : ContMDiff model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M))) :
    ContMDiff model model.tangent ∞ (fun x ↦
      (CovariantDerivative.leviCivitaConnection model M Y x (X x) : TangentBundle model M)) :=
  fun x ↦ leviCivita_contMDiffAt X Y (hX x) (hY x)

/-- Smoothness is preserved on an open set, with no global extension assumption. -/
theorem leviCivita_contMDiffOn
    (X Y : ∀ x : M, TangentSpace model x) {U : Set M} (hU : IsOpen U)
    (hX : ContMDiffOn model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) U)
    (hY : ContMDiffOn model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M)) U) :
    ContMDiffOn model model.tangent ∞ (fun x ↦
      (CovariantDerivative.leviCivitaConnection model M Y x (X x) : TangentBundle model M)) U := by
  intro x hx
  exact (leviCivita_contMDiffAt X Y (hX.contMDiffAt (hU.mem_nhds hx))
    (hY.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

end CriticalPoint
