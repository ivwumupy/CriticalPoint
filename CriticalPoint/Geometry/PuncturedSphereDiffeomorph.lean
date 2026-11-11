module

public import CriticalPoint.Geometry.SphereComplexCharts
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Tactic

/-! The plane and cylinder models of the finitely punctured sphere. -/

public section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint

local instance : Fact (Module.finrank ℝ SphereAmbient = 2 + 1) := ⟨by simp [SphereAmbient]⟩

/-- The sphere with its north pole removed. -/
@[expose] def sphereWithoutNorth : TopologicalSpace.Opens TwoSphere :=
  ⟨{sphereSouthChart 0}ᶜ, isOpen_compl_singleton⟩

/-- The sphere with both stereographic poles removed. -/
@[expose] def sphereWithoutPoles : TopologicalSpace.Opens TwoSphere :=
  ⟨{sphereSouthChart 0, sphereNorthChart 0}ᶜ, (Set.toFinite _).isClosed.isOpen_compl⟩

theorem sphereNorthChart_ne_north (z : ℂ) : sphereNorthChart z ≠ sphereSouthChart 0 := by
  intro h
  have hz := congrArg (fun p : TwoSphere ↦ p.val 2) h
  simp [sphereNorthChart, sphereSouthChart, sphereStereo, stereoVector] at hz
  have hd : 1 + Complex.normSq z ≠ 0 := by linarith [Complex.normSq_nonneg z]
  field_simp [hd] at hz
  linarith

private theorem exists_chart_of_ne_north {p : TwoSphere} (hp : p ≠ sphereSouthChart 0) :
    ∃ z : ℂ, sphereNorthChart z = p := by
  rcases sphereCharts_closedDisk_cover p with ⟨z, _, hz⟩ | ⟨z, _, hz⟩
  · exact ⟨z, hz⟩
  · have h : z ≠ 0 := fun h ↦ hp ((h ▸ hz).symm)
    have hi : sphereNorthChart z⁻¹ = sphereSouthChart z := by
      simpa using sphereNorthChart_overlap (inv_ne_zero h)
    exact ⟨z⁻¹, hi.trans hz⟩

theorem northCoordinate_right {p : TwoSphere} (hp : p ≠ sphereSouthChart 0) :
    sphereNorthChart (sphereNorthCoordinate p) = p := by
  obtain ⟨z, rfl⟩ := exists_chart_of_ne_north hp
  simp

theorem northCoordinate_smooth {p : TwoSphere} (hp : p ≠ sphereSouthChart 0) :
    ContMDiffAt model 𝓘(ℝ, ℂ) ∞ sphereNorthCoordinate p := by
  obtain ⟨z, rfl⟩ := exists_chart_of_ne_north hp
  exact sphereNorthCoordinate_smoothAt z

/-- Inverse stereographic projection identifies the plane with the sphere
punctured at the north pole. -/
@[expose] def complexDiffeomorphSphereWithoutNorth : Diffeomorph 𝓘(ℝ, ℂ) model ℂ sphereWithoutNorth ∞ where
  toFun z := ⟨sphereNorthChart z, sphereNorthChart_ne_north z⟩
  invFun p := sphereNorthCoordinate p
  left_inv := sphereNorthCoordinate_chart
  right_inv p := Subtype.ext (northCoordinate_right p.2)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp sphereNorthChart_smooth
  contMDiff_invFun p := (northCoordinate_smooth p.2).comp p (contMDiff_subtype_val p)

theorem unitChart_mem (u : ℂˣ) : sphereNorthChart (u : ℂ) ∈ sphereWithoutPoles := by
  change sphereNorthChart (u : ℂ) ∉ ({sphereSouthChart 0, sphereNorthChart 0} : Set TwoSphere)
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨sphereNorthChart_ne_north _, fun h ↦ u.ne_zero (by
    simpa using congrArg sphereNorthCoordinate h)⟩

theorem poles_ne (p : sphereWithoutPoles) :
    (p : TwoSphere) ≠ sphereSouthChart 0 ∧ (p : TwoSphere) ≠ sphereNorthChart 0 := by
  simpa [sphereWithoutPoles, not_or] using p.2

theorem coordinate_ne_zero (p : sphereWithoutPoles) : sphereNorthCoordinate p ≠ 0 := by
  intro h
  exact (poles_ne p).2 ((northCoordinate_right (poles_ne p).1).symm.trans (congrArg sphereNorthChart h))

/-- Inverse stereographic projection restricts to a diffeomorphism from the
complex units onto the sphere punctured at both poles. -/
@[expose] def unitsDiffeomorphSphereWithoutPoles : Diffeomorph 𝓘(ℝ, ℂ) model ℂˣ sphereWithoutPoles ∞ where
  toFun u := ⟨sphereNorthChart (u : ℂ), unitChart_mem u⟩
  invFun p := Units.mk0 (sphereNorthCoordinate p) (coordinate_ne_zero p)
  left_inv _ := Units.ext (sphereNorthCoordinate_chart _)
  right_inv p := Subtype.ext (northCoordinate_right (poles_ne p).1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp (sphereNorthChart_smooth.comp Units.contMDiff_val)
  contMDiff_invFun := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact fun p ↦ (northCoordinate_smooth (poles_ne p).1).comp p (contMDiff_subtype_val p)

@[simp] theorem complexDiffeomorphSphereWithoutNorth_apply (z : ℂ) :
    (complexDiffeomorphSphereWithoutNorth z : TwoSphere) = sphereNorthChart z := rfl

@[simp] theorem unitsDiffeomorphSphereWithoutPoles_apply (z : ℂˣ) :
    (unitsDiffeomorphSphereWithoutPoles z : TwoSphere) = sphereNorthChart (z : ℂ) := rfl

end CriticalPoint
