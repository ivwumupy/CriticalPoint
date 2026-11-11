module

public import CriticalPoint.Geometry.PuncturedSphereDiffeomorph
public import CriticalPoint.Geometry.CylinderTranslationCover
public import Mathlib.Analysis.Complex.Conformal
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Complex coordinates for the finite-end compactifications of the flat plane and cylinder. -/

@[expose] public noncomputable section
open Filter Function Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint

private theorem northChart_range : range sphereNorthChart = {sphereSouthChart 0}ᶜ := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact sphereNorthChart_ne_north z
  · intro h
    obtain ⟨z, hz⟩ := complexDiffeomorphSphereWithoutNorth.surjective ⟨p, h⟩
    exact ⟨z, congrArg Subtype.val hz⟩

private theorem southChart_range : range sphereSouthChart = {sphereNorthChart 0}ᶜ := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩ (h : sphereSouthChart z = sphereNorthChart 0)
    by_cases hz : z = 0
    · exact sphereNorthChart_ne_north 0 ((hz ▸ h).symm)
    · have h' : sphereSouthChart z = sphereNorthChart z⁻¹ := by
        simpa using (sphereNorthChart_overlap (inv_ne_zero hz)).symm
      exact inv_ne_zero hz (by simpa using congrArg sphereNorthCoordinate (h'.symm.trans h))
  · intro h
    rcases sphereCharts_closedDisk_cover p with ⟨z, _, rfl⟩ | ⟨z, _, rfl⟩
    · exact ⟨z⁻¹, (sphereNorthChart_overlap (fun hz ↦ h (hz ▸ rfl))).symm⟩
    · exact ⟨z, rfl⟩

private def stereoPartial (F : ℂ → TwoSphere) (G : TwoSphere → ℂ)
    (hGF : LeftInverse G F) (ho : IsOpen (range F)) (hs : ContMDiff 𝓘(ℝ, ℂ) model ∞ F)
    (hg : ∀ z, ContMDiffAt model 𝓘(ℝ, ℂ) ∞ G (F z)) :
    PartialDiffeomorph model 𝓘(ℝ, ℂ) TwoSphere ℂ ∞ where
  toFun := G
  invFun := F
  source := range F
  target := univ
  map_source' := fun _ _ ↦ mem_univ _
  map_target' := fun z _ ↦ mem_range_self z
  left_inv' := fun _ ⟨z, hz⟩ ↦ hz ▸ congrArg F (hGF z)
  right_inv' z _ := hGF z
  open_source := ho
  open_target := isOpen_univ
  contMDiffOn_toFun := fun _ ⟨z, hz⟩ ↦ hz ▸ (hg z).contMDiffWithinAt
  contMDiffOn_invFun := hs.contMDiffOn

private theorem sphereCoordinate_of_holomorphic (f : ℂ → ℂ)
    (hf : ∀ w, DifferentiableAt ℂ f w) (hd : ∀ w, deriv f w ≠ 0) (y : TwoSphere) :
    ∃ c : PartialDiffeomorph model 𝓘(ℝ, ℂ) TwoSphere ℂ ∞, y ∈ c.source ∧
      ∀ z, sphereNorthChart (f z) ∈ c.source →
        ConformalAt (fun w : ℂ ↦ c (sphereNorthChart (f w))) z := by
  rcases sphereCharts_closedDisk_cover y with ⟨z₀, _, rfl⟩ | ⟨z₀, _, rfl⟩
  · let c := stereoPartial sphereNorthChart sphereNorthCoordinate sphereNorthCoordinate_chart
      (northChart_range ▸ isOpen_compl_singleton) sphereNorthChart_smooth sphereNorthCoordinate_smoothAt
    refine ⟨c, mem_range_self _, fun z _ ↦ ?_⟩
    change ConformalAt (fun w ↦ sphereNorthCoordinate (sphereNorthChart (f w))) z
    simpa using (hf z).conformalAt (hd z)
  · let c := stereoPartial sphereSouthChart sphereSouthCoordinate sphereSouthCoordinate_chart
      (southChart_range ▸ isOpen_compl_singleton) sphereSouthChart_smooth sphereSouthCoordinate_smoothAt
    refine ⟨c, mem_range_self _, fun z hz ↦ ?_⟩
    have hn : f z ≠ 0 := by
      intro h
      change sphereNorthChart (f z) ∈ range sphereSouthChart at hz
      rw [h, southChart_range] at hz
      exact hz rfl
    have he : (fun w ↦ c (sphereNorthChart (f w))) =ᶠ[𝓝 z] (fun w ↦ (f w)⁻¹) := by
      filter_upwards [(hf z).continuousAt.eventually_ne hn] with w hw
      change sphereSouthCoordinate (sphereNorthChart (f w)) = _
      rw [sphereNorthChart_overlap hw, sphereSouthCoordinate_chart]
    rw [conformalAt_iff_isConformalMap_fderiv, he.fderiv_eq]
    apply conformalAt_iff_isConformalMap_fderiv.mp
    apply ((hf z).inv hn).conformalAt
    rw [((hf z).hasDerivAt.inv hn).deriv]
    exact div_ne_zero (neg_ne_zero.mpr (hd z)) (pow_ne_zero _ hn)

/-- A flat translation quotient of rank zero or one is diffeomorphic to the sphere
with finitely many punctures. Around each point of its compactification there is
a sphere chart in which the lifted quotient map is conformal at each regular point. -/
theorem exists_punctured_sphere_quotient_coordinates
    {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] {p : Plane → M}
    (hp : IsLocalDiffeomorph model model ∞ p) (hs : Surjective p)
    (hfib : Injective p ∨ ∃ a : Plane, a ≠ 0 ∧ ∀ z w, p z = p w ↔ z - w ∈ ℤ ∙ a) :
    ∃ (D : TopologicalSpace.Opens TwoSphere) (H : Diffeomorph model model M D ∞),
      (D : Set TwoSphere)ᶜ.Finite ∧
      ∀ y : TwoSphere, ∃ c : PartialDiffeomorph model 𝓘(ℝ, ℂ) TwoSphere ℂ ∞,
        y ∈ c.source ∧ ∀ z : ℂ, (H (p (Complex.orthonormalBasisOneI.repr z)) : TwoSphere) ∈ c.source →
          ConformalAt (fun w : ℂ ↦ c (H (p (Complex.orthonormalBasisOneI.repr w)))) z := by
  let J := Complex.orthonormalBasisOneI.repr
  rcases hfib with h | ⟨a, ha, hf⟩
  · let e₀ := Equiv.ofBijective p ⟨h, hs⟩
    let e : Diffeomorph model model Plane M ∞ := {
      toEquiv := e₀
      contMDiff_toFun := hp.contMDiff
      contMDiff_invFun := fun y ↦ by
        obtain ⟨x, rfl⟩ := hs y
        apply (hp x).contMDiffAt_localInverse.congr_of_eventuallyEq
        filter_upwards [(hp x).localInverse_eventuallyEq_right] with m hm
        exact h ((e₀.apply_symm_apply m).trans hm.symm) }
    let H := (e.symm.trans J.symm.toContinuousLinearEquiv.toDiffeomorph).trans
      complexDiffeomorphSphereWithoutNorth
    have he (z : ℂ) : (H (p (J z)) : TwoSphere) = sphereNorthChart z := by
      change sphereNorthChart (J.symm (e.symm (e (J z)))) = sphereNorthChart z
      rw [e.symm_apply_apply, J.symm_apply_apply]
    refine ⟨sphereWithoutNorth, H, by simp [sphereWithoutNorth], fun y ↦ ?_⟩
    obtain ⟨c, hy, hc⟩ := sphereCoordinate_of_holomorphic id
      (fun _ ↦ differentiableAt_id) (fun z ↦ by simp) y
    refine ⟨c, hy, fun z hz ↦ ?_⟩
    change (H (p (J z)) : TwoSphere) ∈ c.source at hz
    rw [he] at hz
    change ConformalAt (fun w ↦ c (H (p (J w)))) z
    simpa only [he, id_eq] using hc z hz
  · obtain ⟨K, hK⟩ := cylinder_of_translation_cover hp hs ha hf
    let H := K.trans unitsDiffeomorphSphereWithoutPoles
    let k := (2 * Real.pi * Complex.I : ℂ) / J.symm a
    have hk : k ≠ 0 := div_ne_zero (by simp [Real.pi_ne_zero])
      (fun hz ↦ ha (J.symm.injective (hz.trans J.symm.map_zero.symm)))
    let f (z : ℂ) := Complex.exp (k*z)
    have hd (z : ℂ) : HasDerivAt f (Complex.exp (k*z) * k) z := by
      simpa [f] using ((hasDerivAt_id z).const_mul k).cexp
    have he (z : ℂ) : (H (p (J z)) : TwoSphere) = sphereNorthChart (f z) := by
      change sphereNorthChart (K (p (J z)) : ℂ) = _
      rw [hK]
      simp [f, k, J]
    refine ⟨sphereWithoutPoles, H, by simp [sphereWithoutPoles], fun y ↦ ?_⟩
    obtain ⟨c, hy, hc⟩ := sphereCoordinate_of_holomorphic f
      (fun z ↦ (hd z).differentiableAt)
      (fun z ↦ (hd z).deriv ▸ mul_ne_zero (Complex.exp_ne_zero _) hk) y
    refine ⟨c, hy, fun z hz ↦ ?_⟩
    change (H (p (J z)) : TwoSphere) ∈ c.source at hz
    rw [he] at hz
    change ConformalAt (fun w ↦ c (H (p (J w)))) z
    simpa only [he] using hc z hz

end CriticalPoint
