module

public import CriticalPoint.Geometry.ConformalEndExtension
public import CriticalPoint.Geometry.ConformalEndsDiffeomorph
public import CriticalPoint.Geometry.CoverIsothermalConformal
public import CriticalPoint.Geometry.IsothermalCoordinates
public import CriticalPoint.Geometry.NoncompactTranslationCover
public import CriticalPoint.Geometry.SphereQuotientCoordinates
import Mathlib.Tactic

/-! Classification of the compactification of a noncompact translation quotient. -/

public section
open Bundle Filter Function Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [ConnectedSpace M] [T2Space M]

omit [IsManifold model ∞ M] [ConnectedSpace M] in
private theorem extend_open_diffeomorph (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens TwoSphere) (hU : (U : Set M)ᶜ.Finite)
    (hV : (V : Set TwoSphere)ᶜ.Finite) (H : Diffeomorph model model U V ∞) :
    ∃ F : M ≃ₜ TwoSphere, ∀ z : U, F z = (H z : TwoSphere) := by
  let u := Homeomorph.setCongr (compl_compl (U : Set M))
  let v := Homeomorph.setCongr (compl_compl (V : Set TwoSphere))
  obtain ⟨F, hF⟩ := extends_homeomorph_punctured_surfaces hU hV
    ((u.trans H.toHomeomorph).trans v.symm)
  exact ⟨F, fun z ↦ hF (u.symm z)⟩

/-- The extension of a translation-quotient parametrization has conformal
derivative in isothermal and stereographic coordinates at each regular point. -/
theorem exists_sphere_conformal_end_coordinates (g : SmoothMetric M)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M)ᶜ.Finite) (hproper : (U : Set M) ≠ univ)
    (q : Plane → U) (hs : Surjective q) (hp : IsLocalDiffeomorph model model ∞ (Subtype.val ∘ q))
    (Γ : Submodule ℤ Plane) (hf : ∀ z w, (q z : M) = q w ↔ z - w ∈ Γ)
    (a : Plane → ℝ) (ha : ∀ z, 0 < a z)
    (hg : ∀ z v w : Plane, let p := Subtype.val ∘ q
      let D := mfderiv model model p z
      let ι := (NormedSpace.fromTangentSpace z).symm
      g.inner (p z) (D (ι v)) (D (ι w)) = a z * inner ℝ v w) :
    ∃ F : M ≃ₜ TwoSphere,
    (∀ x ∈ U, ContMDiffAt model model ∞ F x ∧ ContMDiffAt model model ∞ F.symm (F x)) ∧
    ∀ x : M, ∃ (c : PartialDiffeomorph model 𝓘(ℝ, ℂ) M ℂ ∞)
      (d : PartialDiffeomorph model 𝓘(ℝ, ℂ) TwoSphere ℂ ∞),
      x ∈ c.source ∧ F x ∈ d.source ∧ ∀ w ∈ c.target, c.invFun w ∈ U →
        F (c.invFun w) ∈ d.source → IsConformalMap (fderiv ℝ (d ∘ F ∘ c.invFun) w) := by
  let p : Plane → M := Subtype.val ∘ q
  have hfib : Injective q ∨ ∃ v : Plane, v ≠ 0 ∧ ∀ z w, q z = q w ↔ z - w ∈ ℤ ∙ v := by
    rcases translation_periods_of_proper_open U hproper q hs hp Γ hf with h | ⟨v,hv,h⟩
    · left
      intro z w he
      have hz := (hf z w).mp (congrArg Subtype.val he)
      simpa only [h, Submodule.mem_bot, sub_eq_zero] using hz
    · exact Or.inr ⟨v, hv, fun z w ↦ Subtype.ext_iff.trans (h ▸ hf z w)⟩
  obtain ⟨V,H,hV,hchart⟩ := exists_punctured_sphere_quotient_coordinates
    (isLocalDiffeomorph_into_open U q hp) hs hfib
  obtain ⟨F,hF⟩ := extend_open_diffeomorph U V hU hV H
  have hinv (y : V) : F.symm y = (H.symm y : M) := by
    apply F.injective
    rw [F.apply_symm_apply, hF, H.apply_symm_apply]
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    refine ⟨contMDiffAt_of_punctured_diffeomorph U V H F hF hx,
      contMDiffAt_of_punctured_diffeomorph V U H.symm F.symm hinv ?_⟩
    exact (hF ⟨x,hx⟩).symm ▸ (H ⟨x,hx⟩).property
  · intro x
    obtain ⟨c₀, σ, hx, hc, hci, _, hgσ⟩ := exists_isothermal_coordinates g x
    let c : PartialDiffeomorph model 𝓘(ℝ, ℂ) M ℂ ∞ :=
      { toPartialEquiv := c₀.toPartialEquiv
        open_source := c₀.open_source
        open_target := c₀.open_target
        contMDiffOn_toFun := hc
        contMDiffOn_invFun := hci }
    obtain ⟨d, hy, hd⟩ := hchart (F x)
    refine ⟨c, d, hx, hy, ?_⟩
    intro w hw hU' hV'
    obtain ⟨z, hz⟩ := hs (⟨c.invFun w, hU'⟩ : U)
    have hz' : c₀.symm w = p z := (congrArg Subtype.val hz).symm
    have hc' := hci.contMDiffAt (c₀.open_target.mem_nhds hw)
    let J := Complex.orthonormalBasisOneI.repr
    let L := (hp z).localInverse
    let Vc := fun t : ℂ ↦ d (H (q (J t)))
    have hL := (conformalAt_coverLocalInverse g (hp z) hz' hc' (ha z)
      (Real.exp_pos (2 * σ w)) (hg z) (hgσ w hw)).2
    have hH : ConformalAt Vc (J.symm z) := hd _ (by
      change (H (q (J (J.symm z))) : TwoSphere) ∈ d.source
      rw [J.apply_symm_apply, ← hF, hz]
      exact hV')
    have hLw : L (c₀.symm w) = z := by
      rw [hz']
      exact (hp z).localInverse_left_inv (hp z).localInverse_mem_target
    have hCp : ConformalAt (Vc ∘ (J.symm ∘ L ∘ c₀.symm)) w := by
      apply ConformalAt.comp
      · simpa only [Function.comp_apply, hLw] using hH
      · exact hL
    have heq : (d ∘ F ∘ c.invFun) =ᶠ[𝓝 w] Vc ∘ (J.symm ∘ L ∘ c₀.symm) := by
      have hright : p ∘ L =ᶠ[𝓝 (p z)] id := (hp z).localInverse_eventuallyEq_right
      rw [← hz'] at hright
      filter_upwards [hc'.continuousAt.tendsto.eventually hright] with y hy'
      change d (F (c₀.symm y)) = d (H (q (J (J.symm (L (c₀.symm y))))))
      rw [J.apply_symm_apply, ← hF]
      exact congrArg (fun m ↦ d (F m)) hy'.symm
    rw [heq.fderiv_eq]
    exact conformalAt_iff_isConformalMap_fderiv.mp hCp

/-- A proper, finitely punctured regular locus with a conformal Euclidean translation
cover compactifies smoothly to the standard sphere. -/
theorem isSphereSurface_of_punctured_translation_cover (g : SmoothMetric M)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M)ᶜ.Finite) (hproper : (U : Set M) ≠ univ)
    (q : Plane → U) (hs : Surjective q) (hp : IsLocalDiffeomorph model model ∞ (Subtype.val ∘ q))
    (Γ : Submodule ℤ Plane) (hf : ∀ z w, (q z : M) = q w ↔ z - w ∈ Γ)
    (a : Plane → ℝ) (ha : ∀ z, 0 < a z)
    (hg : ∀ z v w : Plane, let p := Subtype.val ∘ q
      let D := mfderiv model model p z
      let ι := (NormedSpace.fromTangentSpace z).symm
      g.inner (p z) (D (ι v)) (D (ι w)) = a z * inner ℝ v w) :
    IsSphereSurface M := by
  obtain ⟨F,hsF,hcharts⟩ := exists_sphere_conformal_end_coordinates g U hU hproper q hs hp Γ hf a ha hg
  obtain ⟨G, _⟩ := diffeomorph_of_conformal_finite_ends F (U : Set M) hU hsF hcharts
  exact ⟨G⟩

end CriticalPoint
