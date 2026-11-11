module

public import CriticalPoint.RevisedStatements
public import CriticalPoint.Geometry.CompactTranslationLattice
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! The one-variable conformal factor of Proposition 5.6. -/

public section
open Bundle
open scoped Manifold ContDiff
namespace CriticalPoint

/-- In coordinates with vertical Killing direction, a smooth log factor
annihilated by that direction gives a smooth positive one-variable metric
factor, periodic under all first components of deck translations. -/
theorem exists_periodic_torus_factor (Γ : Submodule ℤ Plane)
    (v : Plane → ℝ) (hv : ContDiff ℝ ∞ v)
    (hy : ∀ z, fderiv ℝ v z (EuclideanSpace.single 1 1) = 0)
    (hinv : ∀ γ ∈ Γ, ∀ z, v (z + γ) = v z) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ x, 0 < q x) ∧
      (∀ γ ∈ Γ, ∀ x : ℝ, q (x + γ 0) = q x) ∧
      ∀ z : Plane, q (z 0) = Real.exp (-2 * v z) := by
  let e (i : Fin 2) : Plane := EuclideanSpace.single i 1
  let q (x : ℝ) := Real.exp (-2 * v (x • e 0))
  have hfactor (z : Plane) : v (z 0 • e 0) = v z := by
    let line (t : ℝ) := z 0 • e 0 + t • e 1
    have hline (t : ℝ) : HasDerivAt line (e 1) t := by
      simpa [line] using ((hasDerivAt_id t).smul_const (e 1)).const_add (z 0 • e 0)
    have hder (t : ℝ) : HasDerivAt (v ∘ line) 0 t := by
      simpa only [e, hy] using
        ((hv.differentiable (by simp) (line t)).hasFDerivAt.comp_hasDerivAt t (hline t))
    have h := is_const_of_deriv_eq_zero (fun t ↦ (hder t).differentiableAt)
      (fun t ↦ (hder t).deriv) 0 (z 1)
    have hz : line (z 1) = z := by
      ext i
      fin_cases i <;> simp [line, e, PiLp.smul_apply]
    simpa [Function.comp_apply, hz, line] using h
  refine ⟨q, ?_, fun _ ↦ Real.exp_pos _, ?_, fun z ↦ congrArg (fun a ↦ Real.exp (-2 * a)) (hfactor z)⟩
  · dsimp [q]
    fun_prop
  · intro γ hγ x
    have h := hfactor (x • e 0 + γ)
    rw [hinv γ hγ] at h
    apply congrArg (fun a ↦ Real.exp (-2 * a))
    simpa [e, PiLp.smul_apply] using h

/-- Proposition 5.6 after construction of the flat translation cover. Compactness
makes its periods a full lattice. The lifted log factor descends from the
surface and is constant in the vertical parallel direction. -/
theorem torusMetricPresentation_of_translation_cover {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] [IsManifold model ∞ M] [CompactSpace M]
    (g : SmoothMetric M) (p : Plane → M) (hp : IsLocalDiffeomorph model model ∞ p)
    (hs : Function.Surjective p) (Γ : Submodule ℤ Plane)
    (hfiber : ∀ z w, p z = p w ↔ z - w ∈ Γ)
    (v : M → ℝ) (hv : ContDiff ℝ ∞ (v ∘ p))
    (hvert : ∀ z, fderiv ℝ (v ∘ p) z (EuclideanSpace.single 1 1) = 0)
    (hg : ∀ z a b : Plane,
      let D := mfderiv model model p z
      let ι := (NormedSpace.fromTangentSpace z).symm
      g.inner (p z) (D (ι a)) (D (ι b)) = Real.exp (-2 * v (p z)) * inner ℝ a b) :
    HasTorusMetricPresentation g := by
  obtain ⟨hdisc, hlat⟩ := translation_isZLattice_of_compact Γ hp.isLocalHomeomorph hs hfiber
  have hperiod (γ : Plane) (hγ : γ ∈ Γ) (z : Plane) :
      (v ∘ p) (z + γ) = (v ∘ p) z := by
    apply congrArg v
    exact (hfiber _ _).mpr (by simpa using hγ)
  obtain ⟨q, hq, hpos, hper, hval⟩ := exists_periodic_torus_factor Γ (v ∘ p) hv hvert hperiod
  exact ⟨Γ, hdisc, hlat, q, p, hq, hpos, hper, hs, hp, hfiber,
    fun z a b ↦ (hg z a b).trans (congrArg (· * inner ℝ a b) (hval z).symm)⟩

end CriticalPoint
