module

public import CriticalPoint.Analysis.PuncturedHarmonicExpansion
public import CriticalPoint.Analysis.LogarithmicProjectionResidue
public import CriticalPoint.Analysis.SmoothProjectionDisk
import Mathlib.Tactic

/-! The logarithmic end of Proposition 5.5 in centered isothermal coordinates. -/

public section
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff ComplexConjugate
namespace CriticalPoint

/-- Local weak harmonicity off the singular center and the projection equations
force the cylindrical logarithm with a smooth harmonic remainder. -/
theorem exists_negative_log_expansion_at_irregular_center_at (p : ℂ)
    {R : ℝ} (hR : 0 < R)
    {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (ball p (3 * R)) volume)
    (hG : IntegrableOn G (ball p (3 * R)) volume)
    (ha : AEStronglyMeasurable a (volume.restrict (ball p (3 * R))))
    (hb : AEStronglyMeasurable b (volume.restrict (ball p (3 * R))))
    (hunit : ∀ᵐ x ∂volume.restrict (ball p (3 * R)), a x ^ 2 + b x ^ 2 = 1)
    (hgradw : ∀ (v : ℂ) (ψ : TestFunction (⟨ball p (3 * R), isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ x in (ball p (3 * R)), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (ball p (3 * R)), inner ℝ (G x) v * ψ x))
    (hgrada : ∀ (v : ℂ) (ψ : TestFunction (⟨ball p (3 * R), isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ x in (ball p (3 * R)), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (ball p (3 * R)), inner ℝ ((2*b x) • (Complex.I * G x)) v * ψ x))
    (hgradb : ∀ (v : ℂ) (ψ : TestFunction (⟨ball p (3 * R), isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ x in (ball p (3 * R)), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (ball p (3 * R)), inner ℝ (-(2*a x) • (Complex.I * G x)) v * ψ x))
    (hirregular : ¬ IsRegularProjectionCenter (ball p (3 * R)) w a b p)
    (hlocal : ∀ x ∈ ball p (3 * R), x ≠ p → ∃ U : TopologicalSpace.Opens ℂ,
      x ∈ U ∧ (U : Set ℂ) ⊆ ball p (3 * R) ∧ ∀ φ : TestFunction U ℝ ⊤,
      (∫ y in (U : Set ℂ), fderiv ℝ φ y (G y)) = 0)
    (hcont : ContinuousOn w (ball p R \ {p}))
    (σ : ℂ → ℝ) (hσ : ContDiffAt ℝ 2 σ p)
    (halign : ∀ᶠ z in 𝓝[≠] p,
      let v := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (w - σ) z)
      ((a z : ℂ) + (b z : ℂ) * I) * conj v = v)
    (hsystem : ∀ᶠ z in 𝓝[≠] p,
      let H := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ w z)
      HasFDerivAt a (InnerProductSpace.toDual ℝ ℂ ((2 * b z) • (I * H))) z ∧
      HasFDerivAt b (InnerProductSpace.toDual ℝ ℂ (-(2 * a z) • (I * H))) z) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ InnerProductSpace.HarmonicOnNhd ψ (ball p R) ∧
      EqOn w (fun z ↦ -Real.log ‖z - p‖ + ψ z) (ball p R \ {p}) := by
  let D : TopologicalSpace.Opens ℂ := ⟨ball p (3 * R), isOpen_ball⟩
  obtain ⟨c, hc⟩ := exists_point_mass_of_punctured_weak_divergence (Ω := D)
    (mem_ball_self (by positivity)) hG
    (integral_fderiv_eq_zero_off_point_of_locally_zero (Ω := D) hG hlocal)
  have hc0 : c ≠ 0 := by
    rintro rfl
    let B : TopologicalSpace.Opens ℂ := ⟨ball p R, isOpen_ball⟩
    have hBD : B ≤ D := ball_subset_ball (show R ≤ 3 * R by linarith)
    have hzero (φ : TestFunction B ℝ ⊤) :
        (∫ z in ball p R, fderiv ℝ φ z (G z)) = 0 := by
      let f : TestFunction D ℝ ⊤ := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hBD⟩
      have hsupport (s : Set ℂ) (hs : (B : Set ℂ) ⊆ s) :
          (∫ z in s, fderiv ℝ φ z (G z)) = ∫ z, fderiv ℝ φ z (G z) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        simp [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (hs (φ.tsupport_subset h)))]
      have hh := hc f
      change (∫ z in (D : Set ℂ), fderiv ℝ φ z (G z)) = 0 * f p at hh
      rw [hsupport _ hBD, zero_mul] at hh
      exact (hsupport _ Subset.rfl).trans hh
    obtain ⟨r, hr, hsub, W, A, B', hhar, hW, hA, hB, he, heA, heB, _⟩ :=
      smooth_projection_at_harmonic_center (Ω := D) hw hG ha hb hunit hgradw hgrada hgradb
        hR (closedBall_subset_ball (by linarith)) hzero
    exact hirregular ⟨r, hr, hsub, W, A, B', hhar, hW, hA, hB, he, heA, heB⟩
  obtain ⟨ψ, hψ, hhar, hweq⟩ := exists_log_expansion_of_point_mass hR hw
    (fun φ ↦ (integral_laplacian_eq_neg_gradient_test (Ω := D) hw hG hgradw φ).trans
      (congrArg Neg.neg (hc φ)))
  let α := -(c / (2 * Real.pi))
  have he : EqOn w (fun z ↦ α * Real.log ‖z - p‖ + ψ z) (ball p R \ {p}) := by
    exact log_expansion_eqOn_punctured_ball hψ.continuous.continuousOn hcont hweq
  have hnear : w =ᶠ[𝓝[≠] p] (fun z ↦ α * Real.log ‖z - p‖ + ψ z) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR), self_mem_nhdsWithin]
      with z hz hn using he ⟨hz, hn⟩
  have hα := logarithmic_residue_of_projection_system_at p α (neg_ne_zero.mpr (div_ne_zero hc0 (by positivity)))
    ψ σ a b (hψ.contDiffAt.of_le (by simp)) hσ w hnear halign hsystem
  refine ⟨ψ, hψ, hhar, ?_⟩
  simpa only [hα, neg_one_mul] using he

/-- The logarithmic-end formula in coordinates centered at the origin. -/
theorem exists_negative_log_expansion_at_irregular_center
    {R : ℝ} (hR : 0 < R)
    {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (ball (0 : ℂ) (3 * R)) volume)
    (hG : IntegrableOn G (ball (0 : ℂ) (3 * R)) volume)
    (ha : AEStronglyMeasurable a (volume.restrict (ball (0 : ℂ) (3 * R))))
    (hb : AEStronglyMeasurable b (volume.restrict (ball (0 : ℂ) (3 * R))))
    (hunit : ∀ᵐ x ∂volume.restrict (ball (0 : ℂ) (3 * R)), a x ^ 2 + b x ^ 2 = 1)
    (hgradw : ∀ (v : ℂ) (ψ : TestFunction (⟨ball (0 : ℂ) (3 * R), isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ x in (ball (0 : ℂ) (3 * R)), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (ball (0 : ℂ) (3 * R)), inner ℝ (G x) v * ψ x))
    (hgrada : ∀ (v : ℂ) (ψ : TestFunction (⟨ball (0 : ℂ) (3 * R), isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ x in (ball (0 : ℂ) (3 * R)), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (ball (0 : ℂ) (3 * R)), inner ℝ ((2*b x) • (Complex.I * G x)) v * ψ x))
    (hgradb : ∀ (v : ℂ) (ψ : TestFunction (⟨ball (0 : ℂ) (3 * R), isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ x in (ball (0 : ℂ) (3 * R)), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (ball (0 : ℂ) (3 * R)), inner ℝ (-(2*a x) • (Complex.I * G x)) v * ψ x))
    (hirregular : ¬ IsRegularProjectionCenter (ball 0 (3 * R)) w a b 0)
    (hlocal : ∀ x ∈ ball (0 : ℂ) (3 * R), x ≠ 0 → ∃ U : TopologicalSpace.Opens ℂ,
      x ∈ U ∧ (U : Set ℂ) ⊆ ball 0 (3 * R) ∧ ∀ φ : TestFunction U ℝ ⊤,
      (∫ y in (U : Set ℂ), fderiv ℝ φ y (G y)) = 0)
    (hcont : ContinuousOn w (ball 0 R \ {0}))
    (σ : ℂ → ℝ) (hσ : ContDiffAt ℝ 2 σ 0)
    (halign : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      let v := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (w - σ) z)
      ((a z : ℂ) + (b z : ℂ) * I) * conj v = v)
    (hsystem : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      let H := (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ w z)
      HasFDerivAt a (InnerProductSpace.toDual ℝ ℂ ((2 * b z) • (I * H))) z ∧
      HasFDerivAt b (InnerProductSpace.toDual ℝ ℂ (-(2 * a z) • (I * H))) z) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ InnerProductSpace.HarmonicOnNhd ψ (ball 0 R) ∧
      EqOn w (fun z ↦ -Real.log ‖z‖ + ψ z) (ball 0 R \ {0}) := by
  simpa only [sub_zero] using exists_negative_log_expansion_at_irregular_center_at 0 hR hw hG ha hb
    hunit hgradw hgrada hgradb hirregular hlocal hcont σ hσ halign hsystem

end CriticalPoint
