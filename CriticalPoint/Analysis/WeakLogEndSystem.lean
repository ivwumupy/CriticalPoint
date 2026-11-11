module

public import CriticalPoint.Analysis.SmoothProjectionDisk

/-! The planar weak projection equations and the gradient alignment used at a logarithmic end. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace CriticalPoint

def HasLogEndWeakGradient (D : TopologicalSpace.Opens ℂ) (w : ℂ → ℝ) (G : ℂ → ℂ) : Prop :=
  ∀ (v : ℂ) (φ : TestFunction D ℝ ⊤),
    (∫ x in (D : Set ℂ), w x * fderiv ℝ (φ : ℂ → ℝ) x v) =
      -(∫ x in (D : Set ℂ), inner ℝ (G x) v * φ x)

structure WeakLogEndSystem (D : TopologicalSpace.Opens ℂ) (w a b : ℂ → ℝ)
    (G : ℂ → ℂ) (σ : ℂ → ℝ) : Prop where
  hw : IntegrableOn w (D : Set ℂ) volume
  hG : IntegrableOn G (D : Set ℂ) volume
  ha : AEStronglyMeasurable a (volume.restrict (D : Set ℂ))
  hb : AEStronglyMeasurable b (volume.restrict (D : Set ℂ))
  hunit : ∀ᵐ z ∂volume.restrict (D : Set ℂ), a z ^ 2 + b z ^ 2 = 1
  hgradw : HasLogEndWeakGradient D w G
  hgrada : HasLogEndWeakGradient D a (fun z ↦ (2 * b z) • (Complex.I * G z))
  hgradb : HasLogEndWeakGradient D b (fun z ↦ -(2 * a z) • (Complex.I * G z))
  halign : ∀ᵐ z ∂volume.restrict (D : Set ℂ),
    let v := G z - (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ z)
    ((a z : ℂ) + (b z : ℂ) * Complex.I) * (starRingEnd ℂ) v = v

theorem HasLogEndWeakGradient.mono {D U : TopologicalSpace.Opens ℂ} {w : ℂ → ℝ}
    {G : ℂ → ℂ} (h : HasLogEndWeakGradient D w G) (hU : U ≤ D) :
    HasLogEndWeakGradient U w G := by
  intro v φ
  let ψ : TestFunction D ℝ ⊤ := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩
  have hl (s : Set ℂ) (hs : (U : Set ℂ) ⊆ s) :
      (∫ x in s, w x * fderiv ℝ φ x v) = ∫ x, w x * fderiv ℝ φ x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [fderiv_of_notMem_tsupport ℝ (fun hp ↦ hx (hs (φ.tsupport_subset hp)))]
  have hr (s : Set ℂ) (hs : (U : Set ℂ) ⊆ s) :
      (∫ x in s, inner ℝ (G x) v * φ x) = ∫ x, inner ℝ (G x) v * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [φ.zero_on_compl (fun h ↦ hx (hs h))]
  have H := h v ψ
  change (∫ x in (D : Set ℂ), w x * fderiv ℝ φ x v) = -(∫ x in (D : Set ℂ), inner ℝ (G x) v * φ x) at H
  rwa [hl _ hU, hr _ hU, ← hl _ Subset.rfl, ← hr _ Subset.rfl] at H

theorem WeakLogEndSystem.mono {D U : TopologicalSpace.Opens ℂ} {w a b : ℂ → ℝ}
    {G : ℂ → ℂ} {σ : ℂ → ℝ} (h : WeakLogEndSystem D w a b G σ) (hU : U ≤ D) :
    WeakLogEndSystem U w a b G σ :=
  ⟨h.hw.mono_set hU, h.hG.mono_set hU, h.ha.mono_measure (Measure.restrict_mono hU le_rfl),
    h.hb.mono_measure (Measure.restrict_mono hU le_rfl),
    ae_restrict_of_ae_restrict_of_subset hU h.hunit, h.hgradw.mono hU, h.hgrada.mono hU,
    h.hgradb.mono hU, ae_restrict_of_ae_restrict_of_subset hU h.halign⟩

end CriticalPoint
