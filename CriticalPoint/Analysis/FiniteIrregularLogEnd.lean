module

public import CriticalPoint.Analysis.WeakLogEndSystem
public import CriticalPoint.Analysis.IrregularLogarithmicEnd
public import CriticalPoint.Analysis.PuncturedProjectionRepresentatives
import CriticalPoint.Analysis.IsolatedProjectionCenter
import CriticalPoint.Analysis.SmoothEndProjectionSystem

/-! The logarithmic expansion at an isolated irregular point of the planar weak system. -/

public section
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff
namespace CriticalPoint

private theorem HasLogEndWeakGradient.congr_ae {D : TopologicalSpace.Opens ℂ}
    {w W : ℂ → ℝ} {G H : ℂ → ℂ} (h : HasLogEndWeakGradient D w G)
    (hw : W =ᵐ[volume.restrict (D : Set ℂ)] w) (hG : H =ᵐ[volume.restrict (D : Set ℂ)] G) :
    HasLogEndWeakGradient D W H := by
  intro v φ
  exact (integral_congr_ae (hw.mono fun x hx ↦ congrArg (· * fderiv ℝ (φ : ℂ → ℝ) x v) hx)).trans
    ((h v φ).trans (congrArg Neg.neg (integral_congr_ae (hG.symm.mono fun x hx ↦
      congrArg (fun z : ℂ ↦ inner ℝ z v * φ x) hx))))

theorem WeakLogEndSystem.congr_ae {D : TopologicalSpace.Opens ℂ}
    {w a b W A B σ : ℂ → ℝ} {G : ℂ → ℂ} (h : WeakLogEndSystem D w a b G σ)
    (hw : W =ᵐ[volume.restrict (D : Set ℂ)] w)
    (ha : A =ᵐ[volume.restrict (D : Set ℂ)] a)
    (hb : B =ᵐ[volume.restrict (D : Set ℂ)] b) : WeakLogEndSystem D W A B G σ := by
  exact ⟨h.hw.congr hw.symm, h.hG, h.ha.congr ha.symm, h.hb.congr hb.symm,
    by filter_upwards [ha, hb, h.hunit] with x hA hB hx; rwa [hA, hB],
    h.hgradw.congr_ae hw .rfl,
    h.hgrada.congr_ae ha (hb.mono fun x hx ↦ by simp only [hx]),
    h.hgradb.congr_ae hb (ha.mono fun x hx ↦ by simp only [hx]),
    by filter_upwards [ha, hb, h.halign] with x hA hB hx; simpa only [hA, hB] using hx⟩

/-- At an irregular center of a weak projection system with finitely many
irregular centers, the shifted logarithm has residue `-1`. -/
theorem exists_negative_log_expansion_of_finite_irregular_centers_at (p : ℂ)
    {D : TopologicalSpace.Opens ℂ} {w a b σ : ℂ → ℝ} {G : ℂ → ℂ}
    (h : WeakLogEndSystem D w a b G σ) (hσ : ContDiffOn ℝ ∞ σ (D : Set ℂ))
    (h₀ : p ∈ D)
    (hfin : {z ∈ (D : Set ℂ) | ¬ IsRegularProjectionCenter D w a b z}.Finite)
    (hirr : ¬ IsRegularProjectionCenter D w a b p) :
    ∃ R : ℝ, 0 < R ∧ closedBall p (3 * R) ⊆ (D : Set ℂ) ∧
      ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ InnerProductSpace.HarmonicOnNhd ψ (ball p R) ∧
        w =ᵐ[volume.restrict (ball p R)] (fun z ↦ -Real.log ‖z - p‖ + ψ z) := by
  obtain ⟨R, hR, hsub, hreg⟩ := exists_isolated_projection_disk h₀ hfin
  let U : TopologicalSpace.Opens ℂ := ⟨ball p (3 * R), isOpen_ball⟩
  let P : TopologicalSpace.Opens ℂ := ⟨(U : Set ℂ) \ {p}, U.isOpen.sdiff isClosed_singleton⟩
  have hUD : U ≤ D := ball_subset_closedBall.trans hsub
  have hPU : P ≤ U := sdiff_subset
  obtain ⟨W, A, B, _, hW, hA, hB, hw, ha, hb⟩ :=
    exists_punctured_projection_representatives (fun z hz ↦ hreg z hz.1 hz.2)
  have hrep := (h.mono hUD).congr_ae hw ha hb
  have hclass := (hrep.classical_on hPU hW hA.continuousOn hB.continuousOn
    (hσ.mono (hPU.trans hUD)) .rfl .rfl .rfl).2
  have hnear : ∀ᶠ z in 𝓝[≠] p, z ∈ P := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (U.isOpen.mem_nhds (show p ∈ U from mem_ball_self (by positivity))),
      self_mem_nhdsWithin] with z hz hn using ⟨hz, hn⟩
  have hi : ¬ IsRegularProjectionCenter U W A B p := by
    intro hreg₀
    exact hirr ((isRegularProjectionCenter_iff_of_subset hUD (ball_mem_nhds _ (by positivity))).mp
      (hreg₀.congr_ae hw ha hb))
  have hsmall : ball p R ⊆ (U : Set ℂ) := ball_subset_ball (by linarith)
  obtain ⟨ψ, hψ, hharm, hEq⟩ := exists_negative_log_expansion_at_irregular_center_at p hR
    hrep.hw hrep.hG hrep.ha hrep.hb hrep.hunit hrep.hgradw hrep.hgrada hrep.hgradb hi
    (fun z hz hn ↦ (hreg z hz hn).exists_divergence_test_neighborhood h.hw h.hG h.hgradw
      (U.isOpen.mem_nhds hz))
    (hW.continuousOn.mono (sdiff_subset_sdiff_left hsmall)) σ
    ((hσ.contDiffAt (D.isOpen.mem_nhds h₀)).of_le (by simp))
    (hnear.mono fun z hz ↦ (hclass z hz).1) (hnear.mono fun z hz ↦ (hclass z hz).2)
  refine ⟨R, hR, hsub, ψ, hψ, hharm, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae_restrict_of_subset hsmall hw,
    ae_restrict_of_ae ((Set.countable_singleton p).ae_notMem (volume : Measure ℂ))]
    with z hz hwz hn using hwz.symm.trans (hEq ⟨hz, hn⟩)

/-- At an irregular center of a weak projection system with finitely many
irregular centers, the shifted logarithm has residue `-1`. -/
theorem exists_negative_log_expansion_of_finite_irregular_centers
    {D : TopologicalSpace.Opens ℂ} {w a b σ : ℂ → ℝ} {G : ℂ → ℂ}
    (h : WeakLogEndSystem D w a b G σ) (hσ : ContDiffOn ℝ ∞ σ (D : Set ℂ))
    (h₀ : (0 : ℂ) ∈ D)
    (hfin : {z ∈ (D : Set ℂ) | ¬ IsRegularProjectionCenter D w a b z}.Finite)
    (hirr : ¬ IsRegularProjectionCenter D w a b 0) :
    ∃ R : ℝ, 0 < R ∧ closedBall (0 : ℂ) (3 * R) ⊆ (D : Set ℂ) ∧
      ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ InnerProductSpace.HarmonicOnNhd ψ (ball 0 R) ∧
        w =ᵐ[volume.restrict (ball 0 R)] (fun z ↦ -Real.log ‖z‖ + ψ z) := by
  simpa only [sub_zero] using exists_negative_log_expansion_of_finite_irregular_centers_at
    0 h hσ h₀ hfin hirr

end CriticalPoint
