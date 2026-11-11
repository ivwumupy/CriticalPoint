module

public import CriticalPoint.Analysis.PlanarLogarithmicKernel
public import CriticalPoint.Analysis.LocalDivergenceTests
public import CriticalPoint.Analysis.WeakHarmonic
public import CriticalPoint.Analysis.PuncturedWeakDivergence
public import CriticalPoint.Analysis.Weyl
import Mathlib.Tactic

/-! Local logarithmic expansion at an isolated singularity in Proposition 5.5. -/

public section
open MeasureTheory Set Metric Filter Laplacian
open scoped Topology ContDiff
namespace CriticalPoint

/-- Subtraction of the planar fundamental solution leaves a harmonic
representative. The sign of the residue uses the pairing with minus Δ. -/
theorem exists_log_expansion_of_point_mass {p : ℂ} {R c : ℝ} (hR : 0 < R) {w : ℂ → ℝ}
    (hw : IntegrableOn w (ball p (3 * R)))
    (hsource : ∀ φ : TestFunction (⟨ball p (3 * R), isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤,
      (∫ x in ball p (3 * R), w x * Δ (φ : ℂ → ℝ) x) = -(c * φ p)) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ InnerProductSpace.HarmonicOnNhd ψ (ball p R) ∧
      w =ᵐ[volume.restrict (ball p R)] (fun x ↦ -(c / (2 * Real.pi)) * Real.log ‖x - p‖ + ψ x) := by
  let D : TopologicalSpace.Opens ℂ := ⟨ball p (3 * R), isOpen_ball⟩
  let K := planarLogarithmicKernel p
  let : IsFiniteMeasure (volume.restrict (D : Set ℂ)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hK : IntegrableOn K (D : Set ℂ) :=
    (((planar_logarithmicKernel_testIdentities p).1 (3 * R)).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)).integrable (by norm_num)
  let u (x : ℂ) := w x - c * K x
  have hu : IntegrableOn u (D : Set ℂ) := hw.sub (hK.const_mul c)
  have hweak (φ : TestFunction D ℝ ⊤) :
      (∫ x in (D : Set ℂ), u x * Δ (φ : ℂ → ℝ) x) = 0 := by
    have hker := ((planar_logarithmicKernel_testIdentities p).2 φ φ.contDiff φ.hasCompactSupport).2.1
    have heq : (∫ x in (D : Set ℂ), K x * Δ (φ : ℂ → ℝ) x) =
        ∫ x, K x * Δ (φ : ℂ → ℝ) x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [laplacianTest_zero_outside φ hx, mul_zero]
    have hkernel : (∫ x in (D : Set ℂ), K x * Δ (φ : ℂ → ℝ) x) = -φ p := by
      simpa only [heq, Pi.neg_apply, mul_neg, integral_neg, neg_eq_iff_eq_neg] using hker
    have hsub (x : ℂ) : u x * Δ (φ : ℂ → ℝ) x =
        w x * Δ (φ : ℂ → ℝ) x - c * (K x * Δ (φ : ℂ → ℝ) x) := by dsimp [u]; ring
    simp_rw [hsub]
    rw [integral_sub (integrableOn_mul_laplacianTest hw φ)
      ((integrableOn_mul_laplacianTest hK φ).const_mul c), integral_const_mul, hkernel]
    change (∫ x in ball p (3 * R), w x * Δ (φ : ℂ → ℝ) x) - c * -φ p = 0
    rw [hsource φ]
    ring
  obtain ⟨ψ, hψ, hhar, hrep⟩ := exists_smooth_harmonicOn_ball_ae_eq_of_weak_laplacian
    hu hweak hR (closedBall_subset_ball (by linarith))
  refine ⟨ψ, hψ, hhar, ?_⟩
  filter_upwards [hrep] with x hx
  simp only [u, K, planarLogarithmicKernel] at hx
  rw [hx]
  ring

/-- A weakly harmonic function on the punctured disk, with integrable weak
gradient on the whole disk, has only a logarithmic singular term. -/
theorem exists_log_expansion_of_punctured_weak_gradient
    {p : ℂ} {R : ℝ} (hR : 0 < R) {w : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (ball p (3 * R))) (hG : IntegrableOn G (ball p (3 * R)))
    (hgrad : ∀ (v : ℂ) (φ : TestFunction
      (⟨ball p (3 * R), isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ x in ball p (3 * R), w x * fderiv ℝ φ x v) =
        -(∫ x in ball p (3 * R), inner ℝ (G x) v * φ x))
    (hoff : ∀ φ : TestFunction
      (⟨ball p (3 * R), isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤,
      p ∉ tsupport (φ : ℂ → ℝ) → (∫ x in ball p (3 * R), fderiv ℝ φ x (G x)) = 0) :
    ∃ (α : ℝ) (ψ : ℂ → ℝ), ContDiff ℝ ∞ ψ ∧ InnerProductSpace.HarmonicOnNhd ψ (ball p R) ∧
      w =ᵐ[volume.restrict (ball p R)] (fun x ↦ α * Real.log ‖x - p‖ + ψ x) := by
  let D : TopologicalSpace.Opens ℂ := ⟨ball p (3 * R), isOpen_ball⟩
  obtain ⟨c, hc⟩ := exists_point_mass_of_punctured_weak_divergence (Ω := D)
    (mem_ball_self (by positivity)) hG hoff
  refine ⟨-(c / (2 * Real.pi)), exists_log_expansion_of_point_mass hR hw ?_⟩
  intro φ
  exact (integral_laplacian_eq_neg_gradient_test (Ω := D) hw hG hgrad φ).trans (congrArg Neg.neg (hc φ))

/-- On the punctured disk a continuous representative has the expansion
pointwise. It can therefore be differentiated and restricted to individual curves. -/
theorem log_expansion_eqOn_punctured_ball {p : ℂ} {R α : ℝ} {ψ w : ℂ → ℝ}
    (hψ : ContinuousOn ψ (ball p R)) (hw : ContinuousOn w (ball p R \ {p}))
    (heq : w =ᵐ[volume.restrict (ball p R)] (fun x ↦ α * Real.log ‖x - p‖ + ψ x)) :
    EqOn w (fun x ↦ α * Real.log ‖x - p‖ + ψ x) (ball p R \ {p}) := by
  apply Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset sdiff_subset heq)
    (isOpen_ball.sdiff isClosed_singleton) hw
  refine (continuousOn_const.mul (ContinuousOn.log ?_ ?_)).add (hψ.mono sdiff_subset)
  · exact (continuous_id.sub continuous_const).norm.continuousOn
  · intro z hz
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.2)

/-- Regularity on neighborhoods of the punctured disk suffices for the
expansion. The final identity is pointwise for its continuous representative. -/
theorem exists_log_expansion_of_locally_harmonic_gradient
    {p : ℂ} {R : ℝ} (hR : 0 < R) {w : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (ball p (3 * R))) (hG : IntegrableOn G (ball p (3 * R)))
    (hgrad : ∀ (v : ℂ) (φ : TestFunction
      (⟨ball p (3 * R), isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ x in ball p (3 * R), w x * fderiv ℝ φ x v) =
        -(∫ x in ball p (3 * R), inner ℝ (G x) v * φ x))
    (hlocal : ∀ x ∈ ball p (3 * R), x ≠ p → ∃ U : TopologicalSpace.Opens ℂ,
      x ∈ U ∧ (U : Set ℂ) ⊆ ball p (3 * R) ∧ ∀ φ : TestFunction U ℝ ⊤,
      (∫ y in (U : Set ℂ), fderiv ℝ φ y (G y)) = 0)
    (hcont : ContinuousOn w (ball p R \ {p})) :
    ∃ (α : ℝ) (ψ : ℂ → ℝ), ContDiff ℝ ∞ ψ ∧ InnerProductSpace.HarmonicOnNhd ψ (ball p R) ∧
      EqOn w (fun x ↦ α * Real.log ‖x - p‖ + ψ x) (ball p R \ {p}) := by
  let D : TopologicalSpace.Opens ℂ := ⟨ball p (3 * R), isOpen_ball⟩
  obtain ⟨α, ψ, hψ, hhar, he⟩ := exists_log_expansion_of_punctured_weak_gradient
    hR hw hG hgrad (integral_fderiv_eq_zero_off_point_of_locally_zero (Ω := D) hG hlocal)
  exact ⟨α, ψ, hψ, hhar, log_expansion_eqOn_punctured_ball hψ.continuous.continuousOn hcont he⟩

end CriticalPoint
