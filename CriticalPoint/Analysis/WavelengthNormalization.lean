module

public import CriticalPoint.Analysis.RescaledOscillation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! Normalization of the rescaled energy on the unit disk in (6.1). -/

public section
open MeasureTheory Set Metric Filter
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

/-- A finite critical set makes the energy integral strictly positive on a
wavelength disk. Scaling by its inverse square root gives (6.1). -/
theorem exists_wavelength_energy_normalization (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hfinite : (criticalSet u).Finite)
    (Φ : PartialDiffeomorph model model Plane M ∞) (hdom : closedBall 0 1 ⊆ Φ.source)
    (ρ : Plane → ℝ) (hρ : ContinuousOn ρ Φ.source) (hpos : ∀ x ∈ Φ.source, 0 < ρ x) :
    ∃ c : ℝ, 0 < c ∧
      ∫ x in ball (0 : Plane) 1, ρ x * (c * u (Φ x)) ^ 2 +
        ‖fderiv ℝ (fun y ↦ c * u (Φ y)) x‖ ^ 2 = 1 := by
  let U := u ∘ Φ
  let E (x : Plane) := ρ x * U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
  have hs : ContDiffOn ℝ ∞ U Φ.source :=
    contMDiffOn_iff_contDiffOn.mp (hu.comp_contMDiffOn Φ.contMDiffOn)
  have hd {x : Plane} (hx : x ∈ Φ.source) := (hs x hx).contDiffAt (Φ.open_source.mem_nhds hx)
  have hE : ContinuousOn E Φ.source := by
    intro x hx
    exact ((hρ x hx).mul ((hd hx).continuousAt.continuousWithinAt.pow 2)).add
      (((hd hx).continuousAt_fderiv (by simp)).norm.continuousWithinAt.pow 2)
  have hb : ball (0 : Plane) 1 ⊆ Φ.source := ball_subset_closedBall.trans hdom
  have hInt : IntegrableOn E (ball 0 1) volume :=
    (((hE.mono hdom).integrableOn_compact (isCompact_closedBall _ _))).mono_set ball_subset_closedBall
  have hnonneg (x : Plane) (hx : x ∈ ball 0 1) : 0 ≤ E x :=
    add_nonneg (mul_nonneg (hpos x (hb hx)).le (sq_nonneg _)) (sq_nonneg _)
  have hm : 0 < ∫ x in ball (0 : Plane) 1, E x := by
    have hae := (ae_restrict_mem (μ := (volume : Measure Plane)) measurableSet_ball).mono hnonneg
    refine lt_of_le_of_ne (integral_nonneg_of_ae hae) ?_
    intro h
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hae hInt).mp h.symm
    have heq := volume.eqOn_open_of_ae_eq hzero isOpen_ball (hE.mono hb) continuousOn_const
    have hi : (ball (0 : Plane) 1).Infinite := infinite_of_mem_nhds _ (ball_mem_nhds _ zero_lt_one)
    apply hi.image (Φ.toPartialEquiv.injOn.mono hb)
    apply hfinite.subset
    rintro _ ⟨x, hx, rfl⟩
    have hnorm : ‖fderiv ℝ U x‖ = 0 := by
      have he : ρ x * U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2 = 0 := heq hx
      nlinarith [mul_nonneg (hpos x (hb hx)).le (sq_nonneg (U x))]
    have hc := mfderiv_comp x ((hu _).mdifferentiableAt (by simp))
      (Φ.mdifferentiableAt (by simp) (hb hx))
    rw [mfderiv_eq_fderiv, show fderiv ℝ (u ∘ Φ) x = 0 from norm_eq_zero.mp hnorm] at hc
    have hl := Φ.isLocalDiffeomorphAt model model ∞ (hb hx)
    ext v
    obtain ⟨w, rfl⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective v
    exact (DFunLike.congr_fun hc w).symm
  let c := (Real.sqrt (∫ x in ball (0 : Plane) 1, E x))⁻¹
  refine ⟨c, inv_pos.mpr (Real.sqrt_pos.mpr hm), ?_⟩
  calc
    _ = ∫ x in ball (0 : Plane) 1, c ^ 2 * E x := by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      have hder := ((hd (hb hx)).differentiableAt (by simp)).hasFDerivAt.const_mul c
      change ρ x * (c * U x) ^ 2 + ‖fderiv ℝ (fun y ↦ c * U y) x‖ ^ 2 = _
      rw [hder.fderiv, norm_smul, Real.norm_eq_abs, mul_pow |c|, sq_abs]
      dsimp [E]
      ring
    _ = 1 := by
      rw [integral_const_mul, show c ^ 2 = (∫ x in ball (0 : Plane) 1, E x)⁻¹ by
        rw [show c = _ from rfl, inv_pow, Real.sq_sqrt hm.le]]
      exact inv_mul_cancel₀ hm.ne'

end CriticalPoint
