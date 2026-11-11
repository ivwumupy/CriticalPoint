module

public import CriticalPoint.Analysis.PlanarAuxiliaryErrors
public import CriticalPoint.Analysis.PlanarCutoffAuxiliary
public import CriticalPoint.Analysis.PlanarDilationDeterminant
import Mathlib.Tactic

/-! Compactly weighted tests for the gradient projections of planar dilations. -/

public noncomputable section
open MeasureTheory Laplacian Filter Set
open scoped Topology ContDiff
namespace CriticalPoint

/-- On each fixed disk the actual gradient projections satisfy the weighted
auxiliary divergence identity up to an error vanishing with the dilation scale. -/
theorem planarDilation_cutoff_tests
    (k : ℕ) (u : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hR : ∀ n, 0 < R n) (hTop : Tendsto R atTop atTop)
    (he : ∀ n z, -Δ (u n) z = (R n)^2 * u n z)
    (hreg : ∀ n, ∀ᵐ z ∂dilationDiskMeasure k, fderiv ℝ (u n) z ≠ 0)
    (hbudget : ∃ K : ℝ, ∀ n,
      let E := fun z ↦ (R n)^2 * u n z^2 + ‖fderiv ℝ (u n) z‖^2
      let V := fun z ↦ Real.log (E z)
      let H := fun z ↦ E z / ‖fderiv ℝ (u n) z‖^2 * ‖fderiv ℝ V z‖^2 / (1 + V z^2)
      Integrable H (dilationDiskMeasure k) ∧ (∫ z, H z ∂dilationDiskMeasure k) ≤ K)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (i : Fin 2) (ψ : TestFunction (dilationDiskOpen k) ℝ ⊤) :
    let V := fun n x ↦ Real.log ((R n)^2 * u n x^2 + ‖fderiv ℝ (u n) x‖^2)
    let Q := fun n j ↦ planarGradientProjectionEntry (u n) i j
    Tendsto (fun n ↦ (∫ x, ∑ j : Fin 2, f (V n x) * Q n j x *
      fderiv ℝ (ψ : ℂ → ℝ) x (planarCoordinateAxis j) ∂dilationDiskMeasure k) -
      (∫ x, ψ x * (f (V n x) - deriv f (V n x)) *
        ∑ j : Fin 2, Q n j x * fderiv ℝ (V n) x (planarCoordinateAxis j)
        ∂dilationDiskMeasure k)) atTop (𝓝 0) := by
  intro V Q
  let μ := dilationDiskMeasure k
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let e := planarCoordinateAxis
  let P := fun n j ↦ planarRegularizedAuxiliaryEntry (u n) (R n) 0 (e i) (e j)
  let d := fun j x ↦ fderiv ℝ (ψ : ℂ → ℝ) x (e j)
  let g := fun t ↦ f t - deriv f t
  let L (n : ℕ) (T : Fin 2 → ℂ → ℝ) (j : Fin 2) (x : ℂ) := f (V n x) * T j x * d j x
  let S (n : ℕ) (T : Fin 2 → ℂ → ℝ) (j : Fin 2) (x : ℂ) :=
    g (V n x) * T j x * fderiv ℝ (V n) x (e j) * ψ x
  let D (n : ℕ) (j : Fin 2) (x : ℂ) := P n j x - Q n j x
  have hg : Continuous g := hf.continuous.sub (hf.continuous_deriv (by simp))
  have hgc : HasCompactSupport g := hfc.sub hfc.deriv
  have hL (j : Fin 2) : (∀ n, Integrable (L n (D n) j) μ) ∧
      Tendsto (fun n ↦ ∫ x, L n (D n) j x ∂μ) atTop (𝓝 0) := by
    have hc : Continuous (d j) := (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcomp := ψ.hasCompactSupport.fderiv_apply ℝ (e j)
    obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuous hc
    exact (planarAuxiliary_pairing_errors μ u R hu hR hTop he hreg hbudget f hf.continuous hfc
      (d j) hc.measurable hB i j).1
  obtain ⟨B,hB⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hS (j : Fin 2) : (∀ n, Integrable (S n (D n) j) μ) ∧
      Tendsto (fun n ↦ ∫ x, S n (D n) j x ∂μ) atTop (𝓝 0) :=
    (planarAuxiliary_pairing_errors μ u R hu hR hTop he hreg hbudget g hg hgc
      ψ ψ.continuous.measurable hB i j).2
  have hP (n : ℕ) (j : Fin 2) : Integrable (L n (P n) j) μ ∧ Integrable (S n (P n) j) μ := by
    obtain ⟨h₁,h₂⟩ := integrable_planarCutoffAuxiliary (hu n) (R n) hf hfc ψ.contDiff
      ψ.hasCompactSupport i j
    exact ⟨h₁.restrict,h₂.restrict⟩
  have hsrc (n : ℕ) (T : Fin 2 → ℂ → ℝ) (x : ℂ) :
      ψ x * (f (V n x) - deriv f (V n x)) * (∑ j, T j x * fderiv ℝ (V n) x (e j)) =
        ∑ j, S n T j x := by
    simp only [Finset.mul_sum, S, g]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hfinite (n : ℕ) : (∫ x, ∑ j, L n (P n) j x ∂μ) =
      ∫ x, ∑ j, S n (P n) j x ∂μ := by
    have ht := planarCutoffAuxiliary_test (hu n) (he n) hf hfc ψ.contDiff ψ.hasCompactSupport i
    change (∫ x, ∑ j, L n (P n) j x) = ∫ x, ψ x * (f (V n x) - deriv f (V n x)) *
      ∑ j, P n j x * fderiv ℝ (V n) x (e j) at ht
    simp_rw [hsrc n (P n)] at ht
    apply Eq.trans _ (ht.trans ?_)
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hd : fderiv ℝ (ψ : ℂ → ℝ) x = 0 :=
        fderiv_of_notMem_tsupport ℝ fun h ↦ hx (ψ.tsupport_subset h)
      simp [L,d,hd]
    · symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [S,ψ.zero_on_compl hx]
  have hleft (n : ℕ) : (∫ x, ∑ j, L n (Q n) j x ∂μ) = (∫ x, ∑ j, L n (P n) j x ∂μ) -
      ∑ j, ∫ x, L n (D n) j x ∂μ := by
    rw [← integral_finsetSum _ (fun j _ ↦ (hL j).1 n), ← integral_sub
      (integrable_finsetSum _ (fun j _ ↦ (hP n j).1))
      (integrable_finsetSum _ (fun j _ ↦ (hL j).1 n))]
    apply integral_congr_ae
    filter_upwards with x
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [L,D]
    ring
  have hright (n : ℕ) : (∫ x, ∑ j, S n (Q n) j x ∂μ) = (∫ x, ∑ j, S n (P n) j x ∂μ) -
      ∑ j, ∫ x, S n (D n) j x ∂μ := by
    rw [← integral_finsetSum _ (fun j _ ↦ (hS j).1 n), ← integral_sub
      (integrable_finsetSum _ (fun j _ ↦ (hP n j).2))
      (integrable_finsetSum _ (fun j _ ↦ (hS j).1 n))]
    apply integral_congr_ae
    filter_upwards with x
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [S,D]
    ring
  change Tendsto (fun n ↦ (∫ x, ∑ j, L n (Q n) j x ∂μ) -
    (∫ x, ψ x * (f (V n x) - deriv f (V n x)) * ∑ j, Q n j x * fderiv ℝ (V n) x (e j) ∂μ)) _ _
  have hlim := (tendsto_finsetSum Finset.univ (fun j _ ↦ (hS j).2)).sub
    (tendsto_finsetSum Finset.univ (fun j _ ↦ (hL j).2))
  simp only [Finset.sum_const_zero, sub_zero] at hlim
  apply hlim.congr
  intro n
  simp only [hsrc n (Q n), hleft, hright, hfinite]
  ring

end CriticalPoint
