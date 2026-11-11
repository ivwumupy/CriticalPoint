module

public import CriticalPoint.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-! Fatou passage for the weighted Dirichlet energies in (6.4). -/

public section
open Filter Set MeasureTheory Metric
open scoped ENNReal Topology

namespace CriticalPoint

/-- A common integral bound on every fixed disk passes to a global lower limit.
Pointwise convergence is needed only where the limiting density is positive. -/
theorem integral_le_of_lorentzian_disk_limits
    (F : ℕ → Plane → ℝ) (f : Plane → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : AEStronglyMeasurable f volume) (hpos : ∀ x, 0 ≤ f x)
    (hFpos : ∀ᶠ j in atTop, ∀ x, 0 ≤ F j x)
    (hbound : ∀ R : ℝ, ∀ᶠ j in atTop, IntegrableOn (F j) (ball 0 R) ∧
      (∫ x in ball 0 R, F j x) ≤ C)
    (hlim : ∀ x, 0 < f x → Tendsto (fun j ↦ F j x) atTop (𝓝 (f x))) :
    Integrable f volume ∧ (∫ x, f x) ≤ C := by
  have hlocal (R : ℝ) :
      (∫⁻ x in ball 0 R, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal C := by
    let μ := volume.restrict (ball (0 : Plane) R)
    obtain ⟨n, hn⟩ := eventually_atTop.1 ((hbound R).and hFpos)
    let a (j : ℕ) (x : Plane) := ENNReal.ofReal (F (n+j) x)
    have hgood (j : ℕ) := hn (n+j) (Nat.le_add_right ..)
    have htime : Tendsto (fun j : ℕ ↦ n+j) atTop atTop :=
      tendsto_atTop_mono (fun j ↦ Nat.le_add_left j n) tendsto_id
    have hpt (x : Plane) : ENNReal.ofReal (f x) ≤ liminf (fun j ↦ a j x) atTop := by
      rcases (hpos x).eq_or_lt with hx | hx
      · simp [← hx]
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hlim x hx).comp htime)).liminf_eq.ge
    calc
      _ ≤ ∫⁻ x, liminf (fun j ↦ a j x) atTop ∂μ := lintegral_mono hpt
      _ ≤ liminf (fun j ↦ ∫⁻ x, a j x ∂μ) atTop :=
        lintegral_liminf_le' (fun j ↦ (hgood j).1.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      _ ≤ _ := liminf_le_of_frequently_le ((Eventually.of_forall (fun j ↦ by
        change (∫⁻ x, ENNReal.ofReal (F (n+j) x) ∂μ) ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal (hgood j).1.1
          (Eventually.of_forall (hgood j).2)]
        exact ENNReal.ofReal_le_ofReal (hgood j).1.2)).frequently)
  have hcover : (⋃ n : ℕ, ball (0 : Plane) n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : Plane))
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hb : (∫⁻ x, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal C := by
    let b (n : ℕ) := ball (0 : Plane) (n : ℝ)
    have hmono : Monotone b := fun i j hij ↦ ball_subset_ball (by exact_mod_cast hij)
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hcover,
      hmono.measure_iUnion]
    apply iSup_le
    intro n
    rw [withDensity_apply _ (show MeasurableSet (b n) from measurableSet_ball)]
    exact hlocal n
  have hi : Integrable f volume := by
    refine ⟨hf, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simpa only [Real.enorm_eq_ofReal (hpos _)] using hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff hC).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hpos)]

end CriticalPoint
