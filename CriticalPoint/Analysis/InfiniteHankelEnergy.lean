module

public import CriticalPoint.Analysis.FiniteHankelEnergy
import Mathlib.Tactic

/-! Passage from finite Fourier–Bessel expansions to the radial integral in (7.5). -/

public noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace CriticalPoint

@[expose] def radialRecoveryIntegrand (E : ℝ → ℂ) (m j : ℤ) (r : ℝ) : ℂ :=
  (deriv E r - ((m+j-4 : ℤ) : ℂ)/r * E r) * angularRecoveryKernel m j r

theorem integrable_finite_radialRecoveryIntegrand (S : Finset ℤ) (c : ℤ → ℂ) (m j : ℤ) :
    Integrable (radialRecoveryIntegrand (finitePolarEnergyCoeff S c (m+j-4)) m j)
      hankelMeasure := by
  let k := m+j-4
  let T := S.filter (fun p ↦ k-p ∈ S)
  let a (p : ℤ) := -(2/(Real.pi : ℂ)) * c p * c (k-p)
  let w (p : ℤ) := hankelTransform (k+1) ((Ioc (0:ℝ) 2).indicator (angularWaveProfile (2*p-k)))
  have hw (p : ℤ) : MemLp (w p) 2 hankelMeasure :=
    memLp_transformed_profile _ _ (by unfold angularWaveProfile; fun_prop)
  have h := integrable_finsetSum T (fun p _ ↦ ((hw p).integrable_mul
    (memLp_angularRecoveryKernel m j)).const_mul (a p))
  apply h.congr
  have hr : ∀ᵐ r ∂hankelMeasure, r ≠ 0 := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ne_of_gt hr
  filter_upwards [hr] with r hr
  change (∑ p ∈ T, a p * (w p r * angularRecoveryKernel m j r)) =
    (deriv (finitePolarEnergyCoeff S c k) r - (k:ℂ)/r * finitePolarEnergyCoeff S c k r) *
      angularRecoveryKernel m j r
  rw [raised_finitePolarEnergyCoeff S c k hr, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ ↦ (mul_assoc ..).symm)

/-- Every sufficiently large finite truncation recovers a given column entry exactly. -/
theorem eventually_finite_radialRecoveryIntegral (c : ℤ → ℂ) (m j : ℤ) :
    ∀ᶠ S : Finset ℤ in atTop,
      2 * (∫ r, radialRecoveryIntegrand (finitePolarEnergyCoeff S c (m+j-4)) m j r
        ∂hankelMeasure) = angularProductColumn c j m := by
  filter_upwards [eventually_ge_atTop ({m-4,j,m-2,j-2,m,j-4} : Finset ℤ)] with S hS
  rw [show (2 * ∫ r, radialRecoveryIntegrand (finitePolarEnergyCoeff S c (m+j-4)) m j r
    ∂hankelMeasure) = _ from finitePolarEnergyCoeff_pairing S c m j]
  unfold angularProductColumn
  have h₁ : m-4 ∈ S := hS (by simp)
  have h₂ : j ∈ S := hS (by simp)
  have h₃ : m-2 ∈ S := hS (by simp)
  have h₄ : j-2 ∈ S := hS (by simp)
  have h₅ : m ∈ S := hS (by simp)
  have h₆ : j-4 ∈ S := hS (by simp)
  simp [h₁, h₂, h₃, h₄, h₅, h₆]

/-- The two limits in (7.6). A bound on the complex exterior integrals suffices
for the finite truncations, allowing the radial Green identity to supply cancellation. -/
theorem angularProductColumn_eq_radialRecoveryIntegral_of_tail
    {ι : Type*} {l : Filter ι} [NeBot l] (S : ι → Finset ℤ) (hS : Tendsto S l atTop)
    (c : ℤ → ℂ) (m j : ℤ) (E : ℝ → ℂ)
    (hi : Integrable (radialRecoveryIntegrand E m j) hankelMeasure)
    (hlocal : ∀ R : ℝ, 1 ≤ R → Tendsto (fun i ↦ ∫ r in Iic R,
      radialRecoveryIntegrand (finitePolarEnergyCoeff (S i) c (m+j-4)) m j r ∂hankelMeasure)
      l (𝓝 (∫ r in Iic R, radialRecoveryIntegrand E m j r ∂hankelMeasure)))
    {b : ℝ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (htail : ∀ R : ℝ, 1 ≤ R → ∀ᶠ i in l, ‖∫ r in Ioi R,
      radialRecoveryIntegrand (finitePolarEnergyCoeff (S i) c (m+j-4)) m j r
        ∂hankelMeasure‖ ≤ b R) :
    angularProductColumn c j m = 2 * ∫ r, radialRecoveryIntegrand E m j r ∂hankelMeasure := by
  let F (i : ι) := radialRecoveryIntegrand (finitePolarEnergyCoeff (S i) c (m+j-4)) m j
  let G := radialRecoveryIntegrand E m j
  let H := angularProductColumn c j m
  have hfinite := hS.eventually (eventually_finite_radialRecoveryIntegral c m j)
  have hbound (R : ℝ) (hR : 1 ≤ R) :
      ‖H/2 - ∫ r in Iic R, G r ∂hankelMeasure‖ ≤ b R := by
    apply le_of_tendsto ((tendsto_const_nhds.sub (hlocal R hR)).norm)
    filter_upwards [hfinite, htail R hR] with i he ht
    have hFi := integrable_finite_radialRecoveryIntegrand (S i) c m j
    have he' : H/2 = ∫ r, F i r ∂hankelMeasure := by
      dsimp only [H, F]
      rw [← he]
      ring
    have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := R) hFi.integrableOn hFi.integrableOn
    change ‖H/2 - ∫ r in Iic R, F i r ∂hankelMeasure‖ ≤ b R
    rw [he', ← hsplit, add_sub_cancel_left]
    exact ht
  have hG : Tendsto (fun R : ℝ ↦ ∫ r in Iic R, G r ∂hankelMeasure) atTop
      (𝓝 (∫ r, G r ∂hankelMeasure)) := by
    simpa [iUnion_Iic] using tendsto_setIntegral_of_monotone (μ := hankelMeasure) (f := G)
      (fun R : ℝ ↦ measurableSet_Iic (a := R)) (fun _ _ h ↦ Iic_subset_Iic.mpr h) hi.integrableOn
  have hzero := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hG).norm) hb
    ((eventually_ge_atTop (1 : ℝ)).mono hbound)
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
  change H = 2 * ∫ r, G r ∂hankelMeasure
  linear_combination 2 * heq

end CriticalPoint
