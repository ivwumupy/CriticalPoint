module

public import CriticalPoint.Analysis.AngularKernelInnerBound
public import CriticalPoint.Analysis.HankelPlancherel
import CriticalPoint.Analysis.BesselAngularIntegral
import Mathlib.Tactic

/-! Radial pairings for the individual terms of Proposition 7.6. -/

@[expose] public noncomputable section
open MeasureTheory Set Complex Filter
open scoped InnerProductSpace ENNReal ComplexConjugate Topology
namespace CriticalPoint

/-- Polarization of the Hankel isometry on its integral domain. -/
theorem hankelTransform_inner_integral (k : ℤ) {f g : ℝ → ℂ}
    (hf : Integrable f hankelMeasure) (hf₂ : MemLp f 2 hankelMeasure)
    (hg : Integrable g hankelMeasure) (hg₂ : MemLp g 2 hankelMeasure) :
    (∫ r, inner ℂ (hankelTransform k f r) (hankelTransform k g r) ∂hankelMeasure) =
      ∫ r, inner ℂ (f r) (g r) ∂hankelMeasure := by
  obtain ⟨T, hT, _⟩ := existsUnique_hankel_isometry k
  calc
    _ = inner ℂ (T (hf₂.toLp f)) (T (hg₂.toLp g)) := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hT f hf hf₂, hT g hg hg₂] with r hr hs
      rw [hr, hs]
    _ = inner ℂ (hf₂.toLp f) (hg₂.toLp g) := T.inner_map_map _ _
    _ = _ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with r hr hs
      rw [hr, hs]

private theorem memLp_compact_profile (f : ℝ → ℂ) (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp ((Ioc (0 : ℝ) 2).indicator f) p hankelMeasure := by
  let : IsLocallyFiniteMeasure hankelMeasure :=
    IsLocallyFiniteMeasure.withDensity_ofReal (μ := (volume : Measure ℝ).restrict (Ioi 0))
      (f := id) continuous_id
  apply (memLp_indicator_iff_restrict (μ := hankelMeasure) measurableSet_Ioc.nullMeasurableSet).mpr
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hf.continuousOn
  let : IsFiniteMeasure (hankelMeasure.restrict (Icc 0 2)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have h : MemLp f p (hankelMeasure.restrict (Icc 0 2)) :=
    MemLp.of_bound hf.aestronglyMeasurable B
      ((ae_restrict_mem measurableSet_Icc).mono hB)
  exact h.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

/-- A single ordered pair of modes gives the angular moment in (7.3) after
pairing with the recovery kernel using the radial measure. -/
theorem integral_hankel_angularWave_kernel (m j n : ℤ) :
    (∫ r, hankelTransform (m+j-3) ((Ioc 0 2).indicator (angularWaveProfile n)) r *
      angularRecoveryKernel m j r ∂hankelMeasure) =
      2 * ((∫ t in (0 : ℝ)..Real.pi/2, Real.sin (2*t)^2 *
        Real.cos ((n : ℝ)*t) * Real.cos (((m-j : ℤ) : ℝ)*t)) : ℝ) := by
  let f := (Ioc (0 : ℝ) 2).indicator (angularWaveProfile n)
  let g := (Ioc (0 : ℝ) 2).indicator (angularKernelProfile (m-j))
  have hf (p) : MemLp f p hankelMeasure :=
    memLp_compact_profile (angularWaveProfile n) (by unfold angularWaveProfile; fun_prop) p
  have hg (p) : MemLp g p hankelMeasure :=
    memLp_compact_profile (angularKernelProfile (m-j)) (by unfold angularKernelProfile; fun_prop) p
  have hreal (ρ : ℝ) : conj (f ρ) = f ρ := by
    by_cases h : ρ ∈ Ioc (0 : ℝ) 2
    · rw [show f ρ = angularWaveProfile n ρ from indicator_of_mem h _, angularWaveProfile]
      exact Complex.conj_ofReal _
    · simp [f, h]
  have htreal (r : ℝ) : conj (hankelTransform (m+j-3) f r) = hankelTransform (m+j-3) f r := by
    rw [hankelTransform_eq_integral, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [] with ρ
    rw [map_mul, hreal, besselJ_eq_integral_cos, Complex.conj_ofReal]
  have hp := hankelTransform_inner_integral (m+j-3)
    (memLp_one_iff_integrable.mp (hf 1)) (hf 2)
    (memLp_one_iff_integrable.mp (hg 1)) (hg 2)
  simp only [RCLike.inner_apply, hreal, htreal] at hp
  change (∫ r, hankelTransform (m+j-3) f r * hankelTransform (m+j-3) g r ∂hankelMeasure) = _
  rw [show (∫ r, hankelTransform (m+j-3) f r * hankelTransform (m+j-3) g r ∂hankelMeasure) =
    ∫ r, f r * g r ∂hankelMeasure by simpa only [mul_comm] using hp]
  rw [hankelMeasure, integral_withDensity_eq_integral_toReal_smul
    ENNReal.continuous_ofReal.measurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  let q (ρ : ℝ) := (ρ : ℂ) * angularWaveProfile n ρ * angularKernelProfile (m-j) ρ
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Ioc (0 : ℝ) 2).indicator q r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      by_cases h : r ∈ Ioc (0 : ℝ) 2
      · simp [q, f, g, h, ENNReal.toReal_ofReal (le_of_lt hr), Complex.real_smul, mul_assoc]
      · simp [f, g, h]
    _ = ∫ r in (0 : ℝ)..2, q r := by
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (show Ioc (0 : ℝ) 2 ⊆ Ioi 0 from fun _ h ↦ h.1),
        intervalIntegral.integral_of_le (by norm_num)]
    _ = _ := by
      rw [show (∫ r in (0 : ℝ)..2, q r) = _ from integral_angularProfile_pair n (m-j)]
      rw [intervalIntegral.integral_ofReal]

/-- For arbitrary coefficient data, the radial pairings of the individual
waves sum to the column. Orthogonality makes this sum finitely supported. -/
theorem hasSum_hankel_angularProductColumn (c : ℤ → ℂ) (m j : ℤ) :
    HasSum (fun p : ℤ ↦ (-(4 / (Real.pi : ℂ))) * c p * c (m+j-4-p) *
      ∫ r, hankelTransform (m+j-3)
        ((Ioc 0 2).indicator (angularWaveProfile (2*p-(m+j-4)))) r *
          angularRecoveryKernel m j r ∂hankelMeasure) (angularProductColumn c j m) := by
  apply (hasSum_angularProduct_integral c m j).congr_fun
  intro p
  rw [integral_hankel_angularWave_kernel]
  ring

theorem memLp_transformed_profile (k : ℤ) (f : ℝ → ℂ) (hf : Continuous f) :
    MemLp (hankelTransform k ((Ioc (0 : ℝ) 2).indicator f)) 2 hankelMeasure :=
  (hankelTransform_plancherel k (memLp_one_iff_integrable.mp (memLp_compact_profile f hf 1))
    (memLp_compact_profile f hf 2)).1

theorem memLp_angularRecoveryKernel (m j : ℤ) :
    MemLp (angularRecoveryKernel m j) 2 hankelMeasure :=
  memLp_transformed_profile _ (angularKernelProfile _) (by unfold angularKernelProfile; fun_prop)

/-- The integral of twice the partial wave sum in the proof of (7.5)
converges to the full column along finite mode sets. -/
theorem tendsto_integral_angularWave_partialSums (c : ℤ → ℂ) (m j : ℤ) :
    Tendsto (fun S : Finset ℤ ↦ 2 * ∫ r, (∑ p ∈ S, (-(2 / (Real.pi : ℂ))) *
      c p * c (m+j-4-p) * hankelTransform (m+j-3)
        ((Ioc 0 2).indicator (angularWaveProfile (2*p-(m+j-4)))) r) *
          angularRecoveryKernel m j r ∂hankelMeasure) atTop (𝓝 (angularProductColumn c j m)) := by
  let a (p : ℤ) := (-(2 / (Real.pi : ℂ))) * c p * c (m+j-4-p)
  let w (p : ℤ) := hankelTransform (m+j-3)
      ((Ioc (0 : ℝ) 2).indicator (angularWaveProfile (2*p-(m+j-4))))
  let Z := angularRecoveryKernel m j
  have hw (p : ℤ) : MemLp (w p) 2 hankelMeasure :=
    memLp_transformed_profile _ (angularWaveProfile _) (by unfold angularWaveProfile; fun_prop)
  have hi (p : ℤ) : Integrable (fun r ↦ w p r * Z r) hankelMeasure :=
    (hw p).integrable_mul (memLp_angularRecoveryKernel m j)
  apply (hasSum_hankel_angularProductColumn c m j).congr
  intro S
  change _ = 2 * ∫ r, (∑ p ∈ S, a p * w p r) * Z r ∂hankelMeasure
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum S (fun p _ ↦ (hi p).const_mul (a p)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_const_mul]
  dsimp only [a, w, Z]
  ring

end CriticalPoint
