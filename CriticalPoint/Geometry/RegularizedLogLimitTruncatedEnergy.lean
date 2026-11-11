module

public import CriticalPoint.Geometry.LogEnergyLimitTruncatedEnergy
public import CriticalPoint.Geometry.RegularizedLogEnergyEstimates

/-!
# Truncated energy for limits of regularized logarithmic energies

A sequence of smooth centered log(E+epsilon), with positive epsilon and a common
Lorentzian weighted-gradient bound, has the local O(m) truncated-gradient energy
estimate in every strong L3 limit. The gradient is the actual local weak gradient
of that limit. No Morse or zero-level regularity is required.

The regularized absorption estimates give uniform scalar L12 and gradient L3/2
bounds. The regularized weighted gradient dominates the scalar gradient, and its
Lorentzian L2 integrability follows from its qualitative L2 bound. The generic
smooth-sequence truncated-energy theorem then applies to the exact fields.
Source: extension of Gu–Yau Proposition 4.2 using regularization at energy zeros.
-/

public section
open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- Actual centered regularized logarithmic energies yield the local linear
truncated energy estimate from their uniform Lorentzian bounds. -/
theorem local_truncated_gradient_energy_of_regularized_logEnergy_sequence
    (g : SmoothMetric M) (K : ℝ) (hK : 0 < K) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : ℕ → M → ℝ) (lam eps : ℕ → ℝ),
      (∀ n, ContMDiff model 𝓘(ℝ, ℝ) ∞ (u n)) →
      (∀ n, 0 ≤ lam n) → (∀ n, 0 < eps n) →
      (∀ n R, 0 < R →
        (∫ x, regularizedLogEnergyGradient (u n) (lam n) (eps n) x ^ 2 /
          (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g)
            (u n) (lam n) (eps n) x ^ 2) ∂riemannianVolume g) ≤ K * Real.pi / R) →
    ∀ (v : M → ℝ), Measurable v →
      Tendsto (fun n ↦ eLpNorm
        (centeredRegularizedLogEnergy (riemannianVolume g) (u n) (lam n) (eps n) - v)
        3 (riemannianVolume g)) atTop (𝓝 0) →
    ∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ χ →
      tsupport χ ⊆ (extChartAt model p).source →
    ∀ (G : Plane → Plane), MemLp G (3 / 2) volume →
      (∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
        (∫ z, chartScalarLocalization p (fun x ↦ χ x * v x) z *
          fderiv ℝ (ψ : Plane → ℝ) z a) = -(∫ z, inner ℝ (G z) a * ψ z)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      IntegrableOn (fun z ↦ ‖G z‖ ^ 2)
        {z | |chartScalarLocalization p (fun x ↦ χ x * v x) z| < (m : ℝ)} volume ∧
      (∫ z in {z | |chartScalarLocalization p (fun x ↦ χ x * v x) z| < (m : ℝ)},
        ‖G z‖ ^ 2) ≤ C * (m : ℝ) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro u lam eps hu hlam heps hLor v hv hlim p χ hχ hs G hG hweak
  let μ := riemannianVolume g
  let V (n : ℕ) := centeredRegularizedLogEnergy μ (u n) (lam n) (eps n)
  let W (n : ℕ) := regularizedLogEnergyGradient (u n) (lam n) (eps n)
  have hV (n : ℕ) : ContMDiff model 𝓘(ℝ, ℝ) ∞ (V n) :=
    centeredRegularizedLogEnergy_contMDiff μ (u n) (hu n) (lam n) (eps n) (hlam n) (heps n)
  obtain ⟨hp, hq⟩ := exists_uniform_regularized_logEnergy_bounds g K hK
  obtain ⟨A, _hA, hAvalue⟩ := hq 12 (by norm_num)
  obtain ⟨B, _hB, hBvalue⟩ := hp (3 / 2) (by norm_num) (by norm_num)
  have hVB (n : ℕ) : eLpNorm (V n) 12 μ ≤ ENNReal.ofReal A := by
    obtain ⟨hint, hb⟩ := hAvalue (u n) (lam n) (eps n) (hu n) (hlam n) (heps n) (hLor n)
    norm_num only [ENNReal.ofReal_ofNat] at hint hb
    rw [← ofReal_lpNorm hint]
    exact ENNReal.ofReal_le_ofReal hb
  have hGB (n : ℕ) : eLpNorm (fun x ↦ ‖gradient (V n) x‖) (3 / 2) μ ≤
      ENNReal.ofReal B := by
    obtain ⟨_, hint, hdom, hb⟩ := hBvalue (u n) (lam n) (eps n) (hu n)
      (hlam n) (heps n) (hLor n)
    norm_num only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat] at hint hdom hb
    rw [← ofReal_lpNorm hint]
    exact ENNReal.ofReal_le_ofReal (hdom.trans hb)
  have hWpos (n : ℕ) (x : M) : 0 ≤ W n x :=
    regularizedLogEnergyGradient_nonneg (u n) (lam n) (eps n) x
  have hdom (n : ℕ) (x : M) : ‖gradient (V n) x‖ ≤ W n x := by
    dsimp only [V, W]
    rw [gradient_centeredRegularizedLogEnergy μ (u n) (hu n) (lam n) (eps n)
      (hlam n) (heps n)]
    exact norm_gradient_regularizedLogEnergy_le (u n) (hu n) (lam n) (eps n)
      (hlam n) (heps n) x
  have hweight (n : ℕ) (R : ℝ) (hR : 0 < R) :
      MemLp (fun x ↦ W n x / Real.sqrt (R ^ 2 + V n x ^ 2)) 2 μ ∧
      (∫ x, W n x ^ 2 / (R ^ 2 + V n x ^ 2) ∂μ) ≤ K * Real.pi / R := by
    refine ⟨?_, hLor n R hR⟩
    have hW : MemLp (W n) 2 μ :=
      memLp_regularizedLogEnergyGradient g (u n) (hu n) (lam n) (eps n) (hlam n) (heps n) 2
    have hroot : Continuous (fun x ↦ Real.sqrt (R ^ 2 + V n x ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add ((hV n).continuous.pow 2))
    have hmeas : AEStronglyMeasurable (fun x ↦ W n x / Real.sqrt (R ^ 2 + V n x ^ 2)) μ :=
      hW.aestronglyMeasurable.div₀ hroot.aestronglyMeasurable
    apply hW.of_le_mul hmeas (c := R⁻¹)
    filter_upwards [] with x
    have hsqrt : R ≤ Real.sqrt (R ^ 2 + V n x ^ 2) := by
      calc
        _ = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    rw [norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simpa only [div_eq_mul_inv, mul_comm] using
      div_le_div_of_nonneg_left (norm_nonneg (W n x)) hR hsqrt
  exact local_truncated_gradient_energy_of_smooth_lorentzian_sequence g V hV A B
    hVB hGB K hK.le W hWpos hdom hweight v hv hlim p χ hχ hs G hG hweak

end CriticalPoint
