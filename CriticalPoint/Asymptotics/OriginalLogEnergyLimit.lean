module

public import CriticalPoint.Asymptotics.NormalizedCriticalSequence
public import CriticalPoint.Analysis.SurfaceWeakCompactness
public import CriticalPoint.Geometry.LogEnergyLimitTruncatedEnergy

/-!
# A genuine scalar logarithmic-energy limit of the original sequence

The original bounded-critical-point sequence for a smooth metric yields a
positively normalized, still divergent eigenfunction sequence and an actual
measurable L12 limit with strong L1 and L3 convergence. After every genuine smooth
chart cutoff, the limit has an actual L3/2 weak gradient, whose squared norm is
integrable on strict integer sublevels and has an O(m) truncated-energy bound.

First take the positive-eigenvalue normalized tail. The proved normalized bounds
and finite-volume exponent comparison feed actual surface compactness. Reindex
all original data by its strict subsequence; then the original-sequence
truncated-energy theorem applies to the weak gradients supplied by compactness.
Thus normalization, uniform estimates, subsequences, limits, weak derivatives
and truncated energy are conclusions, not additional assumptions. The original
metric, Levi-Civita operators and Riemannian volume are unchanged.

Source: Gu–Yau, `critical-points.pdf`, §§2.3 and 4.1–4.2. These fixed exponents
suffice for the rigidity proof; no all-exponent compactness assertion is made.
The tensor/projection limit and its balance identities are separate obligations.
-/

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

public theorem exists_original_logEnergy_limit (g : SmoothMetric M)
    (hseq : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      HasBoundedCriticalSequence (M := M)) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
    ∃ (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ) (v : M → ℝ),
      Tendsto lam atTop atTop ∧
      (∀ j, 1 ≤ lam j ∧ IsEigenfunction (u j) (lam j) ∧
        IsMorse (u j) ∧ ZeroIsRegular (u j) ∧
        (criticalSet (u j)).encard ≤ N ∧
        Integrable (fun x ↦ Real.log (energy (lam j) (u j x) (gradient (u j) x)))
          (riemannianVolume g) ∧
        (∫ x, Real.log (energy (lam j) (u j x) (gradient (u j) x))
          ∂riemannianVolume g) = 0) ∧
      Measurable v ∧ MemLp v 12 (riemannianVolume g) ∧
      Tendsto (fun j ↦ eLpNorm ((fun x ↦ Real.log
        (energy (lam j) (u j x) (gradient (u j) x))) - v) 1
        (riemannianVolume g)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ eLpNorm ((fun x ↦ Real.log
        (energy (lam j) (u j x) (gradient (u j) x))) - v) 3
        (riemannianVolume g)) atTop (𝓝 0) ∧
      ∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ χ →
        tsupport χ ⊆ (extChartAt model p).source →
        MemLp (chartScalarLocalization p (fun x ↦ χ x * v x)) (3 / 2) volume ∧
        ∃ G : Plane → Plane, MemLp G (3 / 2) volume ∧
          (∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
            (∫ z, chartScalarLocalization p (fun x ↦ χ x * v x) z *
              fderiv ℝ (ψ : Plane → ℝ) z a) = -(∫ z, inner ℝ (G z) a * ψ z)) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
            IntegrableOn (fun z ↦ ‖G z‖ ^ 2)
              {z | |chartScalarLocalization p (fun x ↦ χ x * v x) z| < (m : ℝ)} volume ∧
            (∫ z in {z | |chartScalarLocalization p (fun x ↦ χ x * v x) z| < (m : ℝ)},
              ‖G z‖ ^ 2) ≤ C * (m : ℝ) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨N, u, lam, hlam, hdata⟩ := exists_normalized_bounded_critical_sequence g hseq
  let μ := riemannianVolume g
  let V (j : ℕ) (x : M) : ℝ := Real.log (energy (lam j) (u j x) (gradient (u j) x))
  have hpos (j : ℕ) : 0 < lam j := zero_lt_one.trans_le (hdata j).1
  have hV (j : ℕ) : ContMDiff model 𝓘(ℝ, ℝ) ∞ (V j) :=
    log_energy_contMDiff (u j) (hdata j).2.1.1 (hpos j) (hdata j).2.2.2.1
  obtain ⟨A, hA, hbound⟩ := exists_uniform_normalized_logEnergy_bounds g N
  have hVB (j : ℕ) : eLpNorm (V j) 12 μ ≤ ENNReal.ofReal A := by
    obtain ⟨_, _, hLp, _, _, _, hb, _⟩ := hbound (u j) (lam j)
      (hdata j).2.1 (hpos j) (hdata j).2.2.1 (hdata j).2.2.2.1
      (hdata j).2.2.2.2.1 (hdata j).2.2.2.2.2.2
    rw [← ofReal_lpNorm hLp]
    exact ENNReal.ofReal_le_ofReal hb
  have hGB (j : ℕ) : eLpNorm (fun x ↦ ‖gradient (V j) x‖) (12 / 7) μ ≤
      ENNReal.ofReal A := by
    obtain ⟨_, hLp, _, _, _, hb, _, _⟩ := hbound (u j) (lam j)
      (hdata j).2.1 (hpos j) (hdata j).2.2.1 (hdata j).2.2.2.1
      (hdata j).2.2.2.2.1 (hdata j).2.2.2.2.2.2
    rw [← ofReal_lpNorm hLp]
    exact ENNReal.ofReal_le_ofReal hb
  let D : ℝ≥0∞ := ENNReal.ofReal A * μ Set.univ ^ (1 / 12 : ℝ)
  have hD : D < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg
      (show 0 ≤ (1 / 12 : ℝ) by norm_num) (measure_ne_top μ Set.univ)))
  have hG32 (j : ℕ) : eLpNorm (fun x ↦ ‖gradient (V j) x‖) (3 / 2) μ ≤ D := by
    have hqp : (3 / 2 : ℝ≥0∞) ≤ 12 / 7 := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      norm_num
    have hmeas : AEStronglyMeasurable (fun x ↦ ‖gradient (V j) x‖) μ := by
      have hLp := (hbound (u j) (lam j) (hdata j).2.1 (hpos j)
        (hdata j).2.2.1 (hdata j).2.2.2.1 (hdata j).2.2.2.2.1
        (hdata j).2.2.2.2.2.2).2.1
      exact hLp.aestronglyMeasurable
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) hqp hmeas
    norm_num only [ENNReal.toReal_div, ENNReal.toReal_ofNat] at h
    exact h.trans (mul_le_mul_left (hGB j) _)
  obtain ⟨v, hv, hvLp, _, φ, hφ, hlim1, hlim3, hlocal⟩ :=
    exists_subseq_surface_L3_with_local_weak_gradient g V hV
      ENNReal.ofReal_lt_top hD hVB hG32
  refine ⟨N, fun j ↦ u (φ j), fun j ↦ lam (φ j), v,
    hlam.comp hφ.tendsto_atTop, fun j ↦ hdata (φ j), hv, hvLp, hlim1, hlim3, ?_⟩
  intro p χ hχ hs
  obtain ⟨hLp, G, hG, hgrad⟩ := hlocal p χ hχ hs
  refine ⟨hLp, G, hG, hgrad, ?_⟩
  exact local_truncated_gradient_energy_of_normalized_logEnergy_sequence g N
    (fun j ↦ u (φ j)) (fun j ↦ lam (φ j))
    (fun j ↦ (hdata (φ j)).2.1) (fun j ↦ hpos (φ j))
    (fun j ↦ (hdata (φ j)).2.2.1) (fun j ↦ (hdata (φ j)).2.2.2.1)
    (fun j ↦ (hdata (φ j)).2.2.2.2.1) (fun j ↦ (hdata (φ j)).2.2.2.2.2.2)
    v hv hlim3 p χ hχ hs G hG hgrad

end CriticalPoint
