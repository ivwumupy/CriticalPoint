module

public import CriticalPoint.Geometry.RegularizedLogStrongConvergence
public import CriticalPoint.Analysis.SurfaceApproximationCompactness
public import CriticalPoint.Geometry.RegularizedLogLimitTruncatedEnergy

/-!
# A scalar limit for eigenfunctions with finitely many critical points

A positive-eigenvalue sequence with finite critical sets, normalized actual
logarithmic means and a uniform regularized Lorentzian estimate has a common
strong L1/L3 scalar limit. Every smooth chart cutoff of that limit has a genuine
L3/2 weak gradient and the linear strict-sublevel energy estimate.

Fixed-term strong L3 convergence of centered regularizations supplies smooth
approximations even when the energy vanishes. Diagonal smooth compactness yields
one limit and the same approximation sequence feeds the truncated-energy theorem.
The finite critical sets remove no points from the original measure or metric;
no Morse or zero-level regularity hypothesis is used. The common Lorentzian bound
remains an explicit input from the finite-critical-set energy estimate.
Source: the finite-singularity extension of Gu–Yau Sections 2.3 and 4.1–4.2.
-/

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- Normalized logarithmic energies with finite critical sets admit a common
strong scalar limit with genuine weak derivatives and truncated energy bounds. -/
public theorem exists_finite_critical_logEnergy_limit_of_regularized_bounds
    (g : SmoothMetric M) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
      (∀ j, IsEigenfunction (u j) (lam j)) →
      (∀ j, 0 < lam j) →
      (∀ j, (criticalSet (u j)).Finite) →
      (∀ j, (∫ x, Real.log (energy (lam j) (u j x) (gradient (u j) x))
        ∂riemannianVolume g) = 0) →
      (∀ j eps, 0 < eps → ∀ R, 0 < R →
        (∫ x, regularizedLogEnergyGradient (u j) (lam j) eps x ^ 2 /
          (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g)
            (u j) (lam j) eps x ^ 2) ∂riemannianVolume g) ≤ C₀ * Real.pi / R) →
    ∃ (φ : ℕ → ℕ) (v : M → ℝ), StrictMono φ ∧ Measurable v ∧
      MemLp v 12 (riemannianVolume g) ∧
      Tendsto (fun j ↦ eLpNorm ((fun x ↦ Real.log
        (energy (lam (φ j)) (u (φ j) x) (gradient (u (φ j)) x))) - v) 1
          (riemannianVolume g)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ eLpNorm ((fun x ↦ Real.log
        (energy (lam (φ j)) (u (φ j) x) (gradient (u (φ j)) x))) - v) 3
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
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro u lam hu hlam hcrit hmean hLor
  let μ := riemannianVolume g
  let V (j : ℕ) (x : M) : ℝ := Real.log (energy (lam j) (u j x) (gradient (u j) x))
  let eps (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let W (j k : ℕ) := centeredRegularizedLogEnergy μ (u j) (lam j) (eps k)
  have heps (k : ℕ) : 0 < eps k := by dsimp [eps]; positivity
  have hV (j : ℕ) : Measurable (V j) :=
    (energy_contMDiff (u j) (hu j).1 (lam j)).continuous.measurable.log
  have hW (j k : ℕ) : ContMDiff model 𝓘(ℝ, ℝ) ∞ (W j k) :=
    centeredRegularizedLogEnergy_contMDiff μ (u j) (hu j).1 (lam j) (eps k)
      (hlam j).le (heps k)
  obtain ⟨hp, hq⟩ := exists_uniform_regularized_logEnergy_bounds g C₀ hC₀
  obtain ⟨A, _hA, hAvalue⟩ := hq 12 (by norm_num)
  obtain ⟨B, _hB, hBvalue⟩ := hp (3 / 2) (by norm_num) (by norm_num)
  have hWB (j k : ℕ) : eLpNorm (W j k) 12 μ ≤ ENNReal.ofReal A := by
    obtain ⟨hint, hb⟩ := hAvalue (u j) (lam j) (eps k) (hu j).1 (hlam j).le
      (heps k) (hLor j _ (heps k))
    norm_num only [ENNReal.ofReal_ofNat] at hint hb
    rw [← ofReal_lpNorm hint]
    exact ENNReal.ofReal_le_ofReal hb
  have hGB (j k : ℕ) : eLpNorm (fun x ↦ ‖gradient (W j k) x‖) (3 / 2) μ ≤
      ENNReal.ofReal B := by
    obtain ⟨_, hint, hdom, hb⟩ := hBvalue (u j) (lam j) (eps k) (hu j).1
      (hlam j).le (heps k) (hLor j _ (heps k))
    norm_num only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat] at hint hdom hb
    rw [← ofReal_lpNorm hint]
    exact ENNReal.ofReal_le_ofReal (hdom.trans hb)
  have happrox (j : ℕ) : Tendsto (fun k ↦ eLpNorm (W j k - V j) 3 μ) atTop (𝓝 0) := by
    have h := tendsto_centeredRegularizedLogEnergy_L3 g C₀ hC₀ (u j) (lam j)
      (hu j) (hlam j) (hcrit j) (hLor j)
    have havg : (⨍ x, V j x ∂μ) = 0 := by rw [average_eq, hmean j, smul_zero]
    simpa only [V, μ, havg, sub_zero] using h
  obtain ⟨k, v, hv, hvLp, _, φ, hφ, hlim1, hlim3, hreglim3, hlocal⟩ :=
    exists_subseq_surface_L3_of_smooth_approximations g V W hV hW
      ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hWB hGB happrox
  refine ⟨φ, v, hφ, hv, hvLp, hlim1, hlim3, ?_⟩
  intro p χ hχ hs
  obtain ⟨hLp, G, hG, hweak⟩ := hlocal p χ hχ hs
  refine ⟨hLp, G, hG, hweak, ?_⟩
  exact local_truncated_gradient_energy_of_regularized_logEnergy_sequence g C₀ hC₀
    (fun j ↦ u (φ j)) (fun j ↦ lam (φ j)) (fun j ↦ eps (k (φ j)))
    (fun j ↦ (hu (φ j)).1) (fun j ↦ (hlam (φ j)).le) (fun j ↦ heps (k (φ j)))
    (fun j ↦ hLor (φ j) _ (heps (k (φ j)))) v hv hreglim3 p χ hχ hs G hG hweak

end CriticalPoint
