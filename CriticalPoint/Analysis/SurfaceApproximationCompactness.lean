module

public import CriticalPoint.Analysis.SurfaceWeakCompactness
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Surface compactness through uniformly bounded smooth approximations

A measurable scalar sequence with termwise L3 smooth approximations and common
L12 and metric-gradient L3/2 bounds has a common strong L1/L3 subsequence and
genuine local weak gradients. Choose approximation errors tending to zero,
apply smooth surface compactness, and transfer both convergence conclusions
by the triangle inequality and finite-volume exponent comparison.

This is the diagonal approximation step for the regularized logarithmic energies
in the extension of Gu–Yau §4.1 to finitely many energy-zero points. The smooth
bounds and approximation convergence are explicit inputs; smoothness of the
original sequence is not assumed.
-/

public section
open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

private theorem transfer_approximation_limit {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f w : ℕ → X → ℝ) (u : X → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (he : Tendsto (fun n ↦ eLpNorm (w n - f n) p μ) atTop (𝓝 0))
    (hl : Tendsto (fun n ↦ eLpNorm (w n - u) p μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (f n - u) p μ) atTop (𝓝 0) := by
  have hmajor := he.add hl
  simp only [zero_add] at hmajor
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
    (fun _ ↦ bot_le)
  intro n
  have heq : f n - u = (f n - w n) + (w n - u) := by abel
  change eLpNorm (f n - u) p μ ≤ _
  rw [heq]
  have h := eLpNorm_add_le (f := f n - w n) (g := w n - u) (μ := μ) hp
  simpa only [eLpNorm_sub_comm] using h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- Uniform smooth approximations yield the same genuine weak scalar limit for
the original measurable sequence. -/
theorem exists_subseq_surface_L3_of_smooth_approximations (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (f : ℕ → M → ℝ) (w : ℕ → ℕ → M → ℝ),
    (∀ n, Measurable (f n)) →
    (∀ n k, ContMDiff model 𝓘(ℝ, ℝ) ∞ (w n k)) →
    ∀ {A B : ℝ≥0∞}, A < (∞ : ℝ≥0∞) → B < (∞ : ℝ≥0∞) →
    (∀ n k, eLpNorm (w n k) 12 (riemannianVolume g) ≤ A) →
    (∀ n k, eLpNorm (fun x ↦ ‖gradient (w n k) x‖) (3 / 2)
      (riemannianVolume g) ≤ B) →
    (∀ n, Tendsto (fun k ↦ eLpNorm (w n k - f n) 3 (riemannianVolume g))
      atTop (𝓝 0)) →
    ∃ (k : ℕ → ℕ) (u : M → ℝ), Measurable u ∧ MemLp u 12 (riemannianVolume g) ∧
      eLpNorm u 12 (riemannianVolume g) ≤ A ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n) - u) 1 (riemannianVolume g)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n) - u) 3 (riemannianVolume g)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (w (φ n) (k (φ n)) - u) 3
          (riemannianVolume g)) atTop (𝓝 0) ∧
        ∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ χ →
          tsupport χ ⊆ (extChartAt model p).source →
          MemLp (chartScalarLocalization p (fun x ↦ χ x * u x)) (3 / 2) volume ∧
          ∃ G : Plane → Plane, MemLp G (3 / 2) volume ∧
            ∀ (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
              (∫ z, chartScalarLocalization p (fun x ↦ χ x * u x) z *
                fderiv ℝ (ψ : Plane → ℝ) z v) =
                  -(∫ z, inner ℝ (G z) v * ψ z) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro f w hf hw A B hA hB hvalue hgradient happrox
  let μ := riemannianVolume g
  have hk (n : ℕ) : ∃ k, eLpNorm (w n k - f n) 3 μ ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    have hpos : 0 < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by positivity
    obtain ⟨k, hk⟩ := ((tendsto_order.mp (happrox n)).2 _ hpos).exists
    exact ⟨k, hk.le⟩
  choose k hk using hk
  let v : ℕ → M → ℝ := fun n ↦ w n (k n)
  have herr3 : Tendsto (fun n ↦ eLpNorm (v n - f n) 3 μ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ bot_le) hk
  let C : ℝ≥0∞ := μ univ ^ (1 - 1 / (3 : ℝ))
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  have herr1 : Tendsto (fun n ↦ eLpNorm (v n - f n) 1 μ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ C * eLpNorm (v n - f n) 3 μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := C) herr3 (Or.inr hC)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
    intro n
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
      (show (1 : ℝ≥0∞) ≤ 3 by norm_num)
      (((hw n (k n)).continuous.measurable.sub (hf n)).aestronglyMeasurable)
    simpa only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one, mul_comm, C] using h
  obtain ⟨u, hu, hu12, hubound, φ, hφ, hlim1, hlim3, hweak⟩ :=
    exists_subseq_surface_L3_with_local_weak_gradient g v (fun n ↦ hw n (k n))
      hA hB (fun n ↦ hvalue n (k n)) (fun n ↦ hgradient n (k n))
  exact ⟨k, u, hu, hu12, hubound, φ, hφ,
    transfer_approximation_limit μ (fun n ↦ f (φ n)) (fun n ↦ v (φ n)) u le_rfl
      (herr1.comp hφ.tendsto_atTop) hlim1,
    transfer_approximation_limit μ (fun n ↦ f (φ n)) (fun n ↦ v (φ n)) u (by norm_num)
      (herr3.comp hφ.tendsto_atTop) hlim3, hlim3, hweak⟩

end CriticalPoint
