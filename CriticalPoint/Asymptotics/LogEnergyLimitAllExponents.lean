module

public import CriticalPoint.Geometry.NormalizedLogEnergyLpEstimates
public import CriticalPoint.Geometry.EigenfunctionNormalization
public import CriticalPoint.Analysis.SurfaceAllExponentCompactness

/-!
# One original logarithmic-energy limit for every source exponent

For the given sequence of Morse eigenfunctions on a compact connected Hausdorff
smooth Borel surface, assume regular zero, a common bound on the number of
critical points, and eigenvalues tending to infinity. Positive scalar
normalizations and one strict subsequence produce one measurable scalar limit
and one Borel tangent weak gradient. The normalized logarithmic energies
converge strongly in every finite Lq, q ≥ 1, and their scalar and gradient
pairings converge against every conjugate-Lp test for each 1 < p < 2.
The common weak gradient belongs to every such Lp and satisfies the guarded
global integration by parts identity for the actual Levi-Civita divergence.
Every metric construction uses the literal bundle instance
`⟨g.toRiemannianMetric⟩`, and all norms and integrals use `riemannianVolume g`.

Take a tail with eigenvalues at least one and use positive scaling to normalize
each logarithmic energy to have integral zero. Proposition 2.4 supplies all
scalar and gradient norm bounds, independently of the sequence index. Apply
`exists_subseq_surface_all_exponents` once and compose its indices with the
tail shift. The conclusion retains the original eigenfunctions through explicit
positive multipliers, preserves their critical sets and eigenvalue divergence,
and chooses both limit representatives before quantifying over exponents.

Source: Gu–Yau, `critical-points.pdf`, §2.3 and Proposition 2.4, p. 5;
§4 and Proposition 4.1, p. 12. This original-sequence assembly supplies the
all-exponent scalar data for the subsequent projection and truncated-energy
arguments.
-/

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- Proposition 4.1 for the given eigenfunction sequence: positive normalization
and one strict subsequence give one scalar limit and one global weak gradient,
with strong convergence in every finite Lq and weak convergence against all
conjugate-Lp scalar and tangent tests for every 1 < p < 2. -/
public theorem exists_logEnergy_limit_all_exponents
    (g : SmoothMetric M)
    (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ)
    (hlam : Tendsto lam atTop atTop)
    (hdata : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ j, IsEigenfunction (u j) (lam j) ∧ IsMorse (u j) ∧
        ZeroIsRegular (u j) ∧ (criticalSet (u j)).encard ≤ N) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ) (v : M → ℝ) (G : ∀ x : M, TangentSpace model x),
      let U : ℕ → M → ℝ := fun j x ↦ c j * u (φ j) x
      let V : ℕ → M → ℝ := fun j x ↦
        Real.log (energy (lam (φ j)) (U j x) (gradient (U j) x))
      StrictMono φ ∧ Tendsto (lam ∘ φ) atTop atTop ∧
      (∀ j, 0 < c j ∧ 1 ≤ lam (φ j) ∧ IsEigenfunction (U j) (lam (φ j)) ∧
        IsMorse (U j) ∧ ZeroIsRegular (U j) ∧
        criticalSet (U j) = criticalSet (u (φ j)) ∧
        (criticalSet (U j)).encard ≤ N ∧
        Integrable (V j) (riemannianVolume g) ∧ (∫ x, V j x ∂riemannianVolume g) = 0) ∧
      Measurable v ∧
      @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (G x : TangentBundle model M)) ∧
      (∀ q : ℝ, 1 ≤ q → MemLp v (ENNReal.ofReal q) (riemannianVolume g) ∧
        Tendsto (fun j ↦ eLpNorm (V j - v) (ENNReal.ofReal q)
          (riemannianVolume g)) atTop (𝓝 0)) ∧
      (∀ X : ∀ x : M, TangentSpace model x,
        ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
        Integrable (fun x ↦ v x * LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap)
          (riemannianVolume g) ∧
        Integrable (fun x ↦ inner ℝ (G x) (X x)) (riemannianVolume g) ∧
        (∫ x, v x * LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
          ∂riemannianVolume g) = -(∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g)) ∧
      (∀ p : ℝ, 1 < p → p < 2 →
        MemLp (fun x ↦ ‖G x‖) (ENNReal.ofReal p) (riemannianVolume g) ∧
        (∀ a : M → ℝ, MemLp a (ENNReal.ofReal (p / (p - 1))) (riemannianVolume g) →
          Tendsto (fun j ↦ ∫ x, V j x * a x ∂riemannianVolume g) atTop
            (𝓝 (∫ x, v x * a x ∂riemannianVolume g))) ∧
        (∀ X : ∀ x : M, TangentSpace model x,
          @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
            (fun x ↦ (X x : TangentBundle model M)) →
          MemLp (fun x ↦ ‖X x‖) (ENNReal.ofReal (p / (p - 1))) (riemannianVolume g) →
          Tendsto (fun j ↦ ∫ x, inner ℝ (gradient (V j) x) (X x)
            ∂riemannianVolume g) atTop
            (𝓝 (∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g)))) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hlam.eventually (eventually_ge_atTop (1 : ℝ)))
  have hnorm (j : ℕ) := exists_pos_smul_eigenfunction_normalization g
    (u (j + k)) (lam (j + k))
    (zero_lt_one.trans_le (hk (j + k) (Nat.le_add_left k j)))
    (hdata (j + k)).1 (hdata (j + k)).2.1 (hdata (j + k)).2.2.1
  choose c hc hn using hnorm
  let U (j : ℕ) (x : M) : ℝ := c j * u (j + k) x
  let V (j : ℕ) (x : M) : ℝ :=
    Real.log (energy (lam (j + k)) (U j x) (gradient (U j) x))
  have hpos (j : ℕ) : 0 < lam (j + k) :=
    zero_lt_one.trans_le (hk (j + k) (Nat.le_add_left k j))
  have hN (j : ℕ) : (criticalSet (U j)).encard ≤ N := by
    change (criticalSet (fun x ↦ c j * u (j + k) x)).encard ≤ N
    rw [(hn j).2.2.2.1]
    exact (hdata (j + k)).2.2.2
  have hV (j : ℕ) : ContMDiff model 𝓘(ℝ, ℝ) ∞ (V j) :=
    log_energy_contMDiff (U j) (hn j).1.1 (hpos j) (hn j).2.2.1
  obtain ⟨hGB, hVB⟩ := exists_uniform_normalized_logEnergy_lp_bounds g N
  have hscalar (q : ℝ) (hq : 1 ≤ q) : ∃ A : ℝ, 0 < A ∧ ∀ j,
      eLpNorm (V j) (ENNReal.ofReal q) (riemannianVolume g) ≤ ENNReal.ofReal A := by
    obtain ⟨A, hA, hbound⟩ := hVB q hq
    refine ⟨A, hA, fun j ↦ ?_⟩
    obtain ⟨hLp, hB⟩ := hbound (U j) (lam (j + k)) (hn j).1 (hpos j)
      (hn j).2.1 (hn j).2.2.1 (hN j) (hn j).2.2.2.2.2
    rw [← ofReal_lpNorm hLp]
    exact ENNReal.ofReal_le_ofReal hB
  have hgrad (p : ℝ) (hp : 1 < p) (hp2 : p < 2) : ∃ B : ℝ, 0 < B ∧ ∀ j,
      eLpNorm (fun x ↦ ‖gradient (V j) x‖) (ENNReal.ofReal p)
        (riemannianVolume g) ≤ ENNReal.ofReal B := by
    obtain ⟨B, hB, hbound⟩ := hGB p hp.le hp2
    refine ⟨B, hB, fun j ↦ ?_⟩
    obtain ⟨_, hLp, hGA, hAB⟩ := hbound (U j) (lam (j + k)) (hn j).1 (hpos j)
      (hn j).2.1 (hn j).2.2.1 (hN j) (hn j).2.2.2.2.2
    rw [← ofReal_lpNorm hLp]
    exact ENNReal.ofReal_le_ofReal (hGA.trans hAB)
  obtain ⟨φ, v, G, hφ, hv, hG, hstrong, hweak, hdual⟩ :=
    exists_subseq_surface_all_exponents g V hV hscalar hgrad
  have hφk : StrictMono (fun j ↦ φ j + k) := fun i j hij ↦ Nat.add_lt_add_right (hφ hij) k
  refine ⟨fun j ↦ φ j + k, fun j ↦ c (φ j), v, G, hφk,
    hlam.comp hφk.tendsto_atTop, ?_, hv, hG, hstrong, hweak, hdual⟩
  intro j
  exact ⟨hc (φ j), hk (φ j + k) (Nat.le_add_left k (φ j)), (hn (φ j)).1,
    (hn (φ j)).2.1, (hn (φ j)).2.2.1, (hn (φ j)).2.2.2.1,
    hN (φ j), (hn (φ j)).2.2.2.2.1, (hn (φ j)).2.2.2.2.2⟩

end CriticalPoint
