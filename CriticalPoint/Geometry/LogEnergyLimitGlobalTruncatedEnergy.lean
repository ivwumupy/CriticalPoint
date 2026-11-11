module

public import CriticalPoint.Asymptotics.LogEnergyLimitAllExponents
public import CriticalPoint.Geometry.WeightedLogEnergyBound
import CriticalPoint.Analysis.SurfaceTruncatedEnergyLowerSemicontinuity

/-!
# Mean zero and the exact global truncated limit energy

For a normalized sequence of Morse eigenfunctions with positive eigenvalues,
regular zero and at most N critical points on the given compact connected
smooth Borel surface, its common strong L1/L3 scalar limit and weak L3/2 tangent
limit satisfy mean zero and the exact bound
`∫_{|v| ≤ L} ‖G‖² ≤ 2 (4πN + 2∫|K|) L` for every real L > 0.
The conclusion includes integrability on the closed sublevel. Every geometric
quantity uses the literal bundle metric `⟨g.toRiemannianMetric⟩`, and every
surface integral uses `riemannianVolume g`.

Apply the general logarithmic-energy weight bound to the indicator of [-L,L],
whose Lebesgue integral is 2L. The pointwise gradient comparison gives the
exact finite-sequence energy bound, including the critical points. The uniform
normalized gradient estimate at exponent 3/2 and the strong/weak surface
lower-semicontinuity theorem pass this bound to the limit. That theorem retains
both endpoints using bounded tangent tests, a vanishing Hölder error, Fatou's
lemma, and outer radii decreasing to L. Strong L1 convergence preserves the
zero integrals and proves integrability of the scalar limit.

The limit hypotheses are supplied by `exists_logEnergy_limit_all_exponents`
for its same subsequence, scalar limit and Levi-Civita weak gradient, by taking
q = 1,3 and p = 3/2. No further extraction is needed, so the existing convergence
for all source exponents is retained. The theorem below is a statement about
that limit; it does not assume its truncated energy or mean.

Source: Gu–Yau, `critical-points.pdf`, Proposition 4.2, pp. 12–13, using
Propositions 2.3–2.4, pp. 4–5, and the limit of Proposition 4.1, p. 12.
-/

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private theorem smooth_logEnergy_closed_sublevel_bound
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsEigenfunction u lam)
    (hlam : 0 < lam)
    (hm : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsMorse u)
    (hreg : ZeroIsRegular u) (N : ℕ) (hN : (criticalSet u).encard ≤ N)
    (L : ℝ) (_hL : 0 < L) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let V : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
    (∫⁻ x in {x | |V x| ≤ L}, ENNReal.ofReal (‖gradient V x‖ ^ 2)
      ∂riemannianVolume g) ≤ ENNReal.ofReal
        (2 * (4 * Real.pi * (N : ℝ) +
          2 * ∫ x, |gaussianCurvature x| ∂riemannianVolume g) * L) := by
  classical
  let _globalTruncatedMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  let μ := riemannianVolume g
  let C : ℝ := 4 * Real.pi * (N : ℝ) + 2 * ∫ x, |gaussianCurvature x| ∂μ
  let h : ℝ → ℝ≥0∞ := (Icc (-L) L).indicator (fun _ ↦ 1)
  have hh : Measurable h := measurable_const.indicator measurableSet_Icc
  have hV : Continuous V := (log_energy_contMDiff u hu.1 hlam hreg).continuous
  have hs : MeasurableSet {x | |V x| ≤ L} :=
    measurableSet_le hV.abs.measurable measurable_const
  have hweight := lintegral_weighted_logEnergy_le g u lam hu hlam hm hreg N hN h hh
  have heq (x : M) :
      h (V x) * ENNReal.ofReal (weightedLogEnergyGradient u lam x ^ 2) =
        {x | |V x| ≤ L}.indicator
          (fun x ↦ ENNReal.ofReal (weightedLogEnergyGradient u lam x ^ 2)) x := by
    by_cases hx : |V x| ≤ L
    · have ht : V x ∈ Icc (-L) L := abs_le.mp hx
      simp only [h, indicator_of_mem ht, one_mul,
        indicator_of_mem (show x ∈ {x | |V x| ≤ L} from hx)]
    · have ht : V x ∉ Icc (-L) L := fun ht ↦ hx (abs_le.mpr ht)
      simp only [h, indicator_of_notMem ht, zero_mul,
        indicator_of_notMem (show x ∉ {x | |V x| ≤ L} from hx)]
  have hinterval : (∫⁻ t, h t) = ENNReal.ofReal (2 * L) := by
    rw [show h = (Icc (-L) L).indicator (fun _ ↦ (1 : ℝ≥0∞)) from rfl,
      lintegral_indicator_const measurableSet_Icc, one_mul, Real.volume_Icc]
    congr 1
    ring
  change (∫⁻ x in {x | |V x| ≤ L}, ENNReal.ofReal (‖gradient V x‖ ^ 2) ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ x in {x | |V x| ≤ L},
        ENNReal.ofReal (weightedLogEnergyGradient u lam x ^ 2) ∂μ := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_gradient_logEnergy_le_weightedLogEnergyGradient u hu.1 lam hlam hreg x) 2
    _ = ∫⁻ x, h (V x) * ENNReal.ofReal (weightedLogEnergyGradient u lam x ^ 2) ∂μ := by
      rw [show (fun x ↦ h (V x) * ENNReal.ofReal (weightedLogEnergyGradient u lam x ^ 2)) =
        {x | |V x| ≤ L}.indicator
          (fun x ↦ ENNReal.ofReal (weightedLogEnergyGradient u lam x ^ 2)) from funext heq]
      exact (lintegral_indicator hs _).symm
    _ ≤ ENNReal.ofReal C * ∫⁻ t, h t := hweight
    _ = ENNReal.ofReal (2 * C * L) := by
      rw [hinterval, ← ENNReal.ofReal_mul (show 0 ≤ C by dsimp [C]; positivity)]
      congr 1
      ring

variable [ConnectedSpace M]

/-- Proposition 4.2: the normalized logarithmic-energy limit has mean zero and
integrable squared weak gradient on every closed sublevel, with the exact
original-metric bound `2 (4πN + 2∫|K|) L` for every real L > 0. -/
public theorem logEnergy_limit_mean_zero_and_truncated_energy
    (g : SmoothMetric M)
    (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let V : ℕ → M → ℝ := fun j x ↦
      Real.log (energy (lam j) (u j x) (gradient (u j) x))
    (∀ j, IsEigenfunction (u j) (lam j) ∧ 0 < lam j ∧ IsMorse (u j) ∧
      ZeroIsRegular (u j) ∧ (criticalSet (u j)).encard ≤ N ∧
      (∫ x, V j x ∂riemannianVolume g) = 0) →
    ∀ (v : M → ℝ) (G : ∀ x : M, TangentSpace model x),
      Measurable v →
      @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (G x : TangentBundle model M)) →
      MemLp (fun x ↦ ‖G x‖) (3 / 2) (riemannianVolume g) →
      Tendsto (fun j ↦ eLpNorm (V j - v) 1 (riemannianVolume g)) atTop (𝓝 0) →
      Tendsto (fun j ↦ eLpNorm (V j - v) 3 (riemannianVolume g)) atTop (𝓝 0) →
      (∀ X : ∀ x : M, TangentSpace model x,
        @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
          (fun x ↦ (X x : TangentBundle model M)) →
        MemLp (fun x ↦ ‖X x‖) 3 (riemannianVolume g) →
        Tendsto (fun j ↦ ∫ x, inner ℝ (gradient (V j) x) (X x) ∂riemannianVolume g)
          atTop (𝓝 (∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g))) →
      Integrable v (riemannianVolume g) ∧ (∫ x, v x ∂riemannianVolume g) = 0 ∧
      ∀ L : ℝ, 0 < L →
        IntegrableOn (fun x ↦ ‖G x‖ ^ 2) {x | |v x| ≤ L} (riemannianVolume g) ∧
        (∫ x in {x | |v x| ≤ L}, ‖G x‖ ^ 2 ∂riemannianVolume g) ≤
          2 * (4 * Real.pi * (N : ℝ) +
            2 * ∫ x, |gaussianCurvature x| ∂riemannianVolume g) * L := by
  let _globalTruncatedMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  intro hdata v G hv hG hG32 hlim1 hlim3 hweak
  let μ := riemannianVolume g
  let V : ℕ → M → ℝ := fun j x ↦
    Real.log (energy (lam j) (u j x) (gradient (u j) x))
  have hV (j : ℕ) : ContMDiff model 𝓘(ℝ, ℝ) ∞ (V j) :=
    log_energy_contMDiff (u j) (hdata j).1.1 (hdata j).2.1 (hdata j).2.2.2.1
  have hi (j : ℕ) : Integrable (V j) μ :=
    (hV j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint : Integrable v μ := by
    obtain ⟨j, hj⟩ := ((tendsto_order.1 hlim1).2 1 zero_lt_one).exists
    have hd : MemLp (V j - v) 1 μ := hj.trans (by norm_num)
    have heq : v = V j - (V j - v) := by abel
    rw [heq]
    exact (hi j).sub (memLp_one_iff_integrable.mp hd)
  have hmean : (∫ x, v x ∂μ) = 0 := by
    have hc : Tendsto (fun j ↦ ∫ x, V j x ∂μ) atTop (𝓝 0) := by
      simpa only [show ∀ j, (∫ x, V j x ∂μ) = 0 from fun j ↦ (hdata j).2.2.2.2.2]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
    exact tendsto_nhds_unique
      (tendsto_integral_of_L1' v (Eventually.of_forall hi) hlim1) hc
  refine ⟨hint, hmean, ?_⟩
  obtain ⟨A, _hA, hbound⟩ := (exists_uniform_normalized_logEnergy_lp_bounds g N).1
    (3 / 2) (by norm_num) (by norm_num)
  have hbound' (j : ℕ) : eLpNorm (fun x ↦ ‖gradient (V j) x‖) (3 / 2) μ ≤
      ENNReal.ofReal A := by
    obtain ⟨_, hLp, hGA, hAB⟩ := hbound (u j) (lam j) (hdata j).1
      (hdata j).2.1 (hdata j).2.2.1 (hdata j).2.2.2.1
      (hdata j).2.2.2.2.1 (hdata j).2.2.2.2.2
    norm_num [ENNReal.ofReal_div_of_pos] at hLp hGA hAB
    rw [← ofReal_lpNorm hLp]
    exact ENNReal.ofReal_le_ofReal (hGA.trans hAB)
  apply surface_truncated_energy_of_strong_weak_limit g V v (fun j ↦ gradient (V j)) G
    (fun j ↦ (hV j).continuous.measurable) hv
    (fun j ↦ (gradient_contMDiff (V j) (hV j)).continuous.measurable)
    hG hG32 hlim3 ⟨A, hbound'⟩ hweak
    (2 * (4 * Real.pi * (N : ℝ) + 2 * ∫ x, |gaussianCurvature x| ∂μ))
    (by positivity)
  intro j L hL
  exact smooth_logEnergy_closed_sublevel_bound g (u j) (lam j) (hdata j).1
    (hdata j).2.1 (hdata j).2.2.1 (hdata j).2.2.2.1
    N (hdata j).2.2.2.2.1 L hL

end CriticalPoint
