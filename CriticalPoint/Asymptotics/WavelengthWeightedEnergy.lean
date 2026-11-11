module

public import CriticalPoint.Asymptotics.WavelengthEnergyUpperBound
public import CriticalPoint.Geometry.WavelengthVolume
public import CriticalPoint.Geometry.FiniteCriticalEnergyEstimate
import CriticalPoint.Geometry.WeightedEnergyIntegrability
import Mathlib.Tactic

/-! Proposition 6.2 in the energy variable, with a smooth bounded primitive. -/

public section
open Bundle Filter Metric Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The bounded-critical hypothesis controls arbitrary increasing smooth primitives
of the normalized energy. The same constant applies on every wavelength disk. -/
theorem exists_uniform_weighted_energy_disk :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, ∀ᶠ j in atTop, ∀ (F : ℝ → ℝ) (c : ℝ),
      ContDiff ℝ ∞ F → F 0 = 0 → 0 ≤ c →
      (∀ t ≥ 0, 0 ≤ F t ∧ F t ≤ c ∧ 0 ≤ deriv F t) →
      let W := fun x ↦ s.ρ j x * deriv F (s.rescaledEnergy j x) *
        (‖fderiv ℝ (s.rescaledEnergy j) x‖ ^ 2 / ‖fderiv ℝ (s.rescaled j) x‖ ^ 2)
      IntegrableOn W (ball 0 R) ∧ (∫ x in ball 0 R, W x) ≤ K * c := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolume g
  let K := 4 * Real.pi * (s.N : ℝ) + 2 * ∫ x : M, |gaussianCurvature x| ∂μ
  refine ⟨K, add_nonneg (by positivity) (mul_nonneg (by norm_num)
    (integral_nonneg fun _ ↦ abs_nonneg _)), fun R ↦ ?_⟩
  filter_upwards [s.eventually_norm_fderiv_pullback_sq, s.eventually_integral_wavelength_disk R,
    s.eventually_rescaled_energy, s.eigenvalue_limit.eventually_gt_atTop 0, s.domains R]
    with j hder hvol henergy hlam hdom
  intro F c hF hF₀ hc hFc W
  let Φ := s.chart j
  let u := s.u j
  let k := s.scale j ^ 2 / s.lam j
  let E (y : M) := energy (s.lam j) (u y) (gradient u y)
  let G (t : ℝ) := F (k * t)
  let Q (x : M) := deriv G (E x) * (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2)
  have hk : 0 < k := div_pos (sq_pos_of_pos (s.scale_pos j)) hlam
  have hE := energy_contMDiff u (s.eigen j).1 (s.lam j)
  have hEn (x : M) : 0 ≤ k * E x := by dsimp [E, energy]; positivity
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_const.mul contDiff_id)
  have hGd (t : ℝ) : deriv G t = deriv F (k * t) * k := by
    have hd := (hF.differentiable (by simp) _).hasDerivAt.comp t ((hasDerivAt_id t).const_mul k)
    simpa only [G, Function.comp_def, id_eq, mul_one] using hd.deriv
  have hQi : Integrable Q μ := integrable_weighted_energyGradient_quotient g u (s.eigen j).1
    (s.lam j) (deriv G ∘ E) ((hG.continuous_deriv (by simp)).comp hE.continuous)
  have hQn (x : M) : 0 ≤ Q x := by
    dsimp only [Q]
    rw [hGd]
    exact mul_nonneg (mul_nonneg (hFc _ (hEn x)).2.2 hk.le)
      (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hm := hvol Q hQi.integrableOn.aestronglyMeasurable
  have heq : W =ᵐ[volume.restrict (ball (0 : Plane) R)]
      fun x ↦ (s.ρ j x / s.lam j) * Q (Φ x) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with x hx
    have hx' : x ∈ Φ.source := hdom (ball_subset_closedBall hx)
    have hj (y : Plane) (hy : y ∈ Φ.source) : s.rescaledEnergy j y = k * E (Φ y) :=
      henergy y hy
    have hEs := ((hE.comp_contMDiffOn Φ.contMDiffOn).contDiffOn x hx').contDiffAt
      (Φ.open_source.mem_nhds hx')
    have hus := (((s.eigen j).1.comp_contMDiffOn Φ.contMDiffOn).contDiffOn x hx').contDiffAt
      (Φ.open_source.mem_nhds hx')
    have hEeq : s.rescaledEnergy j =ᶠ[𝓝 x] fun y ↦ k * (E ∘ Φ) y :=
      Filter.mem_of_superset (Φ.open_source.mem_nhds hx') (fun _ hy ↦ hj _ hy)
    have hdE := hEeq.fderiv_eq (𝕜 := ℝ)
    rw [((hEs.differentiableAt (by simp)).hasFDerivAt.const_mul k).fderiv] at hdE
    have hdu : fderiv ℝ (s.rescaled j) x = s.scale j • fderiv ℝ (u ∘ Φ) x :=
      ((hus.differentiableAt (by simp)).hasFDerivAt.const_mul (s.scale j)).fderiv
    dsimp only [W, Q]
    rw [hj x hx', hdE, hdu, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hder E hE x hx',
      hder u (s.eigen j).1 x hx', hGd]
    by_cases hu : ‖gradient u (Φ x)‖ = 0
    · dsimp only [Φ] at hu ⊢
      simp [hu]
    · dsimp only [k, Φ]
      field_simp [hu, (s.scale_pos j).ne', hlam.ne', (s.factor_pos j x).ne']
  refine ⟨(hm.2.mp hQi.integrableOn).congr heq.symm, ?_⟩
  calc
    _ = ∫ x in (s.chart j) '' ball 0 R, Q x ∂μ := (integral_congr_ae heq).trans hm.1.symm
    _ ≤ ∫ x, Q x ∂μ := setIntegral_le_integral hQi (Eventually.of_forall hQn)
    _ ≤ _ := integral_weighted_energy_le_of_finite_criticalSet g u (s.lam j)
      (s.eigen j) s.N (s.count j) G hG (by simpa [G] using hF₀) c hc
      (fun x ↦ ⟨(hFc _ (hEn x)).1, (hFc _ (hEn x)).2.1⟩)

end CriticalPoint.SphereWavelengthSequence
