module

public import CriticalPoint.Asymptotics.WavelengthEnergyUpperBound
public import CriticalPoint.Geometry.WavelengthVolume
public import CriticalPoint.Geometry.FiniteCriticalLorentzianBound
import Mathlib.Tactic

/-! The full weighted Dirichlet estimate in wavelength coordinates, §6.1. -/

@[expose] public noncomputable section
open Bundle Filter Set MeasureTheory Metric
open scoped Manifold ContDiff Topology

namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The regularized integrand in the Lorentzian case of (6.4), before taking the
wavelength limit. Division at a critical point gives zero. -/
def weightedEnergyDensity (j : ℕ) (ε m H : ℝ) (x : Plane) : ℝ :=
  s.ρ j x * ‖fderiv ℝ (s.rescaledEnergy j) x‖ ^ 2 /
    (‖fderiv ℝ (s.rescaled j) x‖ ^ 2 * (s.rescaledEnergy j x + ε) *
      (H ^ 2 + (Real.log (s.rescaledEnergy j x + ε) - m) ^ 2))

private theorem weighted_density_algebra {ρ lam c e ε A B d : ℝ}
    (hρ : ρ ≠ 0) (hl : lam ≠ 0) (hc : c ≠ 0) :
    let k := c ^ 2 / lam
    ρ * (k ^ 2 * (ρ / lam * A)) /
        ((c ^ 2 * (ρ / lam * B)) * (k * e + ε) * d) =
      (ρ / lam) * (A / ((e + ε / k) * B) / d) := by
  dsimp only
  by_cases hb : B = 0
  · simp [hb]
  by_cases hd : d = 0
  · simp [hd]
  have hk : c ^ 2 / lam ≠ 0 := div_ne_zero (pow_ne_zero _ hc) hl
  have heq : c ^ 2 / lam * e + ε = (c ^ 2 / lam) * (e + ε / (c ^ 2 / lam)) := by
    field_simp
  rw [heq]
  by_cases he : e + ε / (c ^ 2 / lam) = 0
  · simp [he]
  field_simp

variable [CompactSpace M] [T2Space M]

/-- The constant in the weighted estimate is independent of the wavelength,
regularization, center, and disk radius. -/
theorem exists_uniform_weightedEnergyDensity_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, ∀ᶠ j in atTop, ∀ ε > 0, ∀ m : ℝ, ∀ H > 0,
      IntegrableOn (s.weightedEnergyDensity j ε m H) (ball 0 R) volume ∧
      (∫ x in ball 0 R, s.weightedEnergyDensity j ε m H x) ≤ K * Real.pi / H := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolume g
  let K := 4 * Real.pi * (s.N : ℝ) + 2 * ∫ x : M, |gaussianCurvature x| ∂μ
  have hK : 0 ≤ K := add_nonneg (by positivity)
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _))
  refine ⟨K + 1, by linarith, fun R ↦ ?_⟩
  filter_upwards [s.eventually_norm_fderiv_pullback_sq, s.eventually_integral_wavelength_disk R,
    s.eventually_rescaled_energy, s.eigenvalue_limit.eventually_gt_atTop 0, s.domains R]
    with j hder hvol henergy hlam hdom
  intro ε hε m H hH
  let k := s.scale j ^ 2 / s.lam j
  have hk : 0 < k := div_pos (sq_pos_of_pos (s.scale_pos j)) hlam
  let E (p : M) := energy (s.lam j) (s.u j p) (gradient (s.u j) p)
  let f := regularizedLogEnergy (s.u j) (s.lam j) (ε / k)
  let W := regularizedLogEnergyGradient (s.u j) (s.lam j) (ε / k)
  let d (p : M) := H ^ 2 + (f p - (m - Real.log k)) ^ 2
  let F (p : M) := W p ^ 2 / d p
  have hε' := div_pos hε hk
  have hf := regularizedLogEnergy_contMDiff _ (s.eigen j).1 _ _ hlam.le hε'
  have hd : Continuous d := continuous_const.add ((hf.continuous.sub continuous_const).pow 2)
  have hden (p : M) : 0 < d p := by dsimp [d]; positivity
  have hw : MemLp W 2 μ := memLp_regularizedLogEnergyGradient g _ (s.eigen j).1 _ _
    hlam.le hε' 2
  have hFin : Integrable F μ := by
    apply (((memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hw).div_const
      (H ^ 2)).mono' (((hw.aestronglyMeasurable.aemeasurable.pow_const 2).div
        hd.measurable.aemeasurable).aestronglyMeasurable)
    filter_upwards [] with p
    change |W p ^ 2 / d p| ≤ W p ^ 2 / H ^ 2
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hden p).le)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hH)
      (le_add_of_nonneg_right (sq_nonneg _))
  have hv := hvol F hFin.integrableOn.aestronglyMeasurable
  have heq (x : Plane) (hx : x ∈ (s.chart j).source) :
      s.weightedEnergyDensity j ε m H x = (s.ρ j x / s.lam j) * F (s.chart j x) := by
    have hE := energy_contMDiff _ (s.eigen j).1 (s.lam j)
    have hdiff (v : M → ℝ) (hs : ContMDiff model 𝓘(ℝ, ℝ) ∞ v) (a : ℝ) :
        ‖fderiv ℝ (fun z ↦ a * v (s.chart j z)) x‖ ^ 2 =
          a ^ 2 * (s.ρ j x / s.lam j * ‖gradient v (s.chart j x)‖ ^ 2) := by
      have h := (((hs.comp_contMDiffOn (s.chart j).contMDiffOn).contDiffOn x hx).contDiffAt
        ((s.chart j).open_source.mem_nhds hx)).differentiableAt (by simp)
      rw [show fderiv ℝ (fun z ↦ a * v (s.chart j z)) x =
        a • fderiv ℝ (v ∘ s.chart j) x from (h.hasFDerivAt.const_mul a).fderiv,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hder v hs x hx]
    have hlocal : s.rescaledEnergy j =ᶠ[𝓝 x] (fun z ↦ k * E (s.chart j z)) := by
      filter_upwards [(s.chart j).open_source.mem_nhds hx] with z hz
      exact henergy z hz
    have hnorm := hdiff E hE k
    rw [← hlocal.fderiv_eq] at hnorm
    have hU : ‖fderiv ℝ (s.rescaled j) x‖ ^ 2 = _ :=
      hdiff (s.u j) (s.eigen j).1 (s.scale j)
    have hpos : 0 < E (s.chart j x) + ε / k := by dsimp [E, energy]; positivity
    have hlog : Real.log (s.rescaledEnergy j x + ε) =
        Real.log k + f (s.chart j x) := by
      rw [hlocal.self_of_nhds]
      change Real.log (k * E (s.chart j x) + ε) = Real.log k + Real.log (E (s.chart j x) + ε/k)
      rw [← Real.log_mul hk.ne' hpos.ne']
      congr 1
      field_simp
    have hshift : Real.log (s.rescaledEnergy j x + ε) - m =
        f (s.chart j x) - (m - Real.log k) := by rw [hlog]; ring
    rw [weightedEnergyDensity, hshift, hnorm, hU, hlocal.self_of_nhds]
    dsimp only [F, W]
    rw [regularizedLogEnergyGradient_sq _ _ _ hlam.le hε']
    exact weighted_density_algebra (s.factor_pos j x).ne' hlam.ne' (s.scale_pos j).ne'
  have hae : s.weightedEnergyDensity j ε m H =ᵐ[volume.restrict (ball 0 R)]
      (fun x ↦ (s.ρ j x / s.lam j) * F (s.chart j x)) :=
    (ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0 : Plane)) (ε := R))).mono
    fun x hx ↦ heq x (hdom (ball_subset_closedBall hx))
  refine ⟨(hv.2.mp hFin.integrableOn).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, ← hv.1]
  apply (setIntegral_le_integral hFin (Eventually.of_forall fun x ↦
    div_nonneg (sq_nonneg _) (hden x).le)).trans
  have hsurface : (∫ x, F x ∂μ) ≤ K * Real.pi / H :=
    integral_regularizedLogEnergyGradient_shifted_le_of_energy_estimate g (s.u j) (s.lam j)
      (s.eigen j) hlam.le K (fun G hG hG₀ c hc hGc ↦
        integral_weighted_energy_le_of_finite_criticalSet g _ _ (s.eigen j) s.N (s.count j)
          G hG hG₀ c hc hGc) (ε/k) hε' H hH (m - Real.log k)
  exact hsurface.trans (by gcongr; linarith)

end CriticalPoint.SphereWavelengthSequence
