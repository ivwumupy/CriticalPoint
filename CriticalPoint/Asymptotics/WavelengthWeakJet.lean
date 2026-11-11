module

public import CriticalPoint.Asymptotics.WavelengthLimitEquation
public import CriticalPoint.Analysis.LocalEllipticSystemWeakJetBound
import CriticalPoint.Analysis.SmoothL2WeakJet
import Mathlib.Tactic

/-! Uniform interior weak jets for the wavelength rescalings in Proposition 6.5. -/

public section
open Set Filter Metric MeasureTheory Bundle
open scoped ContDiff Manifold Topology

namespace CriticalPoint

/-- Green's identity on a disk, with the test supported in its interior. -/
theorem wavelength_disk_green {a : Plane} {R : ℝ} {u : Plane → ℝ}
    (hu : ∀ x ∈ closedBall a R, ContDiffAt ℝ ∞ u x)
    (ψ : TestFunction (⟨ball a R, isOpen_ball⟩ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    (∫ x in ball a R, inner ℝ (_root_.gradient u x) (_root_.gradient (ψ : Plane → ℝ) x)) =
    -(∫ x in ball a R, Laplacian.laplacian u x * ψ x) := by
  let b := stdOrthonormalBasis ℝ Plane
  let D (v x : Plane) := fderiv ℝ u x v
  let dψ (v x : Plane) := fderiv ℝ (ψ : Plane → ℝ) x v
  let H (v x : Plane) := fderiv ℝ (D v) x v
  have hd (v x : Plane) (hx : x ∈ closedBall a R) : ContDiffAt ℝ ∞ (D v) x :=
    ((hu x hx).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hH (v x : Plane) (hx : x ∈ closedBall a R) : ContDiffAt ℝ ∞ (H v) x :=
    ((hd v x hx).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hL (v : Plane) : IntegrableOn (fun x ↦ D v x * dψ v x) (ball a R) := by
    apply IntegrableOn.mono_set (t := closedBall a R) _ ball_subset_closedBall
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall ..)
    exact (fun x hx ↦ (hd v x hx).continuousAt.continuousWithinAt.mul
      (((ψ.contDiff.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := v))).continuousAt.continuousWithinAt))
  have hR (v : Plane) : IntegrableOn (fun x ↦ H v x * ψ x) (ball a R) := by
    apply IntegrableOn.mono_set (t := closedBall a R) _ ball_subset_closedBall
    exact ((show ContinuousOn (H v) (closedBall a R) from fun x hx ↦
      (hH v x hx).continuousAt.continuousWithinAt).mul ψ.continuous.continuousOn)
        |>.integrableOn_compact (isCompact_closedBall ..)
  have hpair (x : Plane) : inner ℝ (_root_.gradient u x) (_root_.gradient (ψ : Plane → ℝ) x) =
      ∑ i, D (b i) x * dψ (b i) x := by
    rw [← b.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    have h (f : Plane → ℝ) : inner ℝ (_root_.gradient f x) (b i) = fderiv ℝ f x (b i) :=
      InnerProductSpace.toDual_symm_apply
    exact congrArg₂ (· * ·) (h u) ((real_inner_comm ..).trans (h ψ))
  have hΔ (x : Plane) (hx : x ∈ ball a R) :
      Laplacian.laplacian u x * ψ x = ∑ i, H (b i) x * ψ x := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hd' := ((hu x (ball_subset_closedBall hx)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp)
    simp [H, D, iteratedFDeriv_two_apply, fderiv_clm_apply hd' (differentiableAt_const (b i))]
  rw [setIntegral_congr_fun measurableSet_ball hΔ]
  simp_rw [hpair]
  rw [integral_finsetSum _ (fun i _ ↦ hL (b i)),
    integral_finsetSum _ (fun i _ ↦ hR (b i)), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ integral_mul_fderiv_test_on_open
    (U := ⟨ball a R, isOpen_ball⟩) (f := D (b i))
    (fun x hx ↦ (hd _ x (ball_subset_closedBall hx)).contDiffWithinAt) ψ (b i)

namespace SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {g : SmoothMetric M} (s : SphereWavelengthSequence g)

private theorem eventually_factor_jet_bound (R : ℝ) (n : ℕ) :
    ∀ᶠ j in atTop, ∀ k ≤ n, ∀ x ∈ closedBall (0 : Plane) R,
      ‖iteratedFDeriv ℝ k (s.ρ j) x‖ ≤ 2 := by
  have each (k : Fin (n+1)) : ∀ᶠ j in atTop, ∀ x ∈ closedBall (0 : Plane) R,
      ‖iteratedFDeriv ℝ k.val (s.ρ j) x‖ ≤ 2 := by
    by_cases hk : k.val = 0
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp (s.factor_limit R) 1 zero_lt_one]
        with j hj x hx
      have h := hj x hx
      rw [Real.dist_eq, abs_lt] at h
      rw [hk, norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (s.factor_pos j x)]
      linarith [h.1]
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp
        (s.factor_jet_limit R k (Nat.pos_of_ne_zero hk)) 1 zero_lt_one] with j hj x hx
      have h := hj x hx
      simpa only [dist_zero_left] using h.le.trans (by norm_num : (1 : ℝ) ≤ 2)
  filter_upwards [eventually_all.mpr each] with j hj k hk
  exact hj ⟨k, Nat.lt_succ_of_le hk⟩

/-- Uniform interior elliptic estimates for the rescaled equation. The bound at any
fixed order depends on the disk and the local energy bound. -/
theorem eventually_weakJet_of_energy_bound
    (hE : ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ x ∈ closedBall (0 : Plane) n,
      s.rescaled j x ^ 2 + (s.ρ j x)⁻¹ * ‖fderiv ℝ (s.rescaled j) x‖ ^ 2 ≤ C)
    (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop, HasL2WeakJet ⟨ball (0 : Plane) r, isOpen_ball⟩
      (n+2) (s.rescaled j) B := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt r
  let U : TopologicalSpace.Opens Plane := ⟨ball (0 : Plane) m, isOpen_ball⟩
  let μ := volume.restrict (U : Set Plane)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (measure_ball_ne_top (μ := volume) (x := (0 : Plane)) (r := (m : ℝ)))
  obtain ⟨C, hC⟩ := hE m
  obtain ⟨A, hA, hgain⟩ := local_elliptic_system_weakJet_bound (I := Unit) n hr hm
    (a := (0 : Plane)) (c := 1) (D := 2) zero_lt_one (by norm_num)
  let K := |C| + 2
  have hK : 0 < K := by dsimp [K]; positivity
  let N := (eLpNorm (fun _ : Plane ↦ K) 2 μ).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  refine ⟨A * (N+N), mul_nonneg hA.le (add_nonneg hN hN), ?_⟩
  filter_upwards [hC, s.eventually_factor_jet_bound m (n+2), s.domains m, s.equation]
    with j he hjet hdom heq
  let u := s.rescaled j
  let G := _root_.gradient u
  have hs : ContDiffOn ℝ ∞ u (s.chart j).source := contDiffOn_const.mul
    (contMDiffOn_iff_contDiffOn.mp ((s.eigen j).1.comp_contMDiffOn (s.chart j).contMDiffOn))
  have hsc (x : Plane) (hx : x ∈ closedBall (0 : Plane) m) : ContDiffAt ℝ ∞ u x :=
    (hs x (hdom hx)).contDiffAt ((s.chart j).open_source.mem_nhds (hdom hx))
  have hreg : ContDiffOn ℝ ∞ u U := hs.mono (ball_subset_closedBall.trans hdom)
  have hpoint (x : Plane) (hx : x ∈ (U : Set Plane)) : ‖u x‖ ≤ K ∧ ‖G x‖ ≤ K := by
    have hx' := ball_subset_closedBall hx
    have h := he x hx'
    have hp := s.factor_pos j x
    have hb := hjet 0 (Nat.zero_le _) x hx'
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos hp] at hb
    have hval : u x ^ 2 ≤ C := by
      change u x ^ 2 + (s.ρ j x)⁻¹ * ‖fderiv ℝ u x‖ ^ 2 ≤ C at h
      linarith [mul_nonneg (inv_pos.mpr hp).le (sq_nonneg ‖fderiv ℝ u x‖)]
    have hgr : ‖fderiv ℝ u x‖ ^ 2 ≤ s.ρ j x * C := by
      have hi := mul_le_mul_of_nonneg_left (show (s.ρ j x)⁻¹ * ‖fderiv ℝ u x‖ ^ 2 ≤ C by
        dsimp only [u]; linarith [sq_nonneg (s.rescaled j x)]) hp.le
      rwa [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at hi
    have hgb := hgr.trans (mul_le_mul_of_nonneg_right hb ((sq_nonneg _).trans hval))
    constructor
    · rw [Real.norm_eq_abs]
      apply (sq_le_sq₀ (abs_nonneg _) hK.le).mp
      rw [sq_abs]
      dsimp [K]
      nlinarith [sq_nonneg (|C|), le_abs_self C, abs_nonneg C]
    · change ‖(InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ u x)‖ ≤ K
      rw [LinearIsometryEquiv.norm_map]
      apply (sq_le_sq₀ (norm_nonneg _) hK.le).mp
      dsimp [K]
      nlinarith [sq_nonneg (|C|), le_abs_self C, abs_nonneg C]
  have bound {F : Type} [NormedAddCommGroup F] (f : Plane → F) (hf : ContinuousOn f U)
      (hb : ∀ x ∈ (U : Set Plane), ‖f x‖ ≤ K) :
      ∃ h : MemLp f 2 μ, ‖h.toLp f‖ ≤ N := by
    have hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ K := (ae_restrict_mem U.isOpen.measurableSet).mono hb
    have h := MemLp.of_bound (hf.aestronglyMeasurable U.isOpen.measurableSet) K hae (p := 2)
    refine ⟨h, ?_⟩
    rw [Lp.norm_toLp]
    apply ENNReal.toReal_mono (memLp_const (p := 2) (μ := μ) K).eLpNorm_lt_top.ne
    exact eLpNorm_mono_ae_real h.aestronglyMeasurable hae
  obtain ⟨hw, hwN⟩ := bound u hreg.continuousOn (fun x hx ↦ (hpoint x hx).1)
  obtain ⟨hG, hGN⟩ := bound G (fun x hx ↦
    ((InnerProductSpace.toDual ℝ Plane).symm.continuous.continuousAt.comp
      ((hsc x (ball_subset_closedBall hx)).continuousAt_fderiv (by simp))).continuousWithinAt)
    (fun x hx ↦ (hpoint x hx).2)
  have hAjet (k : ℕ) : ∀ x : Plane, ‖iteratedFDeriv ℝ k
      (fun _ : Plane ↦ ContinuousLinearMap.id ℝ Plane) x‖ ≤ 2 := by
    intro x
    rcases k with _ | k
    · simp [norm_iteratedFDeriv_zero]
    · simp [iteratedFDeriv_const_of_ne]
  have h := hgain (u := fun _ ↦ u) (G := fun _ ↦ G)
    (F := fun _ _ ↦ 0) (A := fun _ ↦ ContinuousLinearMap.id ℝ Plane)
    (B := fun _ _ _ _ ↦ 0) (Z := fun _ _ ↦ s.ρ j) (H := 0)
    (fun _ ↦ hw) (fun _ ↦ hG) le_rfl (fun _ ↦ HasL2WeakJet.zero U n)
    (fun _ v ψ ↦ by
      have hg (x : Plane) : inner ℝ (G x) v = fderiv ℝ u x v :=
        InnerProductSpace.toDual_symm_apply
      simpa only [hg] using integral_mul_fderiv_test_on_open hreg ψ v) (fun _ ψ ↦ ?_)
    contDiffOn_const (fun _ _ _ ↦ contDiffOn_const)
    (fun _ _ ↦ (s.factor_smooth j).mono (ball_subset_closedBall.trans hdom))
    (fun k _ x _ ↦ hAjet k x) (fun _ _ _ k _ x _ ↦ by simp)
    (fun _ _ k hk x hx ↦ hjet k hk x (ball_subset_closedBall hx))
    (fun x _ v ↦ by simp) ()
  · apply h.mono
    simpa only [Finset.univ_unique, Finset.sum_singleton, add_zero] using
      mul_le_mul_of_nonneg_left (add_le_add hwN hGN) hA.le
  · simp only [ContinuousLinearMap.id_apply, zero_mul, Finset.sum_const_zero, zero_add,
      Finset.univ_unique, Finset.sum_singleton]
    change (∫ x in ball (0 : Plane) m, inner ℝ (_root_.gradient u x)
      (_root_.gradient (ψ : Plane → ℝ) x)) = _
    rw [wavelength_disk_green hsc ψ, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    change -(Laplacian.laplacian u x * ψ x) = s.ρ j x * u x * ψ x
    rw [← neg_mul]
    exact congrArg (· * ψ x) (heq x (hdom (ball_subset_closedBall hx)))

end SphereWavelengthSequence
end CriticalPoint
