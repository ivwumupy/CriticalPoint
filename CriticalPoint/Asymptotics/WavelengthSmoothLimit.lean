module

public import CriticalPoint.Asymptotics.WavelengthWeakJet
import CriticalPoint.Analysis.WeakJetLimit
import CriticalPoint.Analysis.WeakJetC2Convergence
import Mathlib.Tactic

/-! Elliptic compactness for the normalized wavelength sequence (Proposition 6.5). -/

public section
open Filter Metric Set MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

namespace CriticalPoint.SphereWavelengthSequence

private theorem disk_L2_convergence {v : ℕ → Plane → ℝ} {U : Plane → ℝ} {R : ℝ}
    (hm : ∀ᶠ j in atTop, AEStronglyMeasurable (v j - U) (volume.restrict (ball 0 R)))
    (hc : TendstoUniformlyOn v U atTop (closedBall 0 R)) :
    Tendsto (fun j ↦ eLpNorm (v j - U) 2 (volume.restrict (ball 0 R))) atTop (𝓝 0) := by
  let μ : Measure Plane := volume.restrict (ball 0 R)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let c (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hc' : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hnorm : Tendsto (fun n ↦ eLpNorm (fun _ : Plane ↦ c n) 2 μ) atTop (𝓝 0) := by
    simp_rw [eLpNorm_const' _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    have h := ENNReal.Tendsto.mul_const (b := μ univ ^ (1 / (2 : ℝ≥0∞).toReal))
      (tendsto_zero_iff_enorm_tendsto_zero.mp hc') (Or.inr (by finiteness))
    simpa only [zero_mul] using h
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.mp hnorm ε hε).exists
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc (c n) (hpos n), hm] with j hj hjm
  apply le_trans _ hn
  apply eLpNorm_mono_ae hjm
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (measurableSet_ball (x := 0) (ε := R))]
    with x hx
  simpa only [Pi.sub_apply, ← dist_eq_norm, dist_comm (v j x), Real.norm_of_nonneg (hpos n).le]
    using (hj x (ball_subset_closedBall hx)).le

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- Locally bounded wavelength energies give a single subsequence converging through order
two to a smooth planar Helmholtz solution with unit energy on the unit disk. -/
theorem exists_smooth_helmholtz_limit_of_energy_bound
    (hE : ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ x ∈ closedBall (0 : Plane) n,
      s.rescaled j x ^ 2 + (s.ρ j x)⁻¹ * ‖fderiv ℝ (s.rescaled j) x‖ ^ 2 ≤ C) :
    ∃ (φ : ℕ → ℕ) (U : Plane → ℝ), StrictMono φ ∧ ContDiff ℝ ∞ U ∧
      (∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) U atTop K) ∧
      (∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
        (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k U) atTop K) ∧
      (∀ x, -Laplacian.laplacian U x = U x) ∧
      (∫ x in ball (0 : Plane) 1, U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2) = 1 := by
  classical
  obtain ⟨φ, U, hφ, hU, hv⟩ := s.exists_uniform_limit_of_energy_bound hE
  let D (R : ℝ) : TopologicalSpace.Opens Plane := ⟨ball 0 R, isOpen_ball⟩
  have hu (R : ℝ) : MemLp U 2 (volume.restrict (ball 0 R)) := by
    let μ := volume.restrict (ball (0 : Plane) R)
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) R).exists_bound_of_continuousOn
      hU.continuousOn
    apply MemLp.of_bound (μ := μ) hU.aestronglyMeasurable C
    exact (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ hC x (ball_subset_closedBall hx)
  have hL (R : ℝ) := disk_L2_convergence (v := s.rescaled ∘ φ) (U := U) (R := R) (by
    let : Bundle.RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    filter_upwards [hφ.tendsto_atTop.eventually (s.domains R)] with j hj
    have hs : ContinuousOn (s.rescaled (φ j)) (ball 0 R) :=
      (continuousOn_const.mul ((s.eigen (φ j)).1.continuous.comp_continuousOn
        (s.chart (φ j)).contMDiffOn.continuousOn)).mono (ball_subset_closedBall.trans hj)
    exact (hs.sub hU.continuousOn).aestronglyMeasurable measurableSet_ball)
    (hv _ (isCompact_closedBall (0 : Plane) R))
  have hj (R : ℝ) (hr : 0 < R) (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ HasL2WeakJet (D R) n U B ∧
      ∀ᶠ j in atTop, HasL2WeakJet (D R) n (s.rescaled (φ j)) B := by
    obtain ⟨B, hb, h⟩ := s.eventually_weakJet_of_energy_bound hE n hr
    have h' : ∀ᶠ j in atTop, HasL2WeakJet (D R) n (s.rescaled (φ j)) B :=
      (hφ.tendsto_atTop.eventually h).mono fun _ hh ↦ hh.down (by omega)
    exact ⟨B, hb, hasL2WeakJet_of_tendsto_eLpNorm (D R) n (hu R) h' (hL R), h'⟩
  have hsmooth : ContDiff ℝ ∞ U := by
    rw [contDiff_iff_contDiffAt]
    intro x
    let R := ‖x‖ + 1
    have hr : 0 < R := by dsimp [R]; positivity
    have hx : x ∈ D R := by change dist x 0 < ‖x‖ + 1; simp
    apply (contDiffOn_of_continuousOn_of_all_weakJets (D R) hU.continuousOn ?_ x hx).contDiffAt
      ((D R).isOpen.mem_nhds hx)
    intro n
    obtain ⟨C, _, h, _⟩ := hj R hr n
    exact ⟨C, h⟩
  have htwo (K : Set Plane) (hK : IsCompact K) : ∀ k ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k U) atTop K := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Plane)
    let a := max 1 r
    let R := a + 1
    have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    have haR : a < R := by dsimp [R]; linarith
    obtain ⟨B, hB, hB₀, hBj⟩ := hj R (ha.trans haR) 6
    let w (j : ℕ) := if closedBall 0 R ⊆ (s.chart (φ j)).source then s.rescaled (φ j) else 0
    have hw : ∀ᶠ j in atTop, w j = s.rescaled (φ j) :=
      (hφ.tendsto_atTop.eventually (s.domains R)).mono fun j hj ↦ by simp [w, hj]
    have hws (j : ℕ) : ContDiffOn ℝ ∞ (w j) (ball 0 R) := by
      classical
      dsimp only [w]
      split
      next h =>
        let : Bundle.RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
        exact (contDiffOn_const.mul
          ((s.eigen (φ j)).1.comp_contMDiffOn (s.chart (φ j)).contMDiffOn).contDiffOn).mono
            (ball_subset_closedBall.trans h)
      next => exact contDiffOn_const
    have hwb : ∀ᶠ j in atTop, HasL2WeakJet (D R) 6 (w j) B := by
      filter_upwards [hw, hBj] with j h h' using h ▸ h'
    have hwL : Tendsto (fun j ↦ eLpNorm (w j - U) 2 (volume.restrict (ball 0 R))) atTop (𝓝 0) :=
      (hL R).congr' (hw.mono fun j h ↦ by simp only [h, Function.comp_apply])
    have ht := tendstoUniformlyOn_twoJets_of_L2_tendsto_uniform_weakJet ha haR hB
        hws hsmooth.contDiffOn hB₀ hwb hwL
    intro k hk
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hw, Metric.tendstoUniformlyOn_iff.mp (ht k hk) ε hε] with j h hh x hx
    rw [← h]
    exact hh x ((hr.trans (closedBall_subset_closedBall (le_max_right ..))) hx)
  refine ⟨φ, U, hφ, hsmooth, hv, htwo, ?_, ?_⟩
  · exact s.helmholtz_of_limit hφ.tendsto_atTop
      (fun x ↦ (hv _ (isCompact_singleton (x := x))).tendsto_at (mem_singleton x))
      (fun x ↦ (htwo _ (isCompact_singleton (x := x)) 2 le_rfl).tendsto_at (mem_singleton x))
  · apply s.unit_energy_of_limit hφ.tendsto_atTop (hsmooth.of_le (by simp))
      (hv _ (isCompact_closedBall _ _))
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (htwo _ (isCompact_closedBall _ _) 1 (by decide)) ε hε] with j h x hx
    have hd := dist_iteratedFDerivWithin_one (𝕜 := ℝ) U (s.rescaled (φ j)) (x := x) (y := x)
      uniqueDiffWithinAt_univ uniqueDiffWithinAt_univ
    simp only [iteratedFDerivWithin_univ, fderivWithin_univ] at hd
    rw [← hd]
    exact h x hx

end CriticalPoint.SphereWavelengthSequence
