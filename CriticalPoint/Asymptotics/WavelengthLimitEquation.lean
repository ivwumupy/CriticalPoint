module

public import CriticalPoint.Asymptotics.SphereWavelengthSequence
import CriticalPoint.Analysis.ExpandingDiskCompactness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Passage to the equation and the unit-disk energy in Proposition 6.5. -/

public section
noncomputable section
open MeasureTheory Filter Metric Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The local energy upper bound of Proposition 6.4 provides locally uniform
compactness of the normalized wavelength functions on the expanding charts. -/
theorem exists_uniform_limit_of_energy_bound
    (hE : ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ x ∈ closedBall (0 : Plane) n,
      s.rescaled j x ^ 2 + (s.ρ j x)⁻¹ * ‖fderiv ℝ (s.rescaled j) x‖ ^ 2 ≤ C) :
    ∃ (φ : ℕ → ℕ) (U : Plane → ℝ), StrictMono φ ∧ Continuous U ∧
      ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) U atTop K := by
  let : Bundle.RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply exists_locallyUniform_subsequence_of_disk_bounds
  intro n
  obtain ⟨C, hC⟩ := hE n
  let L := Real.toNNReal (Real.sqrt (2 * C))
  refine ⟨Real.sqrt C, L, ?_⟩
  filter_upwards [hC, s.domains n, Metric.tendstoUniformlyOn_iff.mp (s.factor_limit n) 1 zero_lt_one]
    with j he hd hρ
  have hgrad (x : Plane) (hx : x ∈ closedBall 0 n) :
      ‖fderiv ℝ (s.rescaled j) x‖₊ ≤ L := by
    have hpos := s.factor_pos j x
    have hupper : s.ρ j x ≤ 2 := by
      have hdiff := hρ x hx
      rw [Real.dist_eq] at hdiff
      linarith [(abs_lt.mp hdiff).1]
    have h1 := he x hx
    have h2 : (s.ρ j x)⁻¹ * ‖fderiv ℝ (s.rescaled j) x‖ ^ 2 ≤ C := by
      linarith [sq_nonneg (s.rescaled j x)]
    have h3 := mul_le_mul_of_nonneg_left h2 hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h3
    have hc : 0 ≤ C :=
      (mul_nonneg (inv_nonneg.mpr hpos.le) (sq_nonneg _)).trans h2
    change ‖fderiv ℝ (s.rescaled j) x‖ ≤ (L : ℝ)
    rw [show (L : ℝ) = Real.sqrt (2 * C) by simp [L]]
    exact Real.le_sqrt_of_sq_le (h3.trans (mul_le_mul_of_nonneg_right hupper hc))
  constructor
  · intro x hx
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (s.factor_pos _ _).le)
      (sq_nonneg _))).trans (he x hx)
  · apply (convex_closedBall (0 : Plane) (n : ℝ)).lipschitzOnWith_of_nnnorm_fderiv_le _ hgrad
    intro x hx
    have hVs : ContDiffOn ℝ ∞ (s.rescaled j) (s.chart j).source :=
      contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp
        ((s.eigen j).1.comp_contMDiffOn (s.chart j).contMDiffOn))
    exact ((hVs x (hd hx)).contDiffAt ((s.chart j).open_source.mem_nhds (hd hx))).differentiableAt (by simp)

private theorem eventually_norm_bound {E : Type*} [NormedAddCommGroup E]
    {V : ℕ → Plane → E} {U : Plane → E} {K : Set Plane} (hK : IsCompact K)
    (hU : ContinuousOn U K) (hlim : TendstoUniformlyOn V U atTop K) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ x ∈ K, ‖V j x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hU
  refine ⟨C + 1, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one] with j hj x hx
  have he := hj x hx
  rw [dist_comm, dist_eq_norm] at he
  exact (norm_le_insert' (V j x) (U x)).trans (by linarith [hC x hx])

/-- Locally uniform convergence of the values and their derivatives preserves (6.1). -/
theorem unit_energy_of_limit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ 1 U)
    (hv : TendstoUniformlyOn (s.rescaled ∘ φ) U atTop (closedBall 0 1))
    (hd : TendstoUniformlyOn (fun j ↦ fderiv ℝ (s.rescaled (φ j))) (fderiv ℝ U)
      atTop (closedBall 0 1)) :
    ∫ x in ball (0 : Plane) 1, U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2 = 1 := by
  let : Bundle.RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let V := s.rescaled ∘ φ
  let E (j : ℕ) (x : Plane) := s.ρ (φ j) x * V j x ^ 2 + ‖fderiv ℝ (V j) x‖ ^ 2
  have hρ := (s.factor_limit 1).seq_tendstoUniformlyOn φ hφ
  obtain ⟨B, hB⟩ := eventually_norm_bound (isCompact_closedBall _ _) hU.continuous.continuousOn hv
  obtain ⟨C, hC⟩ := eventually_norm_bound (isCompact_closedBall _ _)
    (hU.continuous_fderiv (by simp)).continuousOn hd
  obtain ⟨D, hD⟩ := eventually_norm_bound (isCompact_closedBall _ _) continuousOn_const hρ
  let K := (volume : Measure Plane).restrict (ball 0 1)
  have hmem : ∀ᵐ x ∂K, x ∈ closedBall (0 : Plane) 1 :=
    (ae_restrict_mem (μ := (volume : Measure Plane)) measurableSet_ball).mono
      fun _ hx ↦ ball_subset_closedBall hx
  have hE : Tendsto (fun j ↦ ∫ x, E j x ∂K) atTop (𝓝 (∫ x, U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2 ∂K)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ D * B ^ 2 + C ^ 2)
    · filter_upwards [hφ.eventually (s.domains 1)] with j hj
      have hb : ball (0 : Plane) 1 ⊆ (s.chart (φ j)).source := ball_subset_closedBall.trans hj
      have hVs : ContDiffOn ℝ ∞ (V j) (s.chart (φ j)).source :=
        contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp
          ((s.eigen (φ j)).1.comp_contMDiffOn (s.chart (φ j)).contMDiffOn))
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_ball
      intro x hx
      have hVx := (hVs x (hb hx)).contDiffAt ((s.chart (φ j)).open_source.mem_nhds (hb hx))
      exact (((s.factor_smooth (φ j)).continuousOn.mono hb x hx).mul
        (hVx.continuousAt.continuousWithinAt.pow 2)).add
        ((hVx.continuousAt_fderiv (by simp)).norm.continuousWithinAt.pow 2)
    · filter_upwards [hB, hC, hD] with j hb hc hd'
      filter_upwards [hmem] with x hx
      dsimp only [E]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_pow]
        exact mul_le_mul (hd' x hx) (pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2)
          (by positivity) ((norm_nonneg _).trans (hd' x hx))
      · rw [norm_pow, Real.norm_of_nonneg (norm_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hc x hx) 2
    · exact integrableOn_const (C := D * B ^ 2 + C ^ 2)
        (s := ball (0 : Plane) 1) (μ := volume) (by finiteness) (by finiteness)
    · filter_upwards [hmem] with x hx
      simpa [E, V] using ((hρ.tendsto_at hx).mul ((hv.tendsto_at hx).pow 2)).add
        ((hd.tendsto_at hx).norm.pow 2)
  exact tendsto_nhds_unique hE (tendsto_const_nhds.congr'
    ((hφ.eventually s.normalization).mono fun j hj ↦ hj.symm))

/-- Under convergence through order two, the rescaled equation tends to the
planar Helmholtz equation at every point. -/
theorem helmholtz_of_limit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ}
    (hv : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ iteratedFDeriv ℝ 2 (s.rescaled (φ j)) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 U x))) (x : Plane) :
    -Laplacian.laplacian U x = U x := by
  let B := stdOrthonormalBasis ℝ Plane
  have hx : x ∈ closedBall (0 : Plane) ‖x‖ := by simp
  have hρ := ((s.factor_limit ‖x‖).tendsto_at hx).comp hφ
  have hleft : Tendsto (fun j ↦ Laplacian.laplacian (s.rescaled (φ j)) x) atTop
      (𝓝 (Laplacian.laplacian U x)) := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ B]
    apply tendsto_finsetSum
    intro i _
    let v := ![B i, B i]
    have he : Continuous (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Plane) ℝ ↦ A v) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Plane) ℝ v).continuous
    exact (he.tendsto _).comp (hd x)
  have heq : ∀ᶠ j in atTop, -Laplacian.laplacian (s.rescaled (φ j)) x =
      s.ρ (φ j) x * s.rescaled (φ j) x := by
    filter_upwards [hφ.eventually s.equation, hφ.eventually (s.domains ‖x‖)] with j hΔ hj
    exact hΔ x (hj hx)
  have hr := hρ.mul (hv x)
  simpa using tendsto_nhds_unique (hleft.neg.congr' heq) hr

end CriticalPoint.SphereWavelengthSequence
