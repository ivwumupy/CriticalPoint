module

public import CriticalPoint.Asymptotics.WavelengthEnergyIdentity
public import CriticalPoint.Geometry.LogEnergyLaplacianBound
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import Mathlib.Tactic

/-! The rescaled lower Laplacian bound (6.2), uniformly in the regularization. -/

public section
open Bundle Filter Metric Set
open scoped Manifold ContDiff Topology

namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- On each fixed disk the Euclidean Laplacians of the regularized logarithms are
eventually bounded below by `-(1+δ)` for every positive δ, simultaneously for all ε. -/
theorem eventually_laplacian_regularizedLogEnergy_ge (R δ : ℝ) (hδ : 0 < δ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ j in atTop, ∀ ε > 0, ∀ x ∈ closedBall (0 : Plane) R,
      -(1 + δ) ≤ Laplacian.laplacian
        (regularizedLogEnergy (s.u j) (s.lam j) ε ∘ s.chart j) x := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (gaussianCurvature_contMDiff (M := M)).continuous.continuousOn
  let t := min 1 (δ / 3)
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have hpoly : (1 + t) * (1 + t) ≤ 1 + δ := by
    have ht₁ : t ≤ 1 := min_le_left ..
    have htδ : t ≤ δ / 3 := min_le_right ..
    nlinarith [mul_le_mul_of_nonneg_left ht₁ ht.le]
  filter_upwards [s.domains R, s.scalar_laplacian, s.eigenvalue_limit.eventually_gt_atTop 0,
    s.eigenvalue_limit.eventually_ge_atTop (2 * B / t),
    Metric.tendstoUniformlyOn_iff.mp (s.factor_limit R) t ht] with j hdom hL hlam hlarge hρ
  intro ε hε x hx
  rw [hL _ (regularizedLogEnergy_contMDiff _ (s.eigen j).1 _ _ hlam.le hε) x (hdom hx)]
  let K := |gaussianCurvature (s.chart j x)|
  have hK : K ≤ B := hB _ (mem_univ _)
  have hKlam : 2 * K / s.lam j ≤ t := by
    apply (div_le_iff₀ hlam).mpr
    linarith [(div_le_iff₀ ht).mp hlarge, mul_comm (s.lam j) t]
  have hρx := hρ x hx
  rw [Real.dist_eq] at hρx
  have hρb : s.ρ j x ≤ 1 + t := by linarith [(abs_lt.mp hρx).1]
  have hlow := regularizedLogEnergy_laplacian_ge g (s.u j) (s.lam j) ε hlam.le hε
    (finite_of_encard_le_coe (s.count j)) (s.eigen j) (s.chart j x)
  calc
    -(1 + δ) ≤ -(s.ρ j x * (1 + 2 * K / s.lam j)) := by
      apply neg_le_neg
      exact (mul_le_mul hρb (by linarith : 1 + 2 * K / s.lam j ≤ 1 + t)
        (by dsimp [K]; positivity) (by positivity)).trans hpoly
    _ = (s.ρ j x / s.lam j) * (-s.lam j - 2 * K) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (div_nonneg (s.factor_pos j x).le hlam.le)

/-- The bound (6.2) for the normalized planar energy itself, with an arbitrary
positive regularization in the rescaled variables. -/
theorem eventually_laplacian_log_rescaledEnergy_ge (R δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ ε > 0, ∀ x ∈ closedBall (0 : Plane) R,
      -(1 + δ) ≤ Laplacian.laplacian (fun y ↦ Real.log (s.rescaled j y ^ 2 +
        ‖fderiv ℝ (s.rescaled j) y‖ ^ 2 / s.ρ j y + ε)) x := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  filter_upwards [s.eventually_laplacian_regularizedLogEnergy_ge R δ hδ,
    s.eventually_rescaled_energy, s.domains R, s.eigenvalue_limit.eventually_gt_atTop 0]
    with j hΔ hE hdom hlam
  intro ε hε x hx
  let k := s.scale j ^ 2 / s.lam j
  have hk : 0 < k := div_pos (sq_pos_of_pos (s.scale_pos j)) hlam
  let f := regularizedLogEnergy (s.u j) (s.lam j) (ε / k)
  have hs := regularizedLogEnergy_contMDiff _ (s.eigen j).1 _ _ hlam.le (div_pos hε hk)
  have hc : ContDiffAt ℝ 2 (f ∘ s.chart j) x :=
    (((hs.comp_contMDiffOn (s.chart j).contMDiffOn).contDiffOn x (hdom hx)).contDiffAt
      ((s.chart j).open_source.mem_nhds (hdom hx))).of_le (by simp)
  have heq : (fun y ↦ Real.log (s.rescaled j y ^ 2 +
      ‖fderiv ℝ (s.rescaled j) y‖ ^ 2 / s.ρ j y + ε)) =ᶠ[𝓝 x]
        (fun _ ↦ Real.log k) + (f ∘ s.chart j) := by
    filter_upwards [(s.chart j).open_source.mem_nhds (hdom hx)] with y hy
    rw [hE y hy]
    let a := energy (s.lam j) (s.u j (s.chart j y)) (gradient (s.u j) (s.chart j y))
    have ha : 0 ≤ a := by dsimp [a, energy]; positivity
    change Real.log (k * a + ε) = Real.log k + Real.log (a + ε / k)
    rw [← Real.log_mul hk.ne' (by positivity : 0 < a + ε / k).ne']
    congr 1
    field_simp
  rw [(InnerProductSpace.laplacian_congr_nhds heq).self_of_nhds,
    contDiffAt_const.laplacian_add hc, InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add]
  exact hΔ (ε / k) (div_pos hε hk) x hx

end CriticalPoint.SphereWavelengthSequence
