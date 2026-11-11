module

public import CriticalPoint.Geometry.EnergyFluxDivergence
public import CriticalPoint.Geometry.LogLaplacian
public import CriticalPoint.Geometry.RegularizedLogEnergyEstimates
public import CriticalPoint.Geometry.GreenIdentity
import CriticalPoint.Geometry.FiniteCriticalLorentzianBound
import CriticalPoint.Geometry.SingularLogEnergyBounds
import CriticalPoint.Geometry.RiemannianVolumePositive
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import CriticalPoint.Geometry.LaplacianSmoothness
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import Mathlib.Tactic

/-! The regularized logarithmic energy inequality in Gu–Yau, Proposition 6.4. -/

public section

open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

section
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- Clearing denominators in the logarithmic Laplacian leaves two nonnegative squares.
This identity holds even at a critical point. -/
theorem regularizedLogEnergy_laplacian_identity (u : M → ℝ) (lam eps : ℝ)
    (hu : IsEigenfunction u lam) (hlam : 0 ≤ lam) (heps : 0 < eps) (x : M) :
    let E := fun y ↦ energy lam (u y) (gradient u y)
    let D := E x + eps
    let X := gradient u x
    let Y := gradient E x
    D ^ 2 * ‖X‖ ^ 2 * (laplacian (regularizedLogEnergy u lam eps) x + lam) =
      2 * gaussianCurvature x * D * ‖X‖ ^ 4 +
        lam * ‖u x • Y - D • X‖ ^ 2 + eps * ‖Y‖ ^ 2 := by
  let E := fun y ↦ energy lam (u y) (gradient u y)
  let D := E x + eps
  let X := gradient u x
  let Y := gradient E x
  let A := fun y ↦ ‖gradient u y‖ ^ 2
  let d := LinearMap.det (hessian u x).toLinearMap
  have hE := energy_contMDiff u hu.1 lam
  have hpos (y : M) : 0 < E y + eps := by dsimp [E, energy]; positivity
  have hgrad : gradient (fun y ↦ E y + eps) = gradient E := by
    funext y
    apply congrArg (InnerProductSpace.toDual ℝ (TangentSpace model y)).symm
    change mvfderiv model (fun y ↦ E y + eps) y = mvfderiv model E y
    rw [mvfderiv_fun_add (hE.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const, add_zero]
  have hΔ := laplacian_log (fun y ↦ E y + eps) (hE.add contMDiff_const) hpos x
  have hL : laplacian (fun y ↦ E y + eps) x = laplacian E x := by
    unfold laplacian hessian
    rw [hgrad]
  rw [hL, hgrad, laplacian_energy_of_isEigenfunction u lam hu x] at hΔ
  change laplacian (regularizedLogEnergy u lam eps) x =
    D⁻¹ * (2 * gaussianCurvature x * ‖X‖ ^ 2 - 4 * d) - (D⁻¹)^2 * ‖Y‖^2 at hΔ
  have hY : Y = gradient A x + (2 * (lam * u x)) • X := by
    have h₁ := gradient_energy u hu.1 lam x
    have h₀ := gradient_energy u hu.1 0 x
    simp only [energy, zero_mul, add_zero, zero_smul] at h₀
    change Y = _ at h₁
    change gradient A x = _ at h₀
    rw [h₀, h₁, smul_add, smul_smul]
  have hpair : inner ℝ Y (gradient A x) = -4 * d * ‖X‖^2 :=
    energy_gradient_pairing u lam hu x
  have hYY := congrArg (inner ℝ Y) hY
  rw [real_inner_self_eq_norm_sq, inner_add_right, real_inner_smul_right, hpair] at hYY
  have hD : D = ‖X‖ ^ 2 + lam * u x ^ 2 + eps := rfl
  change D ^ 2 * ‖X‖ ^ 2 * (_ + lam) =
    2 * gaussianCurvature x * D * ‖X‖ ^ 4 + lam * ‖u x • Y - D • X‖ ^ 2 + eps * ‖Y‖ ^ 2
  rw [hΔ, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  have hn : D ≠ 0 := (hpos x).ne'
  field_simp [hn]
  linear_combination ‖Y‖ ^ 2 * hD - D * hYY

end

/-- The pointwise bound for the smooth regularizations, uniform in ε. -/
theorem regularizedLogEnergy_laplacian_ge (g : SmoothMetric M)
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (u : M → ℝ) (lam eps : ℝ) (hlam : 0 ≤ lam) (heps : 0 < eps)
    (hcrit : (criticalSet u).Finite) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsEigenfunction u lam → ∀ x, -lam - 2 * |gaussianCurvature x| ≤
      laplacian (regularizedLogEnergy u lam eps) x := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hu
  let V := regularizedLogEnergy u lam eps
  have hc := regularizedLogEnergy_contMDiff u hu.1 lam eps hlam heps
  have hclosed : IsClosed {x : M | -lam - 2 * |gaussianCurvature x| ≤ laplacian V x} :=
    isClosed_le (continuous_const.sub (continuous_const.mul
      (gaussianCurvature_contMDiff (M := M)).continuous.abs)) (laplacian_contMDiff V hc).continuous
  suffices hd : Dense {x : M | -lam - 2 * |gaussianCurvature x| ≤ laplacian V x} by
    intro x
    change x ∈ {y : M | -lam - 2 * |gaussianCurvature y| ≤ laplacian V y}
    simpa only [hclosed.closure_eq] using hd x
  apply Measure.dense_of_ae (μ := riemannianVolume g)
  filter_upwards [hcrit.countable.ae_notMem (riemannianVolume g)] with x hx
  let D := energy lam (u x) (gradient u x) + eps
  let X := gradient u x
  let Y := gradient (fun y ↦ energy lam (u y) (gradient u y)) x
  have hX : 0 < ‖X‖ := norm_pos_iff.mpr (fun hz ↦ hx ((gradient_eq_zero_iff u x).mp hz))
  have hD : ‖X‖ ^ 2 ≤ D := by
    dsimp [D, X, energy]
    linarith [mul_nonneg hlam (sq_nonneg (u x))]
  have hDpos : 0 < D := lt_of_lt_of_le (sq_pos_of_pos hX) hD
  have hid := regularizedLogEnergy_laplacian_identity u lam eps hu hlam heps x
  change D ^ 2 * ‖X‖ ^ 2 * (laplacian V x + lam) =
    2 * gaussianCurvature x * D * ‖X‖ ^ 4 +
      lam * ‖u x • Y - D • X‖ ^ 2 + eps * ‖Y‖ ^ 2 at hid
  have hk : -(2 * |gaussianCurvature x| * D) ≤ 2 * gaussianCurvature x * ‖X‖ ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hD (abs_nonneg (gaussianCurvature x))
    have h₂ := mul_le_mul_of_nonneg_right (neg_abs_le (gaussianCurvature x)) (sq_nonneg ‖X‖)
    linarith
  have hk' := mul_le_mul_of_nonneg_right hk (show 0 ≤ D * ‖X‖ ^ 2 by positivity)
  change -lam - 2 * |gaussianCurvature x| ≤ laplacian V x
  apply le_of_mul_le_mul_left (a := D ^ 2 * ‖X‖ ^ 2) _ (by positivity)
  nlinarith only [hid, hk', mul_nonneg hlam (sq_nonneg ‖u x • Y - D • X‖),
    mul_nonneg heps.le (sq_nonneg ‖Y‖)]

/-- Distributional lower bound for the logarithmic energy of a positive-eigenvalue
eigenfunction with finitely many critical points (Proposition 6.4). -/
theorem logEnergy_distributional_laplacian_ge [CompactSpace M] [T2Space M]
    [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric M) (u φ : M → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hcrit : (criticalSet u).Finite) (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ)
    (hφpos : ∀ x, 0 ≤ φ x) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsEigenfunction u lam →
    (∫ x, φ x * (-lam - 2 * |gaussianCurvature x|) ∂riemannianVolume g) ≤
      ∫ x, Real.log (energy lam (u x) (gradient u x)) * laplacian φ x ∂riemannianVolume g := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hu
  let μ := riemannianVolume g
  let E := fun y ↦ energy lam (u y) (gradient u y)
  let v := fun y ↦ Real.log (E y)
  let eps (n : ℕ) := 1 / ((n : ℝ) + 1)
  let V (n : ℕ) := regularizedLogEnergy u lam (eps n)
  have heps (n : ℕ) : 0 < eps n := by dsimp [eps]; positivity
  have hc (n : ℕ) := regularizedLogEnergy_contMDiff u hu.1 lam (eps n) hlam.le (heps n)
  have hΔφ := (laplacian_contMDiff φ hφ).continuous
  obtain ⟨C, hC, hweight⟩ := exists_uniform_finite_critical_regularized_lorentzian_bound
    g (criticalSet u).ncard
  have hN : (criticalSet u).encard ≤ (criticalSet u).ncard := hcrit.cast_ncard_eq.ge
  have hint : Integrable v μ := (integrable_logEnergy_of_regularized_lorentzian_bounds
    g C hC u lam hu hlam hcrit (hweight u lam hu hlam.le hN)).1
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hΔφ.continuousOn
  have hpos : ∀ᵐ x ∂μ, 0 < E x := by
    filter_upwards [hcrit.countable.ae_notMem μ] with x hx
    exact (energy_pos_iff hlam).mpr (.inl fun h ↦ hx ((gradient_eq_zero_iff u x).mp h))
  have hlim : Tendsto (fun n ↦ ∫ x, V n x * laplacian φ x ∂μ) atTop
      (𝓝 (∫ x, v x * laplacian φ x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ (|v x| + |V 0 x|) * B)
    · intro n
      exact ((hc n).continuous.mul hΔφ).aestronglyMeasurable
    · have h₀ : Integrable (V 0) μ := (hc 0).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      exact (hint.abs.add h₀.abs).mul_const B
    · intro n
      filter_upwards [hpos] with x hx
      have hlo : v x ≤ V n x := Real.log_le_log hx (le_add_of_nonneg_right (heps n).le)
      have hhi : V n x ≤ V 0 x := by
        apply Real.log_le_log (show 0 < E x + eps n by linarith [heps n])
        apply add_le_add_right
        dsimp [eps]
        exact one_div_le_one_div_of_le (by norm_num) (by simp)
      rw [norm_mul]
      apply mul_le_mul _ (hB x (mem_univ x)) (norm_nonneg _) (by positivity)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [neg_abs_le (v x), le_abs_self (V 0 x),
        abs_nonneg (v x), abs_nonneg (V 0 x)]
    · filter_upwards [hpos] with x hx
      have hε : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h := (Real.continuousAt_log hx.ne').tendsto.comp
        (show Tendsto (fun n ↦ E x + eps n) atTop (𝓝 (E x)) by
          simpa only [add_zero] using tendsto_const_nhds.add hε)
      exact h.mul_const _
  apply ge_of_tendsto' hlim
  intro n
  have h₁ := integral_gradient_pairing_eq_neg_laplacian g φ (V n) hφ (hc n)
  have h₂ := integral_gradient_pairing_eq_neg_laplacian g (V n) φ (hc n) hφ
  have heq : (∫ x, φ x * laplacian (V n) x ∂μ) = ∫ x, V n x * laplacian φ x ∂μ := by
    have hs : (∫ x, inner ℝ (gradient φ x) (gradient (V n) x) ∂μ) =
        ∫ x, inner ℝ (gradient (V n) x) (gradient φ x) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm ..)
    exact neg_injective (h₁.2.2.symm.trans (hs.trans h₂.2.2))
  rw [← heq]
  apply integral_mono _ h₁.2.1 (fun x ↦ mul_le_mul_of_nonneg_left
    (regularizedLogEnergy_laplacian_ge g u lam (eps n) hlam.le (heps n) hcrit hu x) (hφpos x))
  exact (hφ.continuous.mul (continuous_const.sub (continuous_const.mul
    (gaussianCurvature_contMDiff (M := M)).continuous.abs))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end CriticalPoint
