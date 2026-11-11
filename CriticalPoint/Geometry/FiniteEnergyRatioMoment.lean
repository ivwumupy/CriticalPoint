module

public import CriticalPoint.Geometry.EnergyRatioMoment
public import CriticalPoint.Geometry.FiniteEnergyRatioDifferential
import CriticalPoint.Geometry.FiniteSingularityDivergence
import CriticalPoint.Geometry.GradientLocal
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# Energy-ratio moments with finitely many critical points

The exact energy-ratio recurrence extends across a finite critical set when
the actual logarithmic-energy gradient is integrable. The vector field used
for integration by parts stays bounded even at energy-zero points. The local
Levi-Civita divergence identity and the finite-singularity divergence theorem
therefore give the same recurrence as Gu–Yau, Theorem 2.5, without regular zero.
-/

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint

private lemma moment_error_pointwise {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (lam a b B : ℝ) (w p q : V)
    (hlam : 0 < lam) (hE : 0 < energy lam a w)
    (_hB : 0 ≤ B) (hb : |b| ≤ B) (k : ℕ) :
    |(lam * a ^ 2 / energy lam a w) ^ k * (a / energy lam a w) *
        inner ℝ w (p - (((k : ℝ) + 1) * b) • q)| ≤
      (‖p‖ + ((k : ℝ) + 1) * B * ‖q‖) / (2 * Real.sqrt lam) := by
  let E := energy lam a w
  let t := lam * a ^ 2 / E
  let c : ℝ := (k : ℝ) + 1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hlam.le (sq_nonneg a)) hE.le
  have ht1 : t ≤ 1 := (div_le_one hE).mpr (le_add_of_nonneg_left (sq_nonneg ‖w‖))
  have htk0 : 0 ≤ t ^ k := pow_nonneg ht0 k
  have htk1 : t ^ k ≤ 1 := pow_le_one₀ ht0 ht1
  have hden : 0 < 2 * Real.sqrt lam := by positivity
  have hFactor : |a| * ‖w‖ / E ≤ 1 / (2 * Real.sqrt lam) := by
    apply (div_le_div_iff₀ hE hden).mpr
    simpa only [one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using
      mixed_term_le_energy hlam.le a w
  have hFactor' : |a / E| * ‖w‖ ≤ 1 / (2 * Real.sqrt lam) := by
    simpa only [abs_div, abs_of_pos (show 0 < E from hE), div_mul_eq_mul_div] using hFactor
  have hNorm : ‖p - (c * b) • q‖ ≤ ‖p‖ + c * B * ‖q‖ := by
    calc
      _ ≤ ‖p‖ + ‖(c * b) • q‖ := norm_sub_le _ _
      _ = ‖p‖ + c * |b| * ‖q‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
      _ ≤ _ := add_le_add_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hc) (norm_nonneg q)) _
  change |t ^ k * (a / E) * inner ℝ w (p - (c * b) • q)| ≤ _
  calc
    _ = t ^ k * |a / E| * |inner ℝ w (p - (c * b) • q)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg htk0]
    _ ≤ t ^ k * |a / E| * (‖w‖ * ‖p - (c * b) • q‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (mul_nonneg htk0 (abs_nonneg _))
    _ = t ^ k * (|a / E| * ‖w‖) * ‖p - (c * b) • q‖ := by ring
    _ ≤ 1 * (1 / (2 * Real.sqrt lam)) * (‖p‖ + c * B * ‖q‖) := by
      exact mul_le_mul (mul_le_mul htk1 hFactor' (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (by norm_num)) hNorm (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [c]; ring


private lemma energyRatio_bounds {V : Type*} [NormedAddCommGroup V]
    (lam a : ℝ) (w : V) (hlam : 0 < lam) :
    0 ≤ lam * a ^ 2 / energy lam a w ∧ lam * a ^ 2 / energy lam a w ≤ 1 := by
  have hE0 : 0 ≤ energy lam a w := by unfold energy; positivity
  refine ⟨div_nonneg (by positivity) hE0, ?_⟩
  by_cases hE : energy lam a w = 0
  · simp [hE]
  · exact (div_le_one (lt_of_le_of_ne hE0 (Ne.symm hE))).mpr
      (le_add_of_nonneg_left (sq_nonneg ‖w‖))

private lemma moment_field_bound {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (lam a b B : ℝ) (w : V) (hlam : 0 < lam)
    (hB : 0 ≤ B) (hb : |b| ≤ B) (k : ℕ) :
    ‖(b * lam ^ k * a ^ (2 * k + 1) * (energy lam a w)⁻¹ ^ (k + 1)) • w‖ ≤
      B / (2 * Real.sqrt lam) := by
  let E := energy lam a w
  let t := lam * a ^ 2 / E
  by_cases hE : E = 0
  · simp [E] at hE
    simp [hE, inv_zero, zero_pow (Nat.succ_ne_zero k)]
    positivity
  · have hEp : 0 < E := lt_of_le_of_ne (by dsimp [E, energy]; positivity) (Ne.symm hE)
    have ht := energyRatio_bounds lam a w hlam
    have htk : 0 ≤ t ^ k := pow_nonneg ht.1 k
    have htk1 : t ^ k ≤ 1 := pow_le_one₀ ht.1 ht.2
    have hfactor : |a / E| * ‖w‖ ≤ 1 / (2 * Real.sqrt lam) := by
      rw [abs_div, abs_of_pos hEp, div_mul_eq_mul_div]
      apply (div_le_div_iff₀ hEp (by positivity : 0 < 2 * Real.sqrt lam)).mpr
      simpa only [one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using
        mixed_term_le_energy hlam.le a w
    have heq : b * lam ^ k * a ^ (2 * k + 1) * E⁻¹ ^ (k + 1) = b * t ^ k * (a / E) := by
      dsimp [t]
      simp only [div_eq_mul_inv, mul_pow, pow_mul, pow_succ]
      ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg htk]
    calc
      _ = |b| * t ^ k * (|a / E| * ‖w‖) := by ring
      _ ≤ B * 1 * (1 / (2 * Real.sqrt lam)) :=
        mul_le_mul (mul_le_mul hb htk1 htk hB) hfactor
          (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity)
      _ = _ := by ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private theorem moment_integrable_data
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hlam : 0 < lam)
    (hS : (criticalSet u).Finite)
    (hlog : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      Integrable (fun x ↦ ‖gradient (fun y ↦ Real.log
        (energy lam (u y) (gradient u y))) x‖) (riemannianVolume g))
    (φ : M → ℝ) (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (k : ℕ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    let v : M → ℝ := fun x ↦ Real.log (E x)
    let t : M → ℝ := fun x ↦ lam * u x ^ 2 / E x
    let F : M → ℝ := fun x ↦ φ x * lam ^ k * u x ^ (2 * k + 1) * (E x)⁻¹ ^ (k + 1)
    let R : M → ℝ := fun x ↦ t x ^ k * (u x / E x) *
      inner ℝ (gradient u x) (gradient φ x - (((k : ℝ) + 1) * φ x) • gradient v x)
    Integrable R (riemannianVolume g) ∧
      (∀ n : ℕ, Integrable (fun x ↦ φ x * t x ^ n) (riemannianVolume g)) ∧
      ∃ B : ℝ, ∀ x, ‖F x • gradient u x‖ ≤ B := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let v : M → ℝ := fun x ↦ Real.log (E x)
  let t : M → ℝ := fun x ↦ lam * u x ^ 2 / E x
  let R : M → ℝ := fun x ↦ t x ^ k * (u x / E x) *
    inner ℝ (gradient u x) (gradient φ x - (((k : ℝ) + 1) * φ x) • gradient v x)
  obtain ⟨B₀, hB₀⟩ := (isCompact_range hφ.continuous.norm).bddAbove
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hφB (x : M) : |φ x| ≤ B :=
    (show |φ x| ≤ B₀ by simpa only [Real.norm_eq_abs] using hB₀ (mem_range_self x)).trans
      (le_max_left _ _)
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu lam
  have hEp (x : M) (hx : x ∉ criticalSet u) : 0 < E x :=
    (energy_pos_iff hlam).mpr (Or.inl fun h ↦ hx ((gradient_eq_zero_iff u x).mp h))
  have htmeas : Measurable t := (measurable_const.mul (hu.continuous.measurable.pow_const 2)).div
    hE.continuous.measurable
  have hRm : Measurable R := by
    apply ContinuousOn.measurable_of_countable_compl (s := (criticalSet u)ᶜ)
    · intro x hx
      have hi := (hE x).inv₀ (hEp x hx).ne'
      have ht : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ t x :=
        (contMDiffAt_const.mul ((hu x).pow 2)).mul hi
      have hv : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ v x :=
        ((Real.contDiffAt_log).mpr (hEp x hx).ne').contMDiffAt.comp x (hE x)
      have hgv := gradient_contMDiffAt v hv
      have hgφ := gradient_contMDiff φ hφ x
      have hgu := gradient_contMDiff u hu x
      have hR : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ R x :=
        ((ht.pow k).mul ((hu x).mul hi)).mul
          (hgu.inner_bundle (hgφ.sub_section
            ((contMDiffAt_const.mul (hφ x)).smul_section hgv)))
      exact hR.continuousAt.continuousWithinAt
    · simpa only [compl_compl] using hS.countable
  have hNorm : Integrable (fun x ↦ ‖gradient φ x‖) (riemannianVolume g) := by
    have hg := gradient_contMDiff φ hφ
    have hc : Continuous (fun x ↦ ‖gradient φ x‖) := by
      simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
        (hg.inner_bundle hg).continuous.sqrt
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBound := (hNorm.add (hlog.const_mul (((k : ℝ) + 1) * B))).div_const (2 * Real.sqrt lam)
  have hR : Integrable R (riemannianVolume g) := by
    apply hBound.mono' hRm.aestronglyMeasurable
    filter_upwards [hS.countable.ae_notMem (riemannianVolume g)] with x hx
    exact moment_error_pointwise lam (u x) (φ x) B (gradient u x) (gradient φ x) (gradient v x)
      hlam (hEp x hx) hB (hφB x) k
  refine ⟨hR, ?_, B / (2 * Real.sqrt lam), ?_⟩
  · intro n
    apply (integrable_const B).mono'
      ((hφ.continuous.measurable.mul (htmeas.pow_const n)).aestronglyMeasurable)
    exact Eventually.of_forall fun x ↦ by
      change ‖φ x * t x ^ n‖ ≤ B
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (energyRatio_bounds lam (u x) (gradient u x) hlam).1 n)]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_one₀ (energyRatio_bounds lam (u x) (gradient u x) hlam).1
          (energyRatio_bounds lam (u x) (gradient u x) hlam).2) (abs_nonneg _)).trans
          (by simpa using hφB x)
  · intro x
    exact moment_field_bound lam (u x) (φ x) B (gradient u x) hlam hB (hφB x) k

/-- The exact Gu–Yau moment recurrence with finite critical set and integrable
logarithmic-energy gradient, allowing zeros of the energy. -/
public theorem integral_energyRatio_moment_recurrence_of_finite_criticalSet
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hlam : 0 < lam) (hS : (criticalSet u).Finite)
    (hlog : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      Integrable (fun x ↦ ‖gradient (fun y ↦ Real.log
        (energy lam (u y) (gradient u y))) x‖) (riemannianVolume g))
    (φ : M → ℝ) (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (k : ℕ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    let v : M → ℝ := fun x ↦ Real.log (E x)
    let t : M → ℝ := fun x ↦ lam * u x ^ 2 / E x
    2 * ((k : ℝ) + 1) * (∫ x, φ x * t x ^ (k + 1) ∂riemannianVolume g) -
        (2 * (k : ℝ) + 1) * (∫ x, φ x * t x ^ k ∂riemannianVolume g) =
      ∫ x, t x ^ k * (u x / E x) *
        inner ℝ (gradient u x) (gradient φ x - (((k : ℝ) + 1) * φ x) • gradient v x)
        ∂riemannianVolume g := by
  classical
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let v : M → ℝ := fun x ↦ Real.log (E x)
  let t : M → ℝ := fun x ↦ lam * u x ^ 2 / E x
  let F : M → ℝ := fun x ↦ φ x * lam ^ k * u x ^ (2 * k + 1) * (E x)⁻¹ ^ (k + 1)
  let R : M → ℝ := fun x ↦ t x ^ k * (u x / E x) *
    inner ℝ (gradient u x) (gradient φ x - (((k : ℝ) + 1) * φ x) • gradient v x)
  let d : M → ℝ := fun x ↦ R x + (2 * (k : ℝ) + 1) * (φ x * t x ^ k) -
    (2 * ((k : ℝ) + 1)) * (φ x * t x ^ (k + 1))
  obtain ⟨hR, hM, hbound⟩ := moment_integrable_data g u lam hu.1 hlam hS hlog φ hφ k
  change Integrable R (riemannianVolume g) at hR
  change ∀ n : ℕ, Integrable (fun x ↦ φ x * t x ^ n) (riemannianVolume g) at hM
  have hd : Integrable d (riemannianVolume g) :=
    (hR.add ((hM k).const_mul _)).sub ((hM (k + 1)).const_mul _)
  have hEp (x : M) (hx : x ∉ hS.toFinset) : 0 < E x := by
    have hx' : x ∉ criticalSet u := by simpa only [Set.Finite.mem_toFinset] using hx
    exact (energy_pos_iff hlam).mpr (Or.inl fun h ↦ hx' ((gradient_eq_zero_iff u x).mp h))
  have hzero := integral_trace_leviCivita_eq_zero_of_finite_singularities g hS.toFinset
    (fun x ↦ F x • gradient u x)
    (fun x hx ↦ energyRatioMomentField_contMDiffAt_of_energy_pos u φ lam k hu.1 hφ x (hEp x hx))
    hbound d hd
    (fun x hx ↦ trace_leviCivita_energyRatioMomentField_of_energy_pos u φ lam k hu hφ x (hEp x hx))
  have hInt : (∫ x, d x ∂riemannianVolume g) =
      (∫ x, R x ∂riemannianVolume g) +
        (2 * (k : ℝ) + 1) * (∫ x, φ x * t x ^ k ∂riemannianVolume g) -
        (2 * ((k : ℝ) + 1)) * (∫ x, φ x * t x ^ (k + 1) ∂riemannianVolume g) := by
    calc
      _ = (∫ x, R x + (2 * (k : ℝ) + 1) * (φ x * t x ^ k) ∂riemannianVolume g) -
          (∫ x, (2 * ((k : ℝ) + 1)) * (φ x * t x ^ (k + 1)) ∂riemannianVolume g) :=
        integral_sub (hR.add ((hM k).const_mul _)) ((hM (k + 1)).const_mul _)
      _ = _ := by
        rw [integral_add hR ((hM k).const_mul (2 * (k : ℝ) + 1)), integral_const_mul,
          integral_const_mul]
  change 2 * ((k : ℝ) + 1) * (∫ x, φ x * t x ^ (k + 1) ∂riemannianVolume g) -
      (2 * (k : ℝ) + 1) * (∫ x, φ x * t x ^ k ∂riemannianVolume g) =
      ∫ x, R x ∂riemannianVolume g
  linarith

/-- The quantitative error estimate survives finite critical singularities under
the same integrable log-gradient hypothesis as the exact recurrence. -/
public theorem abs_integral_energyRatio_moment_error_le_of_finite_criticalSet
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hlam : 0 < lam) (hS : (criticalSet u).Finite)
    (hlog : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      Integrable (fun x ↦ ‖gradient (fun y ↦ Real.log
        (energy lam (u y) (gradient u y))) x‖) (riemannianVolume g))
    (φ : M → ℝ) (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ)
    (B : ℝ) (hB : 0 ≤ B) (hφB : ∀ x, |φ x| ≤ B) (k : ℕ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    let v : M → ℝ := fun x ↦ Real.log (E x)
    let t : M → ℝ := fun x ↦ lam * u x ^ 2 / E x
    |2 * ((k : ℝ) + 1) * (∫ x, φ x * t x ^ (k + 1) ∂riemannianVolume g) -
        (2 * (k : ℝ) + 1) * (∫ x, φ x * t x ^ k ∂riemannianVolume g)| ≤
      ((∫ x, ‖gradient φ x‖ ∂riemannianVolume g) +
        ((k : ℝ) + 1) * B * (∫ x, ‖gradient v x‖ ∂riemannianVolume g)) /
        (2 * Real.sqrt lam) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let v : M → ℝ := fun x ↦ Real.log (E x)
  let t : M → ℝ := fun x ↦ lam * u x ^ 2 / E x
  let R : M → ℝ := fun x ↦ t x ^ k * (u x / E x) *
    inner ℝ (gradient u x) (gradient φ x - (((k : ℝ) + 1) * φ x) • gradient v x)
  have hR := (moment_integrable_data g u lam hu.1 hlam hS hlog φ hφ k).1
  have hNorm : Integrable (fun x ↦ ‖gradient φ x‖) (riemannianVolume g) := by
    have hg := gradient_contMDiff φ hφ
    have hc : Continuous (fun x ↦ ‖gradient φ x‖) := by
      simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
        (hg.inner_bundle hg).continuous.sqrt
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBound := (hNorm.add (hlog.const_mul (((k : ℝ) + 1) * B))).div_const (2 * Real.sqrt lam)
  have hpoint : ∀ᵐ x ∂riemannianVolume g, |R x| ≤
      (‖gradient φ x‖ + ((k : ℝ) + 1) * B * ‖gradient v x‖) / (2 * Real.sqrt lam) := by
    filter_upwards [hS.countable.ae_notMem (riemannianVolume g)] with x hx
    have hE : 0 < E x :=
      (energy_pos_iff hlam).mpr (Or.inl fun h ↦ hx ((gradient_eq_zero_iff u x).mp h))
    exact moment_error_pointwise lam (u x) (φ x) B (gradient u x) (gradient φ x) (gradient v x)
      hlam hE hB (hφB x) k
  change |2 * ((k : ℝ) + 1) * (∫ x, φ x * t x ^ (k + 1) ∂riemannianVolume g) -
      (2 * (k : ℝ) + 1) * (∫ x, φ x * t x ^ k ∂riemannianVolume g)| ≤ _
  rw [integral_energyRatio_moment_recurrence_of_finite_criticalSet g u lam hu hlam hS hlog φ hφ k]
  change |∫ x, R x ∂riemannianVolume g| ≤ _
  calc
    _ ≤ ∫ x, |R x| ∂riemannianVolume g := abs_integral_le_integral_abs
    _ ≤ ∫ x, (‖gradient φ x‖ + ((k : ℝ) + 1) * B * ‖gradient v x‖) /
          (2 * Real.sqrt lam) ∂riemannianVolume g := integral_mono_ae hR.abs hBound hpoint
    _ = _ := by
      rw [integral_div, integral_add hNorm (hlog.const_mul _), integral_const_mul]

end CriticalPoint
