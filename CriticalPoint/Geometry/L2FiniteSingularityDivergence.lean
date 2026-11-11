module

public import CriticalPoint.Geometry.FiniteSingularityDivergence
import CriticalPoint.Geometry.ChartCutoffL2
import CriticalPoint.Geometry.ConnectionCoordinates
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import CriticalPoint.Geometry.Gradient
import CriticalPoint.Geometry.Energy
import CriticalPoint.Analysis.L2ShrinkingPairing
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic

/-!
# L² tangent fields across finite singular sets

On a compact smooth Borel surface, an actual tangent field smooth outside a
finite set and square integrable in the given metric has total divergence zero
whenever its classical divergence has an integrable extension. No boundedness
of the field or vanishing-flux premise is needed.

Smooth chart cutoffs have uniformly bounded gradient L² norms. Their derivative
supports eventually avoid every point other than the center, so Hölder and
absolute continuity of the fixed field's L² mass make all cutoff errors vanish.
The finite cutoff product rule reduces the result to the smooth divergence
theorem; dominated convergence removes the scalar cutoffs.

This extends the finite-singularity Stokes step used in Gu–Yau, Section 3,
to fields with possible energy-zero singularities. Tensor weak divergence is
assembled separately using the endomorphism product rule.
-/

public section

open Bundle Filter Function MeasureTheory Set Metric TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
attribute [local instance] connectionCoordinatesMetricC1

section Differential
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem fs_trace_smul (χ : M → ℝ)
    (X : ∀ x : M, TangentSpace model x) {x : M}
    (hχ : MDifferentiableAt model 𝓘(ℝ, ℝ) χ x)
    (hX : MDifferentiableAt model model.tangent
      (fun y ↦ (X y : TangentBundle model M)) x) :
    LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M (fun y ↦ χ y • X y) x).toLinearMap =
      χ x * LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap +
        mvfderiv model χ x (X x) := by
  change LinearMap.trace ℝ (TangentSpace model x)
    (CovariantDerivative.leviCivitaConnection model M (χ • X) x).toLinearMap = _
  rw [(CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.leibniz hX hχ]
  change LinearMap.trace ℝ (TangentSpace model x)
      (χ x • (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap +
        (mvfderiv model χ x).toLinearMap.smulRight (X x)) = _
  simp only [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
  rfl

end Differential

private theorem fs_cutoff_contMDiff (S : Set M) (Φ : M → ℝ)
    (hΦ : ContMDiff model 𝓘(ℝ, ℝ) ∞ Φ)
    (hzero : ∀ p ∈ S, Φ =ᶠ[𝓝 p] 0)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) x) :
    ContMDiff model model.tangent ∞
      (fun y ↦ ((Φ y • X y : TangentSpace model y) : TangentBundle model M)) := by
  intro x
  by_cases hx : x ∈ S
  · have h0 : ContMDiffAt model model.tangent ∞
        (fun y ↦ ((0 : TangentSpace model y) : TangentBundle model M)) x :=
      contMDiffAt_zeroSection ℝ (TangentSpace model)
    apply h0.congr_of_eventuallyEq
    filter_upwards [hzero x hx] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy, zero_smul]
  · exact (hΦ x).smul_section (hX x hx)

omit [IsManifold model ∞ M] in
private theorem fs_mvfderiv_cutoff (S : Finset M) (χ : M → M → ℝ)
    (hχ : ∀ p ∈ S, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ p)) (x : M)
    (v : TangentSpace model x) :
    mvfderiv model (fun y ↦ 1 - ∑ p ∈ S, χ p y) x v =
      -(∑ p ∈ S, mvfderiv model (χ p) x v) := by
  have hs : ContMDiff model 𝓘(ℝ, ℝ) ∞ (∑ p ∈ S, χ p) :=
    by simpa only [← Finset.sum_apply] using contMDiff_finsetSum hχ
  have hd : mvfderiv model (∑ p ∈ S, χ p) x = ∑ p ∈ S, mvfderiv model (χ p) x := by
    change mfderiv model 𝓘(ℝ, ℝ) (∑ p ∈ S, χ p) x =
      ∑ p ∈ S, mfderiv model 𝓘(ℝ, ℝ) (χ p) x
    exact (HasMFDerivAt.sum fun p hp ↦ ((hχ p hp x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have heq : (fun y ↦ 1 - ∑ p ∈ S, χ p y) = (fun _ : M ↦ (1 : ℝ)) - ∑ p ∈ S, χ p := by
    funext y
    simp only [Pi.sub_apply, Finset.sum_apply]
  rw [heq, mvfderiv_sub mdifferentiableAt_const (hs.mdifferentiable (by simp) x),
    mvfderiv_const, hd]
  simp only [zero_sub, neg_apply, sum_apply]

section Global
variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private theorem fs_finite_cutoff_balance (g : SmoothMetric M)
    (S : Finset M) (χ : M → M → ℝ)
    (hχ : ∀ p ∈ S, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ p))
    (X : ∀ x : M, TangentSpace model x)
    (hX : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) x)
    (d : M → ℝ) (hd : Integrable d (riemannianVolume g))
    (hdiv : letI _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ x ∉ S, LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap = d x)
    (hzero : ∀ p ∈ S, (fun y ↦ 1 - ∑ q ∈ S, χ q y) =ᶠ[𝓝 p] 0)
    (B : ℝ) (hbound : ∀ x, |1 - ∑ p ∈ S, χ p x| ≤ B)
    (hPair : ∀ p ∈ S, Integrable (fun x ↦ mvfderiv model (χ p) x (X x))
      (riemannianVolume g)) :
    (∫ x, (1 - ∑ p ∈ S, χ p x) * d x ∂riemannianVolume g) =
      ∑ p ∈ S, ∫ x, mvfderiv model (χ p) x (X x) ∂riemannianVolume g := by
  let _identityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let Φ : M → ℝ := fun x ↦ 1 - ∑ p ∈ S, χ p x
  have hΦ : ContMDiff model 𝓘(ℝ, ℝ) ∞ Φ :=
    contMDiff_const.sub (contMDiff_finsetSum hχ)
  have hZ : ContMDiff model model.tangent ∞
      (fun x ↦ ((Φ x • X x : TangentSpace model x) : TangentBundle model M)) :=
    fs_cutoff_contMDiff (S : Set M) Φ hΦ hzero X hX
  have hzeroInt := (integral_trace_leviCivita_eq_zero g (fun x ↦ Φ x • X x) hZ).2
  have hΦd : Integrable (fun x ↦ Φ x * d x) (riemannianVolume g) :=
    hd.bdd_mul hΦ.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbound x)
  have heq : (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ Φ y • X y) x).toLinearMap) =ᵐ[riemannianVolume g]
      (fun x ↦ Φ x * d x - ∑ p ∈ S, mvfderiv model (χ p) x (X x)) := by
    filter_upwards [S.finite_toSet.countable.ae_notMem (riemannianVolume g)] with x hx
    rw [fs_trace_smul Φ X (hΦ.mdifferentiable (by simp) x)
      ((hX x hx).mdifferentiableAt (by simp)), hdiv x hx]
    change Φ x * d x + mvfderiv model (fun y ↦ 1 - ∑ p ∈ S, χ p y) x (X x) = _
    rw [fs_mvfderiv_cutoff S χ hχ x (X x)]
    rfl
  have hI : (∫ x, Φ x * d x - ∑ p ∈ S, mvfderiv model (χ p) x (X x)
      ∂riemannianVolume g) = 0 :=
    (integral_congr_ae heq.symm).trans hzeroInt
  rw [integral_sub hΦd (integrable_finsetSum S hPair), integral_finsetSum S hPair] at hI
  exact sub_eq_zero.mp hI


private theorem cutoff_pairing_integrable (g : SmoothMetric M)
    (S : Finset M) (Z : ∀ x : M, TangentSpace model x)
    (hZ : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (Z y : TangentBundle model M)) x)
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hL : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; MemLp (fun x ↦ ‖Z x‖) 2 (riemannianVolume g))
    (hχL : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      MemLp (fun x ↦ ‖gradient χ x‖) 2 (riemannianVolume g)) :
    Integrable (fun x ↦ mvfderiv model χ x (Z x)) (riemannianVolume g) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hmeas : Measurable (fun x ↦ mvfderiv model χ x (Z x)) := by
    apply ContinuousOn.measurable_of_countable_compl (s := (S : Set M)ᶜ)
    · intro x hx
      have h := ((gradient_contMDiff χ hχ x).inner_bundle (hZ x hx)).continuousAt
      have heq : (fun y ↦ inner ℝ (gradient χ y) (Z y)) =
          (fun y ↦ mvfderiv model χ y (Z y)) := by
        funext y
        exact InnerProductSpace.toDual_symm_apply
      rw [heq] at h
      exact h.continuousWithinAt
    · simpa only [compl_compl] using S.finite_toSet.countable
  apply (hL.integrable_mul hχL).mono' hmeas.aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ by
    have h : inner ℝ (gradient χ x) (Z x) = mvfderiv model χ x (Z x) :=
      InnerProductSpace.toDual_symm_apply
    rw [← h]
    exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)

private theorem cutoff_pairing_tendsto_zero (g : SmoothMetric M)
    (S : Finset M) (Z : ∀ x : M, TangentSpace model x)
    (_hZ : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (Z y : TangentBundle model M)) x)
    (χ : ℕ → M → ℝ) (hχ : ∀ n, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ n))
    (hL : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; MemLp (fun x ↦ ‖Z x‖) 2 (riemannianVolume g))
    (hχL : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ n, MemLp (fun x ↦ ‖gradient (χ n) x‖) 2 (riemannianVolume g))
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hbound : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ n, eLpNorm (fun x ↦ ‖gradient (χ n) x‖) 2 (riemannianVolume g) ≤ C)
    (hvanish : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ᵐ x ∂riemannianVolume g, ∀ᶠ n in atTop, gradient (χ n) x = 0) :
    Tendsto (fun n ↦ ∫ x, mvfderiv model (χ n) x (Z x) ∂riemannianVolume g)
      atTop (𝓝 0) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let F : M → ℝ := fun x ↦ ‖Z x‖
  let G : ℕ → M → ℝ := fun n x ↦ ‖gradient (χ n) x‖
  have hGcont (n : ℕ) : Continuous (G n) := by
    have h := ((gradient_contMDiff (χ n) (hχ n)).inner_bundle
      (gradient_contMDiff (χ n) (hχ n))).continuous.sqrt
    simpa only [← norm_eq_sqrt_real_inner] using h
  have hzero := tendsto_integral_mul_of_l2_shrinking_support hL hχL hC hbound
    (s := fun n ↦ Function.support (G n))
    (fun n ↦ ((hGcont n).isOpen_preimage _ isOpen_ne).measurableSet)
    (fun n x hx ↦ notMem_support.mp hx)
    (by
      filter_upwards [hvanish] with x hx
      filter_upwards [hx] with n hn
      simp only [G, hn, norm_zero, Function.mem_support, ne_eq, not_true_eq_false, not_false_eq_true])
  apply squeeze_zero_norm _ hzero
  intro n
  apply norm_integral_le_of_norm_le (hL.integrable_mul (hχL n))
  exact Eventually.of_forall fun x ↦ by
    have h : inner ℝ (gradient (χ n) x) (Z x) = mvfderiv model (χ n) x (Z x) :=
      InnerProductSpace.toDual_symm_apply
    rw [← h]
    exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)

private theorem integral_trace_leviCivita_eq_zero_of_l2_cutoff_sequence
    (g : SmoothMetric M) (S : Finset M)
    (Z : ∀ x : M, TangentSpace model x)
    (hZ : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (Z y : TangentBundle model M)) x)
    (hL : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; MemLp (fun x ↦ ‖Z x‖) 2 (riemannianVolume g))
    (d : M → ℝ) (hd : Integrable d (riemannianVolume g))
    (hdiv : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ x ∉ S, LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M Z x).toLinearMap = d x)
    (χ : M → ℕ → M → ℝ)
    (hχ : ∀ p ∈ S, ∀ n, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ p n))
    (hbound : ∀ p ∈ S, ∀ n x, |χ p n x| ≤ 1)
    (hzero : ∀ p ∈ S, ∀ᶠ n in atTop,
      (fun x ↦ 1 - ∑ q ∈ S, χ q n x) =ᶠ[𝓝 p] 0)
    (haway : ∀ x ∉ S, ∀ p ∈ S, ∀ᶠ n in atTop, χ p n x = 0)
    (hχL : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ p ∈ S, ∀ n, MemLp (fun x ↦ ‖gradient (χ p n) x‖) 2 (riemannianVolume g))
    (hχLB : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ p ∈ S, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ n, eLpNorm (fun x ↦ ‖gradient (χ p n) x‖) 2 (riemannianVolume g) ≤ C)
    (hgradvanish : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ p ∈ S, ∀ᵐ x ∂riemannianVolume g,
        ∀ᶠ n in atTop, gradient (χ p n) x = 0) :
    (∫ x, d x ∂riemannianVolume g) = 0 := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let μ := riemannianVolume g
  let Φ : ℕ → M → ℝ := fun n x ↦ 1 - ∑ p ∈ S, χ p n x
  have hΦ (n : ℕ) : ContMDiff model 𝓘(ℝ, ℝ) ∞ (Φ n) :=
    contMDiff_const.sub (contMDiff_finsetSum (fun p hp ↦ hχ p hp n))
  have hΦb (n : ℕ) (x : M) : |Φ n x| ≤ 1 + (S.card : ℝ) := by
    calc
      |Φ n x| ≤ |(1 : ℝ)| + |∑ p ∈ S, χ p n x| := abs_sub _ _
      _ ≤ 1 + ∑ _p ∈ S, (1 : ℝ) := by
        simp only [abs_one]
        exact add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun p hp ↦ hbound p hp n x))) _
      _ = _ := by simp
  have hlim : Tendsto (fun n ↦ ∫ x, Φ n x * d x ∂μ) atTop
      (𝓝 (∫ x, d x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x ↦ (1 + (S.card : ℝ)) * ‖d x‖)
    · intro n
      exact (hΦ n).continuous.aestronglyMeasurable.mul hd.aestronglyMeasurable
    · exact hd.norm.const_mul _
    · intro n
      exact Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hΦb n x) (norm_nonneg _)
    · filter_upwards [S.finite_toSet.countable.ae_notMem μ] with x hx
      have heq : (fun n ↦ Φ n x * d x) =ᶠ[atTop] fun _ ↦ d x := by
        filter_upwards [(eventually_all_finset S).mpr (haway x hx)] with n hn
        simp only [Φ, Finset.sum_eq_zero (fun p hp ↦ hn p hp), sub_zero, one_mul]
      exact tendsto_const_nhds.congr' heq.symm
  have hPair (p : M) (hp : p ∈ S) (n : ℕ) :=
    cutoff_pairing_integrable g S Z hZ (χ p n) (hχ p hp n) hL (hχL p hp n)
  have hPairLim (p : M) (hp : p ∈ S) :
      Tendsto (fun n ↦ ∫ x, mvfderiv model (χ p n) x (Z x) ∂μ) atTop (𝓝 0) := by
    obtain ⟨C, hC, hCB⟩ := hχLB p hp
    exact cutoff_pairing_tendsto_zero g S Z hZ (χ p) (hχ p hp) hL
      (hχL p hp) C hC hCB (hgradvanish p hp)
  have heq : (fun n ↦ ∫ x, Φ n x * d x ∂μ) =ᶠ[atTop]
      (fun n ↦ ∑ p ∈ S, ∫ x, mvfderiv model (χ p n) x (Z x) ∂μ) := by
    filter_upwards [(eventually_all_finset S).mpr hzero] with n hn
    exact fs_finite_cutoff_balance g S (fun p ↦ χ p n) (fun p hp ↦ hχ p hp n)
      Z hZ d hd hdiv hn (1 + (S.card : ℝ)) (hΦb n) (fun p hp ↦ hPair p hp n)
  have hsum := tendsto_finsetSum S hPairLim
  simp only [Finset.sum_const_zero] at hsum
  exact tendsto_nhds_unique hlim (hsum.congr' heq.symm)

/-- A square-integrable tangent field smooth off finitely many points has zero
integral of any integrable extension of its actual Levi-Civita divergence. -/
theorem integral_trace_leviCivita_eq_zero_of_finite_singularities_l2
    (g : SmoothMetric M) (S : Finset M)
    (Z : ∀ x : M, TangentSpace model x)
    (hZ : ∀ x ∉ S, ContMDiffAt model model.tangent ∞
      (fun y ↦ (Z y : TangentBundle model M)) x)
    (hL : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; MemLp (fun x ↦ ‖Z x‖) 2 (riemannianVolume g))
    (d : M → ℝ) (hd : Integrable d (riemannianVolume g))
    (hdiv : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ x ∉ S, LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M Z x).toLinearMap = d x) :
    (∫ x, d x ∂riemannianVolume g) = 0 := by
  classical
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  choose χ C hC hχ h01 hone hχL hχB haway using fun p ↦ exists_chart_cutoff_l2_sequence g p
  apply integral_trace_leviCivita_eq_zero_of_l2_cutoff_sequence g S Z hZ hL d hd hdiv χ
    (fun p _ ↦ hχ p) (fun p _ n x ↦ by rw [abs_of_nonneg (h01 p n x).1]; exact (h01 p n x).2)
    ?_ ?_ (fun p _ ↦ hχL p) (fun p _ ↦ ⟨C p, hC p, hχB p⟩) ?_
  · intro p hp
    have hother (q : M) (_hq : q ∈ S) :
        ∀ᶠ n in atTop, q ≠ p → χ q n =ᶠ[𝓝 p] 0 := by
      by_cases hqp : q = p
      · exact Eventually.of_forall fun _ hn ↦ (hn hqp).elim
      · exact (haway q p (Ne.symm hqp)).mono fun _ hn _ ↦ hn
    filter_upwards [(eventually_all_finset S).mpr hother] with n hn
    have hother' (q : M) (_hq : q ∈ S) :
        ∀ᶠ x in 𝓝 p, q ≠ p → χ q n x = 0 := by
      by_cases hqp : q = p
      · exact Eventually.of_forall fun _ hh ↦ (hh hqp).elim
      · exact (hn q _hq hqp).mono fun _ hh _ ↦ hh
    filter_upwards [hone p n, (eventually_all_finset S).mpr hother'] with x hx hxs
    change 1 - ∑ q ∈ S, χ q n x = 0
    rw [Finset.sum_eq_single p]
    · simp only [Pi.one_apply] at hx
      simp only [hx, sub_self]
    · intro q hq hqp
      exact hxs q hq hqp
    · exact fun hh ↦ (hh hp).elim
  · intro x hx p hp
    exact (haway p x (fun heq ↦ hx (heq ▸ hp))).mono fun _ hn ↦ hn.self_of_nhds
  · intro p _hp
    filter_upwards [show ∀ᵐ x ∂riemannianVolume g, x ≠ p from (Set.countable_singleton p).ae_notMem (riemannianVolume g)] with x hx
    filter_upwards [haway p x hx] with n hn
    have hf : mfderiv model 𝓘(ℝ, ℝ) (χ p n) x = 0 := by
      rw [hn.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))]
      change _ ∘L mfderiv model 𝓘(ℝ, ℝ) (fun _ : M ↦ (0 : ℝ)) x = 0
      rw [mfderiv_const]
      exact ContinuousLinearMap.comp_zero _
    apply (gradient_eq_zero_iff (χ p n) x).mpr
    exact hf

end Global

end CriticalPoint
