module

public import CriticalPoint.Geometry.FiniteCriticalWeightedProjectionDivergence
public import CriticalPoint.Geometry.SingularTensorWeakDivergence
import CriticalPoint.Geometry.EndomorphismScalarDivergence
import CriticalPoint.Geometry.GradientLocal
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic

/-!
# The logarithmic weighted complement across finite critical sets

For a positive-eigenvalue eigenfunction with finite critical set, the actual
weighted complementary projection W satisfies div(log(E) W) = log(E) div(W)
minus twice the complementary projection of div(W), in distributions on the
original surface. The assumptions are the L3 logarithmic-energy guard and the
L3/2 divergence guard. Neither a Morse condition nor regularity of zero occurs.

Away from the critical set the scalar product rule and the classical projection
equation give the identity. The Hilbert–Schmidt norm of W equals the bounded
ratio of gradient norm to square-root energy, so log(E) W belongs to L2.
Hölder bounds its divergence source in L1. The finite-singularity L2 tensor
extension therefore gives the global weak equation without a point defect.
Both test pairings remain integrable, despite possible energy zeros.

Source role: the product identity in Gu–Yau Proposition 4.5, extended to the
finite-critical hypotheses required when strengthening Theorem 1.1.
-/

public section
open Bundle MeasureTheory Filter Set ContinuousLinearMap
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint
namespace FiniteCriticalLogProduct

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem massNorm_smul (g : SmoothMetric M)
    (f : M → ℝ) (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    tracefreeFieldMassNorm g (fun y ↦ f y • A y) x = |f x| * tracefreeFieldMassNorm g A x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only [tracefreeFieldMassNorm]
  simp only [smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem massNorm_complement_of_not_critical (g : SmoothMetric M) (u : M → ℝ)
    (x : M) (hx : x ∉ criticalSet u) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    tracefreeFieldMassNorm g (fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace model y) -
      gradientProjection u y) x = 1 := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let P := ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x
  have hPadj : P.adjoint = P := by
    simp only [P, map_sub, ContinuousLinearMap.adjoint_id, gradientProjection_adjoint]
  have hPcomp : P.comp P = P := by
    dsimp only [P]
    rw [sub_comp, comp_sub, comp_sub, id_comp, id_comp, comp_id,
      gradientProjection_idempotent]
    abel
  have hsq : (∑ i : Fin 2, ‖P (tracefreeBasis g x i)‖ ^ 2) =
      LinearMap.trace ℝ (TangentSpace model x) P.toLinearMap := by
    conv_rhs => rw [← hPcomp]
    rw [LinearMap.trace_eq_sum_inner _ (tracefreeBasis g x)]
    apply Finset.sum_congr rfl
    intro i _
    change ‖P ((tracefreeBasis g x) i)‖ ^ 2 =
      inner ℝ ((tracefreeBasis g x) i) (P (P ((tracefreeBasis g x) i)))
    calc
      _ = inner ℝ (P (tracefreeBasis g x i)) (P (tracefreeBasis g x i)) :=
        (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ (tracefreeBasis g x i) (P.adjoint (P (tracefreeBasis g x i))) :=
        (ContinuousLinearMap.adjoint_inner_right P _ _).symm
      _ = _ := by rw [hPadj]
  have htrace : LinearMap.trace ℝ (TangentSpace model x) P.toLinearMap = 1 := by
    have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
      change Module.finrank ℝ Plane = 2
      simp [Plane]
    change LinearMap.trace ℝ (TangentSpace model x)
      (LinearMap.id - (gradientProjection u x).toLinearMap) = 1
    rw [map_sub, LinearMap.trace_id, hdim, trace_gradientProjection u hx]
    norm_num
  change Real.sqrt (∑ i : Fin 2, ‖P (tracefreeBasis g x i)‖ ^ 2) = 1
  rw [hsq, htrace, Real.sqrt_one]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem massNorm_weighted_complement (g : SmoothMetric M) (u : M → ℝ)
    (lam : ℝ) (x : M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    tracefreeFieldMassNorm g (weightedComplementaryProjection u lam) x =
      ‖gradient u x‖ / Real.sqrt (energy lam (u x) (gradient u x)) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  by_cases hx : x ∈ criticalSet u
  · have hg : gradient u x = 0 := (gradient_eq_zero_iff u x).mpr hx
    simp only [tracefreeFieldMassNorm, weightedComplementaryProjection, hg,
      norm_zero, zero_div, zero_smul, zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, Real.sqrt_zero]
  · change tracefreeFieldMassNorm g (fun y ↦
        (‖gradient u y‖ / Real.sqrt (energy lam (u y) (gradient u y))) •
          (ContinuousLinearMap.id ℝ (TangentSpace model y) - gradientProjection u y)) x = _
    rw [massNorm_smul,
      massNorm_complement_of_not_critical g u x hx, mul_one,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem ratio_le_one (u : M → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    [RiemannianBundle (TangentSpace model : M → Type _)] (x : M) :
    ‖gradient u x‖ / Real.sqrt (energy lam (u x) (gradient u x)) ≤ 1 := by
  by_cases hE : energy lam (u x) (gradient u x) = 0
  · simp only [hE, Real.sqrt_zero, div_zero, zero_le_one]
  · have hE0 : 0 ≤ energy lam (u x) (gradient u x) :=
      add_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))
    apply (div_le_one (Real.sqrt_pos.mpr (lt_of_le_of_ne hE0 (Ne.symm hE)))).mpr
    apply Real.le_sqrt_of_sq_le
    exact le_add_of_nonneg_right (mul_nonneg hlam (sq_nonneg _))

private theorem massNorm_log_complement_memLp (g : SmoothMetric M) (u : M → ℝ)
    (lam : ℝ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ContMDiff model 𝓘(ℝ, ℝ) ∞ u → 0 ≤ lam →
    MemLp (fun x ↦ Real.log (energy lam (u x) (gradient u x))) 3 (riemannianVolume g) →
    MemLp (tracefreeFieldMassNorm g (fun x ↦ Real.log (energy lam (u x) (gradient u x)) •
      weightedComplementaryProjection u lam x)) 2 (riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hu hlam hv
  let v := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  have hE := (energy_contMDiff u hu lam).continuous.measurable
  have hgrad : Measurable (fun x ↦ ‖gradient u x‖) := by
    have h := ((gradient_contMDiff u hu).inner_bundle (gradient_contMDiff u hu)).continuous.sqrt
    simpa only [← norm_eq_sqrt_real_inner] using h.measurable
  have hnorm : tracefreeFieldMassNorm g (fun x ↦ v x • weightedComplementaryProjection u lam x) =
      fun x ↦ |v x| * (‖gradient u x‖ / Real.sqrt (energy lam (u x) (gradient u x))) := by
    funext x
    rw [massNorm_smul, massNorm_weighted_complement]
  rw [hnorm]
  apply (hv.norm.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).mono'
    ((hE.log.norm.mul (hgrad.div hE.sqrt)).aestronglyMeasurable)
  filter_upwards [] with x
  simp only [Pi.mul_apply, Pi.div_apply, Real.norm_eq_abs, abs_mul, abs_abs]
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  exact mul_le_of_le_one_right (abs_nonneg _) (ratio_le_one u lam hlam x)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem complement_apply_norm_le (u : M → ℝ)
    [RiemannianBundle (TangentSpace model : M → Type _)] (x : M) (w : TangentSpace model x) :
    ‖(ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x) w‖ ≤ ‖w‖ := by
  let Q := gradientProjection u x
  have hfix : Q (Q w) = Q w :=
    congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A w)
      (gradientProjection_idempotent u x)
  have hinner : inner ℝ w (Q w) = ‖Q w‖ ^ 2 := by
    calc
      _ = inner ℝ w (Q.adjoint (Q w)) := by rw [gradientProjection_adjoint, hfix]
      _ = inner ℝ (Q w) (Q w) := ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = _ := real_inner_self_eq_norm_sq _
  change ‖w - Q w‖ ≤ ‖w‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, hinner]
  linarith [sq_nonneg ‖Q w‖]

private instance logComplement_three_threeHalves_conjugate :
    ENNReal.HolderConjugate (3 : ℝ≥0∞) (3 / 2) := by
  rw [ENNReal.holderConjugate_iff,
    ENNReal.inv_div (by norm_num) (by norm_num), ← one_div, ← ENNReal.add_div]
  norm_num [ENNReal.div_self]

end FiniteCriticalLogProduct
open FiniteCriticalLogProduct

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- Finite critical points create no defect in the weak divergence of the
logarithmic weighted complementary projection. Only the displayed Lp guards
are needed; the logarithmic energy need not be smooth at its zeros. -/
theorem hasWeakEndomorphismDivergence_logEnergy_weightedComplementaryProjection_of_finite_criticalSet
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsEigenfunction u lam → 0 < lam → (criticalSet u).Finite →
    MemLp (fun x ↦ Real.log (energy lam (u x) (gradient u x))) 3 (riemannianVolume g) →
    MemLp (fun x ↦ ‖endomorphismDivergence (weightedComplementaryProjection u lam) x‖)
      (3 / 2) (riemannianVolume g) →
    let v := fun x ↦ Real.log (energy lam (u x) (gradient u x))
    let W := weightedComplementaryProjection u lam
    let D := endomorphismDivergence W
    let P := fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x
    HasWeakEndomorphismDivergence g (fun x ↦ v x • W x)
      (fun x ↦ v x • D x - (2 : ℝ) • P x (D x)) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hu hlam hS hv hD v W D P
  let U := fun x ↦ v x • W x
  let F := fun x ↦ v x • D x - (2 : ℝ) • P x (D x)
  have hvSmooth (x : M) (hx : x ∉ criticalSet u) :
      ContMDiffAt model 𝓘(ℝ, ℝ) ∞ v x := by
    have hE : 0 < energy lam (u x) (gradient u x) := (energy_pos_iff hlam).mpr
      (Or.inl (fun hzero ↦ hx ((gradient_eq_zero_iff u x).mp hzero)))
    exact ((Real.contDiffAt_log).mpr hE.ne').contMDiffAt.comp x (energy_contMDiff u hu.1 lam x)
  have hW (x : M) (hx : x ∉ criticalSet u) :=
    weightedComplementaryProjection_contMDiffAt_of_not_critical u lam hu.1 hlam hx
  have hU (x : M) (hx : x ∉ criticalSet u) :
      ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
        (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
          (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (U y)) x :=
    (hvSmooth x hx).smul_section (hW x hx)
  have hdiv (x : M) (hx : x ∉ criticalSet u) : endomorphismDivergence U x = F x := by
    have hWadj : (W x).adjoint = W x := by
      simp only [W, weightedComplementaryProjection, map_smul, map_sub,
        ContinuousLinearMap.adjoint_id, gradientProjection_adjoint]
    have hPD := complementary_divergence_weightedComplementaryProjection_of_not_critical
      u lam hu hlam hx
    have hWgrad : W x (gradient v x) = -(2 : ℝ) • P x (D x) := by
      change _ = -(2 : ℝ) • ((ContinuousLinearMap.id ℝ (TangentSpace model x) -
        gradientProjection u x) (D x))
      rw [hPD]
      change (‖gradient u x‖ / Real.sqrt (energy lam (u x) (gradient u x))) •
        P x (gradient v x) = _
      rw [smul_smul]
      congr 1
      ring
    dsimp only [U]
    rw [endomorphismDivergence_smul v W ((hvSmooth x hx).mdifferentiableAt (by simp))
      ((hW x hx).mdifferentiableAt (by simp)), hWadj, hWgrad]
    simp only [F, sub_eq_add_neg, neg_smul]
    rfl
  have hFm : Measurable (fun x ↦ ‖F x‖) := by
    apply ContinuousOn.measurable_of_countable_compl (s := (criticalSet u)ᶜ) _
      (by simpa only [compl_compl] using hS.countable)
    intro x hx
    have hActual := endomorphismDivergence_contMDiffAt U (hU x hx)
    have hn : ContinuousAt (fun y ↦ ‖endomorphismDivergence U y‖) x := by
      simpa only [← norm_eq_sqrt_real_inner] using (hActual.inner_bundle hActual).continuousAt.sqrt
    apply ContinuousAt.continuousWithinAt
    apply hn.congr_of_eventuallyEq
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact congrArg (fun w : TangentSpace model y ↦ ‖w‖) (hdiv y hy).symm
  have hFbound (x : M) : ‖F x‖ ≤ |v x| * ‖D x‖ + 2 * ‖D x‖ := by
    calc
      _ ≤ ‖v x • D x‖ + ‖(2 : ℝ) • P x (D x)‖ := norm_sub_le _ _
      _ = |v x| * ‖D x‖ + 2 * ‖P x (D x)‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (complement_apply_norm_le u x (D x))
          (by norm_num : (0 : ℝ) ≤ 2))
  have hDint : Integrable (fun x ↦ ‖D x‖) (riemannianVolume g) :=
    hD.integrable (by
      rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
      norm_num)
  have hFint : Integrable (fun x ↦ ‖F x‖) (riemannianVolume g) := by
    apply ((hv.norm.integrable_mul hD).add (hDint.const_mul 2)).mono' hFm.aestronglyMeasurable
    filter_upwards [] with x
    change ‖‖F x‖‖ ≤ |v x| * ‖D x‖ + 2 * ‖D x‖
    rw [norm_norm]
    exact hFbound x
  classical
  exact hasWeakEndomorphismDivergence_of_finite_singularities_l2 g hS.toFinset U F
    (fun x hx ↦ hU x (by simpa only [Set.Finite.mem_toFinset] using hx))
    (massNorm_log_complement_memLp g u lam hu.1 hlam.le hv) hFint
    (fun x hx ↦ hdiv x (by simpa only [Set.Finite.mem_toFinset] using hx))

/-- The smooth-test formulation of the logarithmic weighted-complement identity,
with both integrability guards and no regularity assumption on zero. -/
theorem weakDivergence_logEnergy_weightedComplementaryProjection_of_finite_criticalSet
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsEigenfunction u lam → 0 < lam → (criticalSet u).Finite →
    MemLp (fun x ↦ Real.log (energy lam (u x) (gradient u x))) 3 (riemannianVolume g) →
    MemLp (fun x ↦ ‖endomorphismDivergence (weightedComplementaryProjection u lam) x‖)
      (3 / 2) (riemannianVolume g) →
    let v := fun x ↦ Real.log (energy lam (u x) (gradient u x))
    let W := weightedComplementaryProjection u lam
    let D := endomorphismDivergence W
    let P := fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x
    ∀ X : ∀ x : M, TangentSpace model x,
      ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
      Integrable (fun x ↦ inner ℝ (v x • D x - (2 : ℝ) • P x (D x)) (X x))
        (riemannianVolume g) ∧
      Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        (((v x) • W x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap)
        (riemannianVolume g) ∧
      (∫ x, inner ℝ (v x • D x - (2 : ℝ) • P x (D x)) (X x) ∂riemannianVolume g) =
        -(∫ x, LinearMap.trace ℝ (TangentSpace model x)
          (((v x) • W x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap
          ∂riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hu hlam hS hv hD v W D P X hX
  obtain ⟨ht, hd, heq⟩ :=
    hasWeakEndomorphismDivergence_logEnergy_weightedComplementaryProjection_of_finite_criticalSet
      g u lam hu hlam hS hv hD X hX
  exact ⟨hd, ht, by linarith⟩

end CriticalPoint
