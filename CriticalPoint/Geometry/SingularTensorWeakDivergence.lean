module

public import CriticalPoint.Geometry.WeakTracefreeDivergence
public import CriticalPoint.Geometry.L2FiniteSingularityDivergence
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import CriticalPoint.Geometry.EndomorphismProductDivergence
import CriticalPoint.Geometry.HessianSmoothness
import CriticalPoint.Geometry.EndomorphismTraceSmoothness
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic

/-!
# Weak tensor divergence across finite singular sets

An actual tangent endomorphism field, smooth away from finitely many points and
with square-integrable Hilbert-Schmidt norm, satisfies its global weak divergence
identity when its classical divergence has an integrable extension. No symmetry
or trace condition is required. The given metric, connection and volume are kept.

For a smooth tangent test field X, the product A X has square-integrable norm.
Its divergence is the sum of the candidate divergence paired with X and the
trace of A composed with the Levi-Civita derivative of X. Smooth compact
coefficients bound both scalar terms; local smoothness outside the finite set
provides measurability. The finite-singularity L2 Stokes theorem makes their
sum have integral zero, proving the genuine weak tensor identity.

Source role: the distributional extension step for the weighted auxiliary tensor
in the finite-critical-point extension of Gu–Yau, Section 3, Theorem 3.6.
-/

@[expose] public section

open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance endNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance endSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]
omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem hom_norm_locally_bounded (g : SmoothMetric M)
    (K : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hK : Continuous (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (K x))) (x : M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖K y‖ < C := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have _continuous : IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _) :=
    inferInstanceAs (let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _))
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) x
  let F : M → Plane →L[ℝ] Plane := fun y ↦ ContinuousLinearMap.inCoordinates
    Plane (TangentSpace model : M → Type _) Plane (TangentSpace model : M → Type _)
      x y x y (K y)
  have hF : ContinuousAt F x := ((continuousAt_hom_bundle _ _).mp hK.continuousAt).2
  obtain ⟨C₁,hC₁,h₁⟩ := eventually_norm_symmL_trivializationAt_lt
    Plane (TangentSpace model : M → Type _) x
  obtain ⟨C₂,hC₂,h₂⟩ := eventually_norm_trivializationAt_lt
    Plane (TangentSpace model : M → Type _) x
  have h₃ : ∀ᶠ y in 𝓝 x, ‖F y‖ < ‖F x‖ + 1 :=
    hF.norm.eventually (gt_mem_nhds (by linarith))
  refine ⟨C₁ * (‖F x‖ + 1) * C₂, by positivity, ?_⟩
  filter_upwards [h₁,h₂,h₃,τ.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt Plane (TangentSpace model : M → Type _) x)]
    with y h₁y h₂y h₃y hy
  have he : K y = (τ.symmL ℝ y).comp ((F y).comp (τ.continuousLinearMapAt ℝ y)) := by
    ext v
    dsimp only [F]
    rw [ContinuousLinearMap.inCoordinates_eq hy hy]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [Trivialization.coe_continuousLinearEquivAt_eq _ hy]
    rw [Trivialization.symm_continuousLinearEquivAt_eq _ hy]
    rw [τ.symmL_continuousLinearMapAt hy, τ.symmL_continuousLinearMapAt hy]
  calc
    ‖K y‖ ≤ ‖τ.symmL ℝ y‖ * (‖F y‖ * ‖τ.continuousLinearMapAt ℝ y‖) := by
      rw [he]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ < C₁ * ((‖F x‖ + 1) * C₂) := by gcongr
    _ = _ := by ring

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A continuous tangent endomorphism field has uniformly bounded metric operator norm. -/
private theorem hom_norm_bounded (g : SmoothMetric M)
    (K : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hK : Continuous (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (K x))) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖K x‖ ≤ C := by
  classical
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  choose C hC hbound using hom_norm_locally_bounded g K hK
  have hnb (x : M) : ∃ U : Set M, U ⊆ {y | ‖K y‖ < C x} ∧ IsOpen U ∧ x ∈ U :=
    mem_nhds_iff.mp (hbound x)
  choose U hUb hUopen hUx using hnb
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U hUopen (by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,hUx x⟩)
  have hsum : 0 ≤ ∑ p ∈ t, C p := Finset.sum_nonneg (fun p _ ↦ (hC p).le)
  refine ⟨1 + ∑ p ∈ t, C p, by linarith, ?_⟩
  intro x
  obtain ⟨p,hpt,hxp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  have hp : ‖K x‖ ≤ C p := le_of_lt (hUb p hxp)
  have hs : C p ≤ ∑ q ∈ t, C q := Finset.single_le_sum (fun q _ ↦ (hC q).le) hpt
  linarith

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Trace contraction with a bounded endomorphism is bounded by the intrinsic tensor norm. -/
private theorem trace_comp_bound (g : SmoothMetric M)
    (A K : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ‖LinearMap.trace ℝ (TangentSpace model x) ((K x).comp (A x)).toLinearMap‖ ≤
      2 * ‖K x‖ * tracefreeFieldMassNorm g A x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hAi (i : Fin 2) : ‖A x (tracefreeBasis g x i)‖ ≤ tracefreeFieldMassNorm g A x := by
    change _ ≤ Real.sqrt _
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖A x (tracefreeBasis g x j)‖)) (Finset.mem_univ i)
  rw [LinearMap.trace_eq_sum_inner _ (tracefreeBasis g x)]
  calc
    ‖∑ i, inner ℝ (tracefreeBasis g x i) (K x (A x (tracefreeBasis g x i)))‖ ≤
        ∑ i : Fin 2, ‖K x‖ * tracefreeFieldMassNorm g A x := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ‖tracefreeBasis g x i‖ * ‖K x (A x (tracefreeBasis g x i))‖ := norm_inner_le_norm _ _
        _ = ‖K x (A x (tracefreeBasis g x i))‖ := by rw [(tracefreeBasis g x).norm_eq_one i,one_mul]
        _ ≤ ‖K x‖ * ‖A x (tracefreeBasis g x i)‖ := (K x).le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hAi i) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring


omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem apply_bound (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ v : TangentSpace model x, ‖A x v‖ ≤ 2 * ‖v‖ * tracefreeFieldMassNorm g A x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro v
  let b := tracefreeBasis g x
  have hAi (i : Fin 2) : ‖A x (b i)‖ ≤ tracefreeFieldMassNorm g A x := by
    change _ ≤ Real.sqrt _
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖A x (b j)‖)) (Finset.mem_univ i)
  calc
    ‖A x v‖ = ‖∑ i : Fin 2, inner ℝ (b i) v • A x (b i)‖ := by
      conv_lhs => rw [← b.sum_repr' v]
      rw [map_sum]
      simp only [map_smul]
    _ ≤ ∑ _i : Fin 2, ‖v‖ * tracefreeFieldMassNorm g A x := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      have hinner : ‖inner ℝ (b i) v‖ ≤ ‖v‖ := by
        simpa only [b.norm_eq_one i, one_mul] using norm_inner_le_norm (b i) v
      exact mul_le_mul hinner (hAi i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

omit [ChartedSpace Plane M] [IsManifold model ∞ M] [CompactSpace M] in
private lemma measurable_off_finite (S : Finset M) (f : M → ℝ)
    (hf : ∀ x, x ∉ S → ContinuousAt f x) : Measurable f := by
  have hc : ContinuousOn f (S : Set M)ᶜ := fun x hx ↦ (hf x hx).continuousWithinAt
  exact hc.measurable_of_countable_compl (by simpa only [compl_compl] using S.finite_toSet.countable)

/-- Finite singularities do not create a distributional divergence defect for
an L2 endomorphism field whose classical divergence has an L1 extension. -/
theorem hasWeakEndomorphismDivergence_of_finite_singularities_l2 (g : SmoothMetric M) (S : Finset M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (D : ∀ x : M, TangentSpace model x)
    (hA : ∀ x ∉ S, ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (A y)) x)
    (hLA : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g))
    (hLD : letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
      Integrable (fun x ↦ ‖D x‖) (riemannianVolume g))
    (hdiv : letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
      ∀ x ∉ S, endomorphismDivergence A x = D x) :
    HasWeakEndomorphismDivergence g A D := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _c1 : IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let μ := riemannianVolume g
  intro X hX
  let Z := fun x ↦ A x (X x)
  let K := fun x ↦ CovariantDerivative.leviCivitaConnection model M X x
  let d₁ := fun x ↦ inner ℝ (D x) (X x)
  let d₂ := fun x ↦ LinearMap.trace ℝ (TangentSpace model x) ((A x).comp (K x)).toLinearMap
  have hZ (x : M) (hx : x ∉ S) : ContMDiffAt model model.tangent ∞
      (fun y ↦ (Z y : TangentBundle model M)) x := (hA x hx).clm_bundle_apply (hX x)
  have hZn : Measurable (fun x ↦ ‖Z x‖) := by
    apply measurable_off_finite S
    intro x hx
    simpa only [← norm_eq_sqrt_real_inner] using ((hZ x hx).inner_bundle (hZ x hx)).continuousAt.sqrt
  have hXnorm : Continuous (fun x ↦ ‖X x‖) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    simpa only [← norm_eq_sqrt_real_inner] using ((hX x).inner_bundle (hX x)).continuousAt.sqrt
  obtain ⟨B, hB⟩ := (isCompact_range hXnorm).bddAbove
  have hBX (x : M) : ‖X x‖ ≤ max B 0 := (hB (mem_range_self x)).trans (le_max_left _ _)
  have hZL : MemLp (fun x ↦ ‖Z x‖) 2 μ := by
    apply (hLA.const_mul (2 * max B 0)).mono' hZn.aestronglyMeasurable
    filter_upwards [] with x
    rw [norm_norm]
    exact (apply_bound g A x (X x)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBX x) (by norm_num))
        (Real.sqrt_nonneg _))
  have hactual : Measurable (fun x ↦ inner ℝ (endomorphismDivergence A x) (X x)) := by
    apply measurable_off_finite S
    intro x hx
    exact ((endomorphismDivergence_contMDiffAt A (hA x hx)).inner_bundle (hX x)).continuousAt
  have hd₁m : AEStronglyMeasurable d₁ μ := by
    apply hactual.aestronglyMeasurable.congr
    filter_upwards [S.finite_toSet.countable.ae_notMem μ] with x hx
    exact congrArg (fun v : TangentSpace model x ↦ inner ℝ v (X x)) (hdiv x hx)
  have hd₁ : Integrable d₁ μ := by
    apply (hLD.mul_const (max B 0)).mono' hd₁m
    filter_upwards [] with x
    exact (norm_inner_le_norm (D x) (X x)).trans
      (mul_le_mul_of_nonneg_left (hBX x) (norm_nonneg _))
  have hK := weakPairing_leviCivita_contMDiff g X hX
  obtain ⟨C, hC, hKC⟩ := hom_norm_bounded g K hK.continuous
  have hd₂m : Measurable d₂ := by
    apply measurable_off_finite S
    intro x hx
    let f := fun y ↦ LinearMap.trace ℝ (TangentSpace model y)
      (CovariantDerivative.leviCivitaConnection model M Z y).toLinearMap -
        inner ℝ (endomorphismDivergence A y) (X y)
    have hf : ContinuousAt f x :=
      (contMDiffAt_trace_endomorphism _ (leviCivita_hom_contMDiffAt Z (hZ x hx))).continuousAt.sub
        ((endomorphismDivergence_contMDiffAt A (hA x hx)).inner_bundle (hX x)).continuousAt
    apply hf.congr_of_eventuallyEq
    filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact eq_sub_of_add_eq' (trace_leviCivita_endomorphism_apply A X
      ((hA y hy).mdifferentiableAt (by simp)) ((hX y).mdifferentiableAt (by simp))).symm
  have hd₂ : Integrable d₂ μ := by
    apply ((hLA.integrable (by norm_num)).const_mul (2 * C)).mono' hd₂m.aestronglyMeasurable
    filter_upwards [] with x
    have he : LinearMap.trace ℝ (TangentSpace model x) ((A x).comp (K x)).toLinearMap =
        LinearMap.trace ℝ (TangentSpace model x) ((K x).comp (A x)).toLinearMap := by
      simpa only [ContinuousLinearMap.toLinearMap_comp] using
        (LinearMap.trace_comp_comm' (A x).toLinearMap (K x).toLinearMap).symm
    change ‖LinearMap.trace ℝ (TangentSpace model x) ((A x).comp (K x)).toLinearMap‖ ≤ _
    rw [he]
    exact (trace_comp_bound g A K x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKC x) (by norm_num))
        (Real.sqrt_nonneg _))
  have hzero := integral_trace_leviCivita_eq_zero_of_finite_singularities_l2 g S Z hZ hZL (fun x ↦ d₁ x + d₂ x) (hd₁.add hd₂) (by
    intro x hx
    have hp := trace_leviCivita_endomorphism_apply A X
      ((hA x hx).mdifferentiableAt (by simp)) ((hX x).mdifferentiableAt (by simp))
    rw [hdiv x hx] at hp
    exact hp)
  have hsum : (∫ x, d₁ x ∂μ) + (∫ x, d₂ x ∂μ) = 0 := by
    rw [← integral_add hd₁ hd₂]
    exact hzero
  exact ⟨hd₂, hd₁, eq_neg_of_add_eq_zero_right hsum⟩

end CriticalPoint
