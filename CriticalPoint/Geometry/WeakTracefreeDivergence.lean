module

public import CriticalPoint.Analysis.TracefreeFieldDifference
public import CriticalPoint.Analysis.TracefreeLpDensity
import CriticalPoint.Geometry.EndomorphismProductDivergence
import CriticalPoint.Geometry.RiemannianDivergence
import CriticalPoint.Geometry.HessianSmoothness
import CriticalPoint.Geometry.TracefreeCoercivity
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Tactic

/-!
# Weak divergence and smooth mass-dual pairing

`HasWeakEndomorphismDivergence` is the distributional divergence identity
against every smooth tangent vector field, with both actual scalar integrals
required to be integrable. It uses the given smooth metric, its Levi-Civita
connection, and its Riemannian volume throughout.

`tracefree_massDual_pairing_of_weak_divergence` pairs an arbitrary measurable
L2, almost-everywhere symmetric tracefree field with a smooth solution of the
native divergence-plus-mass dual variational problem. It needs no H1 or
pointwise differentiability of the original field. Smooth L2 density provides
arbitrarily accurate approximants; smooth integration by parts transfers their
derivative to the smooth dual divergence. Compactness bounds the coefficient
endomorphisms, so the intrinsic L2 errors control all three integral errors.
The weak divergence identity then identifies the limiting derivative pairing.

The auxiliary smooth integration-by-parts theorem applies to every smooth
endomorphism field, with no symmetry assumption. The distributional premise
contains only tangent test fields, and no dual solution or desired mass-pairing
identity is assumed in it.

This is the weak-data duality step in Gu--Yau, `critical-points.pdf`, Theorem 3.6.
-/

@[expose] public section

open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint.WeakTraceContraction

local instance weakTraceContractionEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance weakTraceContractionEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace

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

/-- The scalar trace contraction is a bounded map from the intrinsic L2 norm to L1. -/
private theorem exists_trace_comp_L2_bound (g : SmoothMetric M)
    (K : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hK : Continuous (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (K x))) :
    ∃ C : ℝ≥0∞, C ≠ (∞ : ℝ≥0∞) ∧ ∀ A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
      AEStronglyMeasurable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((K x).comp (A x)).toLinearMap) (riemannianVolume g) →
      eLpNorm (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((K x).comp (A x)).toLinearMap) 1 (riemannianVolume g) ≤
      C * eLpNorm (tracefreeFieldMassNorm g A) 2 (riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨B,hB,hKB⟩ := hom_norm_bounded g K hK
  let D := (riemannianVolume g) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hD : D ≠ (∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg (by norm_num : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
    (measure_ne_top (riemannianVolume g) Set.univ)
  refine ⟨ENNReal.ofReal (2*B) * D, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD, ?_⟩
  intro A hm
  have hb (x : M) : ‖LinearMap.trace ℝ (TangentSpace model x) ((K x).comp (A x)).toLinearMap‖ ≤
      (2 * B) * ‖tracefreeFieldMassNorm g A x‖ := by
    apply (trace_comp_bound g A K x).trans
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ tracefreeFieldMassNorm g A x from Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKB x) (by norm_num))
      (Real.sqrt_nonneg _)
  calc
    _ ≤ ENNReal.ofReal (2*B) * eLpNorm (tracefreeFieldMassNorm g A) 1
        (riemannianVolume g) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (Eventually.of_forall hb) 1
    _ ≤ ENNReal.ofReal (2*B) *
        (eLpNorm (tracefreeFieldMassNorm g A) 2 (riemannianVolume g) * D) := by
      exact mul_le_mul_right (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
        (f := tracefreeFieldMassNorm g A) (μ := riemannianVolume g)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num)) _
    _ = _ := by ac_rfl

end CriticalPoint.WeakTraceContraction

namespace CriticalPoint

local instance weakTracefreeEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance weakTracefreeEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- Distributional divergence against every actual smooth tangent field, for
exactly the metric and Riemannian volume of `g`. Both sides are required to be
integrable, so the equation never uses a nonintegrable Bochner integral. -/
def HasWeakEndomorphismDivergence (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (D : ∀ x : M, TangentSpace model x) : Prop :=
  let _weakDivergenceMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  ∀ X : ∀ x : M, TangentSpace model x,
    ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
    Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      ((A x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap)
      (riemannianVolume g) ∧
    Integrable (fun x ↦ inner ℝ (D x) (X x)) (riemannianVolume g) ∧
    (∫ x, LinearMap.trace ℝ (TangentSpace model x)
      ((A x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap
      ∂riemannianVolume g) = - ∫ x, inner ℝ (D x) (X x) ∂riemannianVolume g

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem weak_massPair_eq_trace (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (V : TracefreeSmooth g) (x : M) : tracefreeFieldMassPair g A V x =
      LinearMap.trace ℝ (TangentSpace model x) ((A x).comp (V.1 x)).toLinearMap := by
  let _weakDivergenceMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
    ← ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_eq_sum_inner _ (tracefreeBasis g x)]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (A x _) (V.1 x _) = inner ℝ _ (V.1 x (A x _))
  rw [← V.selfAdjoint g]
  exact real_inner_comm _ _

private theorem weak_smooth_dual_equation (g : SmoothMetric M)
    (φ S V : TracefreeSmooth g)
    (hS : ∀ W : TracefreeSmooth g,
      tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
        (tracefreeSmoothToCompletion g .h1 W) =
        ∫ x, tracefreeMassIntegrand g φ W x ∂riemannianVolume g) :
    (∫ x, tracefreeFieldMassPair g V.1 φ x ∂riemannianVolume g) =
      (∫ x, tracefreeFieldMassPair g V.1 S x ∂riemannianVolume g) +
      (∫ x, tracefreeDivergenceIntegrand g V S x ∂riemannianVolume g) := by
  let _weakDivergenceMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := hS V
  rw [tracefreeH1DivergenceForm_smooth] at h
  have hm (U W : TracefreeSmooth g) : tracefreeMassIntegrand g U W =
      tracefreeFieldMassPair g W.1 U := by
    funext x
    unfold tracefreeMassIntegrand tracefreeFieldMassPair
    exact Finset.sum_congr rfl (fun i _ ↦ real_inner_comm _ _)
  have hd : tracefreeDivergenceIntegrand g S V =
      tracefreeDivergenceIntegrand g V S := by
    funext x
    exact real_inner_comm _ _
  rw [hm φ V, hm S V, hd] at h
  exact h.symm.trans (add_comm _ _)

private theorem eq_of_three_approximation_bounds
    (a b c : ℝ) (C₁ C₂ C₃ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (h : ∀ ε : ℝ, 0 < ε → ∃ a' b' c' : ℝ,
      a' = b' + c' ∧ |a - a'| ≤ ε * C₁ ∧ |b - b'| ≤ ε * C₂ ∧
      |c - c'| ≤ ε * C₃) : a = b + c := by
  apply eq_of_abs_sub_nonpos
  by_contra hn
  have hd : 0 < |a - (b + c)| := lt_of_not_ge hn
  let C := C₁ + C₂ + C₃ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  let ε := |a - (b + c)| / C
  have hε : 0 < ε := div_pos hd hC
  obtain ⟨a', b', c', he, ha, hb, hc⟩ := h ε hε
  have htri : |a - (b + c)| ≤ |a - a'| + |b - b'| + |c - c'| := by
    calc
      |a - (b + c)| = |(a - a') - (b - b') - (c - c')| := by congr 1; linarith
      _ ≤ |(a - a') - (b - b')| + |c - c'| := abs_sub _ _
      _ ≤ (|a - a'| + |b - b'|) + |c - c'| := add_le_add (abs_sub _ _) le_rfl
  have hεC : ε * C = |a - (b + c)| := div_mul_cancel₀ _ (ne_of_gt hC)
  dsimp only [C] at hεC
  nlinarith

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The derivative of a smooth vector field is a smooth actual Hom section. -/
theorem weakPairing_leviCivita_contMDiff (g : SmoothMetric M)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun y : M ↦ TangentSpace model y →L[ℝ] TangentSpace model y) x
        (CovariantDerivative.leviCivitaConnection model M X x)) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact fun x ↦ leviCivita_hom_contMDiffAt X (hX x)

/-- Actual smooth endomorphism integration by parts, with both L1 guards. -/
theorem integral_trace_comp_leviCivita_smooth (g : SmoothMetric M)
    (Q : TangentHomSmooth M) (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    Integrable (fun x ↦ inner ℝ (endomorphismDivergence Q x) (X x)) (riemannianVolume g) ∧
    Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      ((Q x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap)
      (riemannianVolume g) ∧
    (∫ x, LinearMap.trace ℝ (TangentSpace model x)
      ((Q x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap
      ∂riemannianVolume g) =
      -(∫ x, inner ℝ (endomorphismDivergence Q x) (X x) ∂riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hinner : ContMDiff model 𝓘(ℝ, ℝ) ∞
      (fun x ↦ inner ℝ (endomorphismDivergence Q x) (X x)) :=
    fun x ↦ (endomorphismDivergence_contMDiffAt Q (Q.contMDiff x)).inner_bundle (hX x)
  have hi : Integrable (fun x ↦ inner ℝ (endomorphismDivergence Q x) (X x))
      (riemannianVolume g) := hinner.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hQX : ContMDiff model model.tangent ∞
      (fun x ↦ (Q x (X x) : TangentBundle model M)) := Q.contMDiff.clm_bundle_apply hX
  obtain ⟨hd, hdz⟩ := integral_trace_leviCivita_eq_zero g (fun x ↦ Q x (X x)) hQX
  have hp (x : M) := trace_leviCivita_endomorphism_apply Q X
    ((Q.contMDiff x).mdifferentiableAt (by simp)) ((hX x).mdifferentiableAt (by simp))
  have he : (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      ((Q x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap) =
      (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M (fun y ↦ Q y (X y)) x).toLinearMap -
          inner ℝ (endomorphismDivergence Q x) (X x)) := by
    funext x
    exact eq_sub_of_add_eq' (hp x).symm
  refine ⟨hi, ?_, ?_⟩
  · rw [he]
    exact hd.sub hi
  · rw [he, integral_sub hd hi, hdz, zero_sub]



private theorem weak_pairing_of_contraction_bound (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (D : ∀ x : M, TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hLA : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g))
    (hTA : TracefreeCorrectionLpReview.IsTracefreeAE g A)
    (hdiv : HasWeakEndomorphismDivergence g A D)
    (φ S : TracefreeSmooth g)
    (hS : ∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
        (tracefreeSmoothToCompletion g .h1 V) =
        ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g)
    (hbound : let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      ∀ K : TangentHomSmooth M, ∃ C : ℝ, 0 ≤ C ∧
        ∀ Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
          MemLp (tracefreeFieldMassNorm g Q) 2 (riemannianVolume g) →
          Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
            ((Q x).comp (K x)).toLinearMap) (riemannianVolume g) →
          |∫ x, LinearMap.trace ℝ (TangentSpace model x)
            ((Q x).comp (K x)).toLinearMap ∂riemannianVolume g| ≤
            (eLpNorm (tracefreeFieldMassNorm g Q) 2 (riemannianVolume g)).toReal * C) :
    (∫ x, tracefreeFieldMassPair g A φ x ∂riemannianVolume g) =
      (∫ x, tracefreeFieldMassPair g A S x ∂riemannianVolume g) +
      (∫ x, tracefreeFieldDivergencePair g D S x ∂riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let X := endomorphismDivergence S.1
  have hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) :=
    fun x ↦ endomorphismDivergence_contMDiffAt S.1 (S.1.contMDiff x)
  let K : TangentHomSmooth M :=
    ⟨CovariantDerivative.leviCivitaConnection model M X,
      weakPairing_leviCivita_contMDiff g X hX⟩
  obtain ⟨Cφ, hCφ, hbφ⟩ := hbound φ.1
  obtain ⟨CS, hCS, hbS⟩ := hbound S.1
  obtain ⟨CK, hCK, hbK⟩ := hbound K
  have hweak := hdiv X hX
  apply eq_of_three_approximation_bounds _ _ _ Cφ CS CK hCφ hCS hCK
  intro ε hε
  obtain ⟨V, hVε⟩ := exists_smooth_tracefree_Lp_approx g 2 (by norm_num)
    A hA (by simpa only [ENNReal.ofReal_ofNat] using hLA) hTA ε hε
  have hVr := tracefreeMassRepresentative_smooth g V
  obtain ⟨hE, hLE, hTE⟩ := tracefreeFieldDifference_data g A V.1 hA hVr.1 hLA
    hVr.2.1 hTA hVr.2.2.1
  simp only [ENNReal.ofReal_ofNat] at hVε
  have herr : (eLpNorm (tracefreeFieldMassNorm g (fun x ↦ A x - V.1 x)) 2
      (riemannianVolume g)).toReal ≤ ε := by
    have ht := (ENNReal.toReal_le_toReal hLE.eLpNorm_ne_top ENNReal.ofReal_ne_top).mpr hVε.le
    simpa only [ENNReal.ofReal_ofNat, ENNReal.toReal_ofReal (le_of_lt hε)] using ht
  have hibp := integral_trace_comp_leviCivita_smooth g V.1 X hX
  have heq := weak_smooth_dual_equation g φ S V hS
  refine ⟨∫ x, tracefreeFieldMassPair g V.1 φ x ∂riemannianVolume g,
    ∫ x, tracefreeFieldMassPair g V.1 S x ∂riemannianVolume g,
    ∫ x, tracefreeDivergenceIntegrand g V S x ∂riemannianVolume g,
    heq, ?_, ?_, ?_⟩
  · have hm := tracefreeFieldMassPair_integral_sub g A V.1 hA hVr.1 hLA hVr.2.1 φ
    have ht : tracefreeFieldMassPair g (fun x ↦ A x - V.1 x) φ =
        fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
          ((A x - V.1 x).comp (φ.1 x)).toLinearMap :=
      funext (weak_massPair_eq_trace g _ φ)
    rw [← hm.2]
    have hi : Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((A x - V.1 x).comp (φ.1 x)).toLinearMap) (riemannianVolume g) := by
      rw [← ht]
      exact hm.1
    rw [ht]
    exact (hbφ _ hLE hi).trans (mul_le_mul_of_nonneg_right herr hCφ)
  · have hm := tracefreeFieldMassPair_integral_sub g A V.1 hA hVr.1 hLA hVr.2.1 S
    have ht : tracefreeFieldMassPair g (fun x ↦ A x - V.1 x) S =
        fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
          ((A x - V.1 x).comp (S.1 x)).toLinearMap :=
      funext (weak_massPair_eq_trace g _ S)
    rw [← hm.2]
    have hi : Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((A x - V.1 x).comp (S.1 x)).toLinearMap) (riemannianVolume g) := by
      rw [← ht]
      exact hm.1
    rw [ht]
    exact (hbS _ hLE hi).trans (mul_le_mul_of_nonneg_right herr hCS)
  · have htrace : (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((A x - V.1 x).comp (K x)).toLinearMap) =
        (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
          ((A x).comp (K x)).toLinearMap -
        LinearMap.trace ℝ (TangentSpace model x)
          ((V.1 x).comp (K x)).toLinearMap) := by
      funext x
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.toLinearMap_sub, map_sub]
    have hi : Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((A x - V.1 x).comp (K x)).toLinearMap) (riemannianVolume g) := by
      rw [htrace]
      exact hweak.1.sub hibp.2.1
    have hident : (∫ x, LinearMap.trace ℝ (TangentSpace model x)
        ((A x - V.1 x).comp (K x)).toLinearMap ∂riemannianVolume g) =
        - ((∫ x, tracefreeFieldDivergencePair g D S x ∂riemannianVolume g) -
          ∫ x, tracefreeDivergenceIntegrand g V S x ∂riemannianVolume g) := by
      rw [htrace]
      change (∫ x, LinearMap.trace ℝ (TangentSpace model x)
          ((A x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap -
          LinearMap.trace ℝ (TangentSpace model x)
          ((V.1 x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap
          ∂riemannianVolume g) = _
      rw [integral_sub hweak.1 hibp.2.1]
      change (∫ x, LinearMap.trace ℝ (TangentSpace model x)
          ((A x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap
          ∂riemannianVolume g) -
          (∫ x, LinearMap.trace ℝ (TangentSpace model x)
          ((V.1 x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap
          ∂riemannianVolume g) = _
      rw [hweak.2.2, hibp.2.2]
      change -(∫ x, inner ℝ (D x) (X x) ∂riemannianVolume g) -
          -(∫ x, inner ℝ (endomorphismDivergence V.1 x) (X x) ∂riemannianVolume g) =
        - ((∫ x, inner ℝ (D x) (X x) ∂riemannianVolume g) -
          ∫ x, inner ℝ (endomorphismDivergence V.1 x) (X x) ∂riemannianVolume g)
      ring
    have hb := hbK _ hLE hi
    rw [hident, abs_neg] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right herr hCK)


private theorem weak_exists_integral_trace_comp_bound (g : SmoothMetric M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ K : TangentHomSmooth M, ∃ C : ℝ, 0 ≤ C ∧
      ∀ Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
        MemLp (tracefreeFieldMassNorm g Q) 2 (riemannianVolume g) →
        Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
          ((Q x).comp (K x)).toLinearMap) (riemannianVolume g) →
        |∫ x, LinearMap.trace ℝ (TangentSpace model x)
          ((Q x).comp (K x)).toLinearMap ∂riemannianVolume g| ≤
          (eLpNorm (tracefreeFieldMassNorm g Q) 2 (riemannianVolume g)).toReal * C := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro K
  obtain ⟨C, hC, hb⟩ := WeakTraceContraction.exists_trace_comp_L2_bound g K K.contMDiff.continuous
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro Q hL hi
  have he : (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      ((Q x).comp (K x)).toLinearMap) =
      (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      ((K x).comp (Q x)).toLinearMap) := by
    funext x
    exact LinearMap.trace_comp_comm' _ _
  rw [he] at hi ⊢
  have hb' := ENNReal.toReal_mono (ENNReal.mul_ne_top hC hL.eLpNorm_ne_top)
    (hb Q hi.aestronglyMeasurable)
  rw [ENNReal.toReal_mul, mul_comm] at hb'
  apply le_trans _ hb'
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
  simpa only [← ofReal_norm, Real.norm_eq_abs] using norm_integral_le_lintegral_norm
    (μ := riemannianVolume g)
    (fun x ↦ LinearMap.trace ℝ (TangentSpace model x) ((K x).comp (Q x)).toLinearMap)


/-- The native smooth mass-dual equation extends to actual L2 symmetric
tracefree fields possessing an actual weak divergence. -/
theorem tracefree_massDual_pairing_of_weak_divergence (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (D : ∀ x : M, TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hLA : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g))
    (hTA : TracefreeCorrectionLpReview.IsTracefreeAE g A)
    (hdiv : HasWeakEndomorphismDivergence g A D)
    (φ S : TracefreeSmooth g)
    (hS : ∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
        (tracefreeSmoothToCompletion g .h1 V) =
        ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g) :
    (∫ x, tracefreeFieldMassPair g A φ x ∂riemannianVolume g) =
      (∫ x, tracefreeFieldMassPair g A S x ∂riemannianVolume g) +
      (∫ x, tracefreeFieldDivergencePair g D S x ∂riemannianVolume g) :=
  weak_pairing_of_contraction_bound g A D hA hLA hTA hdiv φ S hS
    (weak_exists_integral_trace_comp_bound g)

/-- A smooth endomorphism has its ordinary divergence as weak divergence. -/
theorem hasWeakEndomorphismDivergence_smooth (g : SmoothMetric M)
    (A : TangentHomSmooth M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    HasWeakEndomorphismDivergence g A (endomorphismDivergence A) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro X hX
  have h := integral_trace_comp_leviCivita_smooth g A X hX
  exact ⟨h.2.1, h.1, h.2.2⟩

end CriticalPoint
