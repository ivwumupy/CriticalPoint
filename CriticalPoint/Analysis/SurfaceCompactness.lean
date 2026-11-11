module

public import CriticalPoint.Geometry.Gradient
public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import CriticalPoint.Analysis.WeakGradientL1Compactness
import CriticalPoint.Analysis.ChartLocalizationLp
import CriticalPoint.Analysis.L1L3Interpolation
import CriticalPoint.Geometry.ChartPartitionOfUnity
import CriticalPoint.Geometry.ChartScalarGradientBound
import CriticalPoint.Geometry.ChartScalarLocalizationSupport
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-exponent strong compactness of actual smooth surface scalars

A smooth real sequence on a compact Hausdorff smooth Borel surface with a common
finite L12 bound and a common L3/2 bound on its actual metric gradients has a
strict subsequence converging strongly in L1 and L3 to an actual L12 function.
The limit inherits the original L12 bound. All norms use the given metric's
Riemannian volume; no connectedness, nonemptiness, supplied localization, or
compactness premise is required.

The finite smooth chart partition and genuine density comparisons reduce the
sequence to uniformly L1-bounded compactly supported planar functions with
uniform actual derivative L1 bounds. Integration by parts identifies these
smooth derivatives with weak gradients, so the planar mollifier compactness
theorem applies. Finite successive extractions make every localization Cauchy
in L1. The chart comparisons and partition identity make the original manifold
sequence Cauchy in its complete L1 space. The fixed L1/L12 interpolation theorem
then supplies the L12 limit bound and strong L3 convergence.

Source: Gu–Yau, `critical-points.pdf`, Proposition 4.1. This is the fixed-exponent
strong compactness step used in the final rigidity route and the genuine H1
inclusion. It does not assert Proposition 4.1's all-exponent weak Sobolev
convergence; weak-gradient representation is a separate extraction step.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace CriticalPoint

private theorem smooth_integral_weak_gradient {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : ℂ) (ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤) :
    (∫ y : ℂ, f y * fderiv ℝ (ψ : ℂ → ℝ) y v) =
      -(∫ y : ℂ, inner ℝ ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ f y)) v * ψ y) := by
  have hd : Continuous (fun x ↦ fderiv ℝ f x v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ : ContDiff ℝ ∞ (ψ : ℂ → ℝ) := ψ.contDiff
  have hdψ : Continuous (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have heq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    ((hd.mul hψ.continuous).integrable_of_hasCompactSupport
      (ψ.hasCompactSupport.mul_left))
    ((hf.continuous.mul hdψ).integrable_of_hasCompactSupport hc.mul_right)
    ((hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ ↦ hf.differentiable (by simp) x)
    (fun x _ ↦ hψ.differentiable (by simp) x)
  simpa only [InnerProductSpace.toDual_symm_apply] using heq

private theorem exists_subseq_tendsto_L1_of_smooth_derivative
    (f : ℕ → ℂ → ℝ) {a : ℂ} {R A B : ℝ}
    (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hs : ∀ n, tsupport (f n) ⊆ Metric.closedBall a R)
    (hA : ∀ n, (∫ x : ℂ, ‖f n x‖) ≤ A)
    (hB : ∀ n, (∫ x : ℂ, ‖fderiv ℝ (f n) x‖) ≤ B) :
    ∃ u : ℂ → ℝ, Integrable u volume ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n) - u) 1 volume) atTop (𝓝 0) := by
  let G : ℕ → ℂ → ℂ := fun n x ↦
    (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (f n) x)
  have hc (n : ℕ) : HasCompactSupport (f n) :=
    (isCompact_closedBall a R).of_isClosed_subset (isClosed_tsupport _) (hs n)
  have hG (n : ℕ) : Integrable (G n) volume := by
    apply ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
      ((hf n).continuous_fderiv (by simp))).integrable_of_hasCompactSupport
    exact ((hc n).fderiv (𝕜 := ℝ)).comp_left (map_zero _)
  apply exists_subseq_tendsto_L1_of_weak_gradient f G
    (fun n ↦ (hf n).continuous.integrable_of_hasCompactSupport (hc n)) hG
  · intro n v ψ
    exact smooth_integral_weak_gradient (hf n) (hc n) v ψ
  · intro n
    exact Filter.Eventually.of_forall (fun x hx ↦
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs n h)))
  · exact hA
  · intro n
    simpa only [G, LinearIsometryEquiv.norm_map] using hB n

end CriticalPoint

open Filter Set
open scoped Topology

namespace CriticalPoint

private theorem finite_cauchy_subsequence {E : Type*} [UniformSpace E]
    {k : ℕ} (f : Fin k → ℕ → E)
    (h : ∀ i (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ CauchySeq (fun n ↦ f i (φ (ψ n)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, CauchySeq (fun n ↦ f i (φ n)) := by
  induction k with
  | zero => exact ⟨id, strictMono_id, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨φ, hφ, hc⟩ := ih (fun i ↦ f i.castSucc) (fun i ↦ h i.castSucc)
    obtain ⟨ψ, hψ, hlast⟩ := h (Fin.last k) φ hφ
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    intro i
    refine Fin.lastCases hlast (fun j ↦ ?_) i
    exact (hc j).comp_tendsto hψ.tendsto_atTop

end CriticalPoint

open Bundle MeasureTheory Set Function Filter
open scoped Manifold ContDiff Topology ENNReal

noncomputable section
namespace CriticalPoint
namespace SurfaceCompactness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem gradient_norm_continuous (f : M → ℝ)
    (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f) :
    Continuous (fun x ↦ ‖gradient f x‖) := by
  have h := gradient_contMDiff f hf
  have hs := (h.inner_bundle h).continuous.sqrt
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using hs

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem gradient_product (χ f : M → ℝ)
    (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ) (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    gradient (fun y ↦ χ y * f y) x = χ x • gradient f x + f x • gradient χ x := by
  apply ext_inner_right ℝ
  intro v
  have hprod : inner ℝ (gradient (fun y ↦ χ y * f y) x) v =
      mvfderiv model (fun y ↦ χ y * f y) x v := InnerProductSpace.toDual_symm_apply
  have hχg : inner ℝ (gradient χ x) v = mvfderiv model χ x v :=
    InnerProductSpace.toDual_symm_apply
  have hfg : inner ℝ (gradient f x) v = mvfderiv model f x v :=
    InnerProductSpace.toDual_symm_apply
  rw [hprod, mvfderiv_fun_mul (hχ.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))]
  simp only [add_apply, smul_apply, smul_eq_mul,
    inner_add_left, inner_smul_left, RCLike.conj_to_real, hχg, hfg]

private theorem cutoff_gradient_bound [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (f : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
      ∀ (r : ℝ≥0∞), 1 ≤ r → ∀ μ : Measure M,
      eLpNorm (fun x ↦ ‖gradient (fun y ↦ χ y * f y) x‖) r μ ≤
        ENNReal.ofReal B * (eLpNorm f r μ + eLpNorm (fun x ↦ ‖gradient f x‖) r μ) := by
  obtain ⟨A, hA⟩ := (isCompact_range hχ.continuous.norm).bddAbove
  obtain ⟨D, hD⟩ := (isCompact_range (gradient_norm_continuous χ hχ)).bddAbove
  let B : ℝ := max 1 (max A D)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAB : A ≤ B := (le_max_left A D).trans (le_max_right _ _)
  have hDB : D ≤ B := (le_max_right A D).trans (le_max_right _ _)
  refine ⟨B, hB, ?_⟩
  intro f hf r hr μ
  have hpoint (x : M) : ‖gradient (fun y ↦ χ y * f y) x‖ ≤
      B * (‖f x‖ + ‖gradient f x‖) := by
    rw [gradient_product χ f hχ hf]
    calc
      ‖χ x • gradient f x + f x • gradient χ x‖ ≤
          ‖χ x‖ * ‖gradient f x‖ + ‖f x‖ * ‖gradient χ x‖ := by
        simpa only [norm_smul] using norm_add_le (χ x • gradient f x) (f x • gradient χ x)
      _ ≤ B * ‖gradient f x‖ + ‖f x‖ * B := by
        gcongr
        · exact (hA (mem_range_self x)).trans hAB
        · exact (hD (mem_range_self x)).trans hDB
      _ = B * (‖f x‖ + ‖gradient f x‖) := by ring
  have hbound := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((gradient_norm_continuous (fun y ↦ χ y * f y) (hχ.mul hf)).aestronglyMeasurable (μ := μ))
    (g := fun x ↦ ‖f x‖ + ‖gradient f x‖) (c := B)
    (Filter.Eventually.of_forall fun x ↦ by
      simpa only [norm_norm,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hpoint x) r
  have hsum : eLpNorm (fun x ↦ ‖f x‖ + ‖gradient f x‖) r μ ≤
      eLpNorm f r μ + eLpNorm (fun x ↦ ‖gradient f x‖) r μ := by
    calc
      _ ≤ eLpNorm (fun x ↦ ‖f x‖) r μ + eLpNorm (fun x ↦ ‖gradient f x‖) r μ :=
        eLpNorm_add_le (f := fun x ↦ ‖f x‖) (g := fun x ↦ ‖gradient f x‖) hr
      _ = _ := by rw [eLpNorm_norm f hf.continuous.aestronglyMeasurable]
  exact hbound.trans (by gcongr)

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem gradient_norm_tsupport (u : M → ℝ) :
    tsupport (fun x ↦ ‖gradient u x‖) ⊆ tsupport u := by
  apply closure_minimal ?_ (isClosed_tsupport u)
  intro x hx
  by_contra hn
  have heq : u =ᶠ[𝓝 x] (fun _ : M ↦ (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hn
  have hd : mfderiv model 𝓘(ℝ, ℝ) u x = 0 := by
    have h := heq.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
    rw [mfderiv_const] at h
    simpa using h
  have hdv : mvfderiv model u x = 0 := by
    simp only [mvfderiv, hd, ContinuousLinearMap.comp_zero]
  apply hx
  change ‖(InnerProductSpace.toDual ℝ (TangentSpace model x)).symm
    (mvfderiv model u x)‖ = 0
  rw [(InnerProductSpace.toDual ℝ (TangentSpace model x)).symm.norm_map, hdv, norm_zero]

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem localized_gradient_eLpNorm_le (p : M) {K : Set Plane}
    (hKtarget : K ⊆ (extChartAt model p).target) {B : ℝ} (hB : 0 ≤ B)
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hcompact : HasCompactSupport u)
    (hsource : tsupport u ⊆ (extChartAt model p).source)
    (hsupport : tsupport (chartScalarLocalization p u) ⊆ K)
    (hbound : ∀ z ∈ K, ‖fderiv ℝ (chartScalarLocalization p u) z‖ ≤
      B * ‖gradient u ((extChartAt model p).symm z)‖) (r : ℝ≥0∞) :
    eLpNorm (fderiv ℝ (chartScalarLocalization p u)) r volume ≤ ENNReal.ofReal B *
      eLpNorm (chartScalarLocalization p (fun x ↦ ‖gradient u x‖)) r volume := by
  have huLoc := (contDiff_hasCompactSupport_chartScalarLocalization p u hu hcompact hsource).1
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (huLoc.continuous_fderiv (by simp)).aestronglyMeasurable
  filter_upwards [] with z
  by_cases hz : z ∈ K
  · have hval : chartScalarLocalization p (fun x ↦ ‖gradient u x‖) z =
        ‖gradient u ((extChartAt model p).symm z)‖ := by
      dsimp only [chartScalarLocalization]
      exact Subtype.val_injective.extend_apply _ _ ⟨z, hKtarget hz⟩
    rw [hval, norm_norm]
    exact hbound z hz
  · rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (hsupport h)), norm_zero]
    positivity

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private theorem localized_cutoff_bounds (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hsource : tsupport χ ⊆ (extChartAt model p).source)
    (K : Set Plane) (hK : IsCompact K) (hKtarget : K ⊆ (extChartAt model p).target)
    (himage : (extChartAt model p) '' tsupport χ ⊆ K)
    (hLocK : ∀ f : M → ℝ, tsupport (chartScalarLocalization p (fun x ↦ χ x * f x)) ⊆ K)
    (hmetric : ∃ B : ℝ, 0 < B ∧ ∀ (f : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
      ∀ z ∈ K, ‖fderiv ℝ (chartScalarLocalization p f) z‖ ≤
        B * ‖gradient f ((extChartAt model p).symm z)‖) :
    ∃ C : ℝ≥0∞, C ≠ (∞ : ℝ≥0∞) ∧ ∀ f : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
      eLpNorm (chartScalarLocalization p (fun x ↦ χ x * f x)) 1 volume ≤
        C * eLpNorm f 1 (riemannianVolume g) ∧
      eLpNorm (fderiv ℝ (chartScalarLocalization p (fun x ↦ χ x * f x))) 1 volume ≤
        C * (eLpNorm f 1 (riemannianVolume g) +
          eLpNorm (fun x ↦ ‖gradient f x‖) 1 (riemannianVolume g)) := by
  obtain ⟨L, hL, hcompare⟩ := eLpNorm_chartScalarLocalization_compare g p K hK hKtarget
    1 (by norm_num) (by norm_num)
  obtain ⟨B, hB, hbound⟩ := hmetric
  obtain ⟨D, hD, hcutoff⟩ := cutoff_gradient_bound χ hχ
  obtain ⟨A, hA⟩ := (isCompact_range hχ.continuous.norm).bddAbove
  let E : ℝ := max 1 A
  have hE : 0 < E := zero_lt_one.trans_le (le_max_left _ _)
  let C : ℝ≥0∞ := ENNReal.ofReal L *
    (ENNReal.ofReal E + ENNReal.ofReal B * ENNReal.ofReal D)
  refine ⟨C, by dsimp [C]; finiteness, ?_⟩
  intro f hf
  let u : M → ℝ := fun x ↦ χ x * f x
  have hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u := hχ.mul hf
  have hus : tsupport u ⊆ tsupport χ := tsupport_mul_subset_left
  have hnorm : eLpNorm u 1 (riemannianVolume g) ≤
      ENNReal.ofReal E * eLpNorm f 1 (riemannianVolume g) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hu.continuous.aestronglyMeasurable
    exact Eventually.of_forall (fun x ↦ by
      change ‖χ x * f x‖ ≤ E * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hA (mem_range_self x)).trans (le_max_right _ _))
        (norm_nonneg _))
  constructor
  · calc
      _ ≤ ENNReal.ofReal L * eLpNorm u 1 (riemannianVolume g) :=
        (hcompare u hu.continuous (hus.trans hsource) ((Set.image_mono hus).trans himage)).2
      _ ≤ ENNReal.ofReal L * (ENNReal.ofReal E * eLpNorm f 1 (riemannianVolume g)) := by
        gcongr
      _ ≤ _ := by dsimp [C]; rw [← mul_assoc]; gcongr; exact le_add_right le_rfl
  · have hgrad := localized_gradient_eLpNorm_le p hKtarget hB.le u hu
      (HasCompactSupport.of_compactSpace u) (hus.trans hsource) (hLocK f) (hbound u hu) 1
    have hgs : tsupport (fun x ↦ ‖gradient u x‖) ⊆ tsupport χ :=
      (gradient_norm_tsupport u).trans hus
    calc
      _ ≤ ENNReal.ofReal B *
          eLpNorm (chartScalarLocalization p (fun x ↦ ‖gradient u x‖)) 1 volume := hgrad
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal L *
          eLpNorm (fun x ↦ ‖gradient u x‖) 1 (riemannianVolume g)) := by
        gcongr
        exact (hcompare _ (gradient_norm_continuous u hu) (hgs.trans hsource)
          ((Set.image_mono hgs).trans himage)).2
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal L * (ENNReal.ofReal D *
          (eLpNorm f 1 (riemannianVolume g) +
            eLpNorm (fun x ↦ ‖gradient f x‖) 1 (riemannianVolume g)))) := by
        gcongr
        exact hcutoff f hf 1 le_rfl _
      _ = (ENNReal.ofReal L * (ENNReal.ofReal B * ENNReal.ofReal D)) *
          (eLpNorm f 1 (riemannianVolume g) +
            eLpNorm (fun x ↦ ‖gradient f x‖) 1 (riemannianVolume g)) := by ac_rfl
      _ ≤ _ := by
        apply mul_le_mul_left
        exact mul_le_mul_right (le_add_left (le_refl (ENNReal.ofReal B * ENNReal.ofReal D))) _

end SurfaceCompactness
end CriticalPoint

open MeasureTheory Filter Set
open scoped Topology ContDiff
noncomputable section
namespace CriticalPoint
namespace SurfaceCompactness

private theorem plane_smooth_compactness (f : ℕ → Plane → ℝ)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ n, tsupport (f n) ⊆ K) {A B : ℝ}
    (hA : ∀ n, (∫ x : Plane, ‖f n x‖) ≤ A)
    (hB : ∀ n, (∫ x : Plane, ‖fderiv ℝ (f n) x‖) ≤ B) :
    ∃ u : Plane → ℝ, Integrable u volume ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n) - u) 1 volume) atTop (𝓝 0) := by
  let e : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
  let w : ℕ → ℂ → ℝ := fun n ↦ f n ∘ e
  have he : MeasurePreserving e volume volume := e.measurePreserving
  have he' : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  obtain ⟨R, hR⟩ := (e.toHomeomorph.isCompact_preimage.mpr hK).isBounded.subset_closedBall (0 : ℂ)
  have hw (n : ℕ) : ContDiff ℝ ∞ (w n) := (hf n).comp e.contDiff
  have hsupport (n : ℕ) : tsupport (w n) ⊆ Metric.closedBall 0 R := by
    apply Subset.trans _ hR
    exact (tsupport_comp_subset_preimage (f n) e.continuous).trans (Set.preimage_mono (hs n))
  have hAw (n : ℕ) : (∫ x : ℂ, ‖w n x‖) ≤ A := by
    change (∫ x : ℂ, ‖f n (e x)‖) ≤ A
    rw [he.integral_comp e.toMeasurableEquiv.measurableEmbedding (fun x : Plane ↦ ‖f n x‖)]
    exact hA n
  have hBw (n : ℕ) : (∫ x : ℂ, ‖fderiv ℝ (w n) x‖) ≤ B := by
    have hd (x : ℂ) : ‖fderiv ℝ (w n) x‖ = ‖fderiv ℝ (f n) (e x)‖ := by
      rw [show fderiv ℝ (w n) x = (fderiv ℝ (f n) (e x)).comp e.toContinuousLinearMap by
        exact ((hf n).differentiable (by simp) (e x)).hasFDerivAt.comp x e.hasFDerivAt |>.fderiv]
      exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e
    simp_rw [hd]
    rw [he.integral_comp e.toMeasurableEquiv.measurableEmbedding
      (fun x : Plane ↦ ‖fderiv ℝ (f n) x‖)]
    exact hB n
  obtain ⟨u, hu, φ, hφ, hlim⟩ := exists_subseq_tendsto_L1_of_smooth_derivative w
    hw hsupport hAw hBw
  have hui : Integrable (u ∘ e.symm) volume := he'.integrable_comp_of_integrable hu
  refine ⟨u ∘ e.symm, hui, φ, hφ, ?_⟩
  have heq (n : ℕ) : eLpNorm (f (φ n) - u ∘ e.symm) 1 volume =
      eLpNorm (w (φ n) - u) 1 volume := by
    have hm := ((hf (φ n)).continuous.aestronglyMeasurable.sub hui.aestronglyMeasurable)
    convert (eLpNorm_comp_measurePreserving hm he).symm using 1
    congr 1
    funext x
    simp [w]
  simpa only [heq] using hlim

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem local_cauchy_subsequence (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ (extChartAt model p).source)
    (hmetric : ∀ (K : Set Plane), IsCompact K → K ⊆ (extChartAt model p).target →
      ∃ B : ℝ, 0 < B ∧ ∀ (f : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
        ∀ z ∈ K, ‖fderiv ℝ (chartScalarLocalization p f) z‖ ≤
          B * ‖gradient f ((extChartAt model p).symm z)‖)
    (f : ℕ → M → ℝ) (hf : ∀ n, ContMDiff model 𝓘(ℝ, ℝ) ∞ (f n))
    {A B : ℝ≥0∞} (hA : A ≠ (∞ : ℝ≥0∞)) (hB : B ≠ (∞ : ℝ≥0∞))
    (hbound : ∀ n, eLpNorm (f n) 1 (riemannianVolume g) ≤ A)
    (hgrad : ∀ n, eLpNorm (fun x ↦ ‖gradient (f n) x‖) 1 (riemannianVolume g) ≤ B) :
    let w : ℕ → Plane → ℝ := fun n ↦ chartScalarLocalization p (fun x ↦ χ x * f n x)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ hw : ∀ n, Integrable (w n) volume,
        CauchySeq (fun n ↦ (hw (φ n)).toL1 (w (φ n))) := by
  dsimp only
  let K : Set Plane := (extChartAt model p) '' tsupport χ
  have hK := chartScalarLocalization_fixedSupport p χ hc hs
  obtain ⟨C, hC, hboundC⟩ := localized_cutoff_bounds g p χ hχ hs K hK.1 hK.2.1
    Subset.rfl hK.2.2 (hmetric K hK.1 hK.2.1)
  let w : ℕ → Plane → ℝ := fun n ↦ chartScalarLocalization p (fun x ↦ χ x * f n x)
  have hw (n : ℕ) : ContDiff ℝ ∞ (w n) ∧ HasCompactSupport (w n) := by
    exact ⟨(contDiff_hasCompactSupport_chartScalarLocalization p _ (hχ.mul (hf n))
      (HasCompactSupport.of_compactSpace _) (tsupport_mul_subset_left.trans hs)).1,
      (contDiff_hasCompactSupport_chartScalarLocalization p _ (hχ.mul (hf n))
        (HasCompactSupport.of_compactSpace _) (tsupport_mul_subset_left.trans hs)).2.1⟩
  have hwi (n : ℕ) : Integrable (w n) volume := (hw n).1.continuous.integrable_of_hasCompactSupport (hw n).2
  have hwdi (n : ℕ) : Integrable (fderiv ℝ (w n)) volume :=
    ((hw n).1.continuous_fderiv (by simp)).integrable_of_hasCompactSupport ((hw n).2.fderiv (𝕜 := ℝ))
  have hAw (n : ℕ) : (∫ x, ‖w n x‖) ≤ (C * A).toReal := by
    rw [integral_norm_eq_lintegral_enorm (hwi n).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm (hwi n).aestronglyMeasurable]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC hA)
      ((hboundC (f n) (hf n)).1.trans (mul_le_mul_right (hbound n) C))
  have hBw (n : ℕ) : (∫ x, ‖fderiv ℝ (w n) x‖) ≤ (C * (A+B)).toReal := by
    rw [integral_norm_eq_lintegral_enorm (hwdi n).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm (hwdi n).aestronglyMeasurable]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr ⟨hA,hB⟩))
      ((hboundC (f n) (hf n)).2.trans (mul_le_mul_right (add_le_add (hbound n) (hgrad n)) C))
  obtain ⟨u, hu, φ, hφ, hlim⟩ := plane_smooth_compactness w (fun n ↦ (hw n).1)
    hK.1 (fun n ↦ hK.2.2 (f n)) hAw hBw
  refine ⟨φ, hφ, ?_⟩
  intro hwi'
  apply Filter.Tendsto.cauchySeq (x := hu.toL1 u)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (fun n ↦ memLp_one_iff_integrable.mpr (hwi' (φ n))) u
      (memLp_one_iff_integrable.mpr hu)).2
  exact hlim

omit [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem localization_sub (p : M) (u v : M → ℝ) :
    chartScalarLocalization p (u - v) = chartScalarLocalization p u - chartScalarLocalization p v := by
  funext z
  by_cases hz : z ∈ (extChartAt model p).target
  · have heq (f : M → ℝ) : chartScalarLocalization p f z =
        f ((extChartAt model p).symm z) := by
      dsimp only [chartScalarLocalization]
      exact Subtype.val_injective.extend_apply _ _ ⟨z,hz⟩
    simp only [heq, Pi.sub_apply]
  · have heq (f : M → ℝ) : chartScalarLocalization p f z = 0 := by
      dsimp only [chartScalarLocalization]
      apply Function.extend_apply'
      rintro ⟨x,hx⟩
      exact hz (hx ▸ x.property)
    simp only [heq, Pi.sub_apply, sub_self]

private theorem surface_L1_compactness (g : SmoothMetric M)
    (hmetric : ∀ (p : M) (K : Set Plane), IsCompact K → K ⊆ (extChartAt model p).target →
      ∃ B : ℝ, 0 < B ∧ ∀ (f : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
        ∀ z ∈ K, ‖fderiv ℝ (chartScalarLocalization p f) z‖ ≤
          B * ‖gradient f ((extChartAt model p).symm z)‖)
    (f : ℕ → M → ℝ) (hf : ∀ n, ContMDiff model 𝓘(ℝ, ℝ) ∞ (f n))
    {A B : ℝ≥0∞} (hA : A ≠ (∞ : ℝ≥0∞)) (hB : B ≠ (∞ : ℝ≥0∞))
    (hbound : ∀ n, eLpNorm (f n) 1 (riemannianVolume g) ≤ A)
    (hgrad : ∀ n, eLpNorm (fun x ↦ ‖gradient (f n) x‖) 1 (riemannianVolume g) ≤ B) :
    ∃ u : M → ℝ, Integrable u (riemannianVolume g) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n) - u) 1 (riemannianVolume g)) atTop (𝓝 0) := by
  classical
  obtain ⟨k,p,χ,hχ,_,hc,hs,hsum⟩ := exists_finite_chart_partition (M := M)
  let w (i : Fin k) (n : ℕ) : Plane → ℝ := chartScalarLocalization (p i) (fun x ↦ χ i x * f n x)
  have hwi (i : Fin k) (n : ℕ) : Integrable (w i n) volume := by
    have h := contDiff_hasCompactSupport_chartScalarLocalization (p i) _ ((hχ i).mul (hf n))
      (HasCompactSupport.of_compactSpace _) (tsupport_mul_subset_left.trans (hs i))
    exact h.1.continuous.integrable_of_hasCompactSupport h.2.1
  let W (i : Fin k) (n : ℕ) : Plane →₁[volume] ℝ := (hwi i n).toL1 (w i n)
  obtain ⟨φ,hφ,hcauchy⟩ := finite_cauchy_subsequence W (by
    intro i φ hφ
    obtain ⟨ψ,hψ,hcauchy⟩ := local_cauchy_subsequence g (p i) (χ i) (hχ i) (hc i) (hs i)
      (hmetric (p i)) (fun n ↦ f (φ n)) (fun n ↦ hf (φ n)) hA hB
      (fun n ↦ hbound (φ n)) (fun n ↦ hgrad (φ n))
    exact ⟨ψ,hψ,hcauchy (fun n ↦ hwi i (φ n))⟩)
  have hraw (i : Fin k) : Tendsto
      (fun nm : ℕ × ℕ ↦ eLpNorm (w i (φ nm.1) - w i (φ nm.2)) 1 volume) atTop (𝓝 0) := by
    have h := (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm _).mp (hcauchy i)
    convert h using 1
    funext nm
    apply eLpNorm_congr_ae
    exact ((hwi i (φ nm.1)).coeFn_toL1.sub (hwi i (φ nm.2)).coeFn_toL1).symm
  have hcompare (i : Fin k) : ∃ D : ℝ, 0 < D ∧ ∀ h : M → ℝ, Continuous h →
      tsupport h ⊆ tsupport (χ i) →
        eLpNorm h 1 (riemannianVolume g) ≤
          ENNReal.ofReal D * eLpNorm (chartScalarLocalization (p i) h) 1 volume := by
    let K : Set Plane := (extChartAt model (p i)) '' tsupport (χ i)
    have hK := chartScalarLocalization_fixedSupport (p i) (χ i) (hc i) (hs i)
    obtain ⟨D,hD,he⟩ := eLpNorm_chartScalarLocalization_compare g (p i) K hK.1 hK.2.1
      1 (by norm_num) (by norm_num)
    refine ⟨D,hD,fun h hh hhs ↦ ?_⟩
    exact (he h hh (hhs.trans (hs i)) (Set.image_mono hhs)).1
  choose D hD hcompare using hcompare
  have hmajor : Tendsto (fun nm : ℕ × ℕ ↦
      ∑ i, ENNReal.ofReal (D i) * eLpNorm (w i (φ nm.1) - w i (φ nm.2)) 1 volume)
      atTop (𝓝 0) := by
    have hm (i : Fin k) : Tendsto (fun nm : ℕ × ℕ ↦ ENNReal.ofReal (D i) *
        eLpNorm (w i (φ nm.1) - w i (φ nm.2)) 1 volume) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (D i)) (hraw i) (Or.inr ENNReal.ofReal_ne_top)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ hm i)
  have hfint (n : ℕ) : Integrable (f n) (riemannianVolume g) :=
    memLp_one_iff_integrable.mp ((hbound n).trans_lt (lt_top_iff_ne_top.mpr hA))
  let F (n : ℕ) : M →₁[riemannianVolume g] ℝ := (hfint (φ n)).toL1 (f (φ n))
  have hF : CauchySeq F := by
    apply (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm F).2
    have hraw' : Tendsto (fun nm : ℕ × ℕ ↦
        eLpNorm (f (φ nm.1) - f (φ nm.2)) 1 (riemannianVolume g)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
      intro nm
      have hdecomp : f (φ nm.1) - f (φ nm.2) =
          ∑ i, (fun x ↦ χ i x * f (φ nm.1) x - χ i x * f (φ nm.2) x) := by
        funext x
        simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hsum, one_mul]
      dsimp only
      rw [hdecomp]
      apply (eLpNorm_sum_le (by norm_num)).trans
      apply Finset.sum_le_sum
      intro i _
      have hsupp : tsupport (fun x ↦ χ i x * f (φ nm.1) x - χ i x * f (φ nm.2) x) ⊆
          tsupport (χ i) := by
        have heq : (fun x ↦ χ i x * f (φ nm.1) x - χ i x * f (φ nm.2) x) =
            (fun x ↦ χ i x * (f (φ nm.1) x - f (φ nm.2) x)) := by
          funext x
          exact (mul_sub _ _ _).symm
        rw [heq]
        exact tsupport_mul_subset_left
      have hcont : Continuous (fun x ↦ χ i x * f (φ nm.1) x - χ i x * f (φ nm.2) x) :=
        (((hχ i).mul (hf (φ nm.1))).sub ((hχ i).mul (hf (φ nm.2)))).continuous
      convert hcompare i _ hcont hsupp using 1
      change ENNReal.ofReal (D i) * eLpNorm (w i (φ nm.1) - w i (φ nm.2)) 1 volume =
        ENNReal.ofReal (D i) * eLpNorm (chartScalarLocalization (p i)
          ((fun x ↦ χ i x * f (φ nm.1) x) - (fun x ↦ χ i x * f (φ nm.2) x))) 1 volume
      rw [localization_sub]
    convert hraw' using 1
    funext nm
    apply eLpNorm_congr_ae
    exact (hfint (φ nm.1)).coeFn_toL1.sub (hfint (φ nm.2)).coeFn_toL1
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hF
  refine ⟨u,L1.integrable_coeFn u,φ,hφ,?_⟩
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F u).mp hu
  convert h using 1
  funext n
  exact eLpNorm_congr_ae ((hfint (φ n)).coeFn_toL1.symm.sub Filter.EventuallyEq.rfl)

end SurfaceCompactness
end CriticalPoint

open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- Common L12 bounds and actual-gradient L3/2 bounds give an actual L12
limit along a strict extraction, with preserved L12 bound and strong L1/L3
convergence for the original metric volume. -/
theorem exists_subseq_tendsto_L3_of_surface_gradient_bounds (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (f : ℕ → M → ℝ), (∀ n, ContMDiff model 𝓘(ℝ, ℝ) ∞ (f n)) →
    ∀ {A B : ℝ≥0∞}, A < (∞ : ℝ≥0∞) → B < (∞ : ℝ≥0∞) →
    (∀ n, eLpNorm (f n) 12 (riemannianVolume g) ≤ A) →
    (∀ n, eLpNorm (fun x ↦ ‖gradient (f n) x‖) (3 / 2) (riemannianVolume g) ≤ B) →
    ∃ u : M → ℝ, MemLp u 12 (riemannianVolume g) ∧ eLpNorm u 12 (riemannianVolume g) ≤ A ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n) - u) 1 (riemannianVolume g)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n) - u) 3 (riemannianVolume g)) atTop (𝓝 0) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro f hf A B hA hB hbound hgrad
  let μ := riemannianVolume g
  have hV1 : μ Set.univ ^ (1 - 1 / (12 : ℝ)) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
  have hV2 : μ Set.univ ^ (1 - 1 / (3 / 2 : ℝ)) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
  have hbound1 (n : ℕ) : eLpNorm (f n) 1 μ ≤ A * μ Set.univ ^ (1 - 1 / (12 : ℝ)) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
      (show (1 : ℝ≥0∞) ≤ 12 by norm_num) (hf n).continuous.aestronglyMeasurable
    norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one] at h ⊢
    exact h.trans (mul_le_mul_left (hbound n) _)
  have hgrad1 (n : ℕ) : eLpNorm (fun x ↦ ‖gradient (f n) x‖) 1 μ ≤
      B * μ Set.univ ^ (1 - 1 / (3 / 2 : ℝ)) := by
    have hm := (SurfaceCompactness.gradient_norm_continuous (f n) (hf n)).aestronglyMeasurable (μ := μ)
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (show (1 : ℝ≥0∞) ≤ 3 / 2 by
        rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
        norm_num) hm
    norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, ENNReal.toReal_div, div_one] at h ⊢
    exact h.trans (mul_le_mul_left (hgrad n) _)
  obtain ⟨u,hu,φ,hφ,hlim⟩ := SurfaceCompactness.surface_L1_compactness g
    (fun p K hK hU ↦ exists_chartScalarLocalization_gradient_bound g p K hK hU)
    f hf (ENNReal.mul_ne_top hA.ne hV1) (ENNReal.mul_ne_top hB.ne hV2) hbound1 hgrad1
  have hseq (n : ℕ) : MemLp (f (φ n)) 12 μ := (hbound (φ n)).trans_lt hA
  obtain ⟨hu12,hulimit,hlim3⟩ := memLp_twelve_and_tendsto_three_of_tendsto_one
    (memLp_one_iff_integrable.mpr hu) hseq hA (fun n ↦ hbound (φ n)) hlim
  exact ⟨u,hu12,hulimit,φ,hφ,hlim,hlim3⟩

end CriticalPoint
