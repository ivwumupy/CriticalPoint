module

public import CriticalPoint.Analysis.SurfaceCompactness
public import CriticalPoint.Geometry.ChartScalarLocalization
public import Mathlib.Analysis.Distribution.TestFunction
import CriticalPoint.Analysis.LpWeakSubsequence
import CriticalPoint.Analysis.ChartLocalizationLp
import CriticalPoint.Geometry.ChartPartitionOfUnity
import CriticalPoint.Geometry.ChartScalarGradientBound
import CriticalPoint.Geometry.ChartScalarLocalizationSupport
import CriticalPoint.Geometry.MetricChartUniformBounds
import CriticalPoint.Geometry.MetricChartVolumeIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genuine local weak gradients of the fixed-exponent surface limit

For a sequence of actual smooth surface scalars with common finite L12 bounds
and actual metric-gradient L3/2 bounds, choose the strong L1/L3 subsequence from
`SurfaceCompactness`. A measurable representative of the same L12 limit has a
genuine Euclidean L3/2 weak gradient after every smooth cutoff supported in a
true chart. The localized scalar itself also belongs to L3/2. Every directional
integration-by-parts identity is proved against actual compact smooth tests.
No weak limit, dual representation, localization estimate, connectedness, or
nonemptiness hypothesis is supplied.

Metric chart comparison and the actual gradient product rule give uniform
localized derivative L3/2 bounds. The scalar weak extraction theorem, based on
its proved L3-dual representation, applies to each of the two actual coordinate
derivatives. Strong localized L1 convergence passes smooth integration by parts
to those weak limits; the two scalar representatives reconstruct an actual
Euclidean vector weak gradient. Measurable chart norm comparison is established
from the original metric volume so this passage applies to the raw limit,
without assuming its continuity.

Source: Gu–Yau, `critical-points.pdf`, Proposition 4.1, at the fixed exponent
p=3/2 needed by the planned final rigidity route. This supplies local W1,3/2
representatives and strong L3 convergence. It does not assert the source's
all-exponent Sobolev weak convergence or construct the later projection limits.
-/

public section

open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology
noncomputable section
namespace CriticalPoint
namespace SurfaceWeakCompactness

private theorem smooth_weak_derivative {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    (∫ y : Plane, f y * fderiv ℝ (ψ : Plane → ℝ) y v) =
      -(∫ y : Plane, fderiv ℝ f y v * ψ y) := by
  have hd : Continuous (fun x ↦ fderiv ℝ f x v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ : ContDiff ℝ ∞ (ψ : Plane → ℝ) := ψ.contDiff
  have hdψ : Continuous (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    ((hd.mul hψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left)
    ((hf.continuous.mul hdψ).integrable_of_hasCompactSupport hc.mul_right)
    ((hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ ↦ hf.differentiable (by simp) x)
    (fun x _ ↦ hψ.differentiable (by simp) x)

private theorem tendsto_integral_mul_of_L1
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : ℕ → α → ℝ) (u a : α → ℝ) (hw : ∀ n, Integrable (w n) μ)
    (ha : AEStronglyMeasurable a μ) {C : ℝ} (hC : ∀ x, ‖a x‖ ≤ C)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n - u) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, w n x * a x ∂μ) atTop (𝓝 (∫ x, u x * a x ∂μ)) := by
  have hmajor : Tendsto (fun n ↦ ENNReal.ofReal C * eLpNorm (w n - u) 1 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hlim
      (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_integral_of_L1' (fun x ↦ u x * a x)
    (Eventually.of_forall fun n ↦ (hw n).mul_bdd ha (Eventually.of_forall hC))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
  intro n
  have hu : Integrable u μ := by
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 1 zero_lt_one).exists
    have hsub : MemLp (w n - u) 1 μ := hn.trans (by norm_num : (1 : ℝ≥0∞) < (∞ : ℝ≥0∞))
    have heq : u = w n - (w n - u) := by abel
    rw [heq]
    exact (hw n).sub (memLp_one_iff_integrable.mp hsub)
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (((hw n).aestronglyMeasurable.sub hu.aestronglyMeasurable).mul ha)
    (g := w n - u) (c := C) (p := 1)
    (Eventually.of_forall fun x ↦ by
      change ‖(w n x - u x) * a x‖ ≤ C * ‖w n x - u x‖
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  change eLpNorm ((fun x ↦ w n x * a x) - (fun x ↦ u x * a x)) 1 μ ≤ _
  convert h using 1
  congr 1
  funext x
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

private theorem exists_planar_weak_components
    (w : ℕ → Plane → ℝ) (u : Plane → ℝ)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hc : ∀ n, HasCompactSupport (w n))
    {B : ℝ≥0∞} (hB : B < (∞ : ℝ≥0∞))
    (hbound : ∀ n, eLpNorm (fderiv ℝ (w n)) (3 / 2) volume ≤ B)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n - u) 1 volume) atTop (𝓝 0)) :
    ∀ i : Fin 2, ∃ d : Plane → ℝ, MemLp d (3 / 2) volume ∧
      ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤,
        (∫ x, u x * fderiv ℝ (ψ : Plane → ℝ) x (EuclideanSpace.single i 1)) =
          -(∫ x, d x * ψ x) := by
  intro i
  let v : Plane := EuclideanSpace.single i 1
  let d (n : ℕ) (x : Plane) : ℝ := fderiv ℝ (w n) x v
  have hv : ‖v‖ = 1 := by simp [v]
  have hd (n : ℕ) : MemLp (d n) (3 / 2) volume := by
    have hdn : MemLp (fderiv ℝ (w n)) (3 / 2) volume := (hbound n).trans_lt hB
    exact hdn.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ v)
  have hdBound (n : ℕ) : eLpNorm (d n) (3 / 2) volume ≤ B := by
    apply le_trans _ (hbound n)
    apply eLpNorm_mono_ae (hd n).aestronglyMeasurable
    exact Eventually.of_forall fun x ↦ by
      simpa only [d,hv,mul_one] using (fderiv ℝ (w n) x).le_opNorm v
  let D (n : ℕ) : Lp ℝ (3 / 2) (volume : Measure Plane) := (hd n).toLp (d n)
  have hD (n : ℕ) : ‖D n‖ ≤ B.toReal := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hB.ne (hdBound n)
  obtain ⟨φ,hφ,Dlim,hweak⟩ := exists_weakLp_threeHalves_subsequence D hD
  refine ⟨Dlim,Lp.memLp Dlim,?_⟩
  intro ψ
  have hψ : MemLp (ψ : Plane → ℝ) 3 volume :=
    ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hleft : Tendsto
      (fun n ↦ ∫ x, w (φ n) x * fderiv ℝ (ψ : Plane → ℝ) x v) atTop
        (𝓝 (∫ x, u x * fderiv ℝ (ψ : Plane → ℝ) x v)) := by
    have hcont : Continuous (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x v) :=
      (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨C,hC⟩ := (ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v).exists_bound_of_continuous hcont
    exact tendsto_integral_mul_of_L1 (fun n ↦ w (φ n)) u _
      (fun n ↦ (hw (φ n)).continuous.integrable_of_hasCompactSupport (hc (φ n)))
      hcont.aestronglyMeasurable hC (hlim.comp hφ.tendsto_atTop)
  have hright : Tendsto (fun n ↦ -(∫ x, d (φ n) x * ψ x)) atTop
      (𝓝 (-(∫ x, Dlim x * ψ x))) := by
    have hh := (hweak (hψ.toLp ψ)).neg
    convert hh using 1
    · funext n
      congr 1
      apply integral_congr_ae
      filter_upwards [hψ.coeFn_toLp,(hd (φ n)).coeFn_toLp] with x hx hy
      rw [hx,hy,mul_comm]
    · congr 2
      apply integral_congr_ae
      filter_upwards [hψ.coeFn_toLp] with x hx
      rw [hx,mul_comm]
  apply tendsto_nhds_unique hleft
  convert hright using 1
  funext n
  exact smooth_weak_derivative (hw (φ n)) (hc (φ n)) v ψ

private theorem exists_planar_weak_gradient
    (w : ℕ → Plane → ℝ) (u : Plane → ℝ)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hc : ∀ n, HasCompactSupport (w n))
    {B : ℝ≥0∞} (hB : B < (∞ : ℝ≥0∞))
    (hbound : ∀ n, eLpNorm (fderiv ℝ (w n)) (3 / 2) volume ≤ B)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n - u) 1 volume) atTop (𝓝 0)) :
    ∃ G : Plane → Plane, MemLp G (3 / 2) volume ∧
      ∀ (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
        (∫ x, u x * fderiv ℝ (ψ : Plane → ℝ) x v) =
          -(∫ x, inner ℝ (G x) v * ψ x) := by
  choose d hd hweak using exists_planar_weak_components w u hw hc hB hbound hlim
  let b (i : Fin 2) : Plane := EuclideanSpace.single i 1
  let L (i : Fin 2) : ℝ →L[ℝ] Plane := (1 : ℝ →L[ℝ] ℝ).smulRight (b i)
  let G : Plane → Plane := fun x ↦ L 0 (d 0 x) + L 1 (d 1 x)
  have hG : MemLp G (3 / 2) volume :=
    ((hd 0).continuousLinearMap_comp (L 0)).add ((hd 1).continuousLinearMap_comp (L 1))
  refine ⟨G,hG,?_⟩
  intro v ψ
  have hb : v = v 0 • b 0 + v 1 • b 1 := by
    ext i
    fin_cases i <;> simp [b]
  have hdψ : ∀ i : Fin 2, Integrable (fun x ↦ u x * fderiv ℝ (ψ : Plane → ℝ) x (b i)) volume := by
    intro i
    have hui : Integrable u volume := by
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 1 zero_lt_one).exists
      have hu : MemLp (w n - u) 1 volume := hn.trans (by norm_num : (1 : ℝ≥0∞) < (∞ : ℝ≥0∞))
      have heq : u = w n - (w n - u) := by abel
      rw [heq]
      exact ((hw n).continuous.integrable_of_hasCompactSupport (hc n)).sub (memLp_one_iff_integrable.mp hu)
    have hcont : Continuous (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x (b i)) :=
      (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨C,hC⟩ := (ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (b i)).exists_bound_of_continuous hcont
    exact hui.mul_bdd hcont.aestronglyMeasurable (Eventually.of_forall hC)
  have hright : ∀ i : Fin 2, Integrable (fun x ↦ d i x * ψ x) volume := by
    intro i
    have hψ : MemLp (ψ : Plane → ℝ) 3 volume :=
      ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
    have : ENNReal.HolderConjugate (3 / 2 : ℝ≥0∞) 3 := by
      rw [ENNReal.holderConjugate_iff, ENNReal.inv_div (by norm_num) (by norm_num),
        ← one_div, ← ENNReal.add_div]
      norm_num [ENNReal.div_self]
    exact (hd i).integrable_mul hψ
  have hleft (x : Plane) : u x * fderiv ℝ (ψ : Plane → ℝ) x v =
      v 0 * (u x * fderiv ℝ (ψ : Plane → ℝ) x (b 0)) +
        v 1 * (u x * fderiv ℝ (ψ : Plane → ℝ) x (b 1)) := by
    conv_lhs => rw [hb]
    simp only [map_add,map_smul,smul_eq_mul]
    ring
  have hpoint (x : Plane) : inner ℝ (G x) v * ψ x =
      v 0 * (d 0 x * ψ x) + v 1 * (d 1 x * ψ x) := by
    simp only [G,L,ContinuousLinearMap.smulRight_apply,one_apply_eq_self,
      inner_add_left,real_inner_smul_left,b,EuclideanSpace.inner_single_left,map_one,one_mul]
    ring
  simp_rw [hleft,hpoint]
  rw [integral_add ((hdψ 0).const_mul _) ((hdψ 1).const_mul _),
    integral_add ((hright 0).const_mul _) ((hright 1).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul]
  rw [hweak 0 ψ,hweak 1 ψ]
  ring

end SurfaceWeakCompactness
end CriticalPoint


open Bundle MeasureTheory Set Function Filter
open scoped Manifold ContDiff Topology ENNReal

noncomputable section
namespace CriticalPoint
namespace SurfaceWeakCompactness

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

private theorem localized_cutoff_threeHalves_bounds (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hsource : tsupport χ ⊆ (extChartAt model p).source)
    (K : Set Plane) (hK : IsCompact K) (hKtarget : K ⊆ (extChartAt model p).target)
    (himage : (extChartAt model p) '' tsupport χ ⊆ K)
    (hLocK : ∀ f : M → ℝ, tsupport (chartScalarLocalization p (fun x ↦ χ x * f x)) ⊆ K)
    (hmetric : ∃ B : ℝ, 0 < B ∧ ∀ (f : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
      ∀ z ∈ K, ‖fderiv ℝ (chartScalarLocalization p f) z‖ ≤
        B * ‖gradient f ((extChartAt model p).symm z)‖) :
    ∃ C : ℝ≥0∞, C ≠ (∞ : ℝ≥0∞) ∧ ∀ f : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
      eLpNorm (chartScalarLocalization p (fun x ↦ χ x * f x)) (3 / 2) volume ≤
        C * eLpNorm f (3 / 2) (riemannianVolume g) ∧
      eLpNorm (fderiv ℝ (chartScalarLocalization p (fun x ↦ χ x * f x))) (3 / 2) volume ≤
        C * (eLpNorm f (3 / 2) (riemannianVolume g) +
          eLpNorm (fun x ↦ ‖gradient f x‖) (3 / 2) (riemannianVolume g)) := by
  obtain ⟨L, hL, hcompare⟩ := eLpNorm_chartScalarLocalization_compare g p K hK hKtarget
    (3 / 2) (by simp) (by finiteness)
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
  have hnorm : eLpNorm u (3 / 2) (riemannianVolume g) ≤
      ENNReal.ofReal E * eLpNorm f (3 / 2) (riemannianVolume g) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hu.continuous.aestronglyMeasurable
    exact Eventually.of_forall (fun x ↦ by
      change ‖χ x * f x‖ ≤ E * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hA (mem_range_self x)).trans (le_max_right _ _))
        (norm_nonneg _))
  constructor
  · calc
      _ ≤ ENNReal.ofReal L * eLpNorm u (3 / 2) (riemannianVolume g) :=
        (hcompare u hu.continuous (hus.trans hsource) ((Set.image_mono hus).trans himage)).2
      _ ≤ ENNReal.ofReal L * (ENNReal.ofReal E * eLpNorm f (3 / 2) (riemannianVolume g)) := by
        gcongr
      _ ≤ _ := by dsimp [C]; rw [← mul_assoc]; gcongr; exact le_add_right le_rfl
  · have hgrad := localized_gradient_eLpNorm_le p hKtarget hB.le u hu
      (HasCompactSupport.of_compactSpace u) (hus.trans hsource) (hLocK f) (hbound u hu) (3 / 2)
    have hgs : tsupport (fun x ↦ ‖gradient u x‖) ⊆ tsupport χ :=
      (gradient_norm_tsupport u).trans hus
    calc
      _ ≤ ENNReal.ofReal B *
          eLpNorm (chartScalarLocalization p (fun x ↦ ‖gradient u x‖)) (3 / 2) volume := hgrad
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal L *
          eLpNorm (fun x ↦ ‖gradient u x‖) (3 / 2) (riemannianVolume g)) := by
        gcongr
        exact (hcompare _ (gradient_norm_continuous u hu) (hgs.trans hsource)
          ((Set.image_mono hgs).trans himage)).2
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal L * (ENNReal.ofReal D *
          (eLpNorm f (3 / 2) (riemannianVolume g) +
            eLpNorm (fun x ↦ ‖gradient f x‖) (3 / 2) (riemannianVolume g)))) := by
        gcongr
        exact hcutoff f hf (3 / 2) (by
          rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
          norm_num) _
      _ = (ENNReal.ofReal L * (ENNReal.ofReal B * ENNReal.ofReal D)) *
          (eLpNorm f (3 / 2) (riemannianVolume g) +
            eLpNorm (fun x ↦ ‖gradient f x‖) (3 / 2) (riemannianVolume g)) := by ac_rfl
      _ ≤ _ := by
        apply mul_le_mul_left
        exact mul_le_mul_right (le_add_left (le_refl (ENNReal.ofReal B * ENNReal.ofReal D))) _

end SurfaceWeakCompactness
end CriticalPoint






open Set Function MeasureTheory
open scoped Manifold ENNReal ContDiff

noncomputable section
namespace CriticalPoint
namespace SurfaceWeakCompactness
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem localizationLp_on_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p f z = f ((extChartAt model p).symm z) := by
  dsimp only [chartScalarLocalization]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem localizationLp_off_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∉ (extChartAt model p).target) : chartScalarLocalization p f z = 0 := by
  dsimp only [chartScalarLocalization]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y, hy⟩
  exact hz (hy ▸ y.property)

omit [IsManifold model ∞ M] in
private theorem localizationLp_measurable (p : M) (f : M → ℝ) (hf : Measurable f) :
    Measurable (chartScalarLocalization p f) := by
  let U : Set Plane := (extChartAt model p).target
  have hU : MeasurableSet U := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hi : Measurable (fun z : U ↦ (extChartAt model p).symm z) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable
  exact (MeasurableEmbedding.subtype_coe hU).measurable_extend (hf.comp hi) measurable_const

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem localizationLp_support (p : M) (f : M → ℝ) (K : Set Plane)
    (hK : (extChartAt model p) '' tsupport f ⊆ K) :
    support (chartScalarLocalization p f) ⊆ K := by
  intro z hz
  have hzU : z ∈ (extChartAt model p).target := by
    by_contra hnot
    exact hz (localizationLp_off_target p f hnot)
  have hfx : f ((extChartAt model p).symm z) ≠ 0 := by
    simpa only [mem_support, localizationLp_on_target p f hzU] using hz
  exact hK ⟨(extChartAt model p).symm z, subset_tsupport f hfx,
    (extChartAt model p).right_inv hzU⟩

variable [CompactSpace M] [T2Space M]

private theorem localizationLp_power_integral (g : SmoothMetric M) (p : M)
    (f : M → ℝ) (hf : Measurable f)
    (hsource : tsupport f ⊆ (extChartAt model p).source) (r : ℝ) (hr : 0 < r) :
    (∫⁻ x, ‖f x‖ₑ ^ r ∂riemannianVolume g) =
      ∫⁻ z : Plane, ‖chartScalarLocalization p f z‖ₑ ^ r *
        ENNReal.ofReal (metricDensity g p z) := by
  have hsupp : support (fun x ↦ ‖f x‖ₑ ^ r) ⊆ (extChartAt model p).source := by
    intro x hx
    apply hsource (subset_tsupport f ?_)
    intro hzero
    apply hx
    simp only [hzero, enorm_zero, ENNReal.zero_rpow_of_pos hr]
  have hloc : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  rw [← setLIntegral_eq_of_support_subset hsupp, hloc,
    lintegral_metricChartVolume g p _ (hf.enorm.pow_const r)]
  calc
    (∫⁻ z in (extChartAt model p).target,
        ‖f ((extChartAt model p).symm z)‖ₑ ^ r *
          ENNReal.ofReal (metricDensity g p z)) =
        ∫⁻ z in (extChartAt model p).target,
          ‖chartScalarLocalization p f z‖ₑ ^ r *
            ENNReal.ofReal (metricDensity g p z) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := model) p).measurableSet]
        with z hz
      rw [localizationLp_on_target p f hz]
    _ = _ := by
      apply setLIntegral_eq_of_support_subset
      intro z hz
      by_contra hnot
      apply hz
      simp only [localizationLp_off_target p f hnot, enorm_zero,
        ENNReal.zero_rpow_of_pos hr, zero_mul]

private theorem localizationLp_density_comparison (g : SmoothMetric M) (p : M)
    (K : Set Plane) (c C : ℝ)
    (hbound : ∀ z ∈ K, c ≤ metricDensity g p z ∧ metricDensity g p z ≤ C)
    (f : M → ℝ) (hf : Measurable f)
    (hsource : tsupport f ⊆ (extChartAt model p).source)
    (hsupport : (extChartAt model p) '' tsupport f ⊆ K)
    (q : ℝ≥0∞) (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) :
    ENNReal.ofReal c ^ (1 / q.toReal) *
        eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) ≤
      eLpNorm f q (riemannianVolume g) ∧
    eLpNorm f q (riemannianVolume g) ≤
      ENNReal.ofReal C ^ (1 / q.toReal) *
        eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) := by
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hrinv : 0 ≤ 1 / q.toReal := (one_div_pos.mpr hr).le
  let a : Plane → ℝ≥0∞ := fun z ↦ ‖chartScalarLocalization p f z‖ₑ ^ q.toReal
  have hsupp := localizationLp_support p f K hsupport
  have hbounds (z : Plane) :
      ENNReal.ofReal c * a z ≤ a z * ENNReal.ofReal (metricDensity g p z) ∧
      a z * ENNReal.ofReal (metricDensity g p z) ≤ ENNReal.ofReal C * a z := by
    by_cases hz : z ∈ K
    · obtain ⟨hlo, hhi⟩ := hbound z hz
      constructor
      · simpa only [mul_comm] using
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hlo) (a z)
      · simpa only [mul_comm] using
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hhi) (a z)
    · have hfzero : chartScalarLocalization p f z = 0 := by
        by_contra hnonzero
        exact hz (hsupp hnonzero)
      simp only [a, hfzero, enorm_zero, ENNReal.zero_rpow_of_pos hr, mul_zero, zero_mul,
        le_refl, and_self]
  have hlow : ENNReal.ofReal c * (∫⁻ z, a z) ≤
      ∫⁻ z, a z * ENNReal.ofReal (metricDensity g p z) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (fun z ↦ (hbounds z).1)
  have hhigh : (∫⁻ z, a z * ENNReal.ofReal (metricDensity g p z)) ≤
      ENNReal.ofReal C * ∫⁻ z, a z := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (fun z ↦ (hbounds z).2)
  have hfm : AEStronglyMeasurable (chartScalarLocalization p f) (volume : Measure Plane) :=
    (localizationLp_measurable p f hf).aestronglyMeasurable
  have hfg : AEStronglyMeasurable f (riemannianVolume g) := hf.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop hfm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop hfg,
    localizationLp_power_integral g p f hf hsource q.toReal hr]
  constructor
  · simpa only [ENNReal.mul_rpow_of_nonneg _ _ hrinv] using
      ENNReal.rpow_le_rpow hlow hrinv
  · simpa only [ENNReal.mul_rpow_of_nonneg _ _ hrinv] using
      ENNReal.rpow_le_rpow hhigh hrinv


private theorem measurable_localization_compare (g : SmoothMetric M) (p : M)
    (K : Set Plane) (hK : IsCompact K) (hU : K ⊆ (extChartAt model p).target)
    (q : ℝ≥0∞) (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : M → ℝ, Measurable f →
      tsupport f ⊆ (extChartAt model p).source →
      (extChartAt model p) '' tsupport f ⊆ K →
      eLpNorm f q (riemannianVolume g) ≤
          ENNReal.ofReal B * eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) ∧
      eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) ≤
          ENNReal.ofReal B * eLpNorm f q (riemannianVolume g) := by
  obtain ⟨c, C, hc, hcC, hbounds⟩ := exists_metricChart_uniformBounds g p K hK hU
  let a : ℝ := c ^ (1 / q.toReal)
  let b : ℝ := C ^ (1 / q.toReal)
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  have hb : 0 < b := Real.rpow_pos_of_pos (hc.trans_le hcC) _
  refine ⟨max a⁻¹ b, hb.trans_le (le_max_right _ _), ?_⟩
  intro f hf hsource hsupport
  obtain ⟨hlo, hhi⟩ := localizationLp_density_comparison g p K c C
    (fun z hz ↦ ⟨(hbounds z hz).1, (hbounds z hz).2.1⟩)
    f hf hsource hsupport q hq0 hqtop
  rw [ENNReal.ofReal_rpow_of_pos hc] at hlo
  rw [ENNReal.ofReal_rpow_of_pos (hc.trans_le hcC)] at hhi
  change ENNReal.ofReal a * eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) ≤
    eLpNorm f q (riemannianVolume g) at hlo
  change eLpNorm f q (riemannianVolume g) ≤ ENNReal.ofReal b *
    eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) at hhi
  constructor
  · exact hhi.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  · have hlower : eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) ≤
        ENNReal.ofReal a⁻¹ * eLpNorm f q (riemannianVolume g) := by
      calc
        eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) =
            (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a *
              eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne'
            ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal a)⁻¹ * eLpNorm f q (riemannianVolume g) :=
          mul_le_mul_right hlo _
        _ = _ := by rw [ENNReal.ofReal_inv_of_pos ha]
    exact hlower.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)

end SurfaceWeakCompactness
end CriticalPoint

open Bundle MeasureTheory Filter Set
open scoped ContDiff Manifold ENNReal Topology
noncomputable section
namespace CriticalPoint
namespace SurfaceWeakCompactness
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

omit [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem localization_sub (p : M) (f h : M → ℝ) :
    chartScalarLocalization p (f - h) = chartScalarLocalization p f - chartScalarLocalization p h := by
  funext z
  by_cases hz : z ∈ (extChartAt model p).target
  · simp only [localizationLp_on_target p _ hz,Pi.sub_apply]
  · simp only [localizationLp_off_target p _ hz,Pi.sub_apply,sub_self]

private theorem localized_strong_L1 (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ (extChartAt model p).source)
    (f : ℕ → M → ℝ) (hf : ∀ n, Measurable (f n))
    (u : M → ℝ) (hu : Measurable u)
    (hlim : Tendsto (fun n ↦ eLpNorm (f n - u) 1 (riemannianVolume g)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm
      (chartScalarLocalization p (fun x ↦ χ x * f n x) -
        chartScalarLocalization p (fun x ↦ χ x * u x)) 1 volume) atTop (𝓝 0) := by
  let K : Set Plane := (extChartAt model p) '' tsupport χ
  have hK := chartScalarLocalization_fixedSupport p χ hc hs
  obtain ⟨D,hD,hcompare⟩ := measurable_localization_compare g p K hK.1 hK.2.1
    1 (by norm_num) (by norm_num)
  obtain ⟨A,hA⟩ := (isCompact_range hχ.continuous.norm).bddAbove
  have hmajor : Tendsto (fun n ↦ (ENNReal.ofReal D * ENNReal.ofReal A) *
      eLpNorm (f n-u) 1 (riemannianVolume g)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim
      (a := ENNReal.ofReal D * ENNReal.ofReal A)
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
  intro n
  let h : M → ℝ := fun x ↦ χ x * f n x - χ x * u x
  have hm : Measurable h := (hχ.continuous.measurable.mul (hf n)).sub (hχ.continuous.measurable.mul hu)
  have heq : h = fun x ↦ χ x * (f n x-u x) := by funext x; exact (mul_sub _ _ _).symm
  have hsupport : tsupport h ⊆ tsupport χ := by rw [heq]; exact tsupport_mul_subset_left
  have hloc : chartScalarLocalization p h = chartScalarLocalization p (fun x ↦ χ x * f n x) -
      chartScalarLocalization p (fun x ↦ χ x * u x) :=
    localization_sub p _ _
  dsimp only
  rw [← hloc]
  calc
    _ ≤ ENNReal.ofReal D * eLpNorm h 1 (riemannianVolume g) :=
      (hcompare h hm (hsupport.trans hs) (Set.image_mono hsupport)).2
    _ ≤ ENNReal.ofReal D * (ENNReal.ofReal A * eLpNorm (f n-u) 1 (riemannianVolume g)) := by
      apply mul_le_mul_right
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.aestronglyMeasurable
      filter_upwards [] with x
      rw [heq]
      change ‖χ x * (f n x-u x)‖ ≤ A * ‖f n x-u x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA (mem_range_self x)) (norm_nonneg _)
    _ = _ := by rw [mul_assoc]

private theorem local_surface_weak_gradient (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (f : ℕ → M → ℝ), (∀ n, ContMDiff model 𝓘(ℝ, ℝ) ∞ (f n)) →
    ∀ {A B : ℝ≥0∞}, A < (∞ : ℝ≥0∞) → B < (∞ : ℝ≥0∞) →
    (∀ n, eLpNorm (f n) 12 (riemannianVolume g) ≤ A) →
    (∀ n, eLpNorm (fun x ↦ ‖gradient (f n) x‖) (3 / 2) (riemannianVolume g) ≤ B) →
    ∀ (u : M → ℝ), Measurable u →
    Tendsto (fun n ↦ eLpNorm (f n-u) 1 (riemannianVolume g)) atTop (𝓝 0) →
    ∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ χ →
    tsupport χ ⊆ (extChartAt model p).source →
    ∃ G : Plane → Plane, MemLp G (3 / 2) volume ∧
      ∀ (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
        (∫ z, chartScalarLocalization p (fun x ↦ χ x * u x) z *
          fderiv ℝ (ψ : Plane → ℝ) z v) = -(∫ z, inner ℝ (G z) v * ψ z) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro f hf A B hA hB hbound hgrad u hu hlim p χ hχ hs
  have hc : HasCompactSupport χ := HasCompactSupport.of_compactSpace χ
  let K : Set Plane := (extChartAt model p) '' tsupport χ
  have hK := chartScalarLocalization_fixedSupport p χ hc hs
  obtain ⟨D,hD,hlocal⟩ := localized_cutoff_threeHalves_bounds g p χ hχ hs K hK.1 hK.2.1
    Subset.rfl hK.2.2 (exists_chartScalarLocalization_gradient_bound g p K hK.1 hK.2.1)
  let μ := riemannianVolume g
  let V : ℝ≥0∞ := μ Set.univ ^ (2 / 3 - 1 / 12 : ℝ)
  have hV : V ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
  have hbound32 (n : ℕ) : eLpNorm (f n) (3 / 2) μ ≤ A * V := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
      (show (3 / 2 : ℝ≥0∞) ≤ 12 by
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
        norm_num) (hf n).continuous.aestronglyMeasurable
    norm_num only [ENNReal.toReal_div,ENNReal.toReal_ofNat] at h
    dsimp [V]
    norm_num only at ⊢
    exact h.trans (mul_le_mul_left (hbound n) _)
  let w (n : ℕ) : Plane → ℝ := chartScalarLocalization p (fun x ↦ χ x * f n x)
  have hw (n : ℕ) : ContDiff ℝ ∞ (w n) ∧ HasCompactSupport (w n) := by
    have h := contDiff_hasCompactSupport_chartScalarLocalization p _ (hχ.mul (hf n))
      (HasCompactSupport.of_compactSpace _) (tsupport_mul_subset_left.trans hs)
    exact ⟨h.1,h.2.1⟩
  apply exists_planar_weak_gradient w (chartScalarLocalization p (fun x ↦ χ x * u x))
    (fun n ↦ (hw n).1) (fun n ↦ (hw n).2)
    (B := D * (A * V + B))
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hD
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hA.ne hV,hB.ne⟩)))
  · intro n
    exact (hlocal (f n) (hf n)).2.trans
      (mul_le_mul_right (add_le_add (hbound32 n) (hgrad n)) D)
  · exact localized_strong_L1 g p χ hχ hc hs f (fun n ↦ (hf n).continuous.measurable) u hu hlim

end SurfaceWeakCompactness
end CriticalPoint


open Bundle MeasureTheory Filter Set
open scoped ContDiff Manifold ENNReal Topology
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- A fixed-exponent compactness theorem for actual smooth scalars: one measurable
L12 limit, one strict extraction with strong L1/L3 convergence, and genuine local
W1,3/2 representatives after every smooth cutoff in a true chart. -/
theorem exists_subseq_surface_L3_with_local_weak_gradient (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (f : ℕ → M → ℝ), (∀ n, ContMDiff model 𝓘(ℝ, ℝ) ∞ (f n)) →
    ∀ {A B : ℝ≥0∞}, A < (∞ : ℝ≥0∞) → B < (∞ : ℝ≥0∞) →
    (∀ n, eLpNorm (f n) 12 (riemannianVolume g) ≤ A) →
    (∀ n, eLpNorm (fun x ↦ ‖gradient (f n) x‖) (3 / 2) (riemannianVolume g) ≤ B) →
    ∃ u : M → ℝ, Measurable u ∧ MemLp u 12 (riemannianVolume g) ∧
      eLpNorm u 12 (riemannianVolume g) ≤ A ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n)-u) 1 (riemannianVolume g)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n)-u) 3 (riemannianVolume g)) atTop (𝓝 0) ∧
        ∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ χ →
        tsupport χ ⊆ (extChartAt model p).source →
        MemLp (chartScalarLocalization p (fun x ↦ χ x * u x)) (3 / 2) volume ∧
        ∃ G : Plane → Plane, MemLp G (3 / 2) volume ∧
          ∀ (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
            (∫ z, chartScalarLocalization p (fun x ↦ χ x * u x) z *
              fderiv ℝ (ψ : Plane → ℝ) z v) = -(∫ z, inner ℝ (G z) v * ψ z) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro f hf A B hA hB hbound hgrad
  obtain ⟨u,hu,hub,φ,hφ,hlim1,hlim3⟩ := exists_subseq_tendsto_L3_of_surface_gradient_bounds
    g f hf hA hB hbound hgrad
  let u' : M → ℝ := hu.aestronglyMeasurable.mk u
  have huu : u =ᵐ[riemannianVolume g] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hu'm : Measurable u' := hu.aestronglyMeasurable.measurable_mk
  have hu' : MemLp u' 12 (riemannianVolume g) := hu.ae_eq huu
  have hnorm : eLpNorm u' 12 (riemannianVolume g) ≤ A := by
    rw [eLpNorm_congr_ae huu.symm]
    exact hub
  have hnormeq (n : ℕ) (r : ℝ≥0∞) :
      eLpNorm (f (φ n)-u') r (riemannianVolume g) = eLpNorm (f (φ n)-u) r (riemannianVolume g) :=
    eLpNorm_congr_ae (EventuallyEq.rfl.sub huu.symm)
  have hlim1' : Tendsto (fun n ↦ eLpNorm (f (φ n)-u') 1 (riemannianVolume g)) atTop (𝓝 0) := by
    simpa only [hnormeq] using hlim1
  refine ⟨u',hu'm,hu',hnorm,φ,hφ,hlim1',?_,?_⟩
  · simpa only [hnormeq] using hlim3
  · intro p χ hχ hs
    constructor
    · have hc : HasCompactSupport χ := HasCompactSupport.of_compactSpace χ
      have hK := chartScalarLocalization_fixedSupport p χ hc hs
      obtain ⟨D,hD,hcompare⟩ := SurfaceWeakCompactness.measurable_localization_compare g p
        ((extChartAt model p) '' tsupport χ) hK.1 hK.2.1 (3 / 2) (by simp) (by finiteness)
      obtain ⟨C,hC⟩ := (isCompact_range hχ.continuous.norm).bddAbove
      have hu32 : MemLp u' (3 / 2) (riemannianVolume g) := hu'.mono_exponent (by
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
        norm_num)
      have hmul : eLpNorm (fun x ↦ χ x * u' x) (3 / 2) (riemannianVolume g) ≤
          ENNReal.ofReal C * eLpNorm u' (3 / 2) (riemannianVolume g) := by
        apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          ((hχ.continuous.measurable.mul hu'm).aestronglyMeasurable)
        filter_upwards [] with x
        change ‖χ x * u' x‖ ≤ C * ‖u' x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC (mem_range_self x)) (norm_nonneg _)
      have hb := (hcompare (fun x ↦ χ x * u' x) (hχ.continuous.measurable.mul hu'm)
        (tsupport_mul_subset_left.trans hs) (Set.image_mono tsupport_mul_subset_left)).2
      exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top
        (hmul.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top hu32)))
    · exact SurfaceWeakCompactness.local_surface_weak_gradient g (fun n ↦ f (φ n))
        (fun n ↦ hf (φ n)) hA hB (fun n ↦ hbound (φ n)) (fun n ↦ hgrad (φ n))
        u' hu'm hlim1' p χ hχ hs

end CriticalPoint
