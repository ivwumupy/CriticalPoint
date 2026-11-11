module

public import CriticalPoint.Geometry.NormalizedLogEnergyEstimates
public import CriticalPoint.Geometry.SurfaceCutoffLocalizationLp
public import Mathlib.Analysis.Distribution.TestFunction
import CriticalPoint.Analysis.LpWeakSubsequence
import CriticalPoint.Analysis.ChartLocalizationLp
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Geometry.Manifold.Algebra.Structures
import CriticalPoint.Analysis.WeakLpProduct
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Actual truncated L2 energy of a normalized logarithmic-energy limit

For a genuine normalized sequence of positive-eigenvalue Morse eigenfunctions
with regular zero and uniformly bounded critical count on one compact connected
Hausdorff smooth Borel surface, take any measurable strong-L3 limit of the actual
logarithmic energies. Every true chart localization of a smooth cutoff times
that limit, and any actual L3/2 weak gradient satisfying its native compact-test
integration-by-parts identity, has square-integrable gradient on every strict
integer sublevel set. One constant bounds that actual energy by C*m for m>=1.
All original gradients and volumes use the explicit original metric. The generic
smooth-sequence theorem also proves the same conclusion from explicit Lorentzian
gradient-majorant bounds, scalar L12 and gradient L3/2 bounds, with no eigenfunction
or regularity hypotheses. No
truncated estimate, lower-semicontinuity certificate, derivative convergence,
extra extraction, or diverging-eigenvalue premise is assumed.

The original Lorentzian bound and the uniform normalized scalar L2 bound give
weighted cutoff-gradient L2 norms at most K/sqrt(R) for R>=1. Genuine chart
metric/density comparison transports this to the actual Euclidean derivatives.
Reextract their scalar L3/2 components; strong L1 convergence passes smooth
integration by parts, and the fundamental lemma identifies the extracted fields
with the given weak gradient. The coefficient 1/sqrt(R^2+t^2) is bounded and
Lipschitz, so strong L3 convergence gives moving L3 tests. Genuine Hilbert-space
Riesz representation and sequential Banach-Alaoglu extract the weighted L2
fields. The moving strong/weak pairings and the fundamental lemma identify
these fields with the weighted given gradient, preserving the L2 bound. On
|f|<m with R=m, unweighting costs at most 2*m^2 and yields the linear bound,
including actual integrability rather than a totalized-integral inequality.

Source: Gu-Yau, `critical-points.pdf`, Proposition 4.2 and the truncated-energy
input to Theorem 5.4, pp. 13 and 18-19. Only the O(m) bound used there is asserted;
the paper's sharp constant is not needed for this chart-localized version.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Bundle MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ContDiff Manifold
noncomputable section
namespace CriticalPoint.LogEnergyLimitTruncatedEnergy

private instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
private instance : Fact ((3 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) := ⟨by simp⟩

private instance : Fact ((2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) := ⟨by simp⟩

private theorem weak_L2_subsequence
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [MeasureTheory.IsSeparable μ]
    (H : ℕ → Lp ℝ 2 μ) {C : ℝ} (hbound : ∀ n, ‖H n‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : Lp ℝ 2 μ, ‖h‖ ≤ C ∧
      ∀ ψ : Lp ℝ 2 μ,
        Tendsto (fun n ↦ ∫ x, ψ x * H (φ n) x ∂μ) atTop (𝓝 (∫ x, ψ x * h x ∂μ)) := by
  let R := InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)
  let D : ℕ → WeakDual ℝ (Lp ℝ 2 μ) := fun n ↦ StrongDual.toWeakDual (R (H n))
  have hD (n : ℕ) : D n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 2 μ)) C := by
    change dist (R (H n)) 0 ≤ C
    simpa only [dist_zero_right, R.norm_map] using hbound n
  obtain ⟨L,hL,φ,hφ,hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 μ) 0 C).subseq_of_frequently_in
      (Eventually.frequently (Eventually.of_forall hD))
  let h : Lp ℝ 2 μ := R.symm (WeakDual.toStrongDual L)
  have hh : ‖h‖ ≤ C := by
    change ‖R.symm (WeakDual.toStrongDual L)‖ ≤ C
    rw [R.symm.norm_map]
    simpa only [mem_preimage,Metric.mem_closedBall,dist_zero_right] using hL
  refine ⟨φ,hφ,h,hh,fun ψ ↦ ?_⟩
  have hp (n : ℕ) : D n ψ = ∫ x, ψ x * H n x ∂μ := by
    change R (H n) ψ = _
    rw [InnerProductSpace.toDual_apply_apply,L2.inner_def]
    simp only [RCLike.inner_apply,conj_trivial]
  have hl : L ψ = ∫ x, ψ x * h x ∂μ := by
    rw [← WeakDual.toStrongDual_apply]
    change WeakDual.toStrongDual L ψ = _
    rw [← InnerProductSpace.toDual_symm_apply,L2.inner_def]
    simp only [RCLike.inner_apply,conj_trivial]
    rfl
  simpa only [hp,hl,Function.comp_def] using
    (WeakDual.eval_continuous ψ).continuousAt.tendsto.comp hlim

private theorem mul_test_tendsto_L3
    (cSeq : ℕ → Plane → ℝ) (c : Plane → ℝ)
    (hcSeq : ∀ n, AEStronglyMeasurable (cSeq n) volume)
    (hc : AEStronglyMeasurable c volume) {A : ℝ}
    (hbound : ∀ n x, ‖cSeq n x‖ ≤ A) (hboundc : ∀ x, ‖c x‖ ≤ A)
    (hlim : Tendsto (fun n ↦ eLpNorm (cSeq n-c) 3 volume) atTop (𝓝 0))
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    let hψ : MemLp (fun x ↦ c x * ψ x) 3 volume := by
      apply (ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).of_le_mul
        (hc.mul ψ.contDiff.continuous.aestronglyMeasurable) (c := A)
      exact Eventually.of_forall fun x ↦ by
        change ‖c x * ψ x‖ ≤ A * ‖ψ x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hboundc x) (norm_nonneg _)
    let hψSeq : ∀ n, MemLp (fun x ↦ cSeq n x * ψ x) 3 volume := fun n ↦ by
      apply (ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).of_le_mul
        ((hcSeq n).mul ψ.contDiff.continuous.aestronglyMeasurable) (c := A)
      exact Eventually.of_forall fun x ↦ by
        change ‖cSeq n x * ψ x‖ ≤ A * ‖ψ x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbound n x) (norm_nonneg _)
    Tendsto (fun n ↦ (hψSeq n).toLp (fun x ↦ cSeq n x * ψ x)) atTop
      (𝓝 (hψ.toLp (fun x ↦ c x * ψ x))) := by
  dsimp only
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  obtain ⟨D,hD⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
  have hmajor : Tendsto (fun n ↦ ENNReal.ofReal D * eLpNorm (cSeq n-c) 3 volume)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
  intro n
  have heq : ((fun x ↦ cSeq n x * ψ x) - fun x ↦ c x * ψ x) =
      fun x ↦ (cSeq n x-c x) * ψ x := by funext x; simp only [Pi.sub_apply]; ring
  dsimp only
  rw [heq]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (((hcSeq n).sub hc).mul ψ.contDiff.continuous.aestronglyMeasurable)
  filter_upwards [] with x
  change ‖(cSeq n x-c x) * ψ x‖ ≤ D * ‖cSeq n x-c x‖
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _)

private theorem weighted_L2_bound_of_weak_L3Half
    (gSeq : ℕ → Plane → ℝ) (g : Plane → ℝ)
    (hgSeq : ∀ n, MemLp (gSeq n) (3 / 2) volume) (hg : MemLp g (3 / 2) volume)
    {C : ℝ} (hbound : ∀ n, ‖(hgSeq n).toLp (gSeq n)‖ ≤ C)
    (hweak : ∀ ψ : Lp ℝ 3 (volume : Measure Plane),
      Tendsto (fun n ↦ ∫ x, ψ x * gSeq n x) atTop (𝓝 (∫ x, ψ x * g x)))
    (cSeq : ℕ → Plane → ℝ) (c : Plane → ℝ)
    (hcSeq : ∀ n, AEStronglyMeasurable (cSeq n) volume)
    (hc : AEStronglyMeasurable c volume) {A : ℝ}
    (hcbound : ∀ n x, ‖cSeq n x‖ ≤ A) (hcboundc : ∀ x, ‖c x‖ ≤ A)
    (hclim : Tendsto (fun n ↦ eLpNorm (cSeq n-c) 3 volume) atTop (𝓝 0))
    (hHSeq : ∀ n, MemLp (fun x ↦ cSeq n x * gSeq n x) 2 volume)
    {B : ℝ} (hHbound : ∀ n, ‖(hHSeq n).toLp (fun x ↦ cSeq n x*gSeq n x)‖ ≤ B) :
    ∃ hH : MemLp (fun x ↦ c x * g x) 2 volume,
      ‖hH.toLp (fun x ↦ c x*g x)‖ ≤ B := by
  let W (n : ℕ) : Lp ℝ (3 / 2) (volume : Measure Plane) := (hgSeq n).toLp (gSeq n)
  let H (n : ℕ) : Lp ℝ 2 (volume : Measure Plane) := (hHSeq n).toLp (fun x ↦ cSeq n x*gSeq n x)
  obtain ⟨φ,hφ,h,hh,hHweak⟩ := weak_L2_subsequence H hHbound
  have hprod : MemLp (fun x ↦ c x*g x) (3 / 2) volume := by
    apply hg.of_le_mul (hc.mul hg.aestronglyMeasurable) (c := A)
    filter_upwards [] with x
    change ‖c x*g x‖ ≤ A*‖g x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hcboundc x) (norm_nonneg _)
  have hsame : (h : Plane → ℝ) =ᵐ[volume] (fun x ↦ c x*g x) := by
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp h).locallyIntegrable (by norm_num))
      (hprod.locallyIntegrable (by
        rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
        norm_num))
    intro ψ hψ hcψ
    let ψT : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ := ⟨ψ,hψ,hcψ,by simp⟩
    have hψ2 : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hcψ
    have hψ3 : MemLp ψ 3 volume := hψ.continuous.memLp_of_hasCompactSupport hcψ
    have htest (n : ℕ) : MemLp (fun x ↦ cSeq n x*ψ x) 3 volume := by
      apply hψ3.of_le_mul ((hcSeq n).mul hψ.continuous.aestronglyMeasurable) (c := A)
      filter_upwards [] with x
      change ‖cSeq n x*ψ x‖ ≤ A*‖ψ x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hcbound n x) (norm_nonneg _)
    have htest0 : MemLp (fun x ↦ c x*ψ x) 3 volume := by
      apply hψ3.of_le_mul (hc.mul hψ.continuous.aestronglyMeasurable) (c := A)
      filter_upwards [] with x
      change ‖c x*ψ x‖ ≤ A*‖ψ x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hcboundc x) (norm_nonneg _)
    have htestlim : Tendsto (fun n ↦ (htest n).toLp (fun x ↦ cSeq n x*ψ x)) atTop
        (𝓝 (htest0.toLp (fun x ↦ c x*ψ x))) :=
      mul_test_tendsto_L3 cSeq c hcSeq hc hcbound hcboundc hclim ψT
    have hWweak : ∀ q : Lp ℝ 3 (volume : Measure Plane),
        Tendsto (fun n ↦ ∫ x, q x * W (φ n) x) atTop
          (𝓝 (∫ x, q x * hg.toLp g x)) := by
      intro q
      have hq := (hweak q).comp hφ.tendsto_atTop
      convert hq using 1
      · funext n
        apply integral_congr_ae
        filter_upwards [(hgSeq (φ n)).coeFn_toLp] with x hx
        rw [hx]
      · congr 1
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toLp] with x hx
        rw [hx]
    have hp := tendsto_integral_mul_of_strongLp_weakLp
      (htestlim.comp hφ.tendsto_atTop) hWweak (fun n ↦ hbound (φ n))
    have hL := hHweak (hψ2.toLp ψ)
    have hL' : Tendsto (fun n ↦ ∫ x, cSeq (φ n) x*ψ x*gSeq (φ n) x) atTop
        (𝓝 (∫ x, ψ x*h x)) := by
      convert hL using 1
      · funext n
        apply integral_congr_ae
        filter_upwards [hψ2.coeFn_toLp,(hHSeq (φ n)).coeFn_toLp] with x hx hy
        rw [hx,hy]
        ring
      · congr 1
        apply integral_congr_ae
        filter_upwards [hψ2.coeFn_toLp] with x hx
        rw [hx]
    have hp' : Tendsto (fun n ↦ ∫ x, cSeq (φ n) x*ψ x*gSeq (φ n) x) atTop
        (𝓝 (∫ x, ψ x*(c x*g x))) := by
      convert hp using 1
      · funext n
        apply integral_congr_ae
        filter_upwards [(htest (φ n)).coeFn_toLp,(hgSeq (φ n)).coeFn_toLp] with x hx hy
        change cSeq (φ n) x*ψ x*gSeq (φ n) x =
          (htest (φ n)).toLp (fun x ↦ cSeq (φ n) x*ψ x) x * (hgSeq (φ n)).toLp (gSeq (φ n)) x
        rw [hx,hy]
      · congr 1
        apply integral_congr_ae
        filter_upwards [htest0.coeFn_toLp,hg.coeFn_toLp] with x hx hy
        rw [hx,hy]
        ring
    simpa only [smul_eq_mul] using tendsto_nhds_unique hL' hp'
  have hH : MemLp (fun x ↦ c x*g x) 2 volume := (Lp.memLp h).ae_eq hsame
  refine ⟨hH,?_⟩
  have heq : hH.toLp (fun x ↦ c x*g x) = h := by
    apply Lp.ext
    exact hH.coeFn_toLp.trans hsame.symm
  rwa [heq]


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

private theorem exists_weak_derivative_subsequence
    (w : ℕ → Plane → ℝ) (f : Plane → ℝ) (G : Plane → Plane)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hc : ∀ n, HasCompactSupport (w n))
    {B : ℝ≥0∞} (hB : B < (∞ : ℝ≥0∞))
    (hbound : ∀ n, eLpNorm (fderiv ℝ (w n)) (3 / 2) volume ≤ B)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n-f) 1 volume) atTop (𝓝 0))
    (hG : MemLp G (3 / 2) volume)
    (hgrad : ∀ (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ x, f x * fderiv ℝ (ψ : Plane → ℝ) x v) = -(∫ x, inner ℝ (G x) v * ψ x))
    (i : Fin 2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ψ : Lp ℝ 3 (volume : Measure Plane),
        Tendsto (fun n ↦ ∫ x, ψ x * fderiv ℝ (w (φ n)) x (EuclideanSpace.single i 1)) atTop
          (𝓝 (∫ x, ψ x * inner ℝ (G x) (EuclideanSpace.single i 1))) := by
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
  have hGv : MemLp (fun x ↦ inner ℝ (G x) v) (3 / 2) volume :=
    hG.continuousLinearMap_comp ((innerSL ℝ v) : Plane →L[ℝ] ℝ) |>.ae_eq
      (Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have heq : (Dlim : Plane → ℝ) =ᵐ[volume] fun x ↦ inner ℝ (G x) v := by
    have hge : (1 : ℝ≥0∞) ≤ 3 / 2 := by
      rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
      norm_num
    apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp Dlim).locallyIntegrable hge)
      (hGv.locallyIntegrable hge)
    intro ψ hψ hcψ
    let ψT : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ := ⟨ψ,hψ,hcψ,by simp⟩
    have hψLp : MemLp ψ 3 volume := hψ.continuous.memLp_of_hasCompactSupport hcψ
    have hleft : Tendsto (fun n ↦ ∫ x, w (φ n) x * fderiv ℝ ψ x v) atTop
        (𝓝 (∫ x, f x * fderiv ℝ ψ x v)) := by
      have hcont : Continuous (fun x ↦ fderiv ℝ ψ x v) :=
        (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      obtain ⟨C,hC⟩ := (hcψ.fderiv_apply (𝕜 := ℝ) v).exists_bound_of_continuous hcont
      exact tendsto_integral_mul_of_L1 (fun n ↦ w (φ n)) f _
        (fun n ↦ (hw (φ n)).continuous.integrable_of_hasCompactSupport (hc (φ n)))
        hcont.aestronglyMeasurable hC (hlim.comp hφ.tendsto_atTop)
    have hright : Tendsto (fun n ↦ -(∫ x, d (φ n) x * ψ x)) atTop
        (𝓝 (-(∫ x, Dlim x * ψ x))) := by
      have hh := (hweak (hψLp.toLp ψ)).neg
      convert hh using 1
      · funext n
        congr 1
        apply integral_congr_ae
        filter_upwards [hψLp.coeFn_toLp,(hd (φ n)).coeFn_toLp] with x hx hy
        rw [hx,hy,mul_comm]
      · congr 2
        apply integral_congr_ae
        filter_upwards [hψLp.coeFn_toLp] with x hx
        rw [hx,mul_comm]
    have hidentity : (∫ x, f x * fderiv ℝ ψ x v) = -(∫ x, Dlim x * ψ x) := by
      apply tendsto_nhds_unique hleft
      convert hright using 1
      funext n
      exact smooth_weak_derivative (hw (φ n)) (hc (φ n)) v ψT
    have hother := hgrad v ψT
    simp only [ψT, TestFunction.coe_mk] at hother
    have hpair := neg_injective (hidentity.symm.trans hother)
    simpa only [smul_eq_mul,mul_comm] using hpair
  refine ⟨φ,hφ,fun ψ ↦ ?_⟩
  have hh := hweak ψ
  convert hh using 1
  · funext n
    apply integral_congr_ae
    filter_upwards [(hd (φ n)).coeFn_toLp] with x hx
    rw [hx]
  · congr 1
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]


private def coefficient (R t : ℝ) : ℝ := (Real.sqrt (R^2+t^2))⁻¹

private theorem coefficient_properties {R : ℝ} (hR : 0<R) :
    (∀ t, 0 < coefficient R t ∧ coefficient R t ≤ R⁻¹) ∧
    (∃ K : ℝ≥0, LipschitzWith K (coefficient R)) := by
  have hd (t : ℝ) : 0 < R^2+t^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _)
  have hs (t : ℝ) : 0 < Real.sqrt (R^2+t^2) := Real.sqrt_pos.2 (hd t)
  have hlow (t : ℝ) : R ≤ Real.sqrt (R^2+t^2) := by
    calc
      R = Real.sqrt (R^2) := (Real.sqrt_sq hR.le).symm
      _ ≤ Real.sqrt (R^2+t^2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hlowt (t : ℝ) : |t| ≤ Real.sqrt (R^2+t^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  constructor
  · intro t
    exact ⟨inv_pos.mpr (hs t),(inv_le_inv₀ (hs t) hR).mpr (hlow t)⟩
  · refine ⟨⟨(R^2)⁻¹,le_of_lt (inv_pos.mpr (sq_pos_of_pos hR))⟩,?_⟩
    have hderiv (t : ℝ) : HasDerivAt (coefficient R)
        (-(t / (Real.sqrt (R^2+t^2))^3)) t := by
      have h := (((hasDerivAt_id t).pow 2).const_add (R^2)).sqrt (ne_of_gt (hd t))
      have hi := h.inv (ne_of_gt (hs t))
      convert hi using 1
      · rfl
      · simp only [id_eq,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
        field_simp
    apply lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hderiv t).differentiableAt)
    intro t
    change ‖deriv (coefficient R) t‖ ≤ (R^2)⁻¹
    rw [(hderiv t).deriv,norm_neg,Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (hs t)]
    calc
      _ ≤ Real.sqrt (R^2+t^2)/(Real.sqrt (R^2+t^2))^3 :=
        div_le_div_of_nonneg_right (hlowt t) (pow_nonneg (hs t).le _)
      _ = (R^2+t^2)⁻¹ := by
        rw [show (Real.sqrt (R^2+t^2))^3 = Real.sqrt (R^2+t^2)*(Real.sqrt (R^2+t^2))^2 by ring,
          Real.sq_sqrt (hd t).le]
        field_simp
      _ ≤ (R^2)⁻¹ := inv_le_inv₀ (hd t) (sq_pos_of_pos hR) |>.mpr
        (le_add_of_nonneg_right (sq_nonneg _))

private theorem coefficient_strong_L3
    {R : ℝ} (hR : 0<R) (w : ℕ → Plane → ℝ) (f : Plane → ℝ)
    (hw : Tendsto (fun n ↦ eLpNorm (w n-f) 3 volume) atTop (𝓝 0))
    (hmw : ∀ n, AEStronglyMeasurable (w n) volume) (hmf : AEStronglyMeasurable f volume) :
    Tendsto (fun n ↦ eLpNorm ((fun x ↦ coefficient R (w n x))-
      (fun x ↦ coefficient R (f x))) 3 volume) atTop (𝓝 0) := by
  obtain ⟨_,K,hK⟩ := coefficient_properties hR
  have hmajor : Tendsto (fun n ↦ (K : ℝ≥0∞)*eLpNorm (w n-f) 3 volume) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hw (Or.inr ENNReal.coe_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
  intro n
  convert eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hK.continuous.comp_aestronglyMeasurable (hmw n)).sub
      (hK.continuous.comp_aestronglyMeasurable hmf))
    (c := (K : ℝ)) (g := w n-f) (p := 3)
    (Eventually.of_forall fun x ↦ hK.norm_sub_le (w n x) (f x)) using 1
  simp


private theorem weighted_component_bound_of_strong_limit
    (w : ℕ → Plane → ℝ) (f : Plane → ℝ) (G : Plane → Plane)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hc : ∀ n, HasCompactSupport (w n))
    (hf : AEStronglyMeasurable f volume)
    {D : ℝ≥0∞} (hD : D < (∞ : ℝ≥0∞))
    (hderiv : ∀ n, eLpNorm (fderiv ℝ (w n)) (3 / 2) volume ≤ D)
    (hlim1 : Tendsto (fun n ↦ eLpNorm (w n-f) 1 volume) atTop (𝓝 0))
    (hlim3 : Tendsto (fun n ↦ eLpNorm (w n-f) 3 volume) atTop (𝓝 0))
    (hG : MemLp G (3 / 2) volume)
    (hgrad : ∀ (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ x, f x * fderiv ℝ (ψ : Plane → ℝ) x v) = -(∫ x, inner ℝ (G x) v * ψ x))
    {R : ℝ} (hR : 0<R) (i : Fin 2)
    (hE : ∀ n, MemLp (fun x ↦ coefficient R (w n x) *
      fderiv ℝ (w n) x (EuclideanSpace.single i 1)) 2 volume)
    {B : ℝ} (hEBound : ∀ n, ‖(hE n).toLp (fun x ↦ coefficient R (w n x) *
      fderiv ℝ (w n) x (EuclideanSpace.single i 1))‖ ≤ B) :
    ∃ h : MemLp (fun x ↦ coefficient R (f x) * inner ℝ (G x) (EuclideanSpace.single i 1)) 2 volume,
      ‖h.toLp (fun x ↦ coefficient R (f x) * inner ℝ (G x) (EuclideanSpace.single i 1))‖ ≤ B := by
  let v : Plane := EuclideanSpace.single i 1
  have hv : ‖v‖ = 1 := by simp [v]
  let d (n : ℕ) (x : Plane) : ℝ := fderiv ℝ (w n) x v
  have hd (n : ℕ) : MemLp (d n) (3 / 2) volume := by
    have hdn : MemLp (fderiv ℝ (w n)) (3 / 2) volume := (hderiv n).trans_lt hD
    exact hdn.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ v)
  have hdBound (n : ℕ) : eLpNorm (d n) (3 / 2) volume ≤ D := by
    apply le_trans _ (hderiv n)
    apply eLpNorm_mono_ae (hd n).aestronglyMeasurable
    exact Eventually.of_forall fun x ↦ by
      simpa only [d,hv,mul_one] using (fderiv ℝ (w n) x).le_opNorm v
  have hDnorm (n : ℕ) : ‖(hd n).toLp (d n)‖ ≤ D.toReal := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hD.ne (hdBound n)
  have hGv : MemLp (fun x ↦ inner ℝ (G x) v) (3 / 2) volume :=
    hG.continuousLinearMap_comp ((innerSL ℝ v) : Plane →L[ℝ] ℝ) |>.ae_eq
      (Eventually.of_forall fun x ↦ real_inner_comm _ _)
  obtain ⟨φ,hφ,hweak⟩ := exists_weak_derivative_subsequence w f G hw hc hD hderiv hlim1 hG hgrad i
  obtain ⟨hcoeff,K,hK⟩ := coefficient_properties hR
  apply weighted_L2_bound_of_weak_L3Half
    (fun n ↦ d (φ n)) (fun x ↦ inner ℝ (G x) v)
    (fun n ↦ hd (φ n)) hGv (fun n ↦ hDnorm (φ n)) hweak
    (fun n x ↦ coefficient R (w (φ n) x)) (fun x ↦ coefficient R (f x))
    (fun n ↦ hK.continuous.comp_aestronglyMeasurable (hw (φ n)).continuous.aestronglyMeasurable)
    (hK.continuous.comp_aestronglyMeasurable hf)
    (A := R⁻¹)
    (fun n x ↦ by rw [Real.norm_eq_abs,abs_of_pos (hcoeff _).1]; exact (hcoeff _).2)
    (fun x ↦ by rw [Real.norm_eq_abs,abs_of_pos (hcoeff _).1]; exact (hcoeff _).2)
    ((coefficient_strong_L3 hR w f hlim3 (fun n ↦ (hw n).continuous.aestronglyMeasurable) hf).comp
      hφ.tendsto_atTop)
    (fun n ↦ hE (φ n))
  exact fun n ↦ hEBound (φ n)

private theorem integral_sq_eq_norm_toLp_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : α → ℝ} (hq : MemLp q 2 μ) :
    (∫ x, q x^2 ∂μ) = ‖hq.toLp q‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hq.coeFn_toLp] with x hx
  rw [hx]
  simp [sq]

private theorem truncated_integral_le_of_weighted_components
    (f : Plane → ℝ) (hf : Measurable f) (G : Plane → Plane) (hG : AEStronglyMeasurable G volume)
    {R B : ℝ} (hR : 0<R)
    (hq : ∀ i : Fin 2, MemLp (fun x ↦ coefficient R (f x)*
      inner ℝ (G x) (EuclideanSpace.single i 1)) 2 volume)
    (hqb : ∀ i : Fin 2, ‖(hq i).toLp (fun x ↦ coefficient R (f x)*
      inner ℝ (G x) (EuclideanSpace.single i 1))‖ ≤ B) :
    IntegrableOn (fun x ↦ ‖G x‖^2) {x | |f x|<R} volume ∧
      (∫ x in {x | |f x|<R}, ‖G x‖^2) ≤ 4*R^2*B^2 := by
  let q (i : Fin 2) (x : Plane) := coefficient R (f x)*inner ℝ (G x) (EuclideanSpace.single i 1)
  let F (x : Plane) := ∑ i : Fin 2, (q i x)^2
  have hF : Integrable F volume := integrable_finsetSum _ (fun i _ ↦ (hq i).integrable_sq)
  have hFpos (x : Plane) : 0≤F x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hFbound : (∫ x, F x) ≤ 2*B^2 := by
    rw [integral_finsetSum _ (fun i _ ↦ (hq i).integrable_sq)]
    calc
      _ ≤ ∑ _i : Fin 2, B^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_sq_eq_norm_toLp_sq (hq i)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hqb i) 2
      _ = _ := by simp
  have hpoint (x : Plane) (hx : |f x|<R) : ‖G x‖^2 ≤ 2*R^2*F x := by
    have hd : 0<R^2+(f x)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _)
    have hs : coefficient R (f x)^2*(R^2+(f x)^2)=1 := by
      dsimp only [coefficient]
      rw [inv_pow,Real.sq_sqrt hd.le]
      exact inv_mul_cancel₀ (ne_of_gt hd)
    have heq : F x = coefficient R (f x)^2*‖G x‖^2 := by
      simp only [F,q,Fin.sum_univ_two,EuclideanSpace.inner_single_right,
        EuclideanSpace.real_norm_sq_eq,starRingEnd_apply,star_trivial]
      ring
    have hcoord : (f x)^2≤R^2 := by
      have hs0 : |f x|^2≤R^2 := pow_le_pow_left₀ (abs_nonneg _) hx.le 2
      simpa only [sq_abs] using hs0
    have hi : ‖G x‖^2=(R^2+(f x)^2)*F x := by rw [heq]; nlinarith [sq_nonneg ‖G x‖]
    rw [hi]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (hFpos x)
  have hS : MeasurableSet {x | |f x|<R} := by
    simpa only [Real.norm_eq_abs] using measurableSet_lt hf.norm measurable_const
  have hmajor : IntegrableOn (fun x ↦ 2*R^2*F x) {x | |f x|<R} volume :=
    (hF.const_mul (2*R^2)).integrableOn
  have hint : IntegrableOn (fun x ↦ ‖G x‖^2) {x | |f x|<R} volume := by
    apply hmajor.mono' (hG.restrict.norm.pow 2)
    filter_upwards [ae_restrict_mem₀ hS.nullMeasurableSet] with x hx
    change ‖‖G x‖^2‖ ≤ 2*R^2*F x
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖G x‖)] using hpoint x hx
  refine ⟨hint,?_⟩
  calc
    _ ≤ ∫ x in {x | |f x|<R}, 2*R^2*F x := by
      apply integral_mono_ae hint hmajor
      filter_upwards [ae_restrict_mem₀ hS.nullMeasurableSet] with x hx
      exact hpoint x hx
    _ ≤ ∫ x, 2*R^2*F x := integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun x ↦ mul_nonneg (by positivity) (hFpos x)) (hF.const_mul (2*R^2))
    _ = 2*R^2*∫ x, F x := integral_const_mul _ _
    _ ≤ 4*R^2*B^2 := by nlinarith [mul_le_mul_of_nonneg_left hFbound (show 0≤2*R^2 by positivity)]



private theorem cutoff_coefficient_mul_le {R H a t : ℝ} (hR : 0<R) (hH : 0<H) (ha : |a|≤H) :
    |a| *coefficient R (a*t) ≤ coefficient (R/H) t := by
  have hd : 0<R^2+(a*t)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _)
  have hd' : 0<(R/H)^2+t^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos (div_pos hR hH)) (sq_nonneg _)
  have hs : |a| *Real.sqrt ((R/H)^2+t^2) ≤ Real.sqrt (R^2+(a*t)^2) := by
    apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt hd'.le,sq_abs]
    have hh : a^2≤H^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg (R/H))
    have hcancel : H^2*(R/H)^2=R^2 := by field_simp
    nlinarith
  dsimp only [coefficient]
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (Real.sqrt_pos.mpr hd) (Real.sqrt_pos.mpr hd')]
  simpa only [one_mul] using hs

section Metric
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

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem weighted_cutoff_gradient_pointwise
    (χ v : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ,ℝ) ∞ χ)
    (hv : ContMDiff model 𝓘(ℝ,ℝ) ∞ v) {R H D : ℝ} (hR : 0<R) (hH : 0<H)
    (hχb : ∀ x, |χ x|≤H) (hDb : ∀ x, ‖gradient χ x‖≤D) (x : M) :
    coefficient R (χ x*v x)*‖gradient (fun y ↦ χ y*v y) x‖ ≤
      coefficient (R/H) (v x)*‖gradient v x‖ + (D/R)*|v x| := by
  have hc : 0<coefficient R (χ x*v x) := inv_pos.mpr (Real.sqrt_pos.2
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _)))
  have hcR : coefficient R (χ x*v x) ≤ R⁻¹ := by
    apply (inv_le_inv₀ (Real.sqrt_pos.2
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))) hR).2
    calc
      R = Real.sqrt (R^2) := (Real.sqrt_sq hR.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  rw [gradient_product χ v hχ hv]
  calc
    _ ≤ coefficient R (χ x*v x)*(|χ x| *‖gradient v x‖+|v x| *‖gradient χ x‖) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le (χ x • gradient v x) (v x • gradient χ x)
    _ = (|χ x| *coefficient R (χ x*v x))*‖gradient v x‖+
        |v x| *(coefficient R (χ x*v x)*‖gradient χ x‖) := by ring
    _ ≤ coefficient (R/H) (v x)*‖gradient v x‖ + |v x| *(R⁻¹*D) := by
      gcongr
      · exact cutoff_coefficient_mul_le hR hH (hχb x)
      · exact hDb x
    _ = _ := by ring

end Metric

private theorem eLpNorm_two_le_sqrt_of_integral_sq_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : α → ℝ} (hq : MemLp q 2 μ)
    {C : ℝ} (hC : 0≤C) (hbound : (∫ x, q x^2 ∂μ)≤C) :
    eLpNorm q 2 μ≤ENNReal.ofReal (Real.sqrt C) := by
  have hn : ‖hq.toLp q‖≤Real.sqrt C := by
    rw [integral_sq_eq_norm_toLp_sq hq] at hbound
    nlinarith [Real.sq_sqrt hC,Real.sqrt_nonneg C]
  rw [← Lp.enorm_toLp hq]
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hn

section Original
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- A smooth scalar with a Lorentzian gradient-majorant estimate has weighted
cutoff-gradient L2 norm bounded at rate R⁻¹/². The metric, gradient and volume
are the actual constructions associated with g. -/
private theorem weighted_cutoff_lorentzian_norm (g : SmoothMetric M) (K : ℝ)
    (hK : 0 ≤ K) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (χ : M → ℝ), ContMDiff model 𝓘(ℝ,ℝ) ∞ χ →
    ∀ {H D Z : ℝ}, 0 < H → 0 ≤ D → 0 ≤ Z →
    (∀ x, |χ x| ≤ H) → (∀ x, ‖gradient χ x‖ ≤ D) →
    ∀ (v A : M → ℝ), ContMDiff model 𝓘(ℝ,ℝ) ∞ v →
    (∀ x, 0 ≤ A x) → (∀ x, ‖gradient v x‖ ≤ A x) →
    (∀ R : ℝ, 0 < R →
      MemLp (fun x ↦ A x / Real.sqrt (R ^ 2 + v x ^ 2)) 2 (riemannianVolume g) ∧
      (∫ x, A x ^ 2 / (R ^ 2 + v x ^ 2) ∂riemannianVolume g) ≤ K * Real.pi / R) →
    eLpNorm v 2 (riemannianVolume g) ≤ ENNReal.ofReal Z →
    ∀ {R : ℝ}, 1 ≤ R →
      eLpNorm (fun x ↦ coefficient R (χ x*v x)*‖gradient (fun y ↦ χ y*v y) x‖)
        2 (riemannianVolume g) ≤ ENNReal.ofReal
          ((Real.sqrt (K * Real.pi * H) + D * Z) / Real.sqrt R) := by
  let _weightedMetricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro χ hχ H D Z hH hD hZ hχb hDb v A hv hAnonneg hgrad hLor hv2 R hR
  let μ := riemannianVolume g
  have hR0 : 0<R := lt_of_lt_of_le zero_lt_one hR
  have hRH : 0<R/H := div_pos hR0 hH
  let X : M → ℝ := fun x ↦ A x/Real.sqrt ((R/H)^2+v x^2)
  obtain ⟨hX,hXenergy⟩ := hLor (R/H) hRH
  change MemLp X 2 μ at hX
  have hXnorm : eLpNorm X 2 μ≤ENNReal.ofReal (Real.sqrt (K*Real.pi*H/R)) := by
    apply eLpNorm_two_le_sqrt_of_integral_sq_le hX (by positivity)
    calc
      _ = ∫ x, A x^2/((R/H)^2+v x^2) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by
          dsimp only [X]
          rw [div_pow,Real.sq_sqrt (by positivity)]
      _ ≤ K*Real.pi/(R/H) := hXenergy
      _ = _ := by field_simp
  let S : M → ℝ := fun x ↦ coefficient R (χ x*v x)*‖gradient (fun y ↦ χ y*v y) x‖
  let Y : M → ℝ := fun x ↦ (D/R)*|v x|
  have hXpos (x : M) : 0≤X x := div_nonneg (hAnonneg x)
    (Real.sqrt_nonneg _)
  have hpoint (x : M) : S x≤X x+Y x := by
    have hp := weighted_cutoff_gradient_pointwise χ v hχ hv hR0 hH hχb hDb x
    have hdom := hgrad x
    have hfirst : coefficient (R/H) (v x)*‖gradient v x‖≤X x := by
      simpa only [X,coefficient,div_eq_mul_inv,mul_comm] using
        mul_le_mul_of_nonneg_left hdom (show 0≤coefficient (R/H) (v x) by dsimp [coefficient]; positivity)
    exact hp.trans (add_le_add hfirst le_rfl)
  have hSmeas : AEStronglyMeasurable S μ := by
    have hcoeff : Continuous (fun x ↦ coefficient R (χ x*v x)) :=
      (Real.continuous_sqrt.comp (continuous_const.add ((hχ.continuous.mul hv.continuous).pow 2))).inv₀
        (fun x ↦ ne_of_gt (Real.sqrt_pos.mpr
          (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR0) (sq_nonneg _))))
    exact (hcoeff.mul (gradient_norm_continuous _ (hχ.mul hv))).aestronglyMeasurable
  have hsum : eLpNorm S 2 μ≤eLpNorm X 2 μ+ENNReal.ofReal (D/R)*eLpNorm v 2 μ := by
    calc
      _ ≤ eLpNorm (fun x ↦ X x+Y x) 2 μ := eLpNorm_mono_ae hSmeas
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [S,coefficient]; positivity),
            Real.norm_eq_abs,abs_of_nonneg (add_nonneg (hXpos x) (mul_nonneg (div_nonneg hD hR0.le) (abs_nonneg _)))]
          exact hpoint x)
      _ ≤ eLpNorm X 2 μ+eLpNorm Y 2 μ := eLpNorm_add_le (f := X) (g := Y) (by norm_num)
      _ = _ := by
        dsimp only [Y]
        change eLpNorm X 2 μ+eLpNorm ((D/R) • (fun x ↦ ‖v x‖)) 2 μ = _
        rw [eLpNorm_const_smul]
        simp only [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hD hR0.le)]
        have hn : eLpNorm (fun x ↦ |v x|) 2 μ=eLpNorm v 2 μ := by
          simpa only [Real.norm_eq_abs] using eLpNorm_norm v hv.continuous.aestronglyMeasurable (p := 2) (μ := μ)
        rw [hn]
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (K*Real.pi*H/R))+ENNReal.ofReal (D/R)*ENNReal.ofReal Z :=
      hsum.trans (add_le_add hXnorm (mul_le_mul_right hv2 _))
    _ = ENNReal.ofReal (Real.sqrt (K*Real.pi*H/R)+(D/R)*Z) := by
      rw [← ENNReal.ofReal_mul (div_nonneg hD hR0.le),ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((Real.sqrt (K*Real.pi*H)+D*Z)/Real.sqrt R) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Real.sqrt_div (by positivity)]
      have hs : Real.sqrt R≤R := Real.sqrt_le_self_iff.mpr (Or.inr hR)
      have hi : R⁻¹≤(Real.sqrt R)⁻¹ := (inv_le_inv₀ hR0 (Real.sqrt_pos.2 hR0)).2 hs
      have hm := mul_le_mul_of_nonneg_left hi (mul_nonneg hD hZ)
      simp only [div_eq_mul_inv]
      nlinarith

private theorem weighted_cutoff_logEnergy_norm (g : SmoothMetric M) (N : ℕ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (χ : M → ℝ), ContMDiff model 𝓘(ℝ,ℝ) ∞ χ →
    ∀ {H D Z : ℝ}, 0<H → 0≤D → 0≤Z →
    (∀ x, |χ x|≤H) → (∀ x, ‖gradient χ x‖≤D) →
    ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 0<lam →
    IsMorse u → ZeroIsRegular u → (criticalSet u).encard≤N →
    let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
    eLpNorm v 2 (riemannianVolume g)≤ENNReal.ofReal Z →
    ∀ {R : ℝ}, 1≤R →
      eLpNorm (fun x ↦ coefficient R (χ x*v x)*‖gradient (fun y ↦ χ y*v y) x‖)
        2 (riemannianVolume g) ≤ ENNReal.ofReal
          ((Real.sqrt ((4*Real.pi*(N : ℝ)+2*∫ x, |gaussianCurvature x| ∂riemannianVolume g)*
            Real.pi*H)+D*Z)/Real.sqrt R) := by
  let _weightedMetricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro χ hχ H D Z hH hD hZ hχb hDb u lam hu hlam hm hreg hN v hv2 R hR
  let μ := riemannianVolume g
  let K : ℝ := 4*Real.pi*(N : ℝ)+2*∫ x, |gaussianCurvature x| ∂μ
  have hK : 0≤K := by dsimp [K]; positivity
  have hR0 : 0<R := lt_of_lt_of_le zero_lt_one hR
  have hRH : 0<R/H := div_pos hR0 hH
  have hv : ContMDiff model 𝓘(ℝ,ℝ) ∞ v := log_energy_contMDiff u hu.1 hlam hreg
  let A : M → ℝ := weightedLogEnergyGradient u lam
  let X : M → ℝ := fun x ↦ A x/Real.sqrt ((R/H)^2+v x^2)
  obtain ⟨hX,hXenergy⟩ := integral_weightedLogEnergyGradient_lorentzian_le g u lam hu hlam hm hreg N hN (R/H) hRH
  change MemLp X 2 μ at hX
  have hXnorm : eLpNorm X 2 μ≤ENNReal.ofReal (Real.sqrt (K*Real.pi*H/R)) := by
    apply eLpNorm_two_le_sqrt_of_integral_sq_le hX (by positivity)
    calc
      _ = ∫ x, A x^2/((R/H)^2+v x^2) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by
          dsimp only [X]
          rw [div_pow,Real.sq_sqrt (by positivity)]
      _ ≤ K*Real.pi/(R/H) := hXenergy
      _ = _ := by field_simp
  let S : M → ℝ := fun x ↦ coefficient R (χ x*v x)*‖gradient (fun y ↦ χ y*v y) x‖
  let Y : M → ℝ := fun x ↦ (D/R)*|v x|
  have hXpos (x : M) : 0≤X x := div_nonneg (weightedLogEnergyGradient_nonneg _ _ _)
    (Real.sqrt_nonneg _)
  have hpoint (x : M) : S x≤X x+Y x := by
    have hp := weighted_cutoff_gradient_pointwise χ v hχ hv hR0 hH hχb hDb x
    have hdom := norm_gradient_logEnergy_le_weightedLogEnergyGradient u hu.1 lam hlam hreg x
    have hfirst : coefficient (R/H) (v x)*‖gradient v x‖≤X x := by
      simpa only [X,A,coefficient,div_eq_mul_inv,mul_comm] using
        mul_le_mul_of_nonneg_left hdom (show 0≤coefficient (R/H) (v x) by dsimp [coefficient]; positivity)
    exact hp.trans (add_le_add hfirst le_rfl)
  have hSmeas : AEStronglyMeasurable S μ := by
    have hcoeff : Continuous (fun x ↦ coefficient R (χ x*v x)) :=
      (Real.continuous_sqrt.comp (continuous_const.add ((hχ.continuous.mul hv.continuous).pow 2))).inv₀
        (fun x ↦ ne_of_gt (Real.sqrt_pos.mpr
          (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR0) (sq_nonneg _))))
    exact (hcoeff.mul (gradient_norm_continuous _ (hχ.mul hv))).aestronglyMeasurable
  have hsum : eLpNorm S 2 μ≤eLpNorm X 2 μ+ENNReal.ofReal (D/R)*eLpNorm v 2 μ := by
    calc
      _ ≤ eLpNorm (fun x ↦ X x+Y x) 2 μ := eLpNorm_mono_ae hSmeas
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [S,coefficient]; positivity),
            Real.norm_eq_abs,abs_of_nonneg (add_nonneg (hXpos x) (mul_nonneg (div_nonneg hD hR0.le) (abs_nonneg _)))]
          exact hpoint x)
      _ ≤ eLpNorm X 2 μ+eLpNorm Y 2 μ := eLpNorm_add_le (f := X) (g := Y) (by norm_num)
      _ = _ := by
        dsimp only [Y]
        change eLpNorm X 2 μ+eLpNorm ((D/R) • (fun x ↦ ‖v x‖)) 2 μ = _
        rw [eLpNorm_const_smul]
        simp only [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hD hR0.le)]
        have hn : eLpNorm (fun x ↦ |v x|) 2 μ=eLpNorm v 2 μ := by
          simpa only [Real.norm_eq_abs] using eLpNorm_norm v hv.continuous.aestronglyMeasurable (p := 2) (μ := μ)
        rw [hn]
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (K*Real.pi*H/R))+ENNReal.ofReal (D/R)*ENNReal.ofReal Z :=
      hsum.trans (add_le_add hXnorm (mul_le_mul_right hv2 _))
    _ = ENNReal.ofReal (Real.sqrt (K*Real.pi*H/R)+(D/R)*Z) := by
      rw [← ENNReal.ofReal_mul (div_nonneg hD hR0.le),ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((Real.sqrt (K*Real.pi*H)+D*Z)/Real.sqrt R) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Real.sqrt_div (by positivity)]
      have hs : Real.sqrt R≤R := Real.sqrt_le_self_iff.mpr (Or.inr hR)
      have hi : R⁻¹≤(Real.sqrt R)⁻¹ := (inv_le_inv₀ hR0 (Real.sqrt_pos.2 hR0)).2 hs
      have hm := mul_le_mul_of_nonneg_left hi (mul_nonneg hD hZ)
      simp only [div_eq_mul_inv]
      nlinarith
private theorem chart_weighted_gradient_comparison (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (_hχ : ContMDiff model 𝓘(ℝ,ℝ) ∞ χ)
    (hsource : tsupport χ⊆(extChartAt model p).source) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0<C ∧ ∀ u : M → ℝ, ContMDiff model 𝓘(ℝ,ℝ) ∞ u → tsupport u⊆tsupport χ →
      ∀ {R : ℝ}, 0<R →
      eLpNorm (fun z ↦ coefficient R (chartScalarLocalization p u z)*
        ‖fderiv ℝ (chartScalarLocalization p u) z‖) 2 volume ≤
      ENNReal.ofReal C*eLpNorm (fun x ↦ coefficient R (u x)*‖gradient u x‖) 2 (riemannianVolume g) := by
  let _chartMetricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let K : Set Plane := (extChartAt model p) '' tsupport χ
  have hc : HasCompactSupport χ := HasCompactSupport.of_compactSpace χ
  have hK := chartScalarLocalization_fixedSupport p χ hc hsource
  obtain ⟨B,hB,hmetric⟩ := exists_chartScalarLocalization_gradient_bound g p K hK.1 hK.2.1
  obtain ⟨L,hL,hcompare⟩ := eLpNorm_chartScalarLocalization_compare g p K hK.1 hK.2.1
    2 (by norm_num) (by norm_num)
  refine ⟨B*L,mul_pos hB hL,?_⟩
  intro u hu hus R hR
  let S : M → ℝ := fun x ↦ coefficient R (u x)*‖gradient u x‖
  have hS : Continuous S := by
    have hcoeff : Continuous (fun x ↦ coefficient R (u x)) :=
      (Real.continuous_sqrt.comp (continuous_const.add (hu.continuous.pow 2))).inv₀
        (fun x ↦ ne_of_gt (Real.sqrt_pos.mpr
          (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))))
    exact hcoeff.mul (gradient_norm_continuous u hu)
  have hgs : tsupport (fun x ↦ ‖gradient u x‖)⊆tsupport u := by
    apply closure_minimal _ (isClosed_tsupport u)
    intro x hx
    by_contra hn
    have heq : u=ᶠ[𝓝 x] (fun _ : M ↦ (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hn
    have hd : mfderiv model 𝓘(ℝ,ℝ) u x=0 := by
      have h := heq.mfderiv_eq (I := model) (I' := 𝓘(ℝ,ℝ))
      rw [mfderiv_const] at h
      simpa using h
    have hdv : mvfderiv model u x=0 := by simp only [mvfderiv,hd,ContinuousLinearMap.comp_zero]
    apply hx
    change ‖(InnerProductSpace.toDual ℝ (TangentSpace model x)).symm (mvfderiv model u x)‖=0
    rw [(InnerProductSpace.toDual ℝ (TangentSpace model x)).symm.norm_map,hdv,norm_zero]
  have hSs : tsupport S⊆tsupport χ := (tsupport_mul_subset_right.trans hgs).trans hus
  have huLoc := contDiff_hasCompactSupport_chartScalarLocalization p u hu
    (HasCompactSupport.of_compactSpace u) (hus.trans hsource)
  have hpoint (z : Plane) : ‖coefficient R (chartScalarLocalization p u z)*
      ‖fderiv ℝ (chartScalarLocalization p u) z‖‖ ≤ B*‖chartScalarLocalization p S z‖ := by
    by_cases hz : z∈K
    · have hzU : z∈(extChartAt model p).target := hK.2.1 hz
      have hloc (f : M → ℝ) : chartScalarLocalization p f z=f ((extChartAt model p).symm z) := by
        dsimp only [chartScalarLocalization]
        exact Subtype.val_injective.extend_apply _ _ ⟨z,hzU⟩
      have hcp : 0≤coefficient R (u ((extChartAt model p).symm z)) := by dsimp [coefficient]; positivity
      rw [hloc u,hloc S]
      change ‖coefficient R (u ((extChartAt model p).symm z))*
        ‖fderiv ℝ (chartScalarLocalization p u) z‖‖≤
        B*‖coefficient R (u ((extChartAt model p).symm z))*‖gradient u ((extChartAt model p).symm z)‖‖
      rw [norm_mul,norm_norm,norm_mul,norm_norm,Real.norm_of_nonneg hcp]
      nlinarith [mul_le_mul_of_nonneg_left (hmetric u hu z hz) hcp]
    · have hlocsupp : tsupport (chartScalarLocalization p u)⊆K := by
        apply closure_minimal _ hK.1.isClosed
        intro z hz
        have hzU : z∈(extChartAt model p).target := by
          by_contra hn
          apply hz
          dsimp only [chartScalarLocalization]
          refine Function.extend_apply' _ _ _ ?_
          rintro ⟨y,hy⟩
          exact hn (hy ▸ y.property)
        have hloc : chartScalarLocalization p u z=u ((extChartAt model p).symm z) := by
          dsimp only [chartScalarLocalization]
          exact Subtype.val_injective.extend_apply _ _ ⟨z,hzU⟩
        refine ⟨(extChartAt model p).symm z,hus (subset_tsupport u ?_), (extChartAt model p).right_inv hzU⟩
        change u ((extChartAt model p).symm z)≠0
        change chartScalarLocalization p u z≠0 at hz
        rwa [hloc] at hz
      rw [fderiv_of_notMem_tsupport ℝ (fun hz' ↦ hz (hlocsupp hz')),norm_zero,mul_zero,norm_zero]
      positivity
  calc
    _ ≤ ENNReal.ofReal B*eLpNorm (chartScalarLocalization p S) 2 volume :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (((Real.continuous_sqrt.comp (continuous_const.add (huLoc.1.continuous.pow 2))).inv₀
          (fun z ↦ ne_of_gt (Real.sqrt_pos.mpr
            (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))))).mul
          (huLoc.1.continuous_fderiv (by simp)).norm).aestronglyMeasurable
        (Eventually.of_forall hpoint) 2
    _ ≤ ENNReal.ofReal B*(ENNReal.ofReal L*eLpNorm S 2 (riemannianVolume g)) := by
      apply mul_le_mul_right
      exact (hcompare S hS (hSs.trans hsource) (Set.image_mono hSs)).2
    _ = _ := by rw [ENNReal.ofReal_mul hB.le]; ac_rfl
end Original

section Localization
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

omit [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem localization_sub (p : M) (f h : M → ℝ) :
    chartScalarLocalization p (f-h)=chartScalarLocalization p f-chartScalarLocalization p h := by
  funext z
  by_cases hz : z∈(extChartAt model p).target
  · have hloc (a : M → ℝ) : chartScalarLocalization p a z=a ((extChartAt model p).symm z) := by
      dsimp only [chartScalarLocalization]
      exact Subtype.val_injective.extend_apply _ _ ⟨z,hz⟩
    simp only [hloc,Pi.sub_apply]
  · have hloc (a : M → ℝ) : chartScalarLocalization p a z=0 := by
      dsimp only [chartScalarLocalization]
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨y,hy⟩
      exact hz (hy ▸ y.property)
    simp only [hloc,Pi.sub_apply,sub_self]

private theorem localized_strong_Lq (g : SmoothMetric M) (p : M) (χ : M → ℝ)
    (hχ : ContMDiff model 𝓘(ℝ,ℝ) ∞ χ) (hs : tsupport χ⊆(extChartAt model p).source)
    (w : ℕ → M → ℝ) (hw : ∀ n, Measurable (w n)) (f : M → ℝ) (hf : Measurable f)
    {q : ℝ≥0∞} (hq : 1≤q) (hqtop : q≠⊤)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n-f) q (riemannianVolume g)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (chartScalarLocalization p (fun x ↦ χ x*w n x)-
      chartScalarLocalization p (fun x ↦ χ x*f x)) q volume) atTop (𝓝 0) := by
  obtain ⟨C,hC,hscalar,_⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs q hq hqtop
  have hmajor : Tendsto (fun n ↦ ENNReal.ofReal C*eLpNorm (w n-f) q (riemannianVolume g)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
  intro n
  have heq : (fun x ↦ χ x*w n x)-(fun x ↦ χ x*f x)=fun x ↦ χ x*(w n x-f x) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  dsimp only
  rw [← localization_sub,heq]
  exact (hscalar (w n-f) ((hw n).sub hf)).2

private theorem strong_L1_of_L3
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (w : ℕ → α → ℝ) (f : α → ℝ)
    (hw : ∀ n, AEStronglyMeasurable (w n) μ) (hf : AEStronglyMeasurable f μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n-f) 3 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (w n-f) 1 μ) atTop (𝓝 0) := by
  let V : ℝ≥0∞ := μ Set.univ^(1-1/3 : ℝ)
  have hV : V≠(∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
  have hmajor : Tendsto (fun n ↦ eLpNorm (w n-f) 3 μ*V) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hlim (Or.inr hV)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
  intro n
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
    (show (1 : ℝ≥0∞)≤3 by norm_num) ((hw n).sub hf)
  simpa only [ENNReal.toReal_one,ENNReal.toReal_ofNat,div_one] using h

private theorem smaller_exponent_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (q p : ℝ≥0∞) (hqp : q≤p) (r : ℝ) (hr : 0≤r)
    (hrdef : 1/q.toReal-1/p.toReal=r)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    {A : ℝ≥0∞} (hA : A<(∞ : ℝ≥0∞)) (hbound : eLpNorm f p μ≤A) :
    eLpNorm f q μ≤ENNReal.ofReal (A*μ Set.univ^r).toReal := by
  have hfin : A*μ Set.univ^r≠(∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top hA.ne (ENNReal.rpow_ne_top_of_nonneg hr (measure_ne_top μ Set.univ))
  rw [ENNReal.ofReal_toReal hfin]
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp hf).trans
    (by rw [hrdef]; exact mul_le_mul_left hbound _)

end Localization
end CriticalPoint.LogEnergyLimitTruncatedEnergy

open CriticalPoint.LogEnergyLimitTruncatedEnergy
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]

public theorem local_truncated_gradient_energy_of_normalized_logEnergy_sequence (g : SmoothMetric M) (N : ℕ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
      (∀ n, IsEigenfunction (u n) (lam n)) → (∀ n, 0<lam n) →
      (∀ n, IsMorse (u n)) → (∀ n, ZeroIsRegular (u n)) →
      (∀ n, (criticalSet (u n)).encard≤N) →
      (∀ n, (∫ x, Real.log (energy (lam n) (u n x) (gradient (u n) x)) ∂riemannianVolume g)=0) →
    ∀ (v : M → ℝ), Measurable v →
      Tendsto (fun n ↦ eLpNorm ((fun x ↦ Real.log (energy (lam n) (u n x) (gradient (u n) x)))-v)
        3 (riemannianVolume g)) atTop (𝓝 0) →
    ∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ,ℝ) ∞ χ →
      tsupport χ⊆(extChartAt model p).source →
    ∀ (G : Plane → Plane), MemLp G (3/2) volume →
      (∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
        (∫ z, chartScalarLocalization p (fun x ↦ χ x*v x) z*fderiv ℝ (ψ : Plane → ℝ) z a)=
          -(∫ z, inner ℝ (G z) a*ψ z)) →
    ∃ C : ℝ, 0≤C ∧ ∀ m : ℕ, 0<m →
      IntegrableOn (fun z ↦ ‖G z‖^2)
        {z | |chartScalarLocalization p (fun x ↦ χ x*v x) z|<(m : ℝ)} volume ∧
      (∫ z in {z | |chartScalarLocalization p (fun x ↦ χ x*v x) z|<(m : ℝ)}, ‖G z‖^2)≤C*(m : ℝ) := by
  let _limitMetricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro u lam hu hlam hm hreg hN hmean v hv hlim p χ hχ hs G hG hgrad
  let μ := riemannianVolume g
  let V (n : ℕ) (x : M) : ℝ := Real.log (energy (lam n) (u n x) (gradient (u n) x))
  have hV (n : ℕ) : ContMDiff model 𝓘(ℝ,ℝ) ∞ (V n) :=
    log_energy_contMDiff (u n) (hu n).1 (hlam n) (hreg n)
  obtain ⟨A,hA,huniform⟩ := exists_uniform_normalized_logEnergy_bounds g N
  have hVB (n : ℕ) : eLpNorm (V n) 12 μ≤ENNReal.ofReal A := by
    obtain ⟨_,_,hLp,_,_,_,hbound,_⟩ := huniform (u n) (lam n) (hu n) (hlam n) (hm n) (hreg n) (hN n) (hmean n)
    rw [← ofReal_lpNorm hLp]
    exact ENNReal.ofReal_le_ofReal hbound
  have hGB (n : ℕ) : eLpNorm (fun x ↦ ‖gradient (V n) x‖) (12/7) μ≤ENNReal.ofReal A := by
    obtain ⟨_,hLp,_,_,_,hbound,_,_⟩ := huniform (u n) (lam n) (hu n) (hlam n) (hm n) (hreg n) (hN n) (hmean n)
    rw [← ofReal_lpNorm hLp]
    exact ENNReal.ofReal_le_ofReal hbound
  let Z : ℝ := (ENNReal.ofReal A*μ Set.univ^(1/2-1/12 : ℝ)).toReal
  let F : ℝ := (ENNReal.ofReal A*μ Set.univ^(2/3-1/12 : ℝ)).toReal
  let D : ℝ := (ENNReal.ofReal A*μ Set.univ^(2/3-7/12 : ℝ)).toReal
  have hZ : 0≤Z := ENNReal.toReal_nonneg
  have hV2 (n : ℕ) : eLpNorm (V n) 2 μ≤ENNReal.ofReal Z :=
    smaller_exponent_bound μ 2 12 (by norm_num) _ (by norm_num) (by norm_num)
      (hV n).continuous.aestronglyMeasurable ENNReal.ofReal_lt_top (hVB n)
  have hV32 (n : ℕ) : eLpNorm (V n) (3/2) μ≤ENNReal.ofReal F :=
    smaller_exponent_bound μ (3/2) 12 (by
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num) _ (by norm_num) (by norm_num)
      (hV n).continuous.aestronglyMeasurable ENNReal.ofReal_lt_top (hVB n)
  have hG32 (n : ℕ) : eLpNorm (fun x ↦ ‖gradient (V n) x‖) (3/2) μ≤ENNReal.ofReal D :=
    smaller_exponent_bound μ (3/2) (12/7) (by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      norm_num) _ (by norm_num) (by norm_num)
      (gradient_norm_continuous _ (hV n)).aestronglyMeasurable ENNReal.ofReal_lt_top (hGB n)
  obtain ⟨L,hL,_,hderiv⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs
    (3/2) (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num) (by finiteness)
  let w (n : ℕ) : Plane → ℝ := chartScalarLocalization p (fun x ↦ χ x*V n x)
  let f : Plane → ℝ := chartScalarLocalization p (fun x ↦ χ x*v x)
  have hw (n : ℕ) : ContDiff ℝ ∞ (w n) ∧ HasCompactSupport (w n) := by
    have h := contDiff_hasCompactSupport_chartScalarLocalization p _ (hχ.mul (hV n))
      (HasCompactSupport.of_compactSpace _) (tsupport_mul_subset_left.trans hs)
    exact ⟨h.1,h.2.1⟩
  let DB : ℝ≥0∞ := ENNReal.ofReal L*(ENNReal.ofReal F+ENNReal.ofReal D)
  have hDB : DB<(∞ : ℝ≥0∞) := by dsimp [DB]; finiteness
  have hderivB (n : ℕ) : eLpNorm (fderiv ℝ (w n)) (3/2) volume≤DB := by
    exact (hderiv (V n) (hV n)).trans (mul_le_mul_right (add_le_add (hV32 n) (hG32 n)) _)
  obtain ⟨_,_,hscalar3,_⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs 3 (by norm_num) (by norm_num)
  have hf : Measurable f := (hscalar3 v hv).1
  have hlim3 : Tendsto (fun n ↦ eLpNorm (w n-f) 3 volume) atTop (𝓝 0) :=
    localized_strong_Lq g p χ hχ hs V (fun n ↦ (hV n).continuous.measurable) v hv (by norm_num) (by norm_num) hlim
  have hlim1 : Tendsto (fun n ↦ eLpNorm (w n-f) 1 volume) atTop (𝓝 0) :=
    localized_strong_Lq g p χ hχ hs V (fun n ↦ (hV n).continuous.measurable) v hv (by norm_num) (by norm_num)
      (strong_L1_of_L3 μ V v (fun n ↦ (hV n).continuous.aestronglyMeasurable) hv.aestronglyMeasurable hlim)
  obtain ⟨H0,hH0⟩ := (isCompact_range hχ.continuous.norm).bddAbove
  obtain ⟨D0,hD0⟩ := (isCompact_range (gradient_norm_continuous χ hχ)).bddAbove
  let H : ℝ := max 1 H0
  let J : ℝ := max 0 D0
  have hH : 0<H := zero_lt_one.trans_le (le_max_left _ _)
  have hJ : 0≤J := le_max_left _ _
  have hχb (x : M) : |χ x|≤H := by simpa only [Real.norm_eq_abs] using (hH0 (mem_range_self x)).trans (le_max_right _ _)
  have hDb (x : M) : ‖gradient χ x‖≤J := (hD0 (mem_range_self x)).trans (le_max_right _ _)
  obtain ⟨Q,hQ,hchart⟩ := chart_weighted_gradient_comparison g p χ hχ hs
  let K : ℝ := Q*(Real.sqrt ((4*Real.pi*(N : ℝ)+2*∫ x, |gaussianCurvature x| ∂μ)*Real.pi*H)+J*Z)
  have hK : 0≤K := mul_nonneg hQ.le (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hJ hZ))
  refine ⟨4*K^2,by positivity,?_⟩
  intro m hm0
  have hm1 : 1≤(m : ℝ) := by exact_mod_cast hm0
  have hmpos : 0<(m : ℝ) := by positivity
  have hWBound (n : ℕ) : eLpNorm (fun z ↦ coefficient (m : ℝ) (w n z)*‖fderiv ℝ (w n) z‖)
      2 volume≤ENNReal.ofReal (K/Real.sqrt (m : ℝ)) := by
    have hcut := weighted_cutoff_logEnergy_norm g N χ hχ hH hJ hZ hχb hDb
      (u n) (lam n) (hu n) (hlam n) (hm n) (hreg n) (hN n) (hV2 n) hm1
    have hloc := hchart (fun x ↦ χ x*V n x) (hχ.mul (hV n)) tsupport_mul_subset_left hmpos
    apply hloc.trans
    calc
      _ ≤ ENNReal.ofReal Q*ENNReal.ofReal
          ((Real.sqrt ((4*Real.pi*(N : ℝ)+2*∫ x, |gaussianCurvature x| ∂μ)*Real.pi*H)+J*Z)/Real.sqrt (m : ℝ)) :=
        mul_le_mul_right hcut _
      _ = _ := by rw [← ENNReal.ofReal_mul hQ.le]; congr 1; dsimp [K]; ring
  have hEbound (i : Fin 2) (n : ℕ) : eLpNorm (fun z ↦ coefficient (m : ℝ) (w n z)*
      fderiv ℝ (w n) z (EuclideanSpace.single i 1)) 2 volume≤ENNReal.ofReal (K/Real.sqrt (m : ℝ)) := by
    apply le_trans _ (hWBound n)
    have hcoeff : Continuous (fun z ↦ coefficient (m : ℝ) (w n z)) :=
      (coefficient_properties hmpos).2.choose_spec.continuous.comp (hw n).1.continuous
    apply eLpNorm_mono_ae (hcoeff.mul
      (((hw n).1.continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable
    filter_upwards [] with z
    change ‖coefficient (m : ℝ) (w n z)*fderiv ℝ (w n) z (EuclideanSpace.single i 1)‖≤
      ‖coefficient (m : ℝ) (w n z)*‖fderiv ℝ (w n) z‖‖
    rw [norm_mul,norm_mul,norm_norm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hsingle : ‖(EuclideanSpace.single i 1 : Plane)‖=1 := by simp
    simpa only [hsingle,mul_one] using
      (fderiv ℝ (w n) z).le_opNorm (EuclideanSpace.single i 1)
  have hE (i : Fin 2) (n : ℕ) : MemLp (fun z ↦ coefficient (m : ℝ) (w n z)*
      fderiv ℝ (w n) z (EuclideanSpace.single i 1)) 2 volume :=
    (hEbound i n).trans_lt ENNReal.ofReal_lt_top
  have hEnorm (i : Fin 2) (n : ℕ) : ‖(hE i n).toLp (fun z ↦ coefficient (m : ℝ) (w n z)*
      fderiv ℝ (w n) z (EuclideanSpace.single i 1))‖≤K/Real.sqrt (m : ℝ) := by
    rw [Lp.norm_toLp]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hEbound i n)
    simpa only [ENNReal.toReal_ofReal (div_nonneg hK (Real.sqrt_nonneg _))] using hh
  have hcomponents (i : Fin 2) : ∃ h : MemLp (fun z ↦ coefficient (m : ℝ) (f z)*
      inner ℝ (G z) (EuclideanSpace.single i 1)) 2 volume,
      ‖h.toLp (fun z ↦ coefficient (m : ℝ) (f z)*inner ℝ (G z) (EuclideanSpace.single i 1))‖≤
        K/Real.sqrt (m : ℝ) :=
    weighted_component_bound_of_strong_limit w f G (fun n ↦ (hw n).1) (fun n ↦ (hw n).2)
      hf.aestronglyMeasurable hDB hderivB hlim1 hlim3 hG hgrad hmpos i (hE i) (hEnorm i)
  choose hcomponent hcomponentBound using hcomponents
  obtain ⟨hint,hintbound⟩ := truncated_integral_le_of_weighted_components f hf G hG.aestronglyMeasurable
    hmpos hcomponent hcomponentBound
  refine ⟨hint,?_⟩
  calc
    _ ≤ 4*(m : ℝ)^2*(K/Real.sqrt (m : ℝ))^2 := hintbound
    _ = 4*K^2*(m : ℝ) := by
      rw [div_pow,Real.sq_sqrt hmpos.le]
      field_simp

omit [ConnectedSpace M] in
/-- A smooth sequence with Lorentzian cutoff-gradient bounds has local linear
truncated energy in every strong L3 limit, for any actual local weak gradient. -/
public theorem local_truncated_gradient_energy_of_smooth_lorentzian_sequence (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (V : ℕ → M → ℝ), (∀ n, ContMDiff model 𝓘(ℝ,ℝ) ∞ (V n)) →
    ∀ (A B : ℝ),
      (∀ n, eLpNorm (V n) 12 (riemannianVolume g) ≤ ENNReal.ofReal A) →
      (∀ n, eLpNorm (fun x ↦ ‖gradient (V n) x‖) (3/2) (riemannianVolume g) ≤ ENNReal.ofReal B) →
    ∀ K0 : ℝ, 0 ≤ K0 →
    ∀ (W : ℕ → M → ℝ),
      (∀ n x, 0 ≤ W n x) → (∀ n x, ‖gradient (V n) x‖ ≤ W n x) →
      (∀ n R, 0 < R →
        MemLp (fun x ↦ W n x / Real.sqrt (R ^ 2 + V n x ^ 2)) 2 (riemannianVolume g) ∧
        (∫ x, W n x ^ 2 / (R ^ 2 + V n x ^ 2) ∂riemannianVolume g) ≤ K0 * Real.pi / R) →
    ∀ (v : M → ℝ), Measurable v →
      Tendsto (fun n ↦ eLpNorm (V n-v) 3 (riemannianVolume g)) atTop (𝓝 0) →
    ∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ,ℝ) ∞ χ →
      tsupport χ⊆(extChartAt model p).source →
    ∀ (G : Plane → Plane), MemLp G (3/2) volume →
      (∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
        (∫ z, chartScalarLocalization p (fun x ↦ χ x*v x) z*fderiv ℝ (ψ : Plane → ℝ) z a)=
          -(∫ z, inner ℝ (G z) a*ψ z)) →
    ∃ C : ℝ, 0≤C ∧ ∀ m : ℕ, 0<m →
      IntegrableOn (fun z ↦ ‖G z‖^2)
        {z | |chartScalarLocalization p (fun x ↦ χ x*v x) z|<(m : ℝ)} volume ∧
      (∫ z in {z | |chartScalarLocalization p (fun x ↦ χ x*v x) z|<(m : ℝ)}, ‖G z‖^2)≤C*(m : ℝ) := by
  let _limitMetricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro V hV A B hVB hGB K0 hK0 W hWpos hdom hLor v hv hlim p χ hχ hs G hG hgrad
  let μ := riemannianVolume g
  let Z : ℝ := (ENNReal.ofReal A*μ Set.univ^(1/2-1/12 : ℝ)).toReal
  let F : ℝ := (ENNReal.ofReal A*μ Set.univ^(2/3-1/12 : ℝ)).toReal
  let D : ℝ := B
  have hZ : 0≤Z := ENNReal.toReal_nonneg
  have hV2 (n : ℕ) : eLpNorm (V n) 2 μ≤ENNReal.ofReal Z :=
    smaller_exponent_bound μ 2 12 (by norm_num) _ (by norm_num) (by norm_num)
      (hV n).continuous.aestronglyMeasurable ENNReal.ofReal_lt_top (hVB n)
  have hV32 (n : ℕ) : eLpNorm (V n) (3/2) μ≤ENNReal.ofReal F :=
    smaller_exponent_bound μ (3/2) 12 (by
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num) _ (by norm_num) (by norm_num)
      (hV n).continuous.aestronglyMeasurable ENNReal.ofReal_lt_top (hVB n)
  have hG32 (n : ℕ) : eLpNorm (fun x ↦ ‖gradient (V n) x‖) (3/2) μ≤ENNReal.ofReal D := hGB n
  obtain ⟨L,hL,_,hderiv⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs
    (3/2) (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num) (by finiteness)
  let w (n : ℕ) : Plane → ℝ := chartScalarLocalization p (fun x ↦ χ x*V n x)
  let f : Plane → ℝ := chartScalarLocalization p (fun x ↦ χ x*v x)
  have hw (n : ℕ) : ContDiff ℝ ∞ (w n) ∧ HasCompactSupport (w n) := by
    have h := contDiff_hasCompactSupport_chartScalarLocalization p _ (hχ.mul (hV n))
      (HasCompactSupport.of_compactSpace _) (tsupport_mul_subset_left.trans hs)
    exact ⟨h.1,h.2.1⟩
  let DB : ℝ≥0∞ := ENNReal.ofReal L*(ENNReal.ofReal F+ENNReal.ofReal D)
  have hDB : DB<(∞ : ℝ≥0∞) := by dsimp [DB]; finiteness
  have hderivB (n : ℕ) : eLpNorm (fderiv ℝ (w n)) (3/2) volume≤DB := by
    exact (hderiv (V n) (hV n)).trans (mul_le_mul_right (add_le_add (hV32 n) (hG32 n)) _)
  obtain ⟨_,_,hscalar3,_⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs 3 (by norm_num) (by norm_num)
  have hf : Measurable f := (hscalar3 v hv).1
  have hlim3 : Tendsto (fun n ↦ eLpNorm (w n-f) 3 volume) atTop (𝓝 0) :=
    localized_strong_Lq g p χ hχ hs V (fun n ↦ (hV n).continuous.measurable) v hv (by norm_num) (by norm_num) hlim
  have hlim1 : Tendsto (fun n ↦ eLpNorm (w n-f) 1 volume) atTop (𝓝 0) :=
    localized_strong_Lq g p χ hχ hs V (fun n ↦ (hV n).continuous.measurable) v hv (by norm_num) (by norm_num)
      (strong_L1_of_L3 μ V v (fun n ↦ (hV n).continuous.aestronglyMeasurable) hv.aestronglyMeasurable hlim)
  obtain ⟨H0,hH0⟩ := (isCompact_range hχ.continuous.norm).bddAbove
  obtain ⟨D0,hD0⟩ := (isCompact_range (gradient_norm_continuous χ hχ)).bddAbove
  let H : ℝ := max 1 H0
  let J : ℝ := max 0 D0
  have hH : 0<H := zero_lt_one.trans_le (le_max_left _ _)
  have hJ : 0≤J := le_max_left _ _
  have hχb (x : M) : |χ x|≤H := by simpa only [Real.norm_eq_abs] using (hH0 (mem_range_self x)).trans (le_max_right _ _)
  have hDb (x : M) : ‖gradient χ x‖≤J := (hD0 (mem_range_self x)).trans (le_max_right _ _)
  obtain ⟨Q,hQ,hchart⟩ := chart_weighted_gradient_comparison g p χ hχ hs
  let K : ℝ := Q*(Real.sqrt (K0*Real.pi*H)+J*Z)
  have hK : 0≤K := mul_nonneg hQ.le (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hJ hZ))
  refine ⟨4*K^2,by positivity,?_⟩
  intro m hm0
  have hm1 : 1≤(m : ℝ) := by exact_mod_cast hm0
  have hmpos : 0<(m : ℝ) := by positivity
  have hWBound (n : ℕ) : eLpNorm (fun z ↦ coefficient (m : ℝ) (w n z)*‖fderiv ℝ (w n) z‖)
      2 volume≤ENNReal.ofReal (K/Real.sqrt (m : ℝ)) := by
    have hcut := weighted_cutoff_lorentzian_norm g K0 hK0 χ hχ hH hJ hZ hχb hDb
      (V n) (W n) (hV n) (hWpos n) (hdom n) (hLor n) (hV2 n) hm1
    have hloc := hchart (fun x ↦ χ x*V n x) (hχ.mul (hV n)) tsupport_mul_subset_left hmpos
    apply hloc.trans
    calc
      _ ≤ ENNReal.ofReal Q*ENNReal.ofReal
          ((Real.sqrt (K0*Real.pi*H)+J*Z)/Real.sqrt (m : ℝ)) :=
        mul_le_mul_right hcut _
      _ = _ := by rw [← ENNReal.ofReal_mul hQ.le]; congr 1; dsimp [K]; ring
  have hEbound (i : Fin 2) (n : ℕ) : eLpNorm (fun z ↦ coefficient (m : ℝ) (w n z)*
      fderiv ℝ (w n) z (EuclideanSpace.single i 1)) 2 volume≤ENNReal.ofReal (K/Real.sqrt (m : ℝ)) := by
    apply le_trans _ (hWBound n)
    have hcoeff : Continuous (fun z ↦ coefficient (m : ℝ) (w n z)) :=
      (coefficient_properties hmpos).2.choose_spec.continuous.comp (hw n).1.continuous
    apply eLpNorm_mono_ae (hcoeff.mul
      (((hw n).1.continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable
    filter_upwards [] with z
    change ‖coefficient (m : ℝ) (w n z)*fderiv ℝ (w n) z (EuclideanSpace.single i 1)‖≤
      ‖coefficient (m : ℝ) (w n z)*‖fderiv ℝ (w n) z‖‖
    rw [norm_mul,norm_mul,norm_norm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hsingle : ‖(EuclideanSpace.single i 1 : Plane)‖=1 := by simp
    simpa only [hsingle,mul_one] using
      (fderiv ℝ (w n) z).le_opNorm (EuclideanSpace.single i 1)
  have hE (i : Fin 2) (n : ℕ) : MemLp (fun z ↦ coefficient (m : ℝ) (w n z)*
      fderiv ℝ (w n) z (EuclideanSpace.single i 1)) 2 volume :=
    (hEbound i n).trans_lt ENNReal.ofReal_lt_top
  have hEnorm (i : Fin 2) (n : ℕ) : ‖(hE i n).toLp (fun z ↦ coefficient (m : ℝ) (w n z)*
      fderiv ℝ (w n) z (EuclideanSpace.single i 1))‖≤K/Real.sqrt (m : ℝ) := by
    rw [Lp.norm_toLp]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hEbound i n)
    simpa only [ENNReal.toReal_ofReal (div_nonneg hK (Real.sqrt_nonneg _))] using hh
  have hcomponents (i : Fin 2) : ∃ h : MemLp (fun z ↦ coefficient (m : ℝ) (f z)*
      inner ℝ (G z) (EuclideanSpace.single i 1)) 2 volume,
      ‖h.toLp (fun z ↦ coefficient (m : ℝ) (f z)*inner ℝ (G z) (EuclideanSpace.single i 1))‖≤
        K/Real.sqrt (m : ℝ) :=
    weighted_component_bound_of_strong_limit w f G (fun n ↦ (hw n).1) (fun n ↦ (hw n).2)
      hf.aestronglyMeasurable hDB hderivB hlim1 hlim3 hG hgrad hmpos i (hE i) (hEnorm i)
  choose hcomponent hcomponentBound using hcomponents
  obtain ⟨hint,hintbound⟩ := truncated_integral_le_of_weighted_components f hf G hG.aestronglyMeasurable
    hmpos hcomponent hcomponentBound
  refine ⟨hint,?_⟩
  calc
    _ ≤ 4*(m : ℝ)^2*(K/Real.sqrt (m : ℝ))^2 := hintbound
    _ = 4*K^2*(m : ℝ) := by
      rw [div_pow,Real.sq_sqrt hmpos.le]
      field_simp



end CriticalPoint
