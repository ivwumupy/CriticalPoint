module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import CriticalPoint.Analysis.WeakGradientMollifierError
import CriticalPoint.Analysis.CompactKernelFamily
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith

/-!
# Planar L1 compactness from bounded actual weak gradients

An original real sequence and its planar weak gradients are globally L1,
with uniform bounds on both genuine L1 norms. If the original functions vanish
a.e. outside one fixed closed ball, an actual integrable function is an L1 limit
along a strictly increasing extraction. The center and real radius are arbitrary;
no regularity, approximating family, compactness, or subsequence is assumed.

Normalized compact smooth kernels with radii `1/(q+1)` give uniformly small L1
errors by `integral_norm_convolution_sub_le_of_weak_gradient`. The kernel index
is chosen using the common gradient bound before an input index is introduced.
Canonical Haar negation and native convolution swap identify every actual
convolution with the compact-source integral in `compactKernelIntegral`.
Native convolution existence verifies all pointwise integrals; genuine global
L1 convolution controls the quotient representatives.

All smoothings vanish outside the same larger compact ball of radius
`max R 0 + 1`. The compact closure from `isCompact_closure_integralKernel_family`
yields finite uniform covers centered in the actual smoothed range. Supremum
bounds on the larger ball imply L1 bounds through its true finite volume.
The triangle inequality gives finite covers of the original L1 range centered
at original sequence elements, without a zero-extension map from arbitrary
continuous maps. Completeness of Lp1 gives a subsequence and limit, and a.e.
representative invariance gives the stated raw-function eLpNorm convergence.

Source role: Gu–Yau, Critical Points on Generic Surfaces, §4, Proposition 4.1.
This is the supported planar L1 Rellich step, not the all-exponent compactness
assertion, weak W1,3/2 extraction, or the original eigenfunction sequence bounds.
-/

open MeasureTheory Set Metric ContinuousLinearMap Filter
open scoped ContDiff Convolution Topology

namespace CriticalPoint

private theorem weakGradientL1_dist {f g : ℂ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    dist (hf.toL1 f) (hg.toL1 g) = ∫ x : ℂ, ‖f x - g x‖ := by
  rw [dist_eq_norm, ← Integrable.toL1_sub]
  simpa only [Pi.sub_apply] using L1.norm_of_fun_eq_integral_norm (hf.sub hg)

private theorem weakGradientL1_kernel_family
    {K S : Set ℂ} (hK : IsCompact K) (hS : IsCompact S)
    {κ : ℂ → ℝ} (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (w : ℕ → ℂ → ℝ) (hw : ∀ n, Integrable (w n) volume)
    (hsupport : ∀ n, ∀ᵐ x : ℂ ∂volume, x ∉ K → w n x = 0)
    (A : ℝ) (hA : ∀ n, (∫ x : ℂ, ‖w n x‖) ≤ A) :
    (∀ n, ConvolutionExists κ (w n) (lsmul ℝ ℝ) volume ∧
      Integrable (κ ⋆[lsmul ℝ ℝ, volume] (w n)) volume) ∧
    ∃ F : ℕ → C(S, ℝ),
      (∀ n (x : S), F n x = (κ ⋆[lsmul ℝ ℝ, volume] (w n)) x) ∧
      IsCompact (closure (Set.range F)) := by
  have hκI : Integrable κ volume := hκ.integrable_of_hasCompactSupport hcκ
  refine ⟨fun n ↦ ⟨hcκ.convolutionExists_left (lsmul ℝ ℝ) hκ (hw n).locallyIntegrable,
    hκI.integrable_convolution (lsmul ℝ ℝ) (hw n)⟩, ?_⟩
  have hkernel : ContinuousOn (Function.uncurry (fun x y : ℂ ↦ κ (x - y))) (S ×ˢ K) :=
    (hκ.comp (continuous_fst.sub continuous_snd)).continuousOn
  have hF (n : ℕ) : IntegrableOn (w n) K volume := (hw n).integrableOn
  have hB (n : ℕ) : (∫ y in K, ‖w n y‖ ∂volume) ≤ A := by
    have heq : (∫ y in K, ‖w n y‖ ∂volume) = ∫ y : ℂ, ‖w n y‖ := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hsupport n] with y hy hyK
      rw [hy hyK, norm_zero]
    rw [heq]
    exact hA n
  let F : ℕ → C(S, ℝ) := fun n ↦ compactKernelIntegral hK hS hkernel (w n) (hF n)
  refine ⟨F, ?_, ?_⟩
  · intro n x
    change (∫ y in K, κ ((x : ℂ) - y) * w n y ∂volume) =
      (κ ⋆[lsmul ℝ ℝ, volume] (w n)) x
    rw [convolution_lsmul_swap]
    simp only [smul_eq_mul]
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hsupport n] with y hy hyK
    rw [hy hyK, mul_zero]
  · apply (isCompact_closure_integralKernel_family hK hS hkernel A).of_isClosed_subset
      isClosed_closure
    apply closure_mono
    rintro f ⟨n, rfl⟩
    exact ⟨⟨w n, hF n, hB n⟩, rfl⟩

private theorem weakGradientL1_convolution_support
    {κ w : ℂ → ℝ} {a : ℂ} {R : ℝ}
    (hκ : tsupport κ ⊆ closedBall (0 : ℂ) 1)
    (hw : ∀ᵐ y : ℂ ∂volume, y ∉ closedBall a R → w y = 0) :
    ∀ x ∉ closedBall a (max R 0 + 1), (κ ⋆[lsmul ℝ ℝ, volume] w) x = 0 := by
  intro x hx
  rw [convolution_lsmul_swap]
  simp only [smul_eq_mul]
  apply integral_eq_zero_of_ae
  filter_upwards [hw] with y hy
  simp only [Pi.zero_apply]
  by_cases hyK : y ∈ closedBall a R
  · have hz : κ (x - y) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hxy
      have hxy1 : ‖x - y‖ ≤ 1 := by
        simpa only [mem_closedBall, dist_zero_right] using hκ hxy
      have hdist : dist x a ≤ max R 0 + 1 := by
        calc
          dist x a ≤ dist x y + dist y a := dist_triangle x y a
          _ ≤ 1 + R := add_le_add (by simpa only [dist_eq_norm] using hxy1)
            (mem_closedBall.mp hyK)
          _ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
      exact hx (mem_closedBall.mpr hdist)
    rw [hz, zero_mul]
  · rw [hy hyK, mul_zero]

private theorem weakGradientL1_dist_le_on_compact
    {f g : ℂ → ℝ} {S : Set ℂ} (hS : IsCompact S)
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hfs : ∀ x ∉ S, f x = 0) (hgs : ∀ x ∉ S, g x = 0)
    {C : ℝ} (hC : ∀ x ∈ S, ‖f x - g x‖ ≤ C) :
    dist (hf.toL1 f) (hg.toL1 g) ≤ (volume S).toReal * C := by
  have hdiff : Integrable (fun x : ℂ ↦ ‖f x - g x‖) volume := by
    simpa only [Pi.sub_apply] using (hf.sub hg).norm
  have heq : (∫ x in S, ‖f x - g x‖ ∂volume) = ∫ x : ℂ, ‖f x - g x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hfs x hx, hgs x hx, sub_self, norm_zero]
  have hconst : IntegrableOn (fun _ : ℂ ↦ C) S volume :=
    integrableOn_const hS.measure_lt_top.ne
  rw [weakGradientL1_dist hf hg, ← heq]
  calc
    (∫ x in S, ‖f x - g x‖ ∂volume) ≤ ∫ x in S, C ∂volume :=
      integral_mono_ae hdiff.integrableOn hconst (ae_restrict_of_forall_mem hS.measurableSet hC)
    _ = (volume S).toReal * C := by simp only [setIntegral_const, smul_eq_mul, measureReal_def]

private theorem weakGradientL1_extract
    (w : ℕ → ℂ → ℝ) (hw : ∀ n, Integrable (w n) volume)
    (ht : TotallyBounded (Set.range fun n ↦ (hw n).toL1 (w n))) :
    ∃ u : ℂ → ℝ, Integrable u volume ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ eLpNorm (w (φ n) - u) 1 volume) atTop (𝓝 0) := by
  let W : ℕ → (ℂ →₁[volume] ℝ) := fun n ↦ (hw n).toL1 (w n)
  have hc : IsCompact (closure (Set.range W)) := ht.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨u, _hu, φ, hφ, hlim⟩ := hc.isSeqCompact (fun n ↦ subset_closure (mem_range_self n))
  have he : Tendsto (fun n ↦ edist (W (φ n)) u) atTop (𝓝 0) := by
    simpa only [edist_self, Function.comp_apply] using
      hlim.edist (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ u) atTop (𝓝 u))
  refine ⟨(u : ℂ → ℝ), L1.integrable_coeFn u, φ, hφ, ?_⟩
  have hnorm (n : ℕ) : eLpNorm (w (φ n) - (u : ℂ → ℝ)) 1 volume = edist (W (φ n)) u := by
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    exact (hw (φ n)).coeFn_toL1.symm.sub Filter.EventuallyEq.rfl
  simpa only [hnorm] using he

public theorem exists_subseq_tendsto_L1_of_weak_gradient
    (w : ℕ → ℂ → ℝ) (G : ℕ → ℂ → ℂ) {a : ℂ} {R A B : ℝ}
    (hw : ∀ n, Integrable (w n) volume) (hG : ∀ n, Integrable (G n) volume)
    (hgrad : ∀ (n : ℕ) (v : ℂ) (ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ y : ℂ, w n y * fderiv ℝ (ψ : ℂ → ℝ) y v) =
        -(∫ y : ℂ, inner ℝ (G n y) v * ψ y))
    (hsupport : ∀ n, ∀ᵐ x : ℂ ∂volume, x ∉ closedBall a R → w n x = 0)
    (hA : ∀ n, (∫ x : ℂ, ‖w n x‖) ≤ A)
    (hB : ∀ n, (∫ x : ℂ, ‖G n x‖) ≤ B) :
    ∃ u : ℂ → ℝ, Integrable u volume ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ eLpNorm (w (φ n) - u) 1 volume) atTop (𝓝 0) := by
  classical
  let K : Set ℂ := closedBall a R
  let S : Set ℂ := closedBall a (max R 0 + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hS : IsCompact S := isCompact_closedBall _ _
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let W : ℕ → (ℂ →₁[volume] ℝ) := fun n ↦ (hw n).toL1 (w n)
  apply weakGradientL1_extract w hw
  change TotallyBounded (Set.range W)
  apply Metric.totallyBounded_iff.2
  intro ε hε
  let b (n : ℕ) : ContDiffBump (0 : ℂ) :=
    ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩
  have hr : Tendsto (fun n : ℕ ↦ (b n).rOut * B) atTop (𝓝 0) := by
    simpa only [b, zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const B
  obtain ⟨q, hq⟩ := ((tendsto_order.1 hr).2 (ε / 3) (by positivity)).exists
  let κ : ℂ → ℝ := (b q).normed volume
  have hκsmooth : ContDiff ℝ (⊤ : ℕ∞) κ := (b q).contDiff_normed
  have hρ : (b q).rOut ≤ 1 := by
    change 1 / ((q : ℝ) + 1) ≤ 1
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hκ1 : tsupport κ ⊆ closedBall (0 : ℂ) 1 :=
    (b q).tsupport_normed_eq.le.trans (closedBall_subset_closedBall hρ)
  obtain ⟨hU, F, hF, hcompact⟩ := weakGradientL1_kernel_family hK hS
    (κ := κ) hκsmooth.continuous (b q).hasCompactSupport_normed
    w hw hsupport A hA
  let U : ℕ → (ℂ →₁[volume] ℝ) := fun n ↦
    (hU n).2.toL1 (κ ⋆[lsmul ℝ ℝ, volume] (w n))
  have happrox (n : ℕ) : dist (W n) (U n) < ε / 3 := by
    rw [dist_comm]
    change dist ((hU n).2.toL1 _) ((hw n).toL1 _) < ε / 3
    rw [weakGradientL1_dist]
    have hb := integral_norm_convolution_sub_le_of_weak_gradient
      (κ := κ) (ε := (b q).rOut) (hw n) (hG n) (hgrad n)
      (b q).contDiff_normed (b q).hasCompactSupport_normed (b q).nonneg_normed
      (b q).integral_normed (b q).tsupport_normed_eq.le (b q).rOut_pos
    exact (hb.2.trans (mul_le_mul_of_nonneg_left (hB n) (b q).rOut_pos.le)).trans_lt hq
  have hUsupport (n : ℕ) : ∀ x ∉ S, (κ ⋆[lsmul ℝ ℝ, volume] (w n)) x = 0 :=
    weakGradientL1_convolution_support hκ1 (hsupport n)
  let V : ℝ := (volume S).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hV1 : 0 < V + 1 := by positivity
  let δ : ℝ := (ε / 3) / (V + 1)
  have hδ : 0 < δ := div_pos (by positivity) hV1
  obtain ⟨t, htsub, htfin, htcover⟩ := Metric.finite_approx_of_totallyBounded
    (hcompact.totallyBounded.subset subset_closure) δ hδ
  let : Fintype t := htfin.fintype
  let j : t → ℕ := fun z ↦ Classical.choose (htsub z.property)
  have hj (z : t) : F (j z) = z := Classical.choose_spec (htsub z.property)
  refine ⟨Set.range (fun z : t ↦ W (j z)), Set.finite_range _, ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (htcover (mem_range_self n))
  obtain ⟨hzt, hzn⟩ := Set.mem_iUnion.mp hz
  let m : ℕ := j ⟨z, hzt⟩
  have hmj : F m = z := hj ⟨z, hzt⟩
  have hFF : dist (F n) (F m) < δ := by
    rw [hmj]
    exact mem_ball.mp hzn
  refine Set.mem_iUnion.mpr ⟨W m, Set.mem_iUnion.mpr ⟨⟨⟨z, hzt⟩, rfl⟩, ?_⟩⟩
  change dist (W n) (W m) < ε
  have hpoint : ∀ x ∈ S,
      ‖(κ ⋆[lsmul ℝ ℝ, volume] (w n)) x -
        (κ ⋆[lsmul ℝ ℝ, volume] (w m)) x‖ ≤ dist (F n) (F m) := by
    intro x hx
    simpa only [hF, dist_eq_norm] using
      (ContinuousMap.dist_apply_le_dist (f := F n) (g := F m) ⟨x, hx⟩)
  have hmid : dist (U n) (U m) ≤ V * δ :=
    (weakGradientL1_dist_le_on_compact hS (hU n).2 (hU m).2
      (hUsupport n) (hUsupport m) hpoint).trans (mul_le_mul_of_nonneg_left hFF.le hV)
  have hsmall : V * δ ≤ ε / 3 := by
    calc
      V * δ ≤ (V + 1) * δ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = δ * (V + 1) := mul_comm _ _
      _ = ε / 3 := div_mul_cancel₀ _ hV1.ne'
  have hn := happrox n
  have hm : dist (U m) (W m) < ε / 3 := by
    rw [dist_comm]
    exact happrox m
  have htr₁ := dist_triangle (W n) (U n) (W m)
  have htr₂ := dist_triangle (U n) (U m) (W m)
  have hmiddle := hmid.trans hsmall
  linarith only [hn, hm, htr₁, htr₂, hmiddle]

end CriticalPoint
