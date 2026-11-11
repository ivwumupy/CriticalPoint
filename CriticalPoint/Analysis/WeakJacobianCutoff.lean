module

public import CriticalPoint.Analysis.WeakProjectionCutoff
import CriticalPoint.Analysis.WeakGradientConvolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The cutoff Jacobian identity for the genuine weak projection system

On a finite-volume open subset of the real complex plane, let `G` be the genuine
L1 weak gradient of `w`, and let measurable `a,b` satisfy `a²+b²=1` a.e. and the
actual weak equations `grad a = 2 b iG`, `grad b = -2 a iG`. A smooth compact
scalar cutoff `χ`, supported in `[-R,R]`, and the truncated L2 bound on `G` imply
that `χ(w)² G` and `2χ(w)χ′(w)|G|²` are integrable and satisfy the genuine weak
divergence identity. No continuity of the original fields is assumed.

The imported Sobolev chain/product theorem supplies the actual H1 fields
`A=χ(w)a`, `B=χ(w)b` and their weak gradients. For genuine H1 weak gradients,
we prove the distributional identity
`(∂y A)(∂x B)-(∂x A)(∂y B) = (∂y(ABx-BAx)-∂x(ABy-BAy))/2`.
Mollify only B on the compact support of a test, use A's genuine weak equations,
and cancel actual mixed second derivatives. Continuity of translations in
actual L2 gives convergence of all scalar pairings; the Fubini products are
integrable by Hölder. Applying the argument with A and B swapped gives the
symmetric current. The unit relation computes its rotation as `χ(w)² G` and
its Jacobian as `+2χ(w)χ′(w)|G|²`. Both L1 assertions follow from the actual H1
products, so no identity is inferred from default nonintegrable integrals.

This is the cutoff Jacobian step in Gu–Yau, `critical-points.pdf`, Theorem 5.4,
pp. 18–19 (text extraction lines 833–849). It supplies the weak divergence input
for the subsequent weak Stokes theorem on balls; it does not assert the circle
flux estimate, harmonicity, or the final surface rigidity theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section
open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Topology Convolution

namespace CriticalPoint

private theorem pairing_translation_continuous {f g : ℂ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Continuous (fun y : ℂ ↦ ∫ x : ℂ, f x * g (x + y)) := by
  let τ : C(ℂ, C(ℂ, ℂ)) :=
    (ContinuousMap.mk (fun p : ℂ × ℂ ↦ p.2 + p.1)
      (continuous_snd.add continuous_fst)).curry
  have hτ : ∀ y, MeasurePreserving (τ y) volume volume :=
    fun y ↦ measurePreserving_add_right volume y
  let T : ℂ → ℂ →₂[volume] ℝ := fun y ↦
    Lp.compMeasurePreserving (τ y) (hτ y) (hg.toLp g)
  have hT : Continuous T :=
    continuous_const.compMeasurePreservingLp τ.continuous hτ (by simp)
  have heq (y : ℂ) : inner ℝ (hf.toLp f) (T y) = ∫ x : ℂ, f x * g (x + y) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have hcomp := (hg.coeFn_toLp).comp_tendsto (hτ y).quasiMeasurePreserving.tendsto_ae
    filter_upwards [hf.coeFn_toLp, Lp.coeFn_compMeasurePreserving (hg.toLp g) (hτ y),
      hcomp] with x hx hy hz
    simp only [Function.comp_apply] at hy hz
    rw [hx, hy, hz]
    simp [τ, RCLike.inner_apply, mul_comm]
  exact (continuous_const.inner hT).congr heq

private theorem pairing_integrand_integrable {f g κ : ℂ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hκ : Integrable κ volume) :
    Integrable (fun p : ℂ × ℂ ↦ f p.1 * (κ p.2 * g (p.1 - p.2)))
      (volume.prod volume) := by
  have hf2 : Integrable (fun x ↦ f x ^ 2) volume := by
    apply (hf.integrable_mul hf).congr
    filter_upwards [] with x
    change f x * f x = f x ^ 2
    ring
  have hg2 : Integrable (fun x ↦ g x ^ 2) volume := by
    apply (hg.integrable_mul hg).congr
    filter_upwards [] with x
    change g x * g x = g x ^ 2
    ring
  have hi₁ : Integrable (fun p : ℂ × ℂ ↦ ‖κ p.2‖ * f p.1 ^ 2)
      (volume.prod volume) := by
    simpa only [mul_comm] using hf2.mul_prod hκ.norm
  have hi₂ : Integrable (fun p : ℂ × ℂ ↦ ‖κ p.2‖ * g (p.1 - p.2) ^ 2)
      (volume.prod volume) := by
    simpa only [lsmul_apply, smul_eq_mul] using
      hκ.norm.convolution_integrand (lsmul ℝ ℝ) hg2
  apply (hi₁.add hi₂).mono' _ ?_
  · exact hf.aestronglyMeasurable.comp_fst.mul (hκ.aestronglyMeasurable.comp_snd.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)))
  · filter_upwards [] with p
    simp only [norm_mul, Real.norm_eq_abs, Pi.add_apply]
    have h : |f p.1| * |g (p.1 - p.2)| ≤ f p.1 ^ 2 + g (p.1 - p.2) ^ 2 := by
      nlinarith [sq_nonneg (|f p.1| - |g (p.1 - p.2)|),
        sq_abs (f p.1), sq_abs (g (p.1 - p.2))]
    nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (κ p.2))]

private theorem pairing_convolution_eq {f g κ : ℂ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hκ : Integrable κ volume) :
    (∫ x, f x * (κ ⋆[lsmul ℝ ℝ, volume] g) x) =
      (κ ⋆[lsmul ℝ ℝ, volume] (fun y : ℂ ↦ ∫ x, f x * g (x + y))) 0 := by
  calc
    _ = ∫ x : ℂ, ∫ y : ℂ, f x * (κ y * g (x - y)) := by
      simp only [convolution_lsmul, smul_eq_mul, integral_const_mul]
    _ = ∫ y : ℂ, ∫ x : ℂ, f x * (κ y * g (x - y)) :=
      integral_integral_swap (pairing_integrand_integrable hf hg hκ)
    _ = _ := by
      simp only [convolution_lsmul, smul_eq_mul, zero_sub]
      apply integral_congr_ae
      filter_upwards [] with y
      simp_rw [show ∀ x : ℂ, f x * (κ y * g (x - y)) = κ y * (f x * g (x + -y)) by
        intro x; simp only [sub_eq_add_neg]; ring]
      rw [integral_const_mul]

private theorem tendsto_pairing_mollification {f g : ℂ → ℝ} {κ : ℕ → ℂ → ℝ} {ε : ℕ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hκsmooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (κ n))
    (hκcompact : ∀ n, HasCompactSupport (κ n))
    (hκnonneg : ∀ n y, 0 ≤ κ n y) (hκmass : ∀ n, ∫ y, κ n y = 1)
    (hκsupport : ∀ n, tsupport (κ n) ⊆ closedBall (0 : ℂ) (ε n))
    (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f x * (κ n ⋆[lsmul ℝ ℝ, volume] g) x)
      atTop (𝓝 (∫ x, f x * g x)) := by
  have hsmall : Tendsto (fun n ↦ Function.support (κ n)) atTop (𝓝 (0 : ℂ)).smallSets := by
    simp_rw [NormedAddGroup.tendsto_nhds_zero, Real.norm_eq_abs, abs_of_pos (hεpos _)] at hε
    rw [nhds_basis_ball.smallSets.tendsto_right_iff]
    intro δ hδ
    filter_upwards [hε δ hδ] with n hn
    exact (subset_tsupport (κ n)).trans ((hκsupport n).trans (closedBall_subset_ball hn))
  let C : ℂ → ℝ := fun y ↦ ∫ x : ℂ, f x * g (x + y)
  have hC : Continuous C := pairing_translation_continuous hf hg
  have ht := convolution_tendsto_right (g := fun _ : ℕ ↦ C) (k := fun _ ↦ (0 : ℂ))
    (Eventually.of_forall hκnonneg) (Eventually.of_forall hκmass) hsmall
    (Eventually.of_forall fun _ ↦ hC.aestronglyMeasurable)
    ((hC.tendsto 0).comp tendsto_snd) tendsto_const_nhds
  have heq (n : ℕ) := pairing_convolution_eq hf hg
    ((hκsmooth n).continuous.integrable_of_hasCompactSupport (hκcompact n))
  simpa only [← heq, C, add_zero] using ht

private theorem mixed_derivatives_commute {b : ℂ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (x u v : ℂ) :
    fderiv ℝ (fun y ↦ fderiv ℝ b y u) x v =
      fderiv ℝ (fun y ↦ fderiv ℝ b y v) x u := by
  have hdb : Differentiable ℝ (fderiv ℝ b) :=
    (hb.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  rw [fderiv_clm_apply (hdb x) (differentiableAt_const u),
    fderiv_clm_apply (hdb x) (differentiableAt_const v)]
  simpa using (hb.contDiffAt.isSymmSndFDerivAt (by simp)).eq v u

private noncomputable def derivativeProductTest {Ω : TopologicalSpace.Opens ℂ}
    (φ : TestFunction Ω ℝ ⊤) {b : ℂ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (v : ℂ) : TestFunction Ω ℝ ⊤ :=
  ⟨fun x ↦ φ x * fderiv ℝ b x v,
    φ.contDiff.mul ((hb.fderiv_right (by simp)).clm_apply contDiff_const),
    φ.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans φ.tsupport_subset⟩

private theorem derivativeProductTest_fderiv {Ω : TopologicalSpace.Opens ℂ}
    (φ : TestFunction Ω ℝ ⊤) {b : ℂ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (x u v : ℂ) :
    fderiv ℝ (derivativeProductTest φ hb u : ℂ → ℝ) x v =
      φ x * fderiv ℝ (fun y ↦ fderiv ℝ b y u) x v +
        fderiv ℝ b x u * fderiv ℝ (φ : ℂ → ℝ) x v := by
  change fderiv ℝ ((φ : ℂ → ℝ) * (fun y ↦ fderiv ℝ b y u)) x v = _
  rw [fderiv_mul (φ.contDiff.differentiable (by simp) x)
    (((hb.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]

private theorem weak_jacobian_smooth_right
    {Ω : TopologicalSpace.Opens ℂ} {a : ℂ → ℝ} {G : ℂ → ℂ}
    (ha : IntegrableOn a (Ω : Set ℂ) volume)
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    {b : ℂ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (φ : TestFunction Ω ℝ ⊤) (u v : ℂ) :
    (∫ x in (Ω : Set ℂ), inner ℝ (G x) v * (φ x * fderiv ℝ b x u)) -
      (∫ x in (Ω : Set ℂ), inner ℝ (G x) u * (φ x * fderiv ℝ b x v)) =
    (∫ x in (Ω : Set ℂ), a x *
      (fderiv ℝ b x v * fderiv ℝ (φ : ℂ → ℝ) x u -
        fderiv ℝ b x u * fderiv ℝ (φ : ℂ → ℝ) x v)) := by
  let Tu := derivativeProductTest φ hb u
  let Tv := derivativeProductTest φ hb v
  have ht := hgrad v Tu
  have hs := hgrad u Tv
  have hdu : IntegrableOn (fun x ↦ a x * fderiv ℝ (Tu : ℂ → ℝ) x v) (Ω : Set ℂ) := by
    let dTu : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ v Tu
    have h : IntegrableOn (fun x ↦ a x * dTu x) (Ω : Set ℂ) :=
      ha.mul_of_top_left dTu.memLp_top
    simpa only [dTu, TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) Tu (by simp)] using h
  have hdv : IntegrableOn (fun x ↦ a x * fderiv ℝ (Tv : ℂ → ℝ) x u) (Ω : Set ℂ) := by
    let dTv : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ u Tv
    have h : IntegrableOn (fun x ↦ a x * dTv x) (Ω : Set ℂ) :=
      ha.mul_of_top_left dTv.memLp_top
    simpa only [dTv, TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) Tv (by simp)] using h
  calc
    _ = (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (Tv : ℂ → ℝ) x u) -
        (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (Tu : ℂ → ℝ) x v) := by
      change (∫ x in (Ω : Set ℂ), inner ℝ (G x) v * Tu x) -
        (∫ x in (Ω : Set ℂ), inner ℝ (G x) u * Tv x) = _
      linarith
    _ = _ := by
      rw [← integral_sub hdv hdu]
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp only [Tu, Tv]
      rw [derivativeProductTest_fderiv, derivativeProductTest_fderiv,
        mixed_derivatives_commute hb x v u]
      ring

private theorem jacobian_mollifier_sequence {R : ℝ} (hR : 0 < R) :
    ∃ σ : ℕ → ContDiffBump (0 : ℂ),
      (∀ n, (σ n).rOut ≤ R) ∧ Tendsto (fun n ↦ (σ n).rOut) atTop (𝓝 0) := by
  let ρ (n : ℕ) : ℝ := R / ((n : ℝ) + 1)
  have hρ (n : ℕ) : 0 < ρ n := div_pos hR (by positivity)
  let σ (n : ℕ) : ContDiffBump (0 : ℂ) :=
    ⟨ρ n / 2, ρ n, half_pos (hρ n), half_lt_self (hρ n)⟩
  refine ⟨σ, ?_, ?_⟩
  · intro n
    change ρ n ≤ R
    exact div_le_self hR.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · change Tendsto ρ atTop (𝓝 0)
    simpa [ρ, div_eq_mul_inv] using
      (tendsto_const_nhds (x := R)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem jacobian_pairing_limit
    {Ω : TopologicalSpace.Opens ℂ} {f : ℂ → ℝ} {H : ℂ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set ℂ)))
    (hH : MemLp H 2 (volume.restrict (Ω : Set ℂ)))
    (φ : TestFunction Ω ℝ ⊤) (v : ℂ)
    {κ : ℕ → ℂ → ℝ} {ε : ℕ → ℝ}
    (hκsmooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (κ n))
    (hκcompact : ∀ n, HasCompactSupport (κ n))
    (hκnonneg : ∀ n y, 0 ≤ κ n y) (hκmass : ∀ n, ∫ y, κ n y = 1)
    (hκsupport : ∀ n, tsupport (κ n) ⊆ closedBall (0 : ℂ) (ε n))
    (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in (Ω : Set ℂ), f x * φ x *
      (κ n ⋆[lsmul ℝ ℝ, volume]
        fun y ↦ inner ℝ ((Ω : Set ℂ).indicator H y) v) x)
      atTop (𝓝 (∫ x in (Ω : Set ℂ), f x * φ x * inner ℝ (H x) v)) := by
  let f₀ : ℂ → ℝ := (Ω : Set ℂ).indicator f
  let H₀ : ℂ → ℂ := (Ω : Set ℂ).indicator H
  have hf₀ : MemLp f₀ 2 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hf
  have hH₀ : MemLp H₀ 2 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hH
  have ht := tendsto_pairing_mollification
    (show MemLp (fun x ↦ f₀ x * φ x) 2 volume from hf₀.mul φ.memLp_top)
    (hH₀.inner_const (𝕜 := ℝ) v) hκsmooth hκcompact hκnonneg hκmass
    hκsupport hεpos hε
  have heq (g : ℂ → ℝ) : (∫ x, (f₀ x * φ x) * g x) =
      ∫ x in (Ω : Set ℂ), f x * φ x * g x := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ (Ω : Set ℂ) <;> simp [f₀, hx]
  simp_rw [heq] at ht
  convert ht using 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simp [H₀, hx]

private theorem jacobian_inner_convolution {κ : ℂ → ℝ} {H : ℂ → ℂ}
    (hH : Integrable H volume) (hκ : HasCompactSupport κ)
    (hκcont : Continuous κ) (x v : ℂ) :
    inner ℝ ((κ ⋆[lsmul ℝ ℝ, volume] H) x) v =
      (κ ⋆[lsmul ℝ ℝ, volume] fun y ↦ inner ℝ (H y) v) x := by
  have hi : Integrable (fun y : ℂ ↦ κ y • H (x - y)) volume :=
    hκ.convolutionExists_left (lsmul ℝ ℝ) hκcont hH.locallyIntegrable x
  change inner ℝ (∫ y, κ y • H (x - y)) v =
    ∫ y, κ y * inner ℝ (H (x - y)) v
  calc
    _ = inner ℝ v (∫ y, κ y • H (x - y)) := real_inner_comm _ _
    _ = ∫ y, inner ℝ v (κ y • H (x - y)) :=
      ((innerSL ℝ v).integral_comp_comm hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [inner_smul_right, real_inner_comm v (H (x - y))]

/-- Integration by parts for the determinant of two weak scalar gradients. -/
theorem integral_weak_jacobian_half
    {Ω : TopologicalSpace.Opens ℂ} {a b : ℂ → ℝ} {G H : ℂ → ℂ}
    (hΩ : volume (Ω : Set ℂ) < ⊤)
    (ha : MemLp a 2 (volume.restrict (Ω : Set ℂ)))
    (hb : MemLp b 2 (volume.restrict (Ω : Set ℂ)))
    (hG : MemLp G 2 (volume.restrict (Ω : Set ℂ)))
    (hH : MemLp H 2 (volume.restrict (Ω : Set ℂ)))
    (hga : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    (hgb : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (H x) v * ψ x))
    (φ : TestFunction Ω ℝ ⊤) (u v : ℂ) :
    (∫ x in (Ω : Set ℂ), inner ℝ (G x) v * φ x * inner ℝ (H x) u) -
      (∫ x in (Ω : Set ℂ), inner ℝ (G x) u * φ x * inner ℝ (H x) v) =
    (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (φ : ℂ → ℝ) x u * inner ℝ (H x) v) -
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (φ : ℂ → ℝ) x v * inner ℝ (H x) u) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set ℂ)) := ⟨by simpa using hΩ⟩
  have ha₁ : IntegrableOn a (Ω : Set ℂ) volume := ha.integrable (by norm_num)
  have hb₁ : IntegrableOn b (Ω : Set ℂ) volume := hb.integrable (by norm_num)
  have hH₁ : IntegrableOn H (Ω : Set ℂ) volume := hH.integrable (by norm_num)
  obtain ⟨R, hR, hmargin⟩ := φ.hasCompactSupport.exists_cthickening_subset_open
    Ω.isOpen φ.tsupport_subset
  obtain ⟨σ, hσR, hσlim⟩ := jacobian_mollifier_sequence hR
  let κ (n : ℕ) : ℂ → ℝ := (σ n).normed volume
  let b₀ : ℂ → ℝ := (Ω : Set ℂ).indicator b
  let H₀ : ℂ → ℂ := (Ω : Set ℂ).indicator H
  let bₙ (n : ℕ) : ℂ → ℝ := b₀ ⋆[lsmul ℝ ℝ, volume] κ n
  have hb₀ : Integrable b₀ volume := hb₁.integrable_indicator Ω.isOpen.measurableSet
  have hH₀ : Integrable H₀ volume := hH₁.integrable_indicator Ω.isOpen.measurableSet
  have hsmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (κ n) := (σ n).contDiff_normed
  have hcompact (n : ℕ) : HasCompactSupport (κ n) := (σ n).hasCompactSupport_normed
  have hnonneg (n : ℕ) (y : ℂ) : 0 ≤ κ n y := (σ n).nonneg_normed y
  have hmass (n : ℕ) : ∫ y, κ n y = 1 := (σ n).integral_normed
  have hsupport (n : ℕ) : tsupport (κ n) ⊆ closedBall (0 : ℂ) (σ n).rOut := by
    rw [(σ n).tsupport_normed_eq]
  have hbn (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bₙ n) :=
    (hcompact n).contDiff_convolution_right (lsmul ℝ ℝ) hb₀.locallyIntegrable (hsmooth n)
  have hderiv (n : ℕ) (x : ℂ) (hx : x ∈ tsupport (φ : ℂ → ℝ)) (e : ℂ) :
      fderiv ℝ (bₙ n) x e =
        (κ n ⋆[lsmul ℝ ℝ, volume] fun y ↦ inner ℝ (H₀ y) e) x := by
    have hball : closedBall x (σ n).rOut ⊆ (Ω : Set ℂ) := by
      intro y hy
      apply hmargin
      exact mem_cthickening_of_dist_le y x R (tsupport (φ : ℂ → ℝ)) hx
        ((mem_closedBall.mp hy).trans (hσR n))
    have hd := hasFDerivAt_convolution_of_weak_gradient hb₁ hH₁ hgb
      (hsmooth n) (hcompact n) (hsupport n) hball
    rw [hd.fderiv, InnerProductSpace.toDual_apply_apply]
    exact jacobian_inner_convolution hH₀ (hcompact n) (hsmooth n).continuous x e
  let D (n : ℕ) (e : ℂ) (x : ℂ) : ℝ :=
    (κ n ⋆[lsmul ℝ ℝ, volume] fun y ↦ inner ℝ (H₀ y) e) x
  have hφD (n : ℕ) (x e : ℂ) : φ x * fderiv ℝ (bₙ n) x e = φ x * D n e x := by
    by_cases hx : x ∈ tsupport (φ : ℂ → ℝ)
    · rw [hderiv n x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have hdφD (n : ℕ) (x d e : ℂ) :
      fderiv ℝ (φ : ℂ → ℝ) x d * fderiv ℝ (bₙ n) x e =
        fderiv ℝ (φ : ℂ → ℝ) x d * D n e x := by
    by_cases hx : x ∈ tsupport (φ : ℂ → ℝ)
    · rw [hderiv n x hx]
    · rw [fderiv_of_notMem_tsupport ℝ hx]
      simp
  have hidentity (n : ℕ) :
      (∫ x in (Ω : Set ℂ), inner ℝ (G x) v * φ x * D n u x) -
        (∫ x in (Ω : Set ℂ), inner ℝ (G x) u * φ x * D n v x) =
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (φ : ℂ → ℝ) x u * D n v x) -
        (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (φ : ℂ → ℝ) x v * D n u x) := by
    have hi := weak_jacobian_smooth_right ha₁ hga (hbn n) φ u v
    have heq₁ (e d : ℂ) :
        (∫ x in (Ω : Set ℂ), inner ℝ (G x) e * (φ x * fderiv ℝ (bₙ n) x d)) =
        ∫ x in (Ω : Set ℂ), inner ℝ (G x) e * φ x * D n d x := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hφD, mul_assoc]
    rw [heq₁, heq₁] at hi
    have hi₁ : IntegrableOn (fun x ↦ a x * fderiv ℝ (φ : ℂ → ℝ) x u *
        fderiv ℝ (bₙ n) x v) (Ω : Set ℂ) := by
      let T := derivativeProductTest (TestFunction.lineDerivCLM ℝ u φ) (hbn n) v
      have ht : IntegrableOn (fun x ↦ a x * T x) (Ω : Set ℂ) :=
        ha₁.mul_of_top_left T.memLp_top
      apply ht.congr
      filter_upwards [] with x
      change a x * (TestFunction.lineDerivCLM ℝ u φ x * fderiv ℝ (bₙ n) x v) = _
      rw [TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) φ (by simp)]
      ring
    have hi₂ : IntegrableOn (fun x ↦ a x * fderiv ℝ (φ : ℂ → ℝ) x v *
        fderiv ℝ (bₙ n) x u) (Ω : Set ℂ) := by
      let T := derivativeProductTest (TestFunction.lineDerivCLM ℝ v φ) (hbn n) u
      have ht : IntegrableOn (fun x ↦ a x * T x) (Ω : Set ℂ) :=
        ha₁.mul_of_top_left T.memLp_top
      apply ht.congr
      filter_upwards [] with x
      change a x * (TestFunction.lineDerivCLM ℝ v φ x * fderiv ℝ (bₙ n) x u) = _
      rw [TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) φ (by simp)]
      ring
    calc
      _ = _ := hi
      _ = (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (φ : ℂ → ℝ) x u * fderiv ℝ (bₙ n) x v) -
          (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (φ : ℂ → ℝ) x v * fderiv ℝ (bₙ n) x u) := by
        rw [← integral_sub hi₁ hi₂]
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = _ := by
        congr 1 <;> apply integral_congr_ae <;> filter_upwards [] with x
        · rw [mul_assoc, hdφD, ← mul_assoc]
        · rw [mul_assoc, hdφD, ← mul_assoc]
  have hlim (f : ℂ → ℝ) (hf : MemLp f 2 (volume.restrict (Ω : Set ℂ)))
      (ψ : TestFunction Ω ℝ ⊤) (e : ℂ) :=
    jacobian_pairing_limit hf hH ψ e hsmooth hcompact hnonneg hmass hsupport
      (fun n ↦ (σ n).rOut_pos) hσlim
  have h₁ := hlim _ (hG.inner_const (𝕜 := ℝ) v) φ u
  have h₂ := hlim _ (hG.inner_const (𝕜 := ℝ) u) φ v
  have h₃ := hlim _ ha (TestFunction.lineDerivCLM ℝ u φ) v
  have h₄ := hlim _ ha (TestFunction.lineDerivCLM ℝ v φ) u
  simp only [TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) φ (by simp)] at h₃ h₄
  exact tendsto_nhds_unique (h₁.sub h₂) ((h₃.sub h₄).congr fun n ↦ (hidentity n).symm)

private theorem integral_weak_jacobian
    {Ω : TopologicalSpace.Opens ℂ} {a b : ℂ → ℝ} {G H : ℂ → ℂ}
    (hΩ : volume (Ω : Set ℂ) < ⊤)
    (ha : MemLp a 2 (volume.restrict (Ω : Set ℂ)))
    (hb : MemLp b 2 (volume.restrict (Ω : Set ℂ)))
    (hG : MemLp G 2 (volume.restrict (Ω : Set ℂ)))
    (hH : MemLp H 2 (volume.restrict (Ω : Set ℂ)))
    (hga : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    (hgb : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (H x) v * ψ x))
    (φ : TestFunction Ω ℝ ⊤) (u v : ℂ) :
    (∫ x in (Ω : Set ℂ),
      (inner ℝ (G x) v * inner ℝ (H x) u -
        inner ℝ (G x) u * inner ℝ (H x) v) * φ x) =
    (1 / 2 : ℝ) * (∫ x in (Ω : Set ℂ),
      (a x * inner ℝ (H x) v - b x * inner ℝ (G x) v) *
        fderiv ℝ (φ : ℂ → ℝ) x u -
      (a x * inner ℝ (H x) u - b x * inner ℝ (G x) u) *
        fderiv ℝ (φ : ℂ → ℝ) x v) := by
  have hi := integral_weak_jacobian_half hΩ ha hb hG hH hga hgb φ u v
  have hj := integral_weak_jacobian_half hΩ hb ha hH hG hgb hga φ u v
  have hGp (d : ℂ) := hG.inner_const (𝕜 := ℝ) d
  have hHp (d : ℂ) := hH.inner_const (𝕜 := ℝ) d
  have hprod (f g : ℂ → ℝ) (hf : MemLp f 2 (volume.restrict (Ω : Set ℂ)))
      (hg : MemLp g 2 (volume.restrict (Ω : Set ℂ)))
      (ψ : TestFunction Ω ℝ ⊤) :
      IntegrableOn (fun x ↦ f x * g x * ψ x) (Ω : Set ℂ) :=
    (hf.integrable_mul hg).mul_of_top_left ψ.memLp_top
  have hderiv (f g : ℂ → ℝ) (hf : MemLp f 2 (volume.restrict (Ω : Set ℂ)))
      (hg : MemLp g 2 (volume.restrict (Ω : Set ℂ))) (d : ℂ) :
      IntegrableOn (fun x ↦ f x * g x * fderiv ℝ (φ : ℂ → ℝ) x d) (Ω : Set ℂ) := by
    have ht := hprod f g hf hg (TestFunction.lineDerivCLM ℝ d φ)
    simpa only [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) φ (by simp)] using ht
  have heq₁ : (∫ x in (Ω : Set ℂ),
      (inner ℝ (G x) v * inner ℝ (H x) u -
        inner ℝ (G x) u * inner ℝ (H x) v) * φ x) =
      (∫ x in (Ω : Set ℂ), inner ℝ (G x) v * φ x * inner ℝ (H x) u) -
        (∫ x in (Ω : Set ℂ), inner ℝ (G x) u * φ x * inner ℝ (H x) v) := by
    have hp₁ : IntegrableOn (fun x ↦ inner ℝ (G x) v * φ x * inner ℝ (H x) u)
        (Ω : Set ℂ) := (hGp v |>.mul (r := 2) φ.memLp_top).integrable_mul (hHp u)
    have hp₂ : IntegrableOn (fun x ↦ inner ℝ (G x) u * φ x * inner ℝ (H x) v)
        (Ω : Set ℂ) := (hGp u |>.mul (r := 2) φ.memLp_top).integrable_mul (hHp v)
    calc
      _ = ∫ x in (Ω : Set ℂ), inner ℝ (G x) v * φ x * inner ℝ (H x) u -
          inner ℝ (G x) u * φ x * inner ℝ (H x) v := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = _ := integral_sub hp₁ hp₂
  have heq₂ : (∫ x in (Ω : Set ℂ), inner ℝ (H x) v * φ x * inner ℝ (G x) u) -
        (∫ x in (Ω : Set ℂ), inner ℝ (H x) u * φ x * inner ℝ (G x) v) =
      -((∫ x in (Ω : Set ℂ), inner ℝ (G x) v * φ x * inner ℝ (H x) u) -
        (∫ x in (Ω : Set ℂ), inner ℝ (G x) u * φ x * inner ℝ (H x) v)) := by
    have hc (d e : ℂ) :
        (∫ x in (Ω : Set ℂ), inner ℝ (H x) d * φ x * inner ℝ (G x) e) =
          ∫ x in (Ω : Set ℂ), inner ℝ (G x) e * φ x * inner ℝ (H x) d := by
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    rw [hc, hc]
    ring
  have heq₃ : (∫ x in (Ω : Set ℂ),
      (a x * inner ℝ (H x) v - b x * inner ℝ (G x) v) *
        fderiv ℝ (φ : ℂ → ℝ) x u -
      (a x * inner ℝ (H x) u - b x * inner ℝ (G x) u) *
        fderiv ℝ (φ : ℂ → ℝ) x v) =
      ((∫ x in (Ω : Set ℂ), a x * fderiv ℝ (φ : ℂ → ℝ) x u * inner ℝ (H x) v) -
        (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (φ : ℂ → ℝ) x v * inner ℝ (H x) u)) -
      ((∫ x in (Ω : Set ℂ), b x * fderiv ℝ (φ : ℂ → ℝ) x u * inner ℝ (G x) v) -
        (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (φ : ℂ → ℝ) x v * inner ℝ (G x) u)) := by
    have hc (f g : ℂ → ℝ) (d : ℂ) :
        (∫ x in (Ω : Set ℂ), f x * fderiv ℝ (φ : ℂ → ℝ) x d * g x) =
          ∫ x in (Ω : Set ℂ), f x * g x * fderiv ℝ (φ : ℂ → ℝ) x d := by
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    simp_rw [hc]
    have hA : IntegrableOn (fun x ↦
        a x * inner ℝ (H x) v * fderiv ℝ (φ : ℂ → ℝ) x u -
        a x * inner ℝ (H x) u * fderiv ℝ (φ : ℂ → ℝ) x v) (Ω : Set ℂ) :=
      (hderiv a _ ha (hHp v) u).sub (hderiv a _ ha (hHp u) v)
    have hB : IntegrableOn (fun x ↦
        b x * inner ℝ (G x) v * fderiv ℝ (φ : ℂ → ℝ) x u -
        b x * inner ℝ (G x) u * fderiv ℝ (φ : ℂ → ℝ) x v) (Ω : Set ℂ) :=
      (hderiv b _ hb (hGp v) u).sub (hderiv b _ hb (hGp u) v)
    calc
      _ = ∫ x in (Ω : Set ℂ),
          (a x * inner ℝ (H x) v * fderiv ℝ (φ : ℂ → ℝ) x u -
            a x * inner ℝ (H x) u * fderiv ℝ (φ : ℂ → ℝ) x v) -
          (b x * inner ℝ (G x) v * fderiv ℝ (φ : ℂ → ℝ) x u -
            b x * inner ℝ (G x) u * fderiv ℝ (φ : ℂ → ℝ) x v) := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = _ := by
        rw [integral_sub hA hB,
          integral_sub (hderiv a _ ha (hHp v) u) (hderiv a _ ha (hHp u) v),
          integral_sub (hderiv b _ hb (hGp v) u) (hderiv b _ hb (hGp u) v)]
  rw [heq₁, heq₃]
  rw [heq₂] at hj
  linarith

private theorem cutoff_jacobian_algebra (a b c d : ℝ) (G : ℂ)
    (hab : a ^ 2 + b ^ 2 = 1) :
    let α : ℂ := (d * a) • G + (2 * c * b) • (Complex.I * G)
    let β : ℂ := (d * b) • G - (2 * c * a) • (Complex.I * G)
    inner ℝ α Complex.I * inner ℝ β 1 -
      inner ℝ α 1 * inner ℝ β Complex.I = 2 * c * d * ‖G‖ ^ 2 := by
  dsimp only
  have hi (z : ℂ) : inner ℝ z Complex.I = z.im := by
    simp [Complex.inner]
  have hr (z : ℂ) : inner ℝ z 1 = z.re := by
    simp [Complex.inner]
  simp only [hi, hr, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.smul_re, Complex.smul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, zero_mul, one_mul, zero_add, zero_sub]
  have hn : ‖G‖ ^ 2 = G.re ^ 2 + G.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hn]
  linear_combination 2 * c * d * (G.re ^ 2 + G.im ^ 2) * hab

private theorem cutoff_current_algebra (a b c d : ℝ) (G : ℂ)
    (hab : a ^ 2 + b ^ 2 = 1) :
    (c * a) • ((d * b) • G - (2 * c * a) • (Complex.I * G)) -
      (c * b) • ((d * a) • G + (2 * c * b) • (Complex.I * G)) =
      (-2 * c ^ 2) • (Complex.I * G) := by
  apply Complex.ext <;>
    simp only [Complex.smul_re, Complex.smul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  · linear_combination 2 * c ^ 2 * G.im * hab
  · linear_combination -2 * c ^ 2 * G.re * hab

private theorem cutoff_current_divergence_pairing (a b c d : ℝ) (G : ℂ)
    (hab : a ^ 2 + b ^ 2 = 1) (L : ℂ →L[ℝ] ℝ) :
    let α : ℂ := (d * a) • G + (2 * c * b) • (Complex.I * G)
    let β : ℂ := (d * b) • G - (2 * c * a) • (Complex.I * G)
    (c * a * inner ℝ β Complex.I - c * b * inner ℝ α Complex.I) * L 1 -
      (c * a * inner ℝ β 1 - c * b * inner ℝ α 1) * L Complex.I =
      -2 * L ((c ^ 2) • G) := by
  dsimp only
  have hcurrent := cutoff_current_algebra a b c d G hab
  have hI := congrArg (fun z : ℂ ↦ inner ℝ z Complex.I) hcurrent
  have h1 := congrArg (fun z : ℂ ↦ inner ℝ z 1) hcurrent
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at hI h1 ⊢
  have hL : L ((c ^ 2) • G) = c ^ 2 * (G.re * L 1 + G.im * L Complex.I) := by
    have hz : G = G.re • (1 : ℂ) + G.im • Complex.I := by
      apply Complex.ext <;> simp
    rw [map_smul, smul_eq_mul]
    congr 1
    calc
      L G = L (G.re • (1 : ℂ) + G.im • Complex.I) := congrArg L hz
      _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hI, h1, hL]
  simp [Complex.inner, Complex.mul_re, Complex.mul_im]
  ring

private theorem cutoff_identity_of_weak_gradients
    {Ω : TopologicalSpace.Opens ℂ} {w a b : ℂ → ℝ} {G : ℂ → ℂ} {χ χ' : ℝ → ℝ}
    (hΩ : volume (Ω : Set ℂ) < ⊤)
    (hab : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hA : MemLp (fun x ↦ χ (w x) * a x) 2 (volume.restrict (Ω : Set ℂ)))
    (hB : MemLp (fun x ↦ χ (w x) * b x) 2 (volume.restrict (Ω : Set ℂ)))
    (hα : MemLp (fun x ↦ (χ' (w x) * a x) • G x +
      (2 * χ (w x) * b x) • (Complex.I * G x)) 2 (volume.restrict (Ω : Set ℂ)))
    (hβ : MemLp (fun x ↦ (χ' (w x) * b x) • G x -
      (2 * χ (w x) * a x) • (Complex.I * G x)) 2 (volume.restrict (Ω : Set ℂ)))
    (hgA : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), (χ (w x) * a x) * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((χ' (w x) * a x) • G x +
          (2 * χ (w x) * b x) • (Complex.I * G x)) v * ψ x))
    (hgB : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), (χ (w x) * b x) * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((χ' (w x) * b x) • G x -
          (2 * χ (w x) * a x) • (Complex.I * G x)) v * ψ x)) :
    IntegrableOn (fun x ↦ χ (w x) ^ 2 • G x) (Ω : Set ℂ) volume ∧
    IntegrableOn (fun x ↦ 2 * χ (w x) * χ' (w x) * ‖G x‖ ^ 2) (Ω : Set ℂ) volume ∧
    ∀ φ : TestFunction Ω ℝ ⊤,
      (∫ x in (Ω : Set ℂ), fderiv ℝ (φ : ℂ → ℝ) x (χ (w x) ^ 2 • G x)) =
        -(∫ x in (Ω : Set ℂ), 2 * χ (w x) * χ' (w x) * ‖G x‖ ^ 2 * φ x) := by
  let A (x : ℂ) : ℝ := χ (w x) * a x
  let B (x : ℂ) : ℝ := χ (w x) * b x
  let α (x : ℂ) : ℂ := (χ' (w x) * a x) • G x + (2 * χ (w x) * b x) • (Complex.I * G x)
  let β (x : ℂ) : ℂ := (χ' (w x) * b x) • G x - (2 * χ (w x) * a x) • (Complex.I * G x)
  let C (x : ℂ) : ℂ := A x • β x - B x • α x
  have hC : IntegrableOn C (Ω : Set ℂ) volume :=
    (memLp_one_iff_integrable.mp (hA.smul (r := 1) hβ)).sub
      (memLp_one_iff_integrable.mp (hB.smul (r := 1) hα))
  have hF : IntegrableOn (fun x ↦ χ (w x) ^ 2 • G x) (Ω : Set ℂ) volume := by
    apply ((hC.const_mul Complex.I).smul (1 / 2 : ℝ)).congr
    filter_upwards [hab] with x hx
    have hc := cutoff_current_algebra (a x) (b x) (χ (w x)) (χ' (w x)) (G x) hx
    change (1 / 2 : ℝ) • (Complex.I * C x) = _
    change C x = _ at hc
    rw [hc]
    apply Complex.ext <;>
      simp only [Complex.smul_re, Complex.smul_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] <;> ring
  have hJ : IntegrableOn (fun x ↦ inner ℝ (α x) Complex.I * inner ℝ (β x) 1 -
      inner ℝ (α x) 1 * inner ℝ (β x) Complex.I) (Ω : Set ℂ) volume :=
    ((hα.inner_const (𝕜 := ℝ) Complex.I).integrable_mul (hβ.inner_const (𝕜 := ℝ) 1)).sub
      ((hα.inner_const (𝕜 := ℝ) 1).integrable_mul (hβ.inner_const (𝕜 := ℝ) Complex.I))
  have hS : IntegrableOn (fun x ↦ 2 * χ (w x) * χ' (w x) * ‖G x‖ ^ 2)
      (Ω : Set ℂ) volume := by
    apply hJ.congr
    filter_upwards [hab] with x hx
    exact cutoff_jacobian_algebra (a x) (b x) (χ (w x)) (χ' (w x)) (G x) hx
  refine ⟨hF, hS, ?_⟩
  intro φ
  have hi := integral_weak_jacobian hΩ hA hB hα hβ hgA hgB φ 1 Complex.I
  have hleft : (∫ x in (Ω : Set ℂ),
      (inner ℝ (α x) Complex.I * inner ℝ (β x) 1 -
        inner ℝ (α x) 1 * inner ℝ (β x) Complex.I) * φ x) =
      ∫ x in (Ω : Set ℂ), 2 * χ (w x) * χ' (w x) * ‖G x‖ ^ 2 * φ x := by
    apply integral_congr_ae
    filter_upwards [hab] with x hx
    rw [cutoff_jacobian_algebra (a x) (b x) (χ (w x)) (χ' (w x)) (G x) hx]
  have hright : (∫ x in (Ω : Set ℂ),
      (A x * inner ℝ (β x) Complex.I - B x * inner ℝ (α x) Complex.I) *
        fderiv ℝ (φ : ℂ → ℝ) x 1 -
      (A x * inner ℝ (β x) 1 - B x * inner ℝ (α x) 1) *
        fderiv ℝ (φ : ℂ → ℝ) x Complex.I) =
      -2 * (∫ x in (Ω : Set ℂ), fderiv ℝ (φ : ℂ → ℝ) x (χ (w x) ^ 2 • G x)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hab] with x hx
    exact cutoff_current_divergence_pairing (a x) (b x) (χ (w x)) (χ' (w x)) (G x) hx
      (fderiv ℝ (φ : ℂ → ℝ) x)
  change (∫ x in (Ω : Set ℂ),
    (inner ℝ (α x) Complex.I * inner ℝ (β x) 1 -
      inner ℝ (α x) 1 * inner ℝ (β x) Complex.I) * φ x) =
    (1 / 2 : ℝ) * (∫ x in (Ω : Set ℂ),
      (A x * inner ℝ (β x) Complex.I - B x * inner ℝ (α x) Complex.I) *
        fderiv ℝ (φ : ℂ → ℝ) x 1 -
      (A x * inner ℝ (β x) 1 - B x * inner ℝ (α x) 1) *
        fderiv ℝ (φ : ℂ → ℝ) x Complex.I) at hi
  rw [hleft, hright] at hi
  linarith

end CriticalPoint

namespace CriticalPoint

/-- The genuine weak projection system implies the cutoff Jacobian divergence identity.
Both the current and its distributional divergence are integrable. -/
theorem integrable_divergence_projection_cutoff
    {Ω : TopologicalSpace.Opens ℂ}
    (hΩ : volume (Ω : Set ℂ) < ⊤)
    {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ω : Set ℂ)))
    (hunit : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hgradw : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    (hgrada : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((2 * b x) • (Complex.I * G x)) v * ψ x))
    (hgradb : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (-((2 * a x) • (Complex.I * G x))) v * ψ x))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχK : HasCompactSupport χ)
    {R : ℝ} (hχsupport : tsupport χ ⊆ Icc (-R) R)
    (htrunc : MemLp ({x | |w x| ≤ R}.indicator G) 2 (volume.restrict (Ω : Set ℂ))) :
    IntegrableOn (fun x ↦ χ (w x) ^ 2 • G x) (Ω : Set ℂ) volume ∧
    IntegrableOn (fun x ↦ 2 * χ (w x) * deriv χ (w x) * ‖G x‖ ^ 2) (Ω : Set ℂ) volume ∧
    ∀ φ : TestFunction Ω ℝ ⊤,
      (∫ x in (Ω : Set ℂ), fderiv ℝ (φ : ℂ → ℝ) x (χ (w x) ^ 2 • G x)) =
        -(∫ x in (Ω : Set ℂ), 2 * χ (w x) * deriv χ (w x) * ‖G x‖ ^ 2 * φ x) := by
  obtain ⟨hA, hB, hα, hβ, hgA, hgB⟩ :=
    memLp_weakGradients_projection_cutoff hΩ hw hG ha hb hunit hgradw hgrada hgradb
      χ hχ hχK hχsupport htrunc
  exact cutoff_identity_of_weak_gradients hΩ hunit hA hB hα hβ hgA hgB

end CriticalPoint
