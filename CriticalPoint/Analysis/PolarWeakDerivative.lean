module

public import CriticalPoint.Analysis.PolarPullbackMeasure
public import CriticalPoint.Analysis.WeakGradientConvolution
import CriticalPoint.Analysis.MollifierL1Convergence
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Genuine weak angular derivatives under polar pullback

Let `f` and `H` be L1 scalar and planar vector data on an open subset of the
complex plane, satisfying the actual constant-direction compact smooth test
identities that make `H` the weak gradient of `f`. On every finite angular
annular rectangle with positive inner radius whose outer ball lies in that
open set, the actual polar pullback of `f` is L1 and has the L1 weak vertical
derivative `inner (H(circleMap c r θ)) (r • (I * exp(θ*I)))`. The conclusion
uses all genuine compact smooth rectangle tests and canonical Lebesgue volume.
The imported measure-pullback module also supplies arbitrary planar a.e.
predicate transfer; no regular representative or circle-slicing identity is
assumed.

For each rectangle test, its compact support has compact polar image inside
the open set, hence a uniform positive margin for shrinking smooth convolution
kernels. The genuine planar weak-gradient convolution theorem identifies the
actual derivatives of the mollified scalar data with the mollified vector
data on that image. The ordinary smooth chain rule and integration by parts
then give the angular identity for each mollification. Scalar L1 convolution
convergence and the same convergence on the real and imaginary parts of the
vector field give actual global L1 convergence. The proved polar measure
bound transfers these limits to the rectangle, and bounded compact-test
pairings pass the identity to the original functions. The angular coefficient
is integrable because its velocity has norm at most the outer radius.

Source: the polar weak-derivative step in Gu–Yau, `critical-points.pdf`,
Theorem 5.3, pp. 17–18. This module supplies the weak transport prerequisite
for the separate rectangle slicing and coupled rotation argument. The private
pairing continuity helpers were independently checked with that assembly.
-/

open MeasureTheory Set Metric ContinuousLinearMap Filter
open scoped Convolution Topology

namespace CriticalPoint

private theorem polarWeak_contDiff_circleMap (c : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2) := by
  unfold circleMap
  exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp))

private theorem polarWeak_fderiv_circleMap (c : ℂ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ circleMap c q.1 q.2) p (0, 1) =
      p.1 • (Complex.I * Complex.exp (p.2 * Complex.I)) := by
  have h := ((polarWeak_contDiff_circleMap c).differentiable (by simp) p).hasFDerivAt
  have hline := h.comp p.2
    ((hasFDerivAt_const (𝕜 := ℝ) (c := p.1) p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
  have heq := (hasDerivAt_circleMap c p.1 p.2).unique
    (by simpa only [Function.comp_def, id_eq] using hline.hasDerivAt)
  simpa only [circleMap, zero_add, Complex.real_smul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    ContinuousLinearMap.id_apply, mul_assoc, mul_comm Complex.I] using heq.symm

private theorem polarWeak_smooth_ibp {A B C D : ℝ} (c : ℂ) {f : ℂ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (Ψ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤) :
    (∫ p in Ioo A B ×ˢ Ioo C D,
      f (circleMap c p.1 p.2) * fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) =
      -(∫ p in Ioo A B ×ˢ Ioo C D,
        fderiv ℝ f (circleMap c p.1 p.2)
          (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))) * Ψ p) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ f (circleMap c p.1 p.2)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hf.comp (polarWeak_contDiff_circleMap c)
  have hFd (p : ℝ × ℝ) : fderiv ℝ F p (0, 1) =
      fderiv ℝ f (circleMap c p.1 p.2)
        (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))) := by
    rw [show F = f ∘ (fun q : ℝ × ℝ ↦ circleMap c q.1 q.2) from rfl,
      fderiv_comp p (hf.differentiable (by simp) _)
        ((polarWeak_contDiff_circleMap c).differentiable (by simp) p),
      ContinuousLinearMap.comp_apply, polarWeak_fderiv_circleMap]
  have hL : Integrable (fun p ↦ F p * fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) := by
    have hderiv : HasCompactSupport (fun p ↦ fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) :=
      Ψ.hasCompactSupport.fderiv_apply ℝ (0, 1)
    exact (hF.continuous.mul
      ((Ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hderiv.mul_left)
  have hR : Integrable (fun p ↦ fderiv ℝ F p (0, 1) * Ψ p) :=
    (((hF.continuous_fderiv (by simp)).clm_apply continuous_const).mul Ψ.contDiff.continuous).integrable_of_hasCompactSupport
      (Ψ.hasCompactSupport.mul_left)
  have hP : Integrable (fun p ↦ F p * Ψ p) :=
    (hF.continuous.mul Ψ.contDiff.continuous).integrable_of_hasCompactSupport
      (Ψ.hasCompactSupport.mul_left)
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hR hL hP
    (fun p _ ↦ hF.differentiable (by simp) p)
    (fun p _ ↦ Ψ.contDiff.differentiable (by simp) p)
  have hΨout (p : ℝ × ℝ) (hp : p ∉ Ioo A B ×ˢ Ioo C D) : Ψ p = 0 :=
    Ψ.zero_on_compl hp
  have hΨdout (p : ℝ × ℝ) (hp : p ∉ Ioo A B ×ˢ Ioo C D) :
      fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1) = 0 := by
    have hp' : p ∉ tsupport (Ψ : ℝ × ℝ → ℝ) := fun h ↦ hp (Ψ.tsupport_subset h)
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 1))
      (fderiv_of_notMem_tsupport ℝ hp')
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by rw [hΨdout p hp, mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by rw [hΨout p hp, mul_zero])]
  simpa only [hFd] using hIBP

private theorem polarWeak_l1_to_integral_norm {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → ℂ → E} (hu : ∀ n, Integrable (u n) volume)
    (h : Tendsto (fun n ↦ eLpNorm (u n) 1 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x : ℂ, ‖u n x‖) atTop (𝓝 0) := by
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have heq (n : ℕ) : (eLpNorm (u n) 1 volume).toReal = ∫ x : ℂ, ‖u n x‖ := by
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm (hu n).aestronglyMeasurable]
  simpa only [Function.comp_def, heq, ENNReal.toReal_zero] using h'

private theorem polarWeak_convolution_complex_l1
    {H : ℂ → ℂ} {κ : ℕ → ℂ → ℝ} {ε : ℕ → ℝ}
    (hH : Integrable H volume)
    (hκsmooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (κ n))
    (hκcompact : ∀ n, HasCompactSupport (κ n))
    (hκnonneg : ∀ n y, 0 ≤ κ n y)
    (hκmass : ∀ n, ∫ y, κ n y = 1)
    (hκsupport : ∀ n, tsupport (κ n) ⊆ closedBall (0 : ℂ) (ε n))
    (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    (∀ n, Integrable (κ n ⋆[lsmul ℝ ℝ, volume] H) volume) ∧
      Tendsto (fun n ↦ ∫ x : ℂ, ‖(κ n ⋆[lsmul ℝ ℝ, volume] H) x - H x‖)
        atTop (𝓝 0) := by
  let Hr : ℂ → ℝ := fun x ↦ (H x).re
  let Hi : ℂ → ℝ := fun x ↦ (H x).im
  have hκint (n : ℕ) : Integrable (κ n) volume :=
    (hκsmooth n).continuous.integrable_of_hasCompactSupport (hκcompact n)
  have hconv (n : ℕ) : Integrable (κ n ⋆[lsmul ℝ ℝ, volume] H) volume :=
    (hκint n).integrable_convolution (lsmul ℝ ℝ) hH
  obtain ⟨hrint, hr⟩ := integrable_convolution_and_tendsto_eLpNorm_one hH.re
    hκsmooth hκcompact hκnonneg hκmass hκsupport hεpos hε
  obtain ⟨hiint, hi⟩ := integrable_convolution_and_tendsto_eLpNorm_one hH.im
    hκsmooth hκcompact hκnonneg hκmass hκsupport hεpos hε
  have hr' := polarWeak_l1_to_integral_norm (fun n ↦ (hrint n).sub hH.re) hr
  have hi' := polarWeak_l1_to_integral_norm (fun n ↦ (hiint n).sub hH.im) hi
  have hswapr (n : ℕ) : Hr ⋆[lsmul ℝ ℝ, volume] κ n =
      κ n ⋆[lsmul ℝ ℝ, volume] Hr := convolution_symm (lsmul ℝ ℝ) (by ext; simp)
  have hswapi (n : ℕ) : Hi ⋆[lsmul ℝ ℝ, volume] κ n =
      κ n ⋆[lsmul ℝ ℝ, volume] Hi := convolution_symm (lsmul ℝ ℝ) (by ext; simp)
  have hcoord (n : ℕ) (x : ℂ) :
      ((κ n ⋆[lsmul ℝ ℝ, volume] H) x).re =
          (Hr ⋆[lsmul ℝ ℝ, volume] κ n) x ∧
      ((κ n ⋆[lsmul ℝ ℝ, volume] H) x).im =
          (Hi ⋆[lsmul ℝ ℝ, volume] κ n) x := by
    have hint : Integrable (fun y : ℂ ↦ κ n y • H (x - y)) volume :=
      (hκcompact n).convolutionExists_left (lsmul ℝ ℝ) (hκsmooth n).continuous hH.locallyIntegrable x
    constructor
    · rw [hswapr]
      change Complex.re (∫ y, κ n y • H (x - y)) = ∫ y, κ n y * (H (x - y)).re
      simpa only [Complex.reCLM_apply, RCLike.re_to_complex, Complex.smul_re, smul_eq_mul] using
        (Complex.reCLM.integral_comp_comm hint).symm
    · rw [hswapi]
      change Complex.im (∫ y, κ n y • H (x - y)) = ∫ y, κ n y * (H (x - y)).im
      simpa only [Complex.imCLM_apply, RCLike.im_to_complex, Complex.smul_im, smul_eq_mul] using
        (Complex.imCLM.integral_comp_comm hint).symm
  refine ⟨hconv, ?_⟩
  have hsum := hr'.add hi'
  simp only [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n ↦ integral_nonneg fun x ↦ norm_nonneg _) (fun n ↦ ?_)
  rw [← integral_add ((hrint n).sub hH.re).norm ((hiint n).sub hH.im).norm]
  apply integral_mono_ae ((hconv n).sub hH).norm
    (((hrint n).sub hH.re).norm.add ((hiint n).sub hH.im).norm)
  exact ae_of_all _ fun x ↦ by
    simpa only [Complex.sub_re, Complex.sub_im, (hcoord n x).1, (hcoord n x).2,
      Pi.sub_apply, Pi.add_apply, RCLike.re_to_complex, RCLike.im_to_complex,
      Hr, Hi, Real.norm_eq_abs] using
      Complex.norm_le_abs_re_add_abs_im ((κ n ⋆[lsmul ℝ ℝ, volume] H) x - H x)

private theorem polarWeak_shrinking_bumps {R : ℝ} (hR : 0 < R) :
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

private theorem polarWeak_test_margin {Ω : TopologicalSpace.Opens ℂ}
    {A B C D : ℝ} {c : ℂ} (hA : 0 < A) (hball : ball c B ⊆ (Ω : Set ℂ))
    (Ψ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ tsupport (Ψ : ℝ × ℝ → ℝ),
      closedBall (circleMap c p.1 p.2) δ ⊆ (Ω : Set ℂ) := by
  let P : ℝ × ℝ → ℂ := fun p ↦ circleMap c p.1 p.2
  have hPc : Continuous P := (polarWeak_contDiff_circleMap c).continuous
  have hK : IsCompact (P '' tsupport (Ψ : ℝ × ℝ → ℝ)) :=
    Ψ.hasCompactSupport.image hPc
  have hKO : P '' tsupport (Ψ : ℝ × ℝ → ℝ) ⊆ (Ω : Set ℂ) := by
    rintro _ ⟨p, hp, rfl⟩
    have hpr := (Ψ.tsupport_subset hp).1
    apply hball
    rw [mem_ball, mem_sphere.mp (circleMap_mem_sphere' c p.1 p.2),
      abs_of_pos (hA.trans hpr.1)]
    exact hpr.2
  obtain ⟨δ, hδ, hmargin⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKO
  refine ⟨δ, hδ, fun p hp x hx ↦ hmargin ?_⟩
  apply closedBall_subset_cthickening (mem_image_of_mem P hp)
  exact hx

private theorem polarWeak_mollified_ibp {Ω : TopologicalSpace.Opens ℂ}
    {f κ : ℂ → ℝ} {H : ℂ → ℂ} {c : ℂ} {A B C D δ : ℝ}
    (hf : IntegrableOn f (Ω : Set ℂ) volume)
    (hH : IntegrableOn H (Ω : Set ℂ) volume)
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set ℂ), f z * fderiv ℝ (ψ : ℂ → ℝ) z v) =
        -(∫ z in (Ω : Set ℂ), inner ℝ (H z) v * ψ z))
    (Ψ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hκc : HasCompactSupport κ)
    (hκs : tsupport κ ⊆ closedBall (0 : ℂ) δ)
    (hmargin : ∀ p ∈ tsupport (Ψ : ℝ × ℝ → ℝ),
      closedBall (circleMap c p.1 p.2) δ ⊆ (Ω : Set ℂ)) :
    let f₀ : ℂ → ℝ := (Ω : Set ℂ).indicator f
    let H₀ : ℂ → ℂ := (Ω : Set ℂ).indicator H
    (∫ p in Ioo A B ×ˢ Ioo C D,
      (f₀ ⋆[lsmul ℝ ℝ, volume] κ) (circleMap c p.1 p.2) *
        fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) =
      -(∫ p in Ioo A B ×ˢ Ioo C D,
        inner ℝ ((κ ⋆[lsmul ℝ ℝ, volume] H₀) (circleMap c p.1 p.2))
          (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))) * Ψ p) := by
  intro f₀ H₀
  have hf₀ : Integrable f₀ volume := hf.integrable_indicator Ω.isOpen.measurableSet
  have hfc : ContDiff ℝ (⊤ : ℕ∞) (f₀ ⋆[lsmul ℝ ℝ, volume] κ) :=
    hκc.contDiff_convolution_right (lsmul ℝ ℝ) hf₀.locallyIntegrable hκ
  have hIBP := polarWeak_smooth_ibp c hfc Ψ
  apply hIBP.trans
  congr 1
  apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
  intro p _
  dsimp only
  change fderiv ℝ ((Ω : Set ℂ).indicator f ⋆[lsmul ℝ ℝ, volume] κ)
      (circleMap c p.1 p.2) (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))) * Ψ p = _
  by_cases hp : p ∈ tsupport (Ψ : ℝ × ℝ → ℝ)
  · have hd := hasFDerivAt_convolution_of_weak_gradient hf hH hgrad hκ hκc hκs (hmargin p hp)
    rw [hd.fderiv, InnerProductSpace.toDual_apply_apply]
  · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero, mul_zero]

private theorem polarWeak_l1_pullback_of_bound {E : Type*} [NormedAddCommGroup E]
    {Ω : TopologicalSpace.Opens ℂ} {S : Set (ℝ × ℝ)} {P : ℝ × ℝ → ℂ}
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ f : ℂ → E, IntegrableOn f (Ω : Set ℂ) volume →
      (∫ p in S, ‖f (P p)‖) ≤ K * ∫ z in (Ω : Set ℂ), ‖f z‖)
    {u : ℕ → ℂ → E} {f : ℂ → E}
    (hu : ∀ n, Integrable (u n) volume) (hf : Integrable f volume)
    (hlim : Tendsto (fun n ↦ ∫ z : ℂ, ‖u n z - f z‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ p in S, ‖u n (P p) - f (P p)‖) atTop (𝓝 0) := by
  have hright := tendsto_const_nhds.mul hlim (a := K)
  simp only [mul_zero] at hright
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hright
    (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  apply (hbound (fun z ↦ u n z - f z) ((hu n).sub hf).integrableOn).trans
  apply mul_le_mul_of_nonneg_left _ hK
  exact setIntegral_le_integral ((hu n).sub hf).norm (ae_of_all _ fun _ ↦ norm_nonneg _)

private theorem polarWeak_integrable_angular {A B C D : ℝ} {H : ℝ × ℝ → ℂ}
    (hA : 0 < A)
    (hH : IntegrableOn H (Ioo A B ×ˢ Ioo C D) volume) :
    IntegrableOn (fun p ↦ inner ℝ (H p)
      (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I)))) (Ioo A B ×ˢ Ioo C D) volume := by
  have hV : Continuous (fun p : ℝ × ℝ ↦
      p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))) := by fun_prop
  apply (hH.norm.const_mul B).mono'
    (hH.aestronglyMeasurable.inner (𝕜 := ℝ) hV.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  calc
    ‖inner ℝ (H p) (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I)))‖ ≤
        ‖H p‖ * ‖p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))‖ := norm_inner_le_norm _ _
    _ = ‖H p‖ * p.1 := by
      rw [norm_smul, Real.norm_of_nonneg (hA.trans hp.1.1).le, norm_mul,
        Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]
    _ ≤ B * ‖H p‖ := by nlinarith [norm_nonneg (H p), hp.1.2]

private theorem polar_tendsto_inner_pairing_of_L1
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} {fn : ℕ → α → E} {f K : α → E} {C : ℝ}
    (hfn : ∀ n, Integrable (fn n) μ) (hf : Integrable f μ)
    (hK : AEStronglyMeasurable K μ) (hb : ∀ᵐ x ∂μ, ‖K x‖ ≤ C)
    (hL1 : Tendsto (fun n ↦ ∫ x, ‖fn n x - f x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, inner ℝ (fn n x) (K x) ∂μ) atTop
      (𝓝 (∫ x, inner ℝ (f x) (K x) ∂μ)) := by
  have hi (n : ℕ) : Integrable (fun x ↦ inner ℝ (fn n x) (K x)) μ :=
    (innerSL ℝ).integrable_of_bilin_of_bdd_right C (hfn n) hK hb
  have hf' : Integrable (fun x ↦ inner ℝ (f x) (K x)) μ :=
    (innerSL ℝ).integrable_of_bilin_of_bdd_right C hf hK hb
  have hbound (n : ℕ) :
      ‖∫ x, inner ℝ (fn n x - f x) (K x) ∂μ‖ ≤
        C * ∫ x, ‖fn n x - f x‖ ∂μ := by
    calc
      _ ≤ ∫ x, C * ‖fn n x - f x‖ ∂μ := by
        apply norm_integral_le_of_norm_le (((hfn n).sub hf).norm.const_mul C)
        filter_upwards [hb] with x hx
        exact (norm_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_comm _ _))
      _ = _ := integral_const_mul _ _
  have hz : Tendsto (fun n ↦ ∫ x, inner ℝ (fn n x - f x) (K x) ∂μ) atTop (𝓝 0) :=
    squeeze_zero_norm hbound (by simpa only [mul_zero] using hL1.const_mul C)
  have hconv := hz.add_const (∫ x, inner ℝ (f x) (K x) ∂μ)
  simp only [zero_add] at hconv
  apply hconv.congr'
  filter_upwards with n
  simp_rw [inner_sub_left]
  rw [integral_sub (hi n) hf', sub_add_cancel]

private theorem polar_tendsto_pairings_of_L1
    {A B C D : ℝ} {un : ℕ → ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {Hn : ℕ → ℝ × ℝ → ℂ} {H : ℝ × ℝ → ℂ}
    (hun : ∀ n, IntegrableOn (un n) (Ioo A B ×ˢ Ioo C D) volume)
    (hu : IntegrableOn u (Ioo A B ×ˢ Ioo C D) volume)
    (hHn : ∀ n, IntegrableOn (Hn n) (Ioo A B ×ˢ Ioo C D) volume)
    (hH : IntegrableOn H (Ioo A B ×ˢ Ioo C D) volume)
    (huL1 : Tendsto (fun n ↦ ∫ p in Ioo A B ×ˢ Ioo C D, ‖un n p - u p‖)
      atTop (𝓝 0))
    (hHL1 : Tendsto (fun n ↦ ∫ p in Ioo A B ×ˢ Ioo C D, ‖Hn n p - H p‖)
      atTop (𝓝 0))
    (Ψ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤) :
    Tendsto (fun n ↦ ∫ p in Ioo A B ×ˢ Ioo C D,
      un n p * fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0,1)) atTop
      (𝓝 (∫ p in Ioo A B ×ˢ Ioo C D,
        u p * fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0,1))) ∧
    Tendsto (fun n ↦ ∫ p in Ioo A B ×ˢ Ioo C D,
      inner ℝ (Hn n p) (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))) * Ψ p)
      atTop (𝓝 (∫ p in Ioo A B ×ˢ Ioo C D,
        inner ℝ (H p) (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))) * Ψ p)) := by
  let V : ℝ × ℝ → ℂ := fun p ↦ p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))
  let K : ℝ × ℝ → ℂ := fun p ↦ Ψ p • V p
  have hV : Continuous V := by dsimp only [V]; fun_prop
  have hK : Continuous K := Ψ.contDiff.continuous.smul hV
  have hKs : HasCompactSupport K := Ψ.hasCompactSupport.smul_right
  obtain ⟨M, hM⟩ := hK.bounded_above_of_compact_support hKs
  have hKbound : ∀ᵐ p ∂volume.restrict (Ioo A B ×ˢ Ioo C D), ‖K p‖ ≤ M :=
    Eventually.of_forall hM
  have hdeq : (TestFunction.lineDerivCLM (k := ⊤) ℝ (0,1) Ψ : ℝ × ℝ → ℝ) =
      (fun p ↦ fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0,1)) := by
    funext p
    simp only [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) Ψ (by simp)]
  have hderiv : HasCompactSupport
      (fun p ↦ fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0,1)) := by
    rw [← hdeq]
    exact (TestFunction.lineDerivCLM (k := ⊤) ℝ (0,1) Ψ).hasCompactSupport
  have hD : Continuous (fun p ↦ fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0,1)) :=
    (Ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨L, hL⟩ := hD.bounded_above_of_compact_support hderiv
  constructor
  · simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      polar_tendsto_inner_pairing_of_L1 hun hu hD.aestronglyMeasurable
        (Eventually.of_forall hL) huL1
  · have hc := polar_tendsto_inner_pairing_of_L1 hHn hH
      hK.aestronglyMeasurable hKbound hHL1
    simpa only [K, V, real_inner_smul_right, mul_comm] using hc

/-- Genuine planar weak gradients give the actual weak angular derivative on
an annular polar rectangle, with both scalar data and derivative in L¹. -/
public theorem integrable_weak_angular_derivative_of_weak_gradient
    {Ω : TopologicalSpace.Opens ℂ} {f : ℂ → ℝ} {H : ℂ → ℂ}
    (hf : IntegrableOn f (Ω : Set ℂ) volume)
    (hH : IntegrableOn H (Ω : Set ℂ) volume)
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set ℂ), f z * fderiv ℝ (ψ : ℂ → ℝ) z v) =
        -(∫ z in (Ω : Set ℂ), inner ℝ (H z) v * ψ z))
    (c : ℂ) {A B C D : ℝ} (hA : 0 < A) (hball : ball c B ⊆ (Ω : Set ℂ)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f (circleMap c p.1 p.2))
        (Ioo A B ×ˢ Ioo C D) volume ∧
      IntegrableOn (fun p : ℝ × ℝ ↦ inner ℝ (H (circleMap c p.1 p.2))
        (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))))
        (Ioo A B ×ˢ Ioo C D) volume ∧
      ∀ Ψ : TestFunction
        (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
          TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤,
        (∫ p in Ioo A B ×ˢ Ioo C D,
          f (circleMap c p.1 p.2) * fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) =
          -(∫ p in Ioo A B ×ˢ Ioo C D,
            inner ℝ (H (circleMap c p.1 p.2))
              (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))) * Ψ p) := by
  classical
  have hfP := integrableOn_comp_circleMap hf c hA hball (C := C) (D := D)
  have hHP := integrableOn_comp_circleMap hH c hA hball (C := C) (D := D)
  refine ⟨hfP, polarWeak_integrable_angular hA hHP, ?_⟩
  intro Ψ
  let f₀ : ℂ → ℝ := (Ω : Set ℂ).indicator f
  let H₀ : ℂ → ℂ := (Ω : Set ℂ).indicator H
  have hf₀ : Integrable f₀ volume := hf.integrable_indicator Ω.isOpen.measurableSet
  have hH₀ : Integrable H₀ volume := hH.integrable_indicator Ω.isOpen.measurableSet
  obtain ⟨δ, hδ, hmargin⟩ := polarWeak_test_margin hA hball Ψ
  obtain ⟨σ, hσδ, hσlim⟩ := polarWeak_shrinking_bumps hδ
  let κ : ℕ → ℂ → ℝ := fun n ↦ (σ n).normed volume
  let fn : ℕ → ℂ → ℝ := fun n ↦ f₀ ⋆[lsmul ℝ ℝ, volume] κ n
  let Hn : ℕ → ℂ → ℂ := fun n ↦ κ n ⋆[lsmul ℝ ℝ, volume] H₀
  have hκsmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (κ n) := (σ n).contDiff_normed
  have hκcompact (n : ℕ) : HasCompactSupport (κ n) := (σ n).hasCompactSupport_normed
  have hκnonneg (n : ℕ) (y : ℂ) : 0 ≤ κ n y := (σ n).nonneg_normed y
  have hκmass (n : ℕ) : ∫ y, κ n y = 1 := (σ n).integral_normed
  have hκsupport (n : ℕ) : tsupport (κ n) ⊆ closedBall (0 : ℂ) (σ n).rOut :=
    (σ n).tsupport_normed_eq.le
  have hκδ (n : ℕ) : tsupport (κ n) ⊆ closedBall (0 : ℂ) δ :=
    (hκsupport n).trans (closedBall_subset_closedBall (hσδ n))
  obtain ⟨hfn, hflim⟩ := integrable_convolution_and_tendsto_eLpNorm_one hf₀
    hκsmooth hκcompact hκnonneg hκmass hκsupport (fun n ↦ (σ n).rOut_pos) hσlim
  have hflim' := polarWeak_l1_to_integral_norm (fun n ↦ (hfn n).sub hf₀) hflim
  obtain ⟨hHn, hHlim⟩ := polarWeak_convolution_complex_l1 hH₀
    hκsmooth hκcompact hκnonneg hκmass hκsupport (fun n ↦ (σ n).rOut_pos) hσlim
  obtain ⟨Kf, hKf, hfbound⟩ :=
    exists_integral_norm_comp_circleMap_le (E := ℝ) c A B C D hA hball
  obtain ⟨KH, hKH, hHbound⟩ :=
    exists_integral_norm_comp_circleMap_le (E := ℂ) c A B C D hA hball
  have hflimP₀ := polarWeak_l1_pullback_of_bound hKf hfbound hfn hf₀ hflim'
  have hHlimP₀ := polarWeak_l1_pullback_of_bound hKH hHbound hHn hH₀ hHlim
  have hPΩ (p : ℝ × ℝ) (hp : p ∈ Ioo A B ×ˢ Ioo C D) :
      circleMap c p.1 p.2 ∈ (Ω : Set ℂ) := by
    apply hball
    rw [mem_ball, mem_sphere.mp (circleMap_mem_sphere' c p.1 p.2),
      abs_of_pos (hA.trans hp.1.1)]
    exact hp.1.2
  have hflimP : Tendsto (fun n ↦ ∫ p in Ioo A B ×ˢ Ioo C D,
      ‖fn n (circleMap c p.1 p.2) - f (circleMap c p.1 p.2)‖) atTop (𝓝 0) := by
    apply hflimP₀.congr'
    filter_upwards with n
    apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    intro p hp
    simp only [fn, f₀, indicator_of_mem (hPΩ p hp)]
  have hHlimP : Tendsto (fun n ↦ ∫ p in Ioo A B ×ˢ Ioo C D,
      ‖Hn n (circleMap c p.1 p.2) - H (circleMap c p.1 p.2)‖) atTop (𝓝 0) := by
    apply hHlimP₀.congr'
    filter_upwards with n
    apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    intro p hp
    simp only [Hn, H₀, indicator_of_mem (hPΩ p hp)]
  have hfnP (n : ℕ) := integrableOn_comp_circleMap (hfn n).integrableOn c hA hball
    (C := C) (D := D)
  have hHnP (n : ℕ) := integrableOn_comp_circleMap (hHn n).integrableOn c hA hball
    (C := C) (D := D)
  obtain ⟨hleft, hright⟩ := polar_tendsto_pairings_of_L1 hfnP hfP hHnP hHP hflimP hHlimP Ψ
  have heq (n : ℕ) := polarWeak_mollified_ibp hf hH hgrad Ψ
    (hκsmooth n) (hκcompact n) (hκδ n) hmargin
  exact tendsto_nhds_unique hleft ((hright.neg).congr' (Eventually.of_forall fun n ↦ (heq n).symm))

end CriticalPoint
