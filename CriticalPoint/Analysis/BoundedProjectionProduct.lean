module

public import CriticalPoint.Analysis.WeakProjectionCutoff
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Genuine weak gradient of the bounded projection product

On a finite-volume open subset of the real complex plane, let v have its actual
weak gradient G, with v in L12 and G in L3/2. Let the a.e. strongly measurable
scalar A have actual weak gradient H in L2. If the actual scalar B satisfies
B=(1+v^2)*A a.e. and has a finite uniform a.e. bound, then B and
D=(1+v^2)*H+(2*v*A)*G belong genuinely to L3/2, and D is the weak gradient of B
against every genuine compact smooth scalar test. No derivative or Sobolev
regularity of B, limiting divergence balance, approximation hypothesis, or
supplied product rule is assumed. These are componentwise local data for the
projection identity Q-I/2=(1+v^2)*A after actual tensor compactness; existence of
those upstream fields remains separate.

Choose a fixed smooth bump eta equal to one near zero, with values in [0,1],
and put chi_n(t)=(1+t^2)*eta(t/(n+1)). The exact bounded-product identity implies
A is bounded and gives uniform bounds for chi_n(v)*A and chi_n'(v)*A. In the
second bound the term 2*v*A is bounded because 2*abs(v)<=1+v^2, while the bump
derivative contribution is bounded by the same bound for B times a fixed bump
derivative bound. The actual weak chain/product theorem
weak_chain_product_of_bounded gives the true weak derivative of chi_n(v)*A;
its existing mollification proof is reused rather than copied or assumed.
For each fixed v the cutoff and derivative eventually equal 1+v^2 and 2*v.
Hölder gives v^2 in L6 and (1+v^2)*H in L3/2 from v in L12 and H in L2;
bounded 2*v*A gives the other derivative term in L3/2. These genuine integrable
majorants justify dominated convergence of both actual weak-test integrals,
which proves the claimed product rule. Only the fixed exponent 3/2 is proved.

Source: Gu-Yau, `critical-points.pdf`, Proposition 4.4, the analytic product rule
for Q-I/2=(1+v^2)*A. The theorem isolates the necessary weak regularity inference,
not the independent construction of A and v or the limiting divergence equation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal Topology ContDiff NNReal
noncomputable section
namespace CriticalPoint.BoundedProjectionProduct

private def η : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
private def radius (n : ℕ) : ℝ := (n : ℝ)+1
private def cutoff (n : ℕ) (t : ℝ) : ℝ := (1+t^2)*η (t/radius n)
private def cutoffDerivative (n : ℕ) (t : ℝ) : ℝ :=
  2*t*η (t/radius n)+(1+t^2)*deriv (η : ℝ → ℝ) (t/radius n)/radius n

private lemma radius_pos (n : ℕ) : 0<radius n := by dsimp [radius]; positivity
private lemma radius_one_le (n : ℕ) : 1≤radius n := by dsimp [radius]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)

private lemma cutoff_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff n) := by
  exact (contDiff_const.add (contDiff_id.pow 2)).mul (η.contDiff.comp (contDiff_id.div_const _))

private lemma cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n) := by
  have hη : HasCompactSupport (fun t : ℝ ↦ η (t/radius n)) := by
    simpa only [div_eq_inv_mul,smul_eq_mul] using
      η.hasCompactSupport.comp_smul (inv_ne_zero (radius_pos n).ne')
  exact hη.mul_left

private lemma cutoff_deriv (n : ℕ) (t : ℝ) : deriv (cutoff n) t=cutoffDerivative n t := by
  have hη := (η.contDiff : ContDiff ℝ (⊤ : ℕ∞) (η : ℝ → ℝ)).differentiable (by simp) (t/radius n)
  have hdη := hη.hasDerivAt.comp t ((hasDerivAt_id t).div_const (radius n))
  have hdpol : HasDerivAt (fun x : ℝ ↦ 1+x^2) (2*t) t := by convert (hasDerivAt_id t).pow 2 |>.const_add 1 using 1 <;> simp
  have hh := (hdpol.mul hdη).deriv
  change deriv (cutoff n) t=_ at hh
  rw [hh]
  dsimp only [cutoffDerivative]
  simp only [Function.comp_apply,id_eq]
  ring

private lemma cutoff_eq_eventually (t : ℝ) : ∀ᶠ n in atTop,
    cutoff n t=1+t^2 ∧ deriv (cutoff n) t=2*t := by
  have hzero : Tendsto (fun n ↦ t/radius n) atTop (𝓝 0) := by
    simpa only [radius,div_eq_mul_inv,one_mul,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
  have hη := (η.eventuallyEq_one : (η : ℝ → ℝ)=ᶠ[𝓝 (0 : ℝ)] 1)
  have hηderiv : deriv (η : ℝ → ℝ)=ᶠ[𝓝 (0 : ℝ)] 0 := by
    simpa using hη.deriv
  filter_upwards [hzero.eventually hη,hzero.eventually hηderiv] with n hn hd
  simp only [Pi.one_apply,Pi.zero_apply] at hn hd
  simp only [cutoff,cutoff_deriv,cutoffDerivative,hn,hd,mul_one,mul_zero,zero_div,add_zero,and_self]

private lemma cutoff_value_bound (n : ℕ) (t : ℝ) : |cutoff n t|≤1+t^2 := by
  have hn : 0≤η (t/radius n) := η.nonneg
  have hle : η (t/radius n)≤1 := η.le_one
  dsimp only [cutoff]
  rw [abs_mul,abs_of_nonneg (by positivity),abs_of_nonneg hn]
  nlinarith [sq_nonneg t]

private instance holder_twelve_twelve_six : ENNReal.HolderTriple (12 : ℝ≥0∞) 12 6 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness)
    (by norm_num [ENNReal.inv_ne_top,ENNReal.div_eq_zero_iff])).mp
  norm_num [ENNReal.toReal_add,ENNReal.toReal_inv,ENNReal.toReal_div]

private instance holder_six_two_threeHalf : ENNReal.HolderTriple (6 : ℝ≥0∞) 2 (3/2) := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness)
    (by norm_num [ENNReal.inv_ne_top,ENNReal.div_eq_zero_iff])).mp
  norm_num [ENNReal.toReal_add,ENNReal.toReal_inv,ENNReal.toReal_div]

private lemma scalar_bounds {C E t a b : ℝ} (hC : 0≤C) (hE : 0≤E)
    (hb : |b|≤C) (hab : b=(1+t^2)*a)
    (hdη : ∀ s, |deriv (η : ℝ → ℝ) s|≤E) (n : ℕ) :
    |a|≤C ∧ |2*t*a|≤C ∧ |cutoff n t*a|≤C ∧ |deriv (cutoff n) t*a|≤C*(1+E) := by
  have hF : 0≤1+t^2 := by positivity
  have hFa : (1+t^2)*|a|≤C := by
    have hh := hab
    rw [hh,abs_mul,abs_of_nonneg hF] at hb
    exact hb
  have ha : |a|≤C := by nlinarith [sq_nonneg t,abs_nonneg a]
  have hratio : 2*|t|≤1+t^2 := by nlinarith [sq_nonneg (|t|-1),sq_abs t]
  have htwo : |2*t*a|≤C := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    exact (mul_le_mul_of_nonneg_right hratio (abs_nonneg a)).trans hFa
  have hηb : |η (t/radius n)|≤1 := by
    rw [abs_of_nonneg η.nonneg]
    exact η.le_one
  have hcut : |cutoff n t*a|≤C := by
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_right (cutoff_value_bound n t) (abs_nonneg a)).trans hFa)
  refine ⟨ha,htwo,hcut,?_⟩
  rw [cutoff_deriv]
  have heq : cutoffDerivative n t*a=(2*t*a)*η (t/radius n)+
      ((1+t^2)*a)*deriv (η : ℝ → ℝ) (t/radius n)/radius n := by dsimp [cutoffDerivative]; ring
  rw [heq]
  have hfirst : |(2*t*a)*η (t/radius n)|≤C := by
    rw [abs_mul]
    exact (mul_le_mul htwo hηb (abs_nonneg _) hC).trans (by simp)
  have hsecond : |((1+t^2)*a)*deriv (η : ℝ → ℝ) (t/radius n)/radius n|≤C*E := by
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg hF,abs_of_pos (radius_pos n)]
    apply (div_le_iff₀ (radius_pos n)).2
    have hh := mul_le_mul hFa (hdη (t/radius n)) (abs_nonneg _) hC
    exact hh.trans (le_mul_of_one_le_right (by positivity) (radius_one_le n))
  exact (abs_add_le _ _).trans (by nlinarith)

private lemma one_le_threeHalf : (1 : ℝ≥0∞)≤3/2 := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).2
  norm_num

end CriticalPoint.BoundedProjectionProduct

open CriticalPoint.BoundedProjectionProduct
namespace CriticalPoint

public theorem bounded_projection_product_weak_gradient
    {Ω : TopologicalSpace.Opens ℂ} [IsFiniteMeasure ((volume : Measure ℂ).restrict (Ω : Set ℂ))]
    {v A B : ℂ → ℝ} {G H : ℂ → ℂ}
    (hv : MemLp v 12 (volume.restrict (Ω : Set ℂ)))
    (hG : MemLp G (3/2) (volume.restrict (Ω : Set ℂ)))
    (hA : AEStronglyMeasurable A (volume.restrict (Ω : Set ℂ)))
    (hH : MemLp H 2 (volume.restrict (Ω : Set ℂ)))
    (hgradv : ∀ (ξ : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ),v x*fderiv ℝ (ψ : ℂ → ℝ) x ξ)=
        -(∫ x in (Ω : Set ℂ),inner ℝ (G x) ξ*ψ x))
    (hgradA : ∀ (ξ : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ),A x*fderiv ℝ (ψ : ℂ → ℝ) x ξ)=
        -(∫ x in (Ω : Set ℂ),inner ℝ (H x) ξ*ψ x))
    {C : ℝ} (hC : 0≤C) (hB : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ),‖B x‖≤C)
    (hformula : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ),B x=(1+v x^2)*A x) :
    let D : ℂ → ℂ := fun x ↦ (1+v x^2) • H x+(2*v x*A x) • G x
    MemLp B (3/2) (volume.restrict (Ω : Set ℂ)) ∧
      MemLp D (3/2) (volume.restrict (Ω : Set ℂ)) ∧
      ∀ (ξ : ℂ) (ψ : TestFunction Ω ℝ ⊤),
        (∫ x in (Ω : Set ℂ),B x*fderiv ℝ (ψ : ℂ → ℝ) x ξ)=
          -(∫ x in (Ω : Set ℂ),inner ℝ (D x) ξ*ψ x) := by
  let μ := (volume : Measure ℂ).restrict (Ω : Set ℂ)
  let D : ℂ → ℂ := fun x ↦ (1+v x^2) • H x+(2*v x*A x) • G x
  have hBm : AEStronglyMeasurable B μ :=
    ((aestronglyMeasurable_const.add (hv.aestronglyMeasurable.pow 2)).mul hA).congr
      (hformula.mono (fun x hx ↦ hx.symm))
  obtain ⟨E,hE⟩ := ((η.contDiff : ContDiff ℝ (⊤ : ℕ∞) (η : ℝ → ℝ)).continuous_deriv (by simp)).bounded_above_of_compact_support
    η.hasCompactSupport.deriv
  have hE0 : 0≤E := (norm_nonneg (deriv (η : ℝ → ℝ) 0)).trans (hE 0)
  have hEm (t : ℝ) : |deriv (η : ℝ → ℝ) t|≤E := hE t
  have hscalar : ∀ᵐ x ∂μ, ∀ n : ℕ, |A x|≤C ∧ |2*v x*A x|≤C ∧
      |cutoff n (v x)*A x|≤C ∧ |deriv (cutoff n) (v x)*A x|≤C*(1+E) := by
    filter_upwards [hB,hformula] with x hx hf
    exact fun n ↦ scalar_bounds hC hE0 hx hf hEm n
  have hAb : ∀ᵐ x ∂μ, ‖A x‖≤C := hscalar.mono (fun x hx ↦ (hx 0).1)
  have htwoB : ∀ᵐ x ∂μ, ‖2*v x*A x‖≤C := hscalar.mono (fun x hx ↦ (hx 0).2.1)
  have hcoefm : AEStronglyMeasurable (fun x ↦ 2*v x*A x) μ :=
    (hv.aestronglyMeasurable.const_mul 2).mul hA
  have hcoef : MemLp (fun x ↦ 2*v x*A x) ∞ μ := memLp_top_of_bound hcoefm C htwoB
  have hv2 : MemLp (fun x ↦ v x^2) 6 μ := by
    simpa only [pow_two] using hv.fun_mul hv
  have hF : MemLp (fun x ↦ 1+v x^2) 6 μ := (memLp_const 1).add hv2
  have hD : MemLp D (3/2) μ := (hF.smul hH).add (hcoef.smul hG)
  refine ⟨MemLp.of_bound hBm C hB,hD,?_⟩
  intro ξ ψ
  have hv1 : Integrable v μ := hv.integrable (by norm_num)
  have hG1 : Integrable G μ := hG.integrable one_le_threeHalf
  have hA1 : Integrable A μ := (MemLp.of_bound hA C hAb : MemLp A 1 μ).integrable (by norm_num)
  have hH1 : Integrable H μ := hH.integrable (by norm_num)
  have hD1 : Integrable D μ := hD.integrable one_le_threeHalf
  let J : ℕ → ℂ → ℂ := fun n x ↦ (deriv (cutoff n) (v x)*A x) • G x+cutoff n (v x) • H x
  have hweak (n : ℕ) : (∫ x,cutoff n (v x)*A x*fderiv ℝ (ψ : ℂ → ℝ) x ξ ∂μ)=
      -(∫ x,inner ℝ (J n x) ξ*ψ x ∂μ) := by
    obtain ⟨P,hP⟩ := (cutoff_smooth n).continuous.bounded_above_of_compact_support (cutoff_compact n)
    obtain ⟨Q,hQ⟩ := ((cutoff_smooth n).continuous_deriv (by simp)).bounded_above_of_compact_support
      (cutoff_compact n).deriv
    have hQ0 : 0≤Q := (norm_nonneg (deriv (cutoff n) 0)).trans (hQ 0)
    exact weak_chain_product_of_bounded hv1 hG1 hA1 hH1 hgradv hgradA hC hAb
      (cutoff n) (cutoff_smooth n) hQ0 hP hQ ξ ψ
  have hdψ : MemLp (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x ξ) ⊤ μ := by
    let dψ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ ξ ψ
    have heq : (dψ : ℂ → ℝ)=(fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x ξ) := by
      funext x
      simp only [dψ,TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)]
    rw [← heq]
    exact dψ.memLp_top
  have hleftlim : Tendsto (fun n ↦ ∫ x,cutoff n (v x)*A x*fderiv ℝ (ψ : ℂ → ℝ) x ξ ∂μ)
      atTop (𝓝 (∫ x,B x*fderiv ℝ (ψ : ℂ → ℝ) x ξ ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ C*‖fderiv ℝ (ψ : ℂ → ℝ) x ξ‖)
    · intro n
      exact ((((cutoff_smooth n).continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable).mul hA).mul
        hdψ.aestronglyMeasurable)
    · exact (hdψ.integrable (by simp)).norm.const_mul C
    · intro n
      filter_upwards [hscalar] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hx n).2.2.1 (norm_nonneg _)
    · filter_upwards [hformula] with x hx
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [cutoff_eq_eventually (v x)] with n hn
      rw [hn.1,← hx]
  let M : ℂ → ℝ := fun x ↦ C*(1+E)*‖G x‖+(1+v x^2)*‖H x‖
  have hM : Integrable M μ :=
    ((hG1.norm.const_mul (C*(1+E))).add ((hF.mul hH.norm).integrable one_le_threeHalf))
  have hJm (n : ℕ) : AEStronglyMeasurable (J n) μ :=
    ((((cutoff_smooth n).continuous_deriv (by simp)).comp_aestronglyMeasurable
      hv.aestronglyMeasurable).mul hA).smul hG.aestronglyMeasurable |>.add
      (((cutoff_smooth n).continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable).smul hH.aestronglyMeasurable)
  have hJbound (n : ℕ) : ∀ᵐ x ∂μ,‖J n x‖≤M x := by
    filter_upwards [hscalar] with x hx
    dsimp only [J,M]
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_right (hx n).2.2.2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (cutoff_value_bound n (v x)) (norm_nonneg _))
  have hrightlim : Tendsto (fun n ↦ ∫ x,inner ℝ (J n x) ξ*ψ x ∂μ) atTop
      (𝓝 (∫ x,inner ℝ (D x) ξ*ψ x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ (M x*‖ξ‖)*‖ψ x‖)
    · intro n
      exact ((hJm n).inner aestronglyMeasurable_const).mul ψ.continuous.aestronglyMeasurable
    · exact (hM.mul_const ‖ξ‖).mul_of_top_left ψ.memLp_top.norm
    · intro n
      filter_upwards [hJbound n] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm (𝕜 := ℝ) (J n x) ξ).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) (norm_nonneg _)
    · filter_upwards [] with x
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [cutoff_eq_eventually (v x)] with n hn
      dsimp only [J,D]
      rw [hn.1,hn.2,add_comm]
  have hsame : Tendsto (fun n ↦ ∫ x,cutoff n (v x)*A x*fderiv ℝ (ψ : ℂ → ℝ) x ξ ∂μ)
      atTop (𝓝 (-(∫ x,inner ℝ (D x) ξ*ψ x ∂μ))) := by
    simpa only [hweak] using hrightlim.neg
  exact tendsto_nhds_unique hleftlim hsame

end CriticalPoint
