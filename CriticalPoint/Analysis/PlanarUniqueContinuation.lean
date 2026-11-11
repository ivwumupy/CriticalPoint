module

import CriticalPoint.Analysis.PlanarFirstOrderZeroPropagation
import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic

/-!
# Weak unique continuation for the original planar scalar equation

Let `U` be an open preconnected subset of the complex plane. An actual real
smooth scalar `u` satisfies the literal native equation `Delta u = b*u`, with
`b` merely continuous on `U`. If `u` vanishes on a nonempty open subset of `U`,
it vanishes on all of `U`. No analytic coefficient, uniform potential bound,
Carleman estimate, first-order system, continuation principle or geometric
orientation is supplied as a hypothesis. Continuity provides the actual local
potential bounds used in the proof. A connected open domain is a direct case;
nonemptiness already follows from the prescribed nonempty open zero subset.

Form only the actual two-component complex field
`W = (u, D_1 u - I * D_I u)`. Native real differentiation and symmetric second
Frechet derivatives compute its dbar components as half the conjugate complex
gradient and half the literal scalar Laplacian. Thus the original PDE gives
`norm (dbar W) <= (1+B) * norm W` wherever `abs b <= B`; this inequality is
proved, not assumed. Vanishing of the original scalar near a point gives a
true zero germ of this field. The genuine holomorphic-weight estimate and
zero-germ propagation theorem therefore apply on sufficiently small balls.

The set of points in `U` where the original scalar has zero germ is open and
nonempty. At each point of its relative closure, continuity of the original
potential gives a bounded neighbourhood; choose an explicit small radius and
a nearby zero-germ point. Applying the actual first-order propagation theorem
shows that the original scalar has zero germ at the closure point too. Native
preconnectedness then forces this relatively clopen zero-germ set to fill `U`.

This is the standard planar weak unique-continuation input in the Uhlenbeck
route cited by Gu–Yau, `critical-points.pdf`, Theorem 1.2. Transfer through actual
isothermal surface coordinates, Green duality, jet-surjectivity and the final
genericity theorem remain separate results. The original real scalar, native
Laplacian and complex-plane Lebesgue structure are retained throughout.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Complex
open scoped ENNReal Topology ContDiff ComplexConjugate

namespace CriticalPoint

private noncomputable def complexGradient (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ u z 1 : ℂ) - Complex.I * (fderiv ℝ u z Complex.I : ℂ)

private noncomputable def firstOrderLift (u : ℂ → ℝ) (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(u z : ℂ), complexGradient u z]

private theorem smooth_complexGradient {U : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (complexGradient u) U := by
  have hdu := hu.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hx := Complex.ofRealCLM.contDiff.comp_contDiffOn (hdu.clm_apply (g := fun _ ↦ (1 : ℂ)) contDiffOn_const)
  have hy := Complex.ofRealCLM.contDiff.comp_contDiffOn (hdu.clm_apply (g := fun _ ↦ Complex.I) contDiffOn_const)
  exact hx.sub (hy.const_smul Complex.I)

private theorem smooth_firstOrderLift {U : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (firstOrderLift u) U := by
  apply (contDiffOn_piLp (𝕜 := ℝ) (p := 2)).mpr
  intro i
  fin_cases i
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn hu
  · exact smooth_complexGradient hU hu

private theorem dbar_apply {f : ℂ → EuclideanSpace ℂ (Fin 2)} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (i : Fin 2) :
    planarDbar f z i = planarDbar (fun y ↦ f y i) z := by
  let L : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) i
  have he : (fun y ↦ f y i) = L ∘ f := rfl
  simp only [planarDbar, he, fderiv_comp z L.differentiableAt hf,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private theorem dbar_real {u : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    planarDbar (fun y ↦ (u y : ℂ)) z = (conj (complexGradient u z)) / 2 := by
  have he : (fun y ↦ (u y : ℂ)) = Complex.ofRealCLM ∘ u := rfl
  simp only [planarDbar, he, fderiv_comp z Complex.ofRealCLM.differentiableAt hu,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, complexGradient, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem dbar_complexGradient {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    planarDbar (complexGradient u) z = (Laplacian.laplacian u z : ℂ) / 2 := by
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hx : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y 1) z := hdu.clm_apply (differentiableAt_const _)
  have hy : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y Complex.I) z := hdu.clm_apply (differentiableAt_const _)
  have he : complexGradient u =
      (Complex.ofRealCLM ∘ (fun y ↦ fderiv ℝ u y 1)) -
        Complex.I • (Complex.ofRealCLM ∘ (fun y ↦ fderiv ℝ u y Complex.I)) := rfl
  have hs := hu.isSymmSndFDerivAt (by norm_num)
  have hs' : fderiv ℝ (fderiv ℝ u) z 1 Complex.I =
      fderiv ℝ (fderiv ℝ u) z Complex.I 1 := hs.eq 1 Complex.I
  simp only [planarDbar, he, fderiv_sub (Complex.ofRealCLM.differentiableAt.comp z hx)
      ((Complex.ofRealCLM.differentiableAt.comp z hy).const_smul Complex.I),
    fderiv_const_smul (Complex.ofRealCLM.differentiableAt.comp z hy),
    fderiv_comp z Complex.ofRealCLM.differentiableAt hx,
    fderiv_comp z Complex.ofRealCLM.differentiableAt hy, ContinuousLinearMap.fderiv,
    sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    fderiv_clm_apply hdu (differentiableAt_const (1 : ℂ)),
    fderiv_clm_apply hdu (differentiableAt_const Complex.I), fderiv_fun_const, Pi.zero_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hs']
  push_cast
  simp only [smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem norm_pair_le_sum (v : EuclideanSpace ℂ (Fin 2)) :
    ‖v‖ ≤ ‖v 0‖ + ‖v 1‖ := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  have hsq : 0 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by positivity
  have he := Real.sq_sqrt hsq
  have hn := Real.sqrt_nonneg (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
  nlinarith [norm_nonneg (v 0), norm_nonneg (v 1), mul_nonneg (norm_nonneg (v 0)) (norm_nonneg (v 1))]

private theorem firstOrderLift_dbar_bound {U : Set ℂ} {u b : ℂ → ℝ} {B : ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (hpde : ∀ z ∈ U, Laplacian.laplacian u z = b z * u z)
    (hB : 0 ≤ B) (hb : ∀ z ∈ U, |b z| ≤ B) :
    ∀ z ∈ U, ‖planarDbar (firstOrderLift u) z‖ ≤ (1 + B) * ‖firstOrderLift u z‖ := by
  intro z hz
  have huAt := (hu z hz).contDiffAt (hU.mem_nhds hz)
  have hWAt := ((smooth_firstOrderLift hU hu) z hz).contDiffAt (hU.mem_nhds hz)
  have h0 : planarDbar (firstOrderLift u) z 0 = (conj (complexGradient u z)) / 2 := by
    rw [dbar_apply (hWAt.differentiableAt (by simp))]
    exact dbar_real (huAt.differentiableAt (by simp))
  have h1 : planarDbar (firstOrderLift u) z 1 = ((b z * u z : ℝ) : ℂ) / 2 := by
    rw [dbar_apply (hWAt.differentiableAt (by simp))]
    change planarDbar (complexGradient u) z = _
    rw [dbar_complexGradient (huAt.of_le (by simp)), hpde z hz]
  have huNorm : |u z| ≤ ‖firstOrderLift u z‖ := by
    simpa only [firstOrderLift, Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs] using
      PiLp.norm_apply_le (firstOrderLift u z) (0 : Fin 2)
  have hgNorm : ‖complexGradient u z‖ ≤ ‖firstOrderLift u z‖ := by
    exact PiLp.norm_apply_le (firstOrderLift u z) (1 : Fin 2)
  have h0b : ‖planarDbar (firstOrderLift u) z 0‖ ≤ ‖firstOrderLift u z‖ := by
    rw [h0, norm_div, Complex.norm_conj]
    norm_num only [norm_ofNat]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans hgNorm
  have h1b : ‖planarDbar (firstOrderLift u) z 1‖ ≤ B * ‖firstOrderLift u z‖ := by
    rw [h1, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num only [norm_ofNat]
    exact (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)).trans
      (mul_le_mul (hb z hz) huNorm (abs_nonneg _) hB)
  calc
    _ ≤ ‖planarDbar (firstOrderLift u) z 0‖ + ‖planarDbar (firstOrderLift u) z 1‖ := norm_pair_le_sum _
    _ ≤ ‖firstOrderLift u z‖ + B * ‖firstOrderLift u z‖ := add_le_add h0b h1b
    _ = _ := by ring

private theorem firstOrderLift_zero_germ {u : ℂ → ℝ} {a : ℂ}
    (hz : u =ᶠ[𝓝 a] 0) : firstOrderLift u =ᶠ[𝓝 a] 0 := by
  filter_upwards [hz, hz.fderiv (𝕜 := ℝ)] with z hz hd
  ext i
  fin_cases i <;> simp [firstOrderLift, complexGradient, hz, hd]

/-- An original smooth real solution of the literal planar scalar potential
equation cannot vanish on a nonempty open set without vanishing on its whole
open preconnected domain. The potential need only be continuous. -/
theorem eqOn_zero_of_laplacian_eq_mul_of_zero_on_open
    {U V : Set ℂ} {u b : ℂ → ℝ}
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hu : ContDiffOn ℝ ∞ u U) (hb : ContinuousOn b U)
    (hpde : ∀ z ∈ U, Laplacian.laplacian u z = b z * u z)
    (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U) (huV : EqOn u 0 V) :
    EqOn u 0 U := by
  obtain ⟨K, hK, hprop⟩ := exists_planar_first_order_zero_propagation_radius_constant
    (F := EuclideanSpace ℂ (Fin 2))
  let Z : Set ℂ := U ∩ {p | u =ᶠ[𝓝 p] 0}
  have hZopen : IsOpen Z := hU.inter isOpen_setOfPred_eventually_nhds
  have hZne : (U ∩ Z).Nonempty := by
    obtain ⟨v, hv⟩ := hVne
    refine ⟨v, hVU hv, hVU hv, ?_⟩
    filter_upwards [hV.mem_nhds hv] with z hz
    exact huV hz
  have hZclosed : closure Z ∩ U ⊆ Z := by
    rintro p ⟨hpcl, hpU⟩
    have hbAt : ContinuousAt b p := (hb p hpU).continuousAt (hU.mem_nhds hpU)
    have hbn : ∀ᶠ z in 𝓝 p, |b z| < |b p| + 1 := by
      simpa only [Real.norm_eq_abs] using hbAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one ‖b p‖))
    have hnb : {z | z ∈ U ∧ |b z| ≤ |b p| + 1} ∈ 𝓝 p := by
      filter_upwards [hU.mem_nhds hpU, hbn] with z hz hzb
      exact ⟨hz, hzb.le⟩
    obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hnb
    let B₀ := |b p| + 1
    let B := 1 + B₀
    have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
    have hB : 0 < B := by dsimp only [B]; positivity
    let R := min (ε / 4) (1 / (4 * K * B))
    have hR : 0 < R := lt_min (by positivity) (by positivity)
    have hRε : R ≤ ε / 4 := min_le_left _ _
    have hRK : R ≤ 1 / (4 * K * B) := min_le_right _ _
    have habs : K * R * B ≤ 1 / 2 := by
      have ht := (le_div_iff₀ (show 0 < 4 * K * B by positivity)).mp hRK
      nlinarith
    obtain ⟨q, hqZ, hqp⟩ := (Metric.mem_closure_iff.mp hpcl) (R / 8) (by positivity)
    have hqp' : dist q p < R / 8 := by simpa only [dist_comm] using hqp
    have hball : Metric.ball q R ⊆ Metric.ball p ε :=
      Metric.ball_subset_ball' (by linarith)
    have hballU : Metric.ball q R ⊆ U := fun z hz ↦ (hεball (hball hz)).1
    have hbBall : ∀ z ∈ Metric.ball q R, |b z| ≤ B₀ := fun z hz ↦ (hεball (hball hz)).2
    have hineq := firstOrderLift_dbar_bound Metric.isOpen_ball (hu.mono hballU)
      (fun z hz ↦ hpde z (hballU hz)) hB₀ hbBall
    have hzero := hprop q R B hR hB.le habs (firstOrderLift u)
      ((smooth_firstOrderLift hU hu).mono hballU) hineq (firstOrderLift_zero_germ hqZ.2)
    have huInner : EqOn u 0 (Metric.ball q (R / 4)) := by
      intro z hz
      have he := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (hzero z hz)
      simpa only [firstOrderLift, PiLp.zero_apply, Pi.zero_apply, Matrix.cons_val_zero, Complex.ofReal_eq_zero] using he
    have hpInner : p ∈ Metric.ball q (R / 4) := by
      change dist p q < R / 4
      rw [dist_comm]
      linarith
    refine ⟨hpU, ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hpInner] with z hz
    exact huInner hz
  have hUZ := hconn.subset_of_closure_inter_subset hZopen hZne hZclosed
  intro z hz
  exact (hUZ hz).2.eq_of_nhds

end CriticalPoint
