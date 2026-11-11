module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Compactly supported moment tests for the Helmholtz equation on the plane. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric Laplacian ContinuousLinearMap
open scoped ContDiff Topology

namespace CriticalPoint

private def momentGrad (u : ℂ → ℝ) (x : ℂ) : ℂ :=
  (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ u x)

private theorem grad_smooth {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (momentGrad u) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff.comp
    (hu.fderiv_right (by simp))

private theorem differential_grad (u : ℂ → ℝ) (x : ℂ) :
    fderiv ℝ u x (momentGrad u x) = ‖fderiv ℝ u x‖ ^ 2 := by
  have h : inner ℝ (momentGrad u x) (momentGrad u x) = _ :=
    InnerProductSpace.toDual_symm_apply
  rw [← h, real_inner_self_eq_norm_sq]
  simp [momentGrad]

private theorem planar_green {u F : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) {lam : ℝ}
    (hEq : ∀ x, -Δ u x = lam * u x) :
    (∫ x, fderiv ℝ F x (momentGrad u x)) = ∫ x, F x * (lam * u x) := by
  let d (v : ℂ) (x : ℂ) := fderiv ℝ u x v
  let H (v : ℂ) (x : ℂ) := fderiv ℝ (d v) x v
  have hd (v : ℂ) : ContDiff ℝ ∞ (d v) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hH (v : ℂ) : Continuous (H v) :=
    ((hd v).continuous_fderiv (by simp)).clm_apply continuous_const
  have hL (v : ℂ) : Integrable (fun x ↦ d v x * fderiv ℝ F x v) :=
    ((hd v).continuous.mul ((hF.continuous_fderiv (by simp)).clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  have hR (v : ℂ) : Integrable (fun x ↦ H v x * F x) :=
    ((hH v).mul hF.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hIBP (v : ℂ) : (∫ x, d v x * fderiv ℝ F x v) = -(∫ x, H v x * F x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v) (f := d v) (g := F)
      (hR v) (hL v) (((hd v).continuous.mul hF.continuous).integrable_of_hasCompactSupport
        hc.mul_left) (fun x _ ↦ (hd v).differentiable (by simp) x)
        (fun x _ ↦ hF.differentiable (by simp) x)
  have hcomp (x : ℂ) : fderiv ℝ F x (momentGrad u x) =
      d 1 x * fderiv ℝ F x 1 + d Complex.I x * fderiv ℝ F x Complex.I := by
    have hh (v : ℂ) : inner ℝ (momentGrad u x) v = d v x :=
      InnerProductSpace.toDual_symm_apply
    have hv : momentGrad u x = d 1 x • (1 : ℂ) + d Complex.I x • Complex.I := by
      rw [← hh, ← hh]
      apply Complex.ext <;> simp [Complex.inner]
    rw [hv, map_add, map_smul, map_smul]
    rfl
  have hΔ (x : ℂ) : Δ u x = H 1 x + H Complex.I x := by
    have ha := (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    dsimp only [H, d]
    simp [iteratedFDeriv_two_apply, fderiv_clm_apply ha (differentiableAt_const (1 : ℂ)),
      fderiv_clm_apply ha (differentiableAt_const Complex.I)]
  simp_rw [hcomp]
  rw [integral_add (hL _) (hL _), hIBP, hIBP, ← neg_add,
    ← integral_add (hR _) (hR _), ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [← add_mul, ← hΔ, ← hEq]
  ring

private def planeEnergy (lam : ℝ) (u : ℂ → ℝ) (x : ℂ) : ℝ :=
  lam * u x ^ 2 + ‖fderiv ℝ u x‖ ^ 2

private theorem planeEnergy_smooth {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (lam : ℝ) :
    ContDiff ℝ ∞ (planeEnergy lam u) := by
  have h := (grad_smooth hu).norm_sq ℝ
  unfold planeEnergy
  simpa only [momentGrad, LinearIsometryEquiv.norm_map] using
    (contDiff_const.mul (hu.pow 2) |>.add h :
      ContDiff ℝ ∞ (fun x ↦ lam * u x ^ 2 + ‖momentGrad u x‖ ^ 2))

private theorem moment_derivative {u A φ : ℂ → ℝ} {x : ℂ}
    (hu : DifferentiableAt ℝ u x) (hA : DifferentiableAt ℝ A x)
    (hφ : DifferentiableAt ℝ φ x) (h0 : A x ≠ 0) (lam : ℝ) (k : ℕ) (v : ℂ) :
    fderiv ℝ (fun z ↦ (φ z * lam ^ k * u z ^ (2*k+1)) * (A z)⁻¹ ^ (k+1)) x v =
      (lam * u x ^ 2 / A x) ^ k / A x *
        (u x * fderiv ℝ φ x v + (2 * (k : ℝ) + 1) * φ x * fderiv ℝ u x v -
          ((k : ℝ) + 1) * φ x * u x / A x * fderiv ℝ A x v) := by
  have hi := (hasDerivAt_inv h0).comp_hasFDerivAt x hA.hasFDerivAt
  have h := (((hφ.hasFDerivAt.mul (hasFDerivAt_const (lam ^ k) x)).mul
    (hu.hasFDerivAt.pow (2*k+1))).mul (hi.pow (k+1))).fderiv
  change fderiv ℝ (fun z ↦ (φ z * lam ^ k * u z ^ (2*k+1)) * (A z)⁻¹ ^ (k+1)) x = _ at h
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul,
    zero_apply, Pi.mul_apply, Nat.add_sub_cancel, mul_zero, div_eq_mul_inv,
    mul_pow, pow_mul, pow_succ, inv_pow, Function.comp_apply]
  ring

private def momentIntegrand (lam : ℝ) (u A φ : ℂ → ℝ) (k : ℕ) (x : ℂ) : ℝ :=
  let t := lam * u x ^ 2 / A x
  let G := momentGrad u x
  t ^ k * (u x / A x) *
      (fderiv ℝ φ x G - ((k : ℝ) + 1) * φ x * (fderiv ℝ A x G / A x)) +
    (2 * (k : ℝ) + 1) * φ x * t ^ k * (‖fderiv ℝ u x‖ ^ 2 / A x) -
      φ x * t ^ (k+1)

/-- Integration by parts with the regularized ratio. The denominator may vanish
outside the support of the test. -/
private theorem integral_moment_test {u A φ : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hA : ContDiff ℝ ∞ A) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (h0 : ∀ x ∈ tsupport φ, A x ≠ 0) {lam : ℝ} (hEq : ∀ x, -Δ u x = lam * u x)
    (k : ℕ) : ∫ x, momentIntegrand lam u A φ k x = 0 := by
  let F (x : ℂ) := (φ x * lam ^ k * u x ^ (2*k+1)) * (A x)⁻¹ ^ (k+1)
  have hoff {x : ℂ} (hx : x ∉ tsupport φ) : F =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
    simp [F, show φ z = 0 from hz]
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact (((hφ.contDiffAt.mul contDiffAt_const).mul (hu.contDiffAt.pow _)).mul
        ((hA.contDiffAt.inv (h0 x hx)).pow _))
    · exact (contDiffAt_const : ContDiffAt ℝ ∞ (0 : ℂ → ℝ) x).congr_of_eventuallyEq (hoff hx)
  have hFc : HasCompactSupport F :=
    ((hc.mul_right (f' := fun _ ↦ lam ^ k)).mul_right).mul_right
  have hG := planar_green hu hF hFc hEq
  have hInt : Integrable (fun x ↦ fderiv ℝ F x (momentGrad u x)) :=
    ((hF.continuous_fderiv (by simp)).clm_apply (grad_smooth hu).continuous)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (hFc.fderiv ℝ) (by
        intro x hx
        apply subset_tsupport
        intro hh
        exact hx (by simp [hh])))
  have hMass : Integrable (fun x ↦ F x * (lam * u x)) :=
    (hF.continuous.mul (continuous_const.mul hu.continuous)).integrable_of_hasCompactSupport
      hFc.mul_right
  have hid (x : ℂ) : momentIntegrand lam u A φ k x =
      fderiv ℝ F x (momentGrad u x) - F x * (lam * u x) := by
    by_cases hx : x ∈ tsupport φ
    · dsimp only [F, momentIntegrand]
      rw [moment_derivative (hu.differentiable (by simp) x) (hA.differentiable (by simp) x)
        (hφ.differentiable (by simp) x) (h0 x hx), differential_grad]
      simp only [div_eq_mul_inv, mul_pow, pow_mul, pow_succ]
      ring
    · have hφz := notMem_tsupport_iff_eventuallyEq.mp hx
      rw [(hoff hx).fderiv_eq, fderiv_zero, Pi.zero_apply, zero_apply,
        show F x = 0 from (hoff hx).self_of_nhds]
      simp [momentIntegrand, show φ x = 0 from hφz.self_of_nhds, hφz.fderiv_eq]
  simp_rw [hid]
  rw [integral_sub hInt hMass, hG, sub_self]

private theorem regularized_factors {R d : ℝ} (hR : 0 < R) (hd : 0 ≤ d)
    (u : ℂ → ℝ) (x : ℂ) :
    let E := planeEnergy (R^2) u x
    let A := E + d
    (0 ≤ R^2 * u x^2 / A ∧ R^2 * u x^2 / A ≤ 1) ∧
      (0 ≤ ‖fderiv ℝ u x‖^2 / A ∧ ‖fderiv ℝ u x‖^2 / A ≤ 1) ∧
      |u x / A| * ‖momentGrad u x‖ ≤ 1 / (2 * R) := by
  let E := planeEnergy (R^2) u x
  have hE : 0 ≤ E := by dsimp [E, planeEnergy]; positivity
  have hG : ‖momentGrad u x‖ = ‖fderiv ℝ u x‖ := by simp [momentGrad]
  change (0 ≤ _ / (E+d) ∧ _ ≤ 1) ∧ (0 ≤ _ / (E+d) ∧ _ ≤ 1) ∧ _ ≤ _
  by_cases h : E + d = 0
  · simp [h, show planeEnergy (R^2) u x + d = 0 from h, hR.le]
  have hA : 0 < E+d := lt_of_le_of_ne (add_nonneg hE hd) (Ne.symm h)
  refine ⟨⟨by positivity, (div_le_one hA).mpr ?_⟩,
    ⟨by positivity, (div_le_one hA).mpr ?_⟩, ?_⟩
  · dsimp [E, planeEnergy]; linarith [sq_nonneg ‖fderiv ℝ u x‖]
  · dsimp [E, planeEnergy]; linarith [mul_nonneg (sq_nonneg R) (sq_nonneg (u x))]
  · change |u x / (E+d)| * _ ≤ _
    rw [abs_div, abs_of_pos hA, hG, div_mul_eq_mul_div, div_le_div_iff₀ hA (by positivity)]
    dsimp [E, planeEnergy]
    nlinarith [sq_nonneg (R * |u x| - ‖fderiv ℝ u x‖), sq_abs (u x),
      show (R*|u x|)^2 = R^2 * u x^2 by rw [mul_pow, sq_abs]]

private theorem moment_error_bound {u φ : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    {R d : ℝ} (hR : 0 < R) (hd : 0 ≤ d) (k : ℕ) (x : ℂ)
    (hx : 0 < planeEnergy (R^2) u x) :
    let E := planeEnergy (R^2) u
    let A := E x + d
    let G := momentGrad u x
    |(R^2 * u x^2 / A)^k * (u x / A) *
      (fderiv ℝ φ x G - ((k : ℝ)+1) * φ x * (fderiv ℝ E x G / A))| ≤
      (1 / (2*R)) * (‖fderiv ℝ φ x‖ +
        ((k : ℝ)+1) * |φ x| * ‖fderiv ℝ (fun y ↦ Real.log (E y)) x‖) := by
  let E := planeEnergy (R^2) u
  let A := E x + d
  let G := momentGrad u x
  have hA : 0 < A := add_pos_of_pos_of_nonneg hx hd
  obtain ⟨ht, _, hb⟩ := regularized_factors hR hd u x
  change 0 ≤ R^2 * u x^2 / A ∧ _ ≤ 1 at ht
  have hl := ((Real.hasDerivAt_log hx.ne').comp_hasFDerivAt x
    (((planeEnergy_smooth hu (R^2)).differentiable (by simp) x).hasFDerivAt)).fderiv
  change fderiv ℝ (fun y ↦ Real.log (E y)) x = (E x)⁻¹ • fderiv ℝ E x at hl
  have hlog : |fderiv ℝ E x G / A| ≤ ‖fderiv ℝ (fun y ↦ Real.log (E y)) x‖ * ‖G‖ := by
    rw [hl, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx, abs_div, abs_of_pos hA]
    calc _ ≤ (‖fderiv ℝ E x‖ * ‖G‖) / A := by
               gcongr; exact (fderiv ℝ E x).le_opNorm G
         _ ≤ (‖fderiv ℝ E x‖ * ‖G‖) / E x :=
               div_le_div_of_nonneg_left (by positivity) hx (le_add_of_nonneg_right hd)
         _ = _ := by ring
  let B := ‖fderiv ℝ φ x‖ + ((k : ℝ)+1) * |φ x| * ‖fderiv ℝ (fun y ↦ Real.log (E y)) x‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpart : |fderiv ℝ φ x G - ((k : ℝ)+1)*φ x*(fderiv ℝ E x G/A)| ≤ B * ‖G‖ := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)+1)]
    calc _ ≤ ‖fderiv ℝ φ x‖ * ‖G‖ + ((k : ℝ)+1) * |φ x| *
               (‖fderiv ℝ (fun y ↦ Real.log (E y)) x‖ * ‖G‖) :=
             add_le_add ((fderiv ℝ φ x).le_opNorm G)
               (mul_le_mul_of_nonneg_left hlog (by positivity))
         _ = _ := by dsimp [B]; ring
  change |(R^2 * u x^2 / A)^k * (u x / A) * _| ≤ (1/(2*R))*B
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.1 k)]
  calc _ ≤ (1 * |u x/A|) * (B * ‖G‖) :=
             mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1 ht.2) (abs_nonneg _))
               hpart (abs_nonneg _) (by positivity)
       _ = (|u x/A| * ‖G‖) * B := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hb hB

/-- The local moment error for a planar Helmholtz solution. Only a null
energy-zero set and a test-weighted logarithmic derivative bound are needed. -/
theorem planar_helmholtz_moment_error {u φ : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {R : ℝ} (hR : 0 < R)
    (hEq : ∀ x, -Δ u x = R^2 * u x)
    (hpos : ∀ᵐ x ∂volume, 0 < R^2 * u x^2 + ‖fderiv ℝ u x‖^2)
    (hlog : Integrable (fun x ↦ |φ x| *
      ‖fderiv ℝ (fun y ↦ Real.log (R^2 * u y^2 + ‖fderiv ℝ u y‖^2)) x‖))
    (k : ℕ) :
    let E (x : ℂ) := R^2 * u x^2 + ‖fderiv ℝ u x‖^2
    let t (x : ℂ) := R^2 * u x^2 / E x
    |2*((k : ℝ)+1) * (∫ x, φ x * t x^(k+1)) -
      (2*(k : ℝ)+1) * (∫ x, φ x * t x^k)| ≤
      (1/(2*R)) * ((∫ x, ‖fderiv ℝ φ x‖) + ((k : ℝ)+1) *
        ∫ x, |φ x| * ‖fderiv ℝ (fun y ↦ Real.log (E y)) x‖) := by
  let E := planeEnergy (R^2) u
  let a := 2*(k : ℝ)+1
  let b := (k : ℝ)+1
  let t (d : ℝ) (x : ℂ) := R^2*u x^2/(E x+d)
  let s (d : ℝ) (x : ℂ) := ‖fderiv ℝ u x‖^2/(E x+d)
  let m (d : ℝ) (x : ℂ) := a * φ x * t d x^k * s d x - φ x * t d x^(k+1)
  let e (d : ℝ) (x : ℂ) := t d x^k * (u x/(E x+d)) *
    (fderiv ℝ φ x (momentGrad u x) - b*φ x*(fderiv ℝ E x (momentGrad u x)/(E x+d)))
  let L (x : ℂ) := |φ x| * ‖fderiv ℝ (fun y ↦ Real.log (E y)) x‖
  let B (x : ℂ) := (1/(2*R)) * (‖fderiv ℝ φ x‖ + b * L x)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hE := planeEnergy_smooth hu (R^2)
  have hD := hu.continuous_fderiv (by simp)
  have hDφ := hφ.continuous_fderiv (by simp)
  have hiφ := hφ.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have hiDφ := hDφ.norm.integrable_of_hasCompactSupport (μ := volume) (hc.fderiv ℝ).norm
  have hiL : Integrable L := hlog
  have hiB : Integrable B := (hiDφ.add (hiL.const_mul b)).const_mul _
  have ht (d : ℝ) : Measurable (t d) :=
    (measurable_const.mul (hu.continuous.measurable.pow_const 2)).div
      (hE.continuous.measurable.add measurable_const)
  have hs (d : ℝ) : Measurable (s d) :=
    (hD.norm.measurable.pow_const 2).div (hE.continuous.measurable.add measurable_const)
  have hm (d : ℝ) : Measurable (m d) :=
    ((((measurable_const.mul hφ.continuous.measurable).mul ((ht d).pow_const _)).mul
      (hs d)).sub (hφ.continuous.measurable.mul ((ht d).pow_const _)))
  have hmb {d : ℝ} (hd : 0 ≤ d) (x : ℂ) : ‖m d x‖ ≤ (a+1)*|φ x| := by
    obtain ⟨htx, hsx, _⟩ := regularized_factors hR hd u x
    change 0 ≤ t d x ∧ t d x ≤ 1 at htx
    change 0 ≤ s d x ∧ s d x ≤ 1 at hsx
    rw [Real.norm_eq_abs]
    apply (abs_sub _ _).trans
    simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hsx.1,
      abs_of_nonneg (pow_nonneg htx.1 _)]
    calc _ ≤ a * |φ x| * 1 * 1 + |φ x| * 1 := by
               gcongr <;> first | exact hsx.1 | exact hsx.2 | exact pow_le_one₀ htx.1 htx.2
         _ = _ := by ring
  have him {d : ℝ} (hd : 0 ≤ d) : Integrable (m d) :=
    (hiφ.abs.const_mul (a+1)).mono' (hm d).aestronglyMeasurable
      (Eventually.of_forall (hmb hd))
  have hfinite {d : ℝ} (hd : 0 < d) : |∫ x, m d x| ≤ ∫ x, B x := by
    have hA (x : ℂ) : 0 < E x+d :=
      add_pos_of_nonneg_of_pos (by dsimp [E, planeEnergy]; positivity) hd
    have hpd (x : ℂ) : fderiv ℝ (fun y ↦ E y+d) x = fderiv ℝ E x := fderiv_add_const _
    have hbm : ∀ᵐ x ∂volume, ‖e d x‖ ≤ B x := by
      filter_upwards [hpos] with x hx
      rw [Real.norm_eq_abs]
      simpa only [e, B, L, E, b, t, mul_assoc] using moment_error_bound (φ := φ) hu hR hd.le k x hx
    have hG := (grad_smooth hu).continuous
    have he : Measurable (e d) :=
      (((ht d).pow_const _).mul (hu.continuous.measurable.div
        (hE.continuous.measurable.add measurable_const))).mul
        ((hDφ.clm_apply hG).measurable.sub ((measurable_const.mul hφ.continuous.measurable).mul
          ((((hE.continuous_fderiv (by simp)).clm_apply hG).measurable).div
            (hE.continuous.measurable.add measurable_const))))
    have hie := hiB.mono' he.aestronglyMeasurable hbm
    have hz := integral_moment_test hu (hE.add contDiff_const) hφ hc (fun x _ ↦ (hA x).ne')
      hEq k
    have heq (x : ℂ) : momentIntegrand (R^2) u (fun y ↦ E y+d) φ k x = e d x + m d x := by
      dsimp only [momentIntegrand, e, m, t, s, a, b]
      rw [hpd]
      ring
    change (∫ x, momentIntegrand (R^2) u (fun y ↦ E y+d) φ k x) = 0 at hz
    simp_rw [heq] at hz
    rw [integral_add hie (him hd.le)] at hz
    rw [show (∫ x, m d x) = -(∫ x, e d x) by linarith, abs_neg]
    apply abs_integral_le_integral_abs.trans
    exact integral_mono_ae hie.abs hiB hbm
  let d (n : ℕ) := ((n : ℝ)+1)⁻¹
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hdlim : Tendsto d atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
  have hlim : Tendsto (fun n ↦ ∫ x, m (d n) x) atTop (𝓝 (∫ x, m 0 x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ (a+1)*|φ x|)
      (fun n ↦ (hm _).aestronglyMeasurable) (hiφ.abs.const_mul _)
      (fun n ↦ Eventually.of_forall (hmb (hd n).le))
    filter_upwards [hpos] with x hx
    have hden := hdlim.const_add (E x)
    have htlim : Tendsto (fun n ↦ t (d n) x) atTop (𝓝 (t 0 x)) :=
      tendsto_const_nhds.div hden (by simpa using (show E x ≠ 0 from hx.ne'))
    have hslim : Tendsto (fun n ↦ s (d n) x) atTop (𝓝 (s 0 x)) :=
      tendsto_const_nhds.div hden (by simpa using (show E x ≠ 0 from hx.ne'))
    exact ((((htlim.pow k).const_mul _).mul hslim).sub ((htlim.pow (k+1)).const_mul _))
  have hbound := le_of_tendsto hlim.abs (Eventually.of_forall fun n ↦ hfinite (hd n))
  let T (x : ℂ) := R^2*u x^2/E x
  have hT (j : ℕ) : Integrable (fun x ↦ φ x * T x^j) := by
    have hmeas : Measurable T := by simpa [t, T] using ht 0
    apply hiφ.abs.mono' (hφ.continuous.measurable.mul (hmeas.pow_const _)).aestronglyMeasurable
    filter_upwards with x
    have hx := (regularized_factors hR (le_refl (0 : ℝ)) u x).1
    change 0 ≤ _ ∧ _ ≤ 1 at hx
    simp only [add_zero] at hx
    change ‖φ x * T x^j‖ ≤ |φ x|
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx.1 _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
  have hmass : (∫ x, m 0 x) = a*(∫ x, φ x*T x^k) - 2*b*(∫ x, φ x*T x^(k+1)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((hT k).const_mul _)
      ((hT (k+1)).const_mul _)]
    apply integral_congr_ae
    filter_upwards [hpos] with x hx
    have hs0 : s 0 x = 1 - T x := by
      dsimp [s, T]; rw [add_zero]; field_simp [show E x ≠ 0 from hx.ne']
      dsimp [E, planeEnergy]; ring
    have ht0 : t 0 x = T x := by simp [t, T]
    dsimp only [m]
    rw [ht0, hs0, pow_succ]
    dsimp [a,b]; ring
  rw [hmass, abs_sub_comm] at hbound
  have hBi : (∫ x, B x) =
      (1/(2*R)) * ((∫ x, ‖fderiv ℝ φ x‖) + b * ∫ x, L x) := by
    dsimp only [B]
    rw [integral_const_mul, integral_add hiDφ (hiL.const_mul b), integral_const_mul]
  exact hbound.trans_eq hBi

/-- The finite-product moment limits for planar Helmholtz solutions with
frequencies tending to infinity, against a fixed compactly supported test. -/
theorem tendsto_planar_helmholtz_moments (u : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hR : ∀ n, 0 < R n) (hTop : Tendsto R atTop atTop)
    (hEq : ∀ n x, -Δ (u n) x = (R n)^2 * u n x)
    (hpos : ∀ n, ∀ᵐ x ∂volume, 0 < (R n)^2 * (u n x)^2 + ‖fderiv ℝ (u n) x‖^2)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (C : ℝ)
    (hlog : ∀ n, let E (x : ℂ) := (R n)^2 * (u n x)^2 + ‖fderiv ℝ (u n) x‖^2
      let L (x : ℂ) := |φ x| * ‖fderiv ℝ (fun y ↦ Real.log (E y)) x‖
      Integrable L ∧ (∫ x, L x) ≤ C) (k : ℕ) :
    let t (n : ℕ) (x : ℂ) := (R n)^2 * (u n x)^2 /
      ((R n)^2 * (u n x)^2 + ‖fderiv ℝ (u n) x‖^2)
    Tendsto (fun n ↦ ∫ x, φ x * t n x^k) atTop
      (𝓝 ((∏ j ∈ Finset.range k, (2*(j : ℝ)+1)/(2*((j : ℝ)+1))) * ∫ x, φ x)) := by
  let t (n : ℕ) (x : ℂ) := (R n)^2 * (u n x)^2 /
    ((R n)^2 * (u n x)^2 + ‖fderiv ℝ (u n) x‖^2)
  let I (j n : ℕ) := ∫ x, φ x * t n x^j
  let a (j : ℕ) := ∏ i ∈ Finset.range j, (2*(i : ℝ)+1)/(2*((i : ℝ)+1))
  have herr (j : ℕ) : Tendsto (fun n ↦ 2*((j : ℝ)+1)*I (j+1) n - (2*(j : ℝ)+1)*I j n)
      atTop (𝓝 0) := by
    let B := (∫ x, ‖fderiv ℝ φ x‖) + ((j : ℝ)+1)*C
    have hscale : Tendsto (fun n ↦ (1/(2*R n))*B) atTop (𝓝 0) := by
      simpa using ((hTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop.mul_const B)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ norm_nonneg _) _ hscale
    intro n
    rw [Real.norm_eq_abs]
    apply (planar_helmholtz_moment_error (hu n) hφ hc (hR n) (hEq n) (hpos n) (hlog n).1 j).trans
    apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (mul_nonneg (by norm_num) (hR n).le))
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hlog n).2 (by positivity)) _
  change Tendsto (I k) atTop (𝓝 (a k * ∫ x, φ x))
  induction k with
  | zero =>
      simp [I, a]
  | succ k ih =>
      have h := ((herr k).add (ih.const_mul (2*(k : ℝ)+1))).div_const (2*((k : ℝ)+1))
      have hfun (n : ℕ) : (2*((k : ℝ)+1)*I (k+1) n - (2*(k : ℝ)+1)*I k n +
          (2*(k : ℝ)+1)*I k n)/(2*((k : ℝ)+1)) = I (k+1) n := by
        field_simp
        ring
      have hval : (0+(2*(k : ℝ)+1)*(a k * ∫ x, φ x))/(2*((k : ℝ)+1)) =
          a (k+1) * ∫ x, φ x := by
        dsimp only [a]
        rw [Finset.prod_range_succ]
        ring
      simpa only [hfun, hval] using h

end CriticalPoint
