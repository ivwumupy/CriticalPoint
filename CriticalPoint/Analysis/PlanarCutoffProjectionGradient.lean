module

public import CriticalPoint.Analysis.PlanarDilationGradientGluing
import CriticalPoint.Analysis.WeakProjectionCutoff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic

/-! Weak derivatives of the squared cutoff of a planar rank-one projection in §5.1. -/

public noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology ComplexConjugate

namespace CriticalPoint

private theorem cutoff_mul_gradient {D : TopologicalSpace.Opens ℂ} {a b : ℂ → ℝ} {A B : ℂ → ℂ}
    (ha : IntegrableOn a D volume) (hb : IntegrableOn b D volume)
    (hA : IntegrableOn A D volume) (hB : IntegrableOn B D volume)
    (hda : HasLogEndWeakGradient D a A) (hdb : HasLogEndWeakGradient D b B)
    (ha' : ∀ᵐ z ∂volume.restrict (D : Set ℂ), ‖a z‖ ≤ 1)
    (hb' : ∀ᵐ z ∂volume.restrict (D : Set ℂ), ‖b z‖ ≤ 1) :
    HasLogEndWeakGradient D (fun z ↦ a z * b z) (fun z ↦ b z • A z + a z • B z) := by
  let θ : ContDiffBump (0 : ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  let χ (u : ℝ) := θ u * u
  have hχ : ContDiff ℝ ∞ χ := θ.contDiff.mul contDiff_id
  have hc : HasCompactSupport χ := θ.hasCompactSupport.mul_right
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuous hχ.continuous
  obtain ⟨L,hL⟩ := hc.deriv.exists_bound_of_continuous (hχ.continuous_deriv (by simp))
  have he (u : ℝ) (hu : ‖u‖ ≤ 1) : χ u = u ∧ deriv χ u = 1 := by
    have ht : u ∈ ball (0:ℝ) θ.rIn := by change dist u 0 < 2; rw [dist_zero_right]; linarith
    have hid : χ =ᶠ[𝓝 u] id := (θ.eventuallyEq_one_of_mem_ball ht).mono (by
      intro t ht
      change θ t * t = t
      rw [show θ t = 1 from ht, one_mul])
    exact ⟨hid.eq_of_nhds, by simpa using hid.deriv_eq⟩
  intro v φ
  have h := weak_chain_product_of_bounded ha hA hb hB hda hdb zero_le_one hb' χ hχ
    ((norm_nonneg _).trans (hL 0)) hK hL v φ
  calc
    _ = ∫ z in (D : Set ℂ), χ (a z) * b z * fderiv ℝ (φ : ℂ → ℝ) z v := by
      apply integral_congr_ae
      filter_upwards [ha'] with z hz
      rw [(he _ hz).1]
    _ = _ := h.trans (congrArg Neg.neg (integral_congr_ae (ha'.mono fun z hz ↦ by
      dsimp only
      rw [(he _ hz).1, (he _ hz).2, one_mul])))

private theorem test_add {D : TopologicalSpace.Opens ℂ} {a b : ℂ → ℝ} {A B : ℂ → ℂ}
    (ha : IntegrableOn a D volume) (hb : IntegrableOn b D volume)
    (hA : IntegrableOn A D volume) (hB : IntegrableOn B D volume)
    (hda : HasLogEndWeakGradient D a A) (hdb : HasLogEndWeakGradient D b B) :
    HasLogEndWeakGradient D (fun z ↦ a z + b z) (fun z ↦ A z + B z) := by
  intro v φ
  let ψ : TestFunction D ℝ ⊤ := TestFunction.lineDerivCLM ℝ v φ
  have he (z : ℂ) : ψ z = fderiv ℝ (φ : ℂ → ℝ) z v := by
    change TestFunction.fderivCLM ℝ ⊤ ⊤ φ z v = _
    rw [TestFunction.fderivCLM_apply_of_le φ (by simp)]
  have hi {u : ℂ → ℝ} (hu : IntegrableOn u D volume) (η : TestFunction D ℝ ⊤) :
      IntegrableOn (fun z ↦ u z * η z) D volume := by
    change Integrable (fun z ↦ u z * η z) (volume.restrict (D : Set ℂ))
    exact (hu.mul_of_top_right η.memLp_top).congr
      (Eventually.of_forall (fun z => mul_comm (η z) (u z)))
  dsimp only
  simp_rw [inner_add_left, add_mul, ← he]
  rw [integral_add (hi ha ψ) (hi hb ψ), integral_add (hi (hA.inner_const v) φ)
    (hi (hB.inner_const v) φ)]
  simp_rw [he]
  rw [hda v φ, hdb v φ, neg_add]

private theorem cutoff_gradient_algebra {a b t d : ℝ} {G A B : ℂ}
    (hu : a^2+b^2=1) (hal : ((a : ℂ) + (b : ℂ)*Complex.I)*conj G = G)
    (hr : (t*a) • A + (t*b) • B = (t*d) • G)
    (hx : A.re+B.im = (d-2*t)*G.re) (hy : B.re-A.im = (d-2*t)*G.im) :
    (t*a) • (d • G) + t • A = (2*t*d*a) • G + (2*t^2*b) • (Complex.I*G) ∧
    (t*b) • (d • G) + t • B = (2*t*d*b) • G - (2*t^2*a) • (Complex.I*G) := by
  have h₁ := congrArg Complex.re hal
  have h₂ := congrArg Complex.im hal
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    mul_zero, mul_one, zero_add, sub_zero, add_zero, mul_neg,
    sub_neg_eq_add] at h₁ h₂
  have h₃ := congrArg Complex.re hr
  have h₄ := congrArg Complex.im hr
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] at h₃ h₄
  have hs : (t*b)*A.re - (t*a)*B.re = t*(d-2*t)*(b*G.re-a*G.im) - t*d*G.im := by
    linear_combination t*b*hx - t*a*hy - h₄
  have hs' : (t*b)*A.re - (t*a)*B.re = -(2*t^2)*G.im := by
    calc
      _ = _ := hs
      _ = _ := by linear_combination t*(d-2*t)*h₂
  have hv : (t*b)*A.im - (t*a)*B.im = -(t*(d-2*t))*(a*G.re+b*G.im) + t*d*G.re := by
    linear_combination -t*a*hx - t*b*hy + h₃
  have hv' : (t*b)*A.im - (t*a)*B.im = 2*t^2*G.re := by
    calc
      _ = _ := hv
      _ = _ := by linear_combination -(t*(d-2*t))*h₁
  constructor <;> apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,zero_add]
  · linear_combination a*h₃ + b*hs' - t*A.re*hu
  · linear_combination a*h₄ + b*hv' - t*A.im*hu
  · linear_combination b*h₃ - a*hs' - t*B.re*hu
  · linear_combination b*h₄ - a*hv' - t*B.im*hu

/-- For a cutoff `t = f(w)` with weak gradient `d • G`, the two Wirtinger
balances for the gradients of `t*a` and `t*b` determine the weak gradients
of `t²*a` and `t²*b` even where the cutoff vanishes. -/
theorem cutoff_projection_weak_gradients {D : TopologicalSpace.Opens ℂ}
    [IsFiniteMeasure (volume.restrict (D : Set ℂ))]
    {t d a b : ℂ → ℝ} {G A B : ℂ → ℂ}
    (ht : IntegrableOn t D volume) (hd : IntegrableOn (fun z ↦ d z • G z) D volume)
    (hdt : HasLogEndWeakGradient D t (fun z ↦ d z • G z))
    (ha : AEStronglyMeasurable a (volume.restrict (D : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (D : Set ℂ)))
    (ht₁ : ∀ᵐ z ∂volume.restrict (D : Set ℂ), ‖t z‖ ≤ 1)
    (hu : ∀ᵐ z ∂volume.restrict (D : Set ℂ), a z ^ 2 + b z ^ 2 = 1)
    (hal : ∀ᵐ z ∂volume.restrict (D : Set ℂ),
      ((a z : ℂ) + (b z : ℂ)*Complex.I)*conj (G z) = G z)
    (hA : IntegrableOn A D volume) (hB : IntegrableOn B D volume)
    (hda : HasLogEndWeakGradient D (fun z ↦ t z * a z) A)
    (hdb : HasLogEndWeakGradient D (fun z ↦ t z * b z) B)
    (hdiv : ∀ᵐ z ∂volume.restrict (D : Set ℂ),
      (A z).re + (B z).im = (d z - 2*t z) * (G z).re ∧
      (B z).re - (A z).im = (d z - 2*t z) * (G z).im) :
    HasLogEndWeakGradient D (fun z ↦ t z ^ 2 * a z)
      (fun z ↦ (2*t z*d z*a z) • G z + (2*t z^2*b z) • (Complex.I*G z)) ∧
    HasLogEndWeakGradient D (fun z ↦ t z ^ 2 * b z)
      (fun z ↦ (2*t z*d z*b z) • G z - (2*t z^2*a z) • (Complex.I*G z)) := by
  let μ := volume.restrict (D : Set ℂ)
  let X (z : ℂ) := t z * a z
  let Y (z : ℂ) := t z * b z
  let T (z : ℂ) := d z • G z
  have hnorm : ∀ᵐ z ∂μ, ‖X z‖ ≤ 1 ∧ ‖Y z‖ ≤ 1 := by
    filter_upwards [hu,ht₁] with z h h'
    have xa : |a z| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (b z)], by nlinarith [sq_nonneg (b z)]⟩
    have xb : |b z| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (a z)], by nlinarith [sq_nonneg (a z)]⟩
    simp only [X,Y,norm_mul]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) h').trans xa,
      (mul_le_of_le_one_left (norm_nonneg _) h').trans xb⟩
  have hX₁ := hnorm.mono fun _ h ↦ h.1
  have hY₁ := hnorm.mono fun _ h ↦ h.2
  have hX : MemLp X ⊤ μ := memLp_top_of_bound (ht.aestronglyMeasurable.mul ha) 1 hX₁
  have hY : MemLp Y ⊤ μ := memLp_top_of_bound (ht.aestronglyMeasurable.mul hb) 1 hY₁
  have hti : MemLp t ⊤ μ := memLp_top_of_bound ht.aestronglyMeasurable 1 ht₁
  let U (z : ℂ) := X z • A z + X z • A z
  let V (z : ℂ) := Y z • B z + Y z • B z
  let W (z : ℂ) := t z • T z + t z • T z
  have hXi := hX.integrable (by simp)
  have hYi := hY.integrable (by simp)
  have hU : Integrable U μ := (hA.smul_of_top_right hX).add (hA.smul_of_top_right hX)
  have hV : Integrable V μ := (hB.smul_of_top_right hY).add (hB.smul_of_top_right hY)
  have hW : Integrable W μ := (hd.smul_of_top_right hti).add (hd.smul_of_top_right hti)
  have hux : HasLogEndWeakGradient D (fun z ↦ X z * X z) U :=
    cutoff_mul_gradient hXi hXi hA hA hda hda hX₁ hX₁
  have hvy : HasLogEndWeakGradient D (fun z ↦ Y z * Y z) V :=
    cutoff_mul_gradient hYi hYi hB hB hdb hdb hY₁ hY₁
  have hw : HasLogEndWeakGradient D (fun z ↦ t z * t z) W :=
    cutoff_mul_gradient ht ht hd hd hdt hdt ht₁ ht₁
  have huv := test_add (hXi.mul_of_top_right hX) (hYi.mul_of_top_right hY) hU hV hux hvy
  have hw' : HasLogEndWeakGradient D (fun z ↦ t z * t z) (fun z ↦ U z + V z) := by
    intro v ψ
    rw [← huv v ψ]
    apply integral_congr_ae
    filter_upwards [hu] with z hz
    dsimp only [X,Y,Pi.mul_apply]
    linear_combination -(t z)^2 * fderiv ℝ (ψ : ℂ → ℝ) z v * hz
  have huv' := hw'.ae_eq hw (hU.add hV) hW
  have hr : ∀ᵐ z ∂μ, X z • A z + Y z • B z = (t z*d z) • G z := by
    filter_upwards [huv'] with z hz
    calc
      X z • A z + Y z • B z = (1/2 : ℝ) • (U z + V z) := by
        dsimp only [U,V]
        module
      _ = (1/2 : ℝ) • W z := congrArg (fun x : ℂ ↦ (1/2 : ℝ) • x) hz
      _ = (t z*d z) • G z := by dsimp only [W,T]; module
  have he := (hu.and (hal.and (hr.and hdiv))).mono (fun z ⟨h₁,h₂,h₃,h₄,h₅⟩ ↦
    cutoff_gradient_algebra h₁ h₂ h₃ h₄ h₅)
  have hs {c : ℂ → ℝ} {H F : ℂ → ℂ}
      (hc : MemLp (fun z ↦ t z*c z) ⊤ μ) (hc₁ : ∀ᵐ z ∂μ, ‖t z*c z‖ ≤ 1)
      (hH : Integrable H μ) (hg : HasLogEndWeakGradient D (fun z ↦ t z*c z) H)
      (heq : ∀ᵐ z ∂μ, (t z*c z) • T z + t z • H z = F z) :
      HasLogEndWeakGradient D (fun z ↦ t z^2*c z) F := by
    have hp := cutoff_mul_gradient ht (hc.integrable (by simp)) hd hH hdt hg ht₁ hc₁
    intro v ψ
    simp only [pow_two, mul_assoc (t _) (t _) (c _)]
    refine (hp v ψ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [heq] with z hz
    change inner ℝ ((t z*c z) • T z + t z • H z) v * ψ z = _
    rw [hz]
  exact ⟨hs hX hX₁ hA hda (he.mono fun _ h ↦ h.1),
    hs hY hY₁ hB hdb (he.mono fun _ h ↦ h.2)⟩

end CriticalPoint
