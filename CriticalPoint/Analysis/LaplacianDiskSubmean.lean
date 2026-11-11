module

public import CriticalPoint.Analysis.DiskCircleAverage
public import CriticalPoint.Analysis.SmoothBallFlux
public import CriticalPoint.Defs
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The disk submean inequality used in Gu–Yau, Proposition 6.4. -/

public section
open MeasureTheory Metric Real Set Filter
open scoped Topology ContDiff

namespace CriticalPoint

private theorem polar_eq_smul (r t : ℝ) :
    Complex.polarCoord.symm (r,t) = r • Complex.polarCoord.symm (1,t) := by
  apply Complex.ext <;> simp [Complex.polarCoord_symm_apply]

private theorem polar_continuous :
    Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
  simp only [Complex.polarCoord_symm_apply]
  fun_prop

/-- Integrating the radial derivative along rays recovers the change in the
angular integral from the center to the circle. -/
private theorem integral_radial_derivative {U : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hU : IsOpen U) (hball : closedBall c r ⊆ U) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    let D := fun s t : ℝ ↦ fderiv ℝ f (c + Complex.polarCoord.symm (s,t))
      (Complex.polarCoord.symm (1,t))
    IntervalIntegrable (fun s ↦ ∫ t in (-π)..π, D s t) volume 0 r ∧
    (∫ s in 0..r, ∫ t in (-π)..π, D s t) =
      (∫ t in (-π)..π, f (c + Complex.polarCoord.symm (r,t))) - (2 * π) * f c := by
  let D := fun s t : ℝ ↦ fderiv ℝ f (c + Complex.polarCoord.symm (s,t))
      (Complex.polarCoord.symm (1,t))
  let P := fun p : ℝ × ℝ ↦ c + Complex.polarCoord.symm p
  have hP : Continuous P := continuous_const.add polar_continuous
  have hu (s : ℝ) (hs : s ∈ Icc 0 r) (t : ℝ) : P (s,t) ∈ U := by
    apply hball
    simpa [P, mem_closedBall, dist_eq_norm, Complex.norm_polarCoord_symm, abs_of_nonneg hs.1] using hs.2
  have hdir : Continuous (fun t : ℝ ↦ Complex.polarCoord.symm (1,t)) :=
    polar_continuous.comp (continuous_const.prodMk continuous_id)
  have hD : ContinuousOn D.uncurry (Icc 0 r ×ˢ Icc (-π) π) :=
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp hP.continuousOn
      (fun p hp ↦ hu _ hp.1 _)).clm_apply (hdir.comp continuous_snd).continuousOn
  have hi : IntegrableOn D.uncurry (uIoc 0 r ×ˢ uIoc (-π) π) := by
    rw [uIoc_of_le hr, uIoc_of_le (neg_le_self pi_pos.le)]
    exact (hD.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hint : Integrable D.uncurry
      ((volume.restrict (uIoc 0 r)).prod (volume.restrict (uIoc (-π) π))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hray (t : ℝ) (s : ℝ) (hs : s ∈ uIcc 0 r) :
      HasDerivAt (fun a ↦ f (c + Complex.polarCoord.symm (a,t))) (D s t) s := by
    rw [uIcc_of_le hr] at hs
    have hd := ((hf _ (hu _ hs t)).contDiffAt (hU.mem_nhds (hu _ hs t))).differentiableAt (by simp)
    have hlin := ((hasDerivAt_id s).smul_const (Complex.polarCoord.symm (1,t))).const_add c
    have hcurve : (fun a : ℝ ↦ c + Complex.polarCoord.symm (a,t)) =
        (fun a : ℝ ↦ c + a • Complex.polarCoord.symm (1,t)) :=
      funext fun a ↦ congrArg (c + ·) (polar_eq_smul a t)
    have hh : HasDerivAt (fun a : ℝ ↦ c + Complex.polarCoord.symm (a,t))
        (Complex.polarCoord.symm (1,t)) s := by
      rw [hcurve]
      simpa using hlin
    exact hd.hasFDerivAt.comp_hasDerivAt s hh
  have heq (t : ℝ) (ht : t ∈ uIcc (-π) π) :
      (∫ s in 0..r, D s t) = f (P (r,t)) - f c := by
    rw [uIcc_of_le (neg_le_self pi_pos.le)] at ht
    have hcont : ContinuousOn (fun s ↦ D s t) (uIcc 0 r) := by
      rw [uIcc_of_le hr]
      let e : ℝ → ℝ × ℝ := fun a ↦ (a,t)
      have hc : Continuous e := continuous_id.prodMk continuous_const
      exact hD.comp (f := e) hc.continuousOn (fun s hs ↦ ⟨hs,ht⟩)
    simpa only [P, polar_eq_smul 0 t, zero_smul, add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hray t s hs) hcont.intervalIntegrable
  constructor
  · change IntervalIntegrable (fun s ↦ ∫ t in (-π)..π, D s t) volume 0 r
    rw [intervalIntegrable_iff]
    have H := hint.integral_prod_left
    simpa only [IntegrableOn, Function.uncurry_apply_pair, uIoc_of_le (neg_le_self pi_pos.le),
      intervalIntegral.integral_of_le (neg_le_self pi_pos.le)] using H
  · rw [intervalIntegral_intervalIntegral_swap hi, intervalIntegral.integral_congr heq]
    have hc : ContinuousOn (fun t : ℝ ↦ f (P (r,t))) (uIcc (-π) π) :=
      hf.continuousOn.comp (hP.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun t _ ↦ hu r ⟨hr,le_rfl⟩ t)
    rw [intervalIntegral.integral_sub hc.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp [P]
    ring

/-- The disk estimate obtained by integrating a lower bound on radial flux.
The error term is the disk average of the quadratic Laplacian correction. -/
theorem disk_submean_of_radial_derivative_bound {U : Set ℂ} {c : ℂ} {R C : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : closedBall c R ⊆ U)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hflux : ∀ᵐ r ∂volume.restrict (Ioo 0 R), -(C * π) * r ≤
      ∫ t in (-π)..π, fderiv ℝ f (c + Complex.polarCoord.symm (r,t))
        (Complex.polarCoord.symm (1,t))) :
    f c ≤ (∫ z in ball c R, f z) / (π * R ^ 2) + C * R ^ 2 / 8 := by
  let g := fun z : ℂ ↦ f (c + z)
  have hi : IntegrableOn g (ball 0 R) := by
    have hcont : ContinuousOn g (closedBall 0 R) := hf.continuousOn.comp
      (continuous_const.add continuous_id).continuousOn
      (fun z hz ↦ hball (by simpa [mem_closedBall, dist_eq_norm] using hz))
    exact (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  obtain ⟨hA, hpolar⟩ := disk_polar_formula hR hi
  have hcirc (r : ℝ) (hr : r ∈ Ioo 0 R) :
      (2 * π) * f c - (C * π) * r ^ 2 / 2 ≤ (2 * π) * circleAverage g 0 r := by
    obtain ⟨hiD,hint⟩ := integral_radial_derivative hr.1.le hU
      ((closedBall_subset_closedBall hr.2.le).trans hball) hf
    have hiL : IntervalIntegrable (fun s : ℝ ↦ -(C * π) * s) volume 0 r :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hrestrict := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo le_rfl hr.2.le) hflux
    have hle := setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mp hiL)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mp hiD) hrestrict
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.1.le,
      ← intervalIntegral.integral_of_le hr.1.le, hint] at hle
    rw [intervalIntegral.integral_const_mul, integral_id] at hle
    have hangle := integral_angle_eq_circleAverage g r
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (neg_le_self pi_pos.le)] at hangle
    change (∫ t in (-π)..π, f (c + Complex.polarCoord.symm (r,t))) = _ at hangle
    rw [hangle] at hle
    linarith
  let A (r : ℝ) := ((2 * π) * f c) * r - (C * π / 2) * r ^ 3
  have hlow := intervalIntegral.integral_mono_on_of_le_Ioo hR.le
    (f := A) (by apply Continuous.intervalIntegrable; dsimp [A]; fun_prop) hA
    (fun r hr ↦ by
      dsimp [A]
      nlinarith [mul_le_mul_of_nonneg_left (hcirc r hr) hr.1.le])
  rw [← hpolar] at hlow
  have htrans : (∫ z in ball (0 : ℂ) R, g z) = ∫ z in ball c R, f z := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self (fun z ↦ (ball c R).indicator f z) c]
    apply integral_congr_ae
    filter_upwards [] with z
    have hmem : c + z ∈ ball c R ↔ z ∈ ball (0 : ℂ) R := by simp [mem_ball, dist_eq_norm]
    by_cases hz : z ∈ ball (0 : ℂ) R <;> simp [g, hmem, hz]
  rw [htrans] at hlow
  dsimp [A] at hlow
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow] at hlow
  apply sub_le_iff_le_add.mp
  apply (le_div_iff₀ (mul_pos pi_pos (sq_pos_of_pos hR))).mpr
  linarith

/-- Proposition 6.4's local disk bound for a smooth function with a lower
Laplacian bound on the disk. -/
theorem disk_submean_of_laplacian_ge {U : Set ℂ} {c : ℂ} {R C : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : closedBall c R ⊆ U)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hΔ : ∀ x ∈ ball c R, -C ≤ Laplacian.laplacian f x) :
    f c ≤ (∫ z in ball c R, f z) / (π * R ^ 2) + C * R ^ 2 / 8 := by
  apply disk_submean_of_radial_derivative_bound hR hU hball (hf.of_le (by simp))
  simpa only [neg_mul] using ae_radial_derivative_integral_ge hR
    (fun x hx ↦ (hf x (hball hx)).contDiffAt (hU.mem_nhds (hball hx))) hΔ

/-- The same estimate in the Euclidean coordinates of the wavelength charts. -/
theorem plane_disk_submean_of_laplacian_ge {U : Set Plane} {c : Plane} {R C : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : closedBall c R ⊆ U)
    {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hΔ : ∀ x ∈ ball c R, -C ≤ Laplacian.laplacian f x) :
    f c ≤ (∫ z in ball c R, f z) / (π * R ^ 2) + C * R ^ 2 / 8 := by
  let e : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  let V := e ⁻¹' U
  have hV : IsOpen V := hU.preimage e.continuous
  have hVball : closedBall (e.symm c) R ⊆ V := by
    intro x hx
    apply hball
    simpa only [mem_closedBall, ← e.dist_map x (e.symm c), e.apply_symm_apply] using hx
  have hfg : ContDiffOn ℝ ∞ (f ∘ L) V :=
    hf.comp L.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hcomp (x : ℂ) (hx : x ∈ V) : Laplacian.laplacian (f ∘ L) x =
      Laplacian.laplacian f (e x) := by
    have hd := L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hV.uniqueDiffOn
      (x := x) hx (i := 2) (by simp)
    change iteratedFDerivWithin ℝ 2 (f ∘ L) V x =
      (iteratedFDerivWithin ℝ 2 f U (e x)).compContinuousLinearMap (fun _ ↦ L) at hd
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
        (((hfg x hx).contDiffAt (hV.mem_nhds hx)).of_le (by simp)) hx,
      iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        (((hf _ hx).contDiffAt (hU.mem_nhds hx)).of_le (by simp)) hx] at hd
    let B := Complex.orthonormalBasisOneI
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ B,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (B.map e)]
    dsimp only
    rw [hd]
    apply Finset.sum_congr rfl
    intro i _
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    apply congrArg (iteratedFDeriv ℝ 2 f (e x))
    funext j
    fin_cases j <;> rfl
  have hsub := disk_submean_of_laplacian_ge hR hV hVball hfg (C := C) (fun x hx ↦ by
    rw [hcomp x (hVball (ball_subset_closedBall hx))]
    apply hΔ
    simpa only [mem_ball, ← e.dist_map x (e.symm c), e.apply_symm_apply] using hx)
  have he := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    f (ball c R)
  rw [e.preimage_ball] at he
  change f (e (e.symm c)) ≤ (∫ z in ball (e.symm c) R, f (e z)) / (π * R ^ 2) + _ at hsub
  rwa [e.apply_symm_apply, he] at hsub

end CriticalPoint
