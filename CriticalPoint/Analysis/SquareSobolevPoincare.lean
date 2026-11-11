module

public import CriticalPoint.Analysis.RectangleL1Poincare
public import CriticalPoint.Analysis.ChartL1Poincare
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-! The endpoint Sobolev–Poincaré inequality on a square. -/

public section
open MeasureTheory Set Filter
open scoped Topology
namespace CriticalPoint

/-- The centered square integral is bounded by four times the square of
the derivative's integral. The constant is independent of the side length. -/
theorem square_integral_sub_mean_sq_le {a b : ℝ} (hab : a < b)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    let S := Icc a b ×ˢ Icc a b
    let m := (∫ z in S, f z) / (b - a) ^ 2
    (∫ z in S, (f z - m) ^ 2) ≤ 4 * (∫ z in S, ‖fderiv ℝ f z‖) ^ 2 := by
  let I := Icc a b
  let S := I ×ˢ I
  let μ : Measure ℝ := volume.restrict I
  let l := b - a
  let D (z : ℝ × ℝ) := ‖fderiv ℝ f z‖
  let J := ∫ z in S, D z
  let m := (∫ z in S, f z) / l ^ 2
  let A (y : ℝ) := ∫ x in I, D (x,y)
  let B (x : ℝ) := ∫ y in I, D (x,y)
  have hl : 0 < l := sub_pos.mpr hab
  have hI : volume.real I = l := Real.volume_real_Icc_of_le hab.le
  have hS : volume.real S = l ^ 2 := by
    simp only [S, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      sq]
    exact congrArg₂ (· * ·) hI hI
  have hμ : μ.prod μ = (volume : Measure (ℝ × ℝ)).restrict S := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hsm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have ci (t : ℝ) : Integrable (fun _ : ℝ ↦ t) μ := continuous_const.integrableOn_Icc
  have hD : Continuous D := (hf.continuous_fderiv one_ne_zero).norm
  have hint : Integrable D (μ.prod μ) := hμ ▸ hD.continuousOn.integrableOn_compact hc
  have hA : Integrable A μ := hint.integral_prod_right
  have hB : Integrable B μ := hint.integral_prod_left
  have ha : (∫ y in I, A y) = J := by rw [← integral_prod_symm D hint, hμ]
  have hb : (∫ x in I, B x) = J := by rw [← integral_prod D hint, hμ]
  have hA' : IntegrableOn (fun w : ℝ × ℝ ↦ A w.2) S := by
    rw [IntegrableOn, ← hμ]
    simpa using (ci 1).mul_prod hA
  have hB' : IntegrableOn (fun w : ℝ × ℝ ↦ B w.1) S := by
    rw [IntegrableOn, ← hμ]
    simpa using hB.mul_prod (ci 1)
  have hAi : (∫ w in S, A w.2) = l * J := by
    simpa only [Measure.volume_eq_prod, one_mul, setIntegral_const, smul_eq_mul, mul_one, hI, ha]
      using setIntegral_prod_mul (μ := volume) (ν := volume) (fun _ : ℝ ↦ (1 : ℝ)) A I I
  have hBi : (∫ w in S, B w.1) = l * J := by
    simpa only [Measure.volume_eq_prod, mul_one, setIntegral_const, smul_eq_mul, hI, hb, mul_comm J l]
      using setIntegral_prod_mul (μ := volume) (ν := volume) B (fun _ : ℝ ↦ (1 : ℝ)) I I
  have ci' (t : ℝ) : IntegrableOn (fun _ : ℝ × ℝ ↦ t) S :=
    continuous_const.continuousOn.integrableOn_compact hc
  have point (z : ℝ × ℝ) (t : ℝ) (g : ℝ × ℝ → ℝ)
      (hg : IntegrableOn g S) (hgi : (∫ w in S, g w) = l * J)
      (hd : ∀ w ∈ S, |f z - f w| ≤ t + g w) : |f z - m| ≤ t + J / l := by
    have hi := (ci' (f z)).sub (hf.continuous.continuousOn.integrableOn_compact hc)
    have hi' : IntegrableOn (fun w ↦ |f z - f w|) S := hi.abs
    have hdiff : l ^ 2 * (f z - m) = ∫ w in S, f z - f w := by
      rw [integral_sub (ci' _) (hf.continuous.continuousOn.integrableOn_compact hc),
        setIntegral_const, hS, smul_eq_mul]
      dsimp only [m]
      field_simp
    have h := setIntegral_mono_on hi' ((ci' t).add hg) hsm hd
    simp only [Pi.add_apply] at h
    rw [integral_add (ci' t) hg, setIntegral_const, hS, smul_eq_mul, hgi] at h
    have hn := norm_integral_le_integral_norm (μ := volume.restrict S) (fun w ↦ f z - f w)
    simp only [Real.norm_eq_abs, ← hdiff, abs_mul, abs_of_nonneg (sq_nonneg l)] at hn
    apply le_of_mul_le_mul_left (a := l ^ 2) _ (sq_pos_of_pos hl)
    calc
      _ ≤ l ^ 2 * t + l * J := hn.trans h
      _ = _ := by field_simp
  let F (x : ℝ) := B x + J / l
  let G (y : ℝ) := A y + J / l
  have hF : Integrable F μ := hB.add (ci _)
  have hG : Integrable G μ := hA.add (ci _)
  have hFi : (∫ x in I, F x) = 2 * J := by
    dsimp only [F]
    rw [integral_add hB (ci _), hb, setIntegral_const, hI, smul_eq_mul]
    field_simp
    ring
  have hGi : (∫ y in I, G y) = 2 * J := by
    dsimp only [G]
    rw [integral_add hA (ci _), ha, setIntegral_const, hI, smul_eq_mul]
    field_simp
    ring
  change (∫ z in S, (f z - m) ^ 2) ≤ 4 * J ^ 2
  calc
    _ ≤ ∫ z in S, F z.1 * G z.2 := by
      apply setIntegral_mono_on ((hf.continuous.sub continuous_const).pow 2
        |>.continuousOn.integrableOn_compact hc) (by
          rw [IntegrableOn, ← hμ]
          exact hF.mul_prod hG) hsm
      intro z hz
      have hy := point z (A z.2) _ hB' hBi fun w hw ↦ rectangleL1_point_bound f hf z w hz hw
      have hx := point z (B z.1) _ hA' hAi fun w hw ↦ by
        rw [abs_sub_comm, add_comm]
        exact rectangleL1_point_bound f hf w z hw hz
      change (f z - m) ^ 2 ≤ F z.1 * G z.2
      rw [← sq_abs, sq]
      exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
    _ = _ := by
      change (∫ z in I ×ˢ I, F z.1 * G z.2) = _
      rw [Measure.volume_eq_prod, setIntegral_prod_mul, hFi, hGi]
      ring

/-- Square Sobolev–Poincaré in the Euclidean plane, for a scalar smooth
on an open neighborhood of the square. -/
theorem plane_square_integral_sub_mean_sq_le {a b : ℝ} (hab : a < b)
    {U : Set Plane} (hU : IsOpen U) (f : Plane → ℝ) (hf : ContDiffOn ℝ 1 f U)
    (hsub : rectangleToPlane '' (Icc a b ×ˢ Icc a b) ⊆ U) :
    let S := rectangleToPlane '' (Icc a b ×ˢ Icc a b)
    let m := (∫ z in S, f z) / (b - a) ^ 2
    (∫ z in S, (f z - m) ^ 2) ≤
      4 * (‖rectangleToPlane.toContinuousLinearMap‖ * ∫ z in S, ‖fderiv ℝ f z‖) ^ 2 := by
  let Q := Icc a b ×ˢ Icc a b
  let S := rectangleToPlane '' Q
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hS : IsCompact S := hQ.image rectangleToPlane.continuous
  obtain ⟨W, hW, hSW, hWU⟩ := hS.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hsub)
  obtain ⟨V, hV, hSV, hVW⟩ := hS.exists_isOpen_closure_subset (hW.mem_nhdsSet.mpr hSW)
  obtain ⟨χ, hχ, _, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) hW isClosed_closure hVW
  let F (x : Plane) := χ x * f x
  have hF : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hxW : x ∈ closure W := by simpa only [tsupport, hsupp] using hx
      exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hWU hxW)))
    · apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : Plane ↦ (0 : ℝ)) x).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
      simp only [F, hz, Pi.zero_apply, zero_mul]
  have heq (x : Plane) (hx : x ∈ S) : F =ᶠ[𝓝 x] f := by
    filter_upwards [hV.mem_nhds (hSV hx)] with z hz
    simp only [F, (hone z).mp (subset_closure hz), one_mul]
  let e := rectangleToPlane
  let g := F ∘ e
  have hg : ContDiff ℝ 1 g := hF.comp e.contDiff
  have hchange (h : Plane → ℝ) : (∫ x in S, h x) = ∫ z in Q, h (e z) :=
    rectangleToPlane_measurePreserving.setIntegral_image_emb e.toHomeomorph.measurableEmbedding h Q
  let m := (∫ x in S, f x) / (b - a)^2
  have hm : m = (∫ z in Q, g z) / (b - a)^2 := by
    dsimp only [m]
    rw [hchange]
    congr 1
    exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
      (fun z hz ↦ (heq (e z) ⟨z, hz, rfl⟩).self_of_nhds.symm)
  have hnorm : ContinuousOn (fun x ↦ ‖fderiv ℝ f x‖) S := by
    intro z hz
    exact ((hf.contDiffAt (hU.mem_nhds (hsub hz))).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  have hd : (∫ z in Q, ‖fderiv ℝ g z‖) ≤
      ‖e.toContinuousLinearMap‖ * ∫ z in S, ‖fderiv ℝ f z‖ := by
    rw [hchange, ← integral_const_mul]
    apply setIntegral_mono_on ((hg.continuous_fderiv one_ne_zero).norm.continuousOn.integrableOn_compact hQ)
      (((hnorm.comp e.continuous.continuousOn (fun z hz ↦ ⟨z, hz, rfl⟩)).integrableOn_compact hQ).const_mul _)
      (measurableSet_Icc.prod measurableSet_Icc)
    intro z hz
    rw [show fderiv ℝ g z = (fderiv ℝ F (e z)).comp e.toContinuousLinearMap from
      (((hF.differentiable one_ne_zero (e z)).hasFDerivAt).comp z e.hasFDerivAt).fderiv,
      (heq (e z) ⟨z, hz, rfl⟩).fderiv_eq, mul_comm]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  change (∫ x in S, (f x - m)^2) ≤ _
  rw [hchange]
  calc
    _ = ∫ z in Q, (g z - m)^2 := setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
      (fun z hz ↦ by rw [show g z = f (e z) from (heq _ ⟨z,hz,rfl⟩).self_of_nhds])
    _ ≤ 4 * (∫ z in Q, ‖fderiv ℝ g z‖)^2 := hm ▸ square_integral_sub_mean_sq_le hab g hg
    _ ≤ _ := by gcongr

end CriticalPoint
