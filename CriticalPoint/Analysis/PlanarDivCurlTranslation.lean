module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic

/-! A translation estimate for the row determinants in Proposition A.13. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace CriticalPoint

private abbrev dir (v : ℂ) (u : ℂ → ℝ) (x : ℂ) := fderiv ℝ u x v

private theorem dir_cont {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (v : ℂ) :
    Continuous (dir v u) := (hu.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem hasDerivAt_pair_shift {p a : ℂ → ℝ} (hp : Continuous p)
    (hpc : HasCompactSupport p) (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (h : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ x, p x * a (x + s • h))
      (∫ x, p x * dir h a (x + t • h)) t := by
  obtain ⟨C,hC⟩ := (hac.fderiv_apply ℝ h).exists_bound_of_continuous (dir_cont ha h)
  let F (s : ℝ) (x : ℂ) := p x * a (x + s • h)
  let D (s : ℝ) (x : ℂ) := p x * dir h a (x + s • h)
  have hc (s : ℝ) : Continuous (F s) := hp.mul (ha.continuous.comp (continuous_id.add continuous_const))
  have hd (s : ℝ) : Continuous (D s) := hp.mul ((dir_cont ha h).comp
    (continuous_id.add continuous_const))
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
    (F := F) (F' := D) (bound := fun x ↦ ‖p x‖ * C) (.of_forall fun s ↦ (hc s).aestronglyMeasurable)
    ((hc t).integrable_of_hasCompactSupport hpc.mul_right) (hd t).aestronglyMeasurable
    (.of_forall fun x s _ ↦ ?_) ((hp.integrable_of_hasCompactSupport hpc).norm.mul_const C)
    (.of_forall fun x s _ ↦ ?_)).2
  · exact (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  · have hl : HasDerivAt (fun v : ℝ ↦ x + v • h) h s := by
      simpa only [Pi.add_def, id_eq, zero_add, one_smul] using ((hasDerivAt_const s x).add ((hasDerivAt_id s).smul_const h))
    exact (((ha.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hl).const_mul (p x))

private theorem ibp {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (d : ℂ) :
    (∫ x, f x * dir d g x) = -(∫ x, dir d f x * g x) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (((dir_cont hf d).mul hg.continuous).integrable_of_hasCompactSupport
      (hfc.fderiv_apply ℝ d).mul_right)
    ((hf.continuous.mul (dir_cont hg d)).integrable_of_hasCompactSupport hfc.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right)
    (fun x _ ↦ hf.differentiable (by simp) x) (fun x _ ↦ hg.differentiable (by simp) x)

private theorem dir_split (v : ℂ) (g : ℂ → ℝ) (x : ℂ) :
    dir v g x = v.re * dir 1 g x + v.im * dir Complex.I g x := by
  have he : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp
  change fderiv ℝ g x v = _
  calc
    _ = (fderiv ℝ g x) (v.re • 1 + v.im • Complex.I) := congrArg _ he.symm
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

/-- The determinant pairing changes by at most the translation length times the
entry bound and the sum of the two row divergence masses. -/
theorem abs_integral_det_translate_sub_le {p q a b : ℂ → ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpc : HasCompactSupport p) (hqc : HasCompactSupport q)
    (hac : HasCompactSupport a) (hbc : HasCompactSupport b)
    {B : ℝ} (hB : ∀ x, |p x| ≤ B ∧ |q x| ≤ B ∧ |a x| ≤ B ∧ |b x| ≤ B) (h : ℂ) :
    |(∫ x, p x * b (x + h) - q x * a (x + h)) - (∫ x, p x * b x - q x * a x)| ≤
      2 * B * ‖h‖ * ((∫ x, |fderiv ℝ p x 1 + fderiv ℝ q x Complex.I|) +
        (∫ x, |fderiv ℝ a x 1 + fderiv ℝ b x Complex.I|)) := by
  let F (t : ℝ) := ∫ x, p x * b (x + t • h) - q x * a (x + t • h)
  let dP (x : ℂ) := dir 1 p x + dir Complex.I q x
  let dQ (x : ℂ) := dir 1 a x + dir Complex.I b x
  have hdPi : Integrable dP := ((dir_cont hp 1).add (dir_cont hq Complex.I)).integrable_of_hasCompactSupport
    ((hpc.fderiv_apply ℝ 1).add (hqc.fderiv_apply ℝ Complex.I))
  have hdQi : Integrable dQ := ((dir_cont ha 1).add (dir_cont hb Complex.I)).integrable_of_hasCompactSupport
    ((hac.fderiv_apply ℝ 1).add (hbc.fderiv_apply ℝ Complex.I))
  have hdf (t : ℝ) : HasDerivAt F
      ((∫ x, p x * dir h b (x + t • h)) - ∫ x, q x * dir h a (x + t • h)) t := by
    have H := (hasDerivAt_pair_shift hp.continuous hpc hb hbc h t).sub
      (hasDerivAt_pair_shift hq.continuous hqc ha hac h t)
    apply H.congr_of_eventuallyEq
    filter_upwards with s
    exact integral_sub ((hp.continuous.mul (hb.continuous.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport hpc.mul_right)
      ((hq.continuous.mul (ha.continuous.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport hqc.mul_right)
  have hf : Differentiable ℝ F := fun t ↦ (hdf t).differentiableAt
  obtain ⟨t, _, he⟩ := exists_deriv_eq_slope F (zero_lt_one) hf.continuous.continuousOn hf.differentiableOn
  simp only [sub_zero, div_one] at he
  let s (x : ℂ) := x + t • h
  let Z (x : ℂ) := h.re * b (s x) - h.im * a (s x)
  let W (x : ℂ) := h.im * p x - h.re * q x
  have hs : ContDiff ℝ ∞ s := contDiff_id.add contDiff_const
  have hZ : ContDiff ℝ ∞ Z := (contDiff_const.mul (hb.comp hs)).sub
    (contDiff_const.mul (ha.comp hs))
  have DZ (d x : ℂ) : dir d Z x = h.re * dir d b (s x) - h.im * dir d a (s x) := by
    have hsf (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g) : fderiv ℝ (g ∘ s) x = fderiv ℝ g (s x) := by
      have hh := (hg.differentiable (by simp) (s x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const (t • h))
      simpa using hh.fderiv
    change (fderiv ℝ (fun x ↦ h.re * (b ∘ s) x - h.im * (a ∘ s) x) x) d = _
    rw [fderiv_fun_sub ((hb.comp hs).differentiable (by simp) x |>.const_mul _)
      ((ha.comp hs).differentiable (by simp) x |>.const_mul _),
      fderiv_const_mul ((hb.comp hs).differentiable (by simp) x),
      fderiv_const_mul ((ha.comp hs).differentiable (by simp) x), hsf _ hb, hsf _ ha]
    rfl
  have heq (x : ℂ) : p x * dir h b (s x) - q x * dir h a (s x) =
      p x * dir 1 Z x + q x * dir Complex.I Z x + W x * dQ (s x) := by
    rw [dir_split h b, dir_split h a, DZ, DZ]
    dsimp only [W,dQ]
    ring
  have hP (v : ℂ → ℝ) (hv : Continuous v) : Integrable (fun x ↦ p x * v x) :=
    (hp.continuous.mul hv).integrable_of_hasCompactSupport hpc.mul_right
  have hQ (v : ℂ → ℝ) (hv : Continuous v) : Integrable (fun x ↦ q x * v x) :=
    (hq.continuous.mul hv).integrable_of_hasCompactSupport hqc.mul_right
  have hW : Continuous W := (continuous_const.mul hp.continuous).sub (continuous_const.mul hq.continuous)
  have hWc : HasCompactSupport W := hpc.mul_left.sub hqc.mul_left
  have hDQc : Continuous dQ := (dir_cont ha _).add (dir_cont hb _)
  have hWQ : Integrable (fun x ↦ W x * dQ (s x)) :=
    (hW.mul (hDQc.comp hs.continuous)).integrable_of_hasCompactSupport hWc.mul_right
  have hZ1 : Integrable (fun x ↦ dir 1 p x * Z x) :=
    ((dir_cont hp _).mul hZ.continuous).integrable_of_hasCompactSupport (hpc.fderiv_apply ℝ _).mul_right
  have hZ2 : Integrable (fun x ↦ dir Complex.I q x * Z x) :=
    ((dir_cont hq _).mul hZ.continuous).integrable_of_hasCompactSupport (hqc.fderiv_apply ℝ _).mul_right
  have hdiv : deriv F t = -(∫ x, dP x * Z x) + ∫ x, W x * dQ (s x) := by
    have hderint : deriv F t =
        (∫ x, p x * dir h b (s x)) - ∫ x, q x * dir h a (s x) := by
      simpa only [s, Function.comp_def] using (hdf t).deriv
    have hpB : Integrable (fun x ↦ p x * dir h b (s x)) :=
      hP _ ((dir_cont hb h).comp hs.continuous)
    have hqA : Integrable (fun x ↦ q x * dir h a (s x)) :=
      hQ _ ((dir_cont ha h).comp hs.continuous)
    rw [hderint, ← integral_sub hpB hqA]
    change (∫ x, p x * dir h b (s x) - q x * dir h a (s x)) = _
    simp_rw [heq]
    have Hsum : Integrable (fun x ↦ p x * dir 1 Z x + q x * dir Complex.I Z x) := by
      simpa only [Pi.add_def] using (hP _ (dir_cont hZ 1)).add (hQ _ (dir_cont hZ Complex.I))
    rw [integral_add Hsum hWQ,
      integral_add (hP _ (dir_cont hZ 1)) (hQ _ (dir_cont hZ Complex.I)),
      ibp hp hpc hZ, ibp hq hqc hZ, ← neg_add, ← integral_add hZ1 hZ2]
    simp only [dP, add_mul]
  let L := 2 * B * ‖h‖
  have hbound {u v c d : ℝ} (hu : |u| ≤ ‖h‖) (hv : |v| ≤ ‖h‖)
      (hc : |c| ≤ B) (hd : |d| ≤ B) : |u*c-v*d| ≤ L := by
    have hm := abs_sub (u*c) (v*d)
    rw [abs_mul,abs_mul] at hm
    refine hm.trans ?_
    calc
      _ ≤ ‖h‖ * B + ‖h‖ * B := add_le_add (mul_le_mul hu hc (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hv hd (abs_nonneg _) (norm_nonneg _))
      _ = _ := by dsimp [L]; ring
  have hz (x : ℂ) : |Z x| ≤ L := hbound (Complex.abs_re_le_norm h) (Complex.abs_im_le_norm h)
    (hB _).2.2.2 (hB _).2.2.1
  have hw (x : ℂ) : |W x| ≤ L := hbound (Complex.abs_im_le_norm h) (Complex.abs_re_le_norm h)
    (hB _).1 (hB _).2.1
  have hi {u v : ℂ → ℝ} (hu : Integrable u) (huv : Integrable (fun x ↦ u x * v x))
      (hv : ∀ x, |v x| ≤ L) : |∫ x, u x * v x| ≤ L * ∫ x, |u x| := by
    calc
      _ ≤ ∫ x, ‖u x * v x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, L * ‖u x‖ := integral_mono huv.norm (hu.norm.const_mul _) fun x ↦ by
        rw [norm_mul, mul_comm L]
        exact mul_le_mul_of_nonneg_left (hv x) (norm_nonneg _)
      _ = _ := integral_const_mul ..
  have hZP : Integrable (fun x ↦ dP x * Z x) := by
    simpa only [dP,add_mul, Pi.add_def] using hZ1.add hZ2
  have hds := (measurePreserving_add_right (volume : Measure ℂ) (t • h))
  have h1 := hi hdPi hZP hz
  have h2 := hi (hds.integrable_comp_of_integrable hdQi)
    (by simpa only [s, Function.comp_def, mul_comm] using hWQ : Integrable (fun x ↦ (dQ ∘ s) x * W x)) hw
  change |∫ x, dQ (x + t • h) * W x| ≤ L * ∫ x, |dQ (x + t • h)| at h2
  rw [integral_add_right_eq_self (fun x ↦ |dQ x|) (t • h)] at h2
  have e : F 1 - F 0 = (∫ x, p x * b (x + h) - q x * a (x + h)) -
      (∫ x, p x * b x - q x * a x) := by simp [F]
  rw [← e, ← he, hdiv]
  apply (abs_add_le ..).trans
  rw [abs_neg]
  simp_rw [mul_comm (W _) (dQ _)]
  exact (add_le_add h1 h2).trans_eq (mul_add ..).symm

end CriticalPoint
