module

public import CriticalPoint.Analysis.WeakGradientChartChange
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

/-!
# Local truncated weak-gradient energy under a smooth chart change

A genuine integrable scalar/weak-gradient pair on the source of a smooth planar
open partial homeomorphism, with smooth inverse, transports to its actual target.
Assume local L3/2 membership and an O(m) squared-gradient estimate on strict
integer scalar sublevels in each source disk whose closure stays in the source.
After composition with the inverse chart and addition of a smooth scalar, every
compact smooth test satisfies the genuine weak gradient identity with integrable
pairings. On each relatively compact target disk the resulting scalar and gradient
are L3/2 and L1 and obey an integrable O(m) strict-sublevel squared-gradient bound.

The transformed gradient is `(D e.symm).adjoint (G ∘ e.symm)`, plus the Riesz
gradient of the smooth shift. By the adjoint identity this is exactly the Riesz
representative of the original gradient covector composed with the actual inverse
derivative. All derivatives, norms and measures are the native real planar ones.
This is a chart-transition lemma; the surface, smooth metric, Levi-Civita operators
and Riemannian volume in its geometric consumers retain their original definitions.

Finite-cover induction first extends the source disk estimates to compact sets.
The inverse image of a target closed disk is compact in the true source. Bound
`|det D e|` and the inverse derivative there, and apply Mathlib's genuine Lebesgue
change-of-variables formulas to both integrability and the energy integral. The
same Jacobian bound transports finite-exponent Lp membership. For AE-measurable
weak data, use a measurable scalar representative inside the proof; differentiable
maps send null sets to null sets, so the final sublevels are those of the original
scalar. `weak_gradient_comp_openPartialHomeomorph` supplies the weak identity.

The smooth-shift argument from `TruncatedEnergySmoothShift` is adapted to these
local inputs: choose an integer k above a compact bound for the shift, include
its level m in the original level m+k, and use the squared-norm sum inequality
and finite smooth-gradient energy. Since m is a positive integer, the result is
again bounded by a fixed constant times m.

Source: Gu--Yau, `critical-points.pdf`, §5.1 (p16), the change to isothermal
coordinates, and the truncated-energy step in Theorem 5.4 (pp18--19). This module
provides the local L3/2 energy transport needed for that step; the original
sequence estimates and the smooth-disk conclusion are proved in their own modules.
-/

public section

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CriticalPoint

private theorem chartEnergy_jacobian_continuousOn (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) :
    ContinuousOn (fun x ↦ |(fderiv ℝ e x).det|) e.source :=
  (ContinuousLinearMap.continuous_det.comp_continuousOn
    (he.continuousOn_fderiv_of_isOpen e.open_source (by simp))).abs

private theorem chartEnergy_integrable_comp {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e : OpenPartialHomeomorph ℂ ℂ) (he : ContDiffOn ℝ ∞ e e.source)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ e.source)
    {f : ℂ → F} (hf : IntegrableOn f K volume) :
    IntegrableOn (fun y ↦ f (e.symm y)) (e '' K) volume := by
  apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hK.measurableSet
    (fun x hx ↦ ((he.contDiffAt (e.open_source.mem_nhds (hKU hx))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) (e.injOn.mono hKU) _).mpr
  apply (hf.continuousOn_smul ((chartEnergy_jacobian_continuousOn e he).mono hKU) hK).congr
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [e.left_inv (hKU hx)]

private theorem chartEnergy_memLp_comp {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e : OpenPartialHomeomorph ℂ ℂ) (he : ContDiffOn ℝ ∞ e e.source)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ e.source)
    {f : ℂ → F} {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    (hf : MemLp f p (volume.restrict K)) :
    MemLp (fun y ↦ f (e.symm y)) p (volume.restrict (e '' K)) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  have hm := (chartEnergy_integrable_comp e he hK hKU (hf.integrable hp)).aestronglyMeasurable
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hptop hm).mpr
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK.measurableSet
    (fun x hx ↦ ((he.contDiffAt (e.open_source.mem_nhds (hKU hx))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) (e.injOn.mono hKU)]
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    ((chartEnergy_jacobian_continuousOn e he).mono hKU)
  apply lt_of_le_of_lt (lintegral_mono_ae ?_)
    (show (∫⁻ x in K, ENNReal.ofReal A * ‖f x‖ₑ ^ p.toReal) < ⊤ from ?_)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [e.left_inv (hKU hx)]
    gcongr
    simpa only [Real.norm_eq_abs, abs_abs] using hA x hx
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hptop hf.eLpNorm_lt_top)

private theorem chartEnergy_adjoint_memLp
    {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {e : ℂ → ℂ} (he : ContDiffOn ℝ ∞ e U) {G : ℂ → ℂ} {p : ℝ≥0∞}
    (hG : MemLp G p (volume.restrict K)) :
    MemLp (fun y ↦ (fderiv ℝ e y).adjoint (G y)) p (volume.restrict K) := by
  have hD : ContinuousOn (fun y ↦ (fderiv ℝ e y).adjoint) K :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      ((he.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hD
  apply hG.of_le_mul ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((hD.aestronglyMeasurable hK.measurableSet).prodMk hG.aestronglyMeasurable))
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  exact ((fderiv ℝ e y).adjoint.le_opNorm (G y)).trans
    (mul_le_mul_of_nonneg_right (hB y hy) (norm_nonneg _))

private theorem chartEnergy_comp_sublevels_measurable
    (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ e.source)
    {u : ℂ → ℝ} {G : ℂ → ℂ} (hu : Measurable u)
    (hG : AEStronglyMeasurable G (volume.restrict K))
    (hE : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (K ∩ {x | |u x| < (m : ℝ)}) volume ∧
      (∫ x in K ∩ {x | |u x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      IntegrableOn (fun y ↦ ‖(fderiv ℝ e.symm y).adjoint (G (e.symm y))‖ ^ 2)
        (e '' K ∩ {y | |u (e.symm y)| < (m : ℝ)}) volume ∧
      (∫ y in e '' K ∩ {y | |u (e.symm y)| < (m : ℝ)},
        ‖(fderiv ℝ e.symm y).adjoint (G (e.symm y))‖ ^ 2) ≤ C * (m : ℝ) := by
  let J : ℂ → ℝ := fun x ↦ |(fderiv ℝ e x).det|
  let L : ℂ → (ℂ →L[ℝ] ℂ) := fun x ↦ (fderiv ℝ e.symm (e x)).adjoint
  have hJ : ContinuousOn J K := (chartEnergy_jacobian_continuousOn e he).mono hKU
  have hL : ContinuousOn L K :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (hes.continuousOn_fderiv_of_isOpen e.open_target (by simp))).comp
      (e.continuousOn.mono hKU) (fun _ hx ↦ e.map_source (hKU hx))
  obtain ⟨A₀, hA₀⟩ := hK.exists_bound_of_continuousOn hJ
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hL
  let A := max A₀ 0
  let B := max B₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  have hJbound (x : ℂ) (hx : x ∈ K) : J x ≤ A := by
    exact (le_abs_self _).trans ((hA₀ x hx).trans (le_max_left _ _))
  have hLbound (x : ℂ) (hx : x ∈ K) : ‖L x (G x)‖ ≤ B * ‖G x‖ :=
    ((L x).le_opNorm (G x)).trans
      (mul_le_mul_of_nonneg_right ((hB₀ x hx).trans (le_max_left _ _)) (norm_nonneg _))
  have hbound (x : ℂ) (hx : x ∈ K) :
      J x * ‖L x (G x)‖ ^ 2 ≤ (A * B ^ 2) * ‖G x‖ ^ 2 := by
    calc
      _ ≤ A * (B * ‖G x‖) ^ 2 :=
        mul_le_mul (hJbound x hx)
          (pow_le_pow_left₀ (norm_nonneg _) (hLbound x hx) 2) (sq_nonneg _) hA
      _ = _ := by ring
  obtain ⟨C, hC, hE⟩ := hE
  refine ⟨A * B ^ 2 * C, by positivity, fun m hm ↦ ?_⟩
  let S := K ∩ {x | |u x| < (m : ℝ)}
  have hSK : S ⊆ K := inter_subset_left
  have hSU : S ⊆ e.source := hSK.trans hKU
  have hS : MeasurableSet S := hK.measurableSet.inter ((continuous_abs.measurable.comp hu) measurableSet_Iio)
  have himage : e '' S = e '' K ∩ {y | |u (e.symm y)| < (m : ℝ)} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxK, hxu⟩, rfl⟩
      refine ⟨⟨x, hxK, rfl⟩, ?_⟩
      simpa only [mem_ofPred_eq, e.left_inv (hKU hxK)] using hxu
    · rintro ⟨⟨x, hxK, rfl⟩, hxu⟩
      refine ⟨x, ⟨hxK, ?_⟩, rfl⟩
      simpa only [mem_ofPred_eq, e.left_inv (hKU hxK)] using hxu
  have hDF (x : ℂ) (hx : x ∈ S) : HasFDerivWithinAt e (fderiv ℝ e x) S x :=
    ((he.contDiffAt (e.open_source.mem_nhds (hSU hx))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hLG : AEStronglyMeasurable (fun x ↦ L x (G x)) (volume.restrict S) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (((hL.mono hSK).aestronglyMeasurable hS).prodMk
        (hG.mono_measure (Measure.restrict_mono hSK le_rfl)))
  have hmeas : AEStronglyMeasurable (fun x ↦ J x * ‖L x (G x)‖ ^ 2)
      (volume.restrict S) :=
    ((hJ.mono hSK).aestronglyMeasurable hS).mul (hLG.norm.pow 2)
  have hI : IntegrableOn (fun x ↦ J x * ‖L x (G x)‖ ^ 2) S volume := by
    apply ((hE m hm).1.const_mul (A * B ^ 2)).mono' hmeas
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    exact hbound x (hSK hx)
  have heq : (fun x ↦ J x * ‖L x (G x)‖ ^ 2) =ᵐ[volume.restrict S]
      (fun x ↦ |(fderiv ℝ e x).det| •
        ‖(fderiv ℝ e.symm (e x)).adjoint (G (e.symm (e x)))‖ ^ 2) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    simp only [e.left_inv (hSU hx), J, L, smul_eq_mul]
  rw [← himage]
  refine ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hDF
    (e.injOn.mono hSU) _).mpr (hI.congr heq), ?_⟩
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hDF (e.injOn.mono hSU),
    ← integral_congr_ae heq]
  calc
    (∫ x in S, J x * ‖L x (G x)‖ ^ 2) ≤ ∫ x in S, (A * B ^ 2) * ‖G x‖ ^ 2 := by
      apply integral_mono_ae hI ((hE m hm).1.const_mul _)
      filter_upwards [ae_restrict_mem hS] with x hx
      exact hbound x (hSK hx)
    _ = (A * B ^ 2) * ∫ x in S, ‖G x‖ ^ 2 := integral_const_mul _ _
    _ ≤ (A * B ^ 2) * (C * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (hE m hm).2 (mul_nonneg hA (sq_nonneg _))
    _ = _ := by ring

private theorem chartEnergy_ae_comp
    (e : OpenPartialHomeomorph ℂ ℂ) (he : ContDiffOn ℝ ∞ e e.source)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ e.source)
    {u v : ℂ → ℝ} (huv : u =ᵐ[volume.restrict K] v) :
    (fun y ↦ u (e.symm y)) =ᵐ[volume.restrict (e '' K)] (fun y ↦ v (e.symm y)) := by
  have hzero : volume {x | x ∈ K ∧ u x ≠ v x} = 0 := by
    simpa only [not_imp] using ae_iff.mp ((ae_restrict_iff' hK.measurableSet).mp huv)
  have himage : volume (e '' {x | x ∈ K ∧ u x ≠ v x}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((he.differentiableOn (by simp)).mono (fun _ hx ↦ hKU hx.1)) hzero
  apply (ae_restrict_iff' (hK.image_of_continuousOn (e.continuousOn.mono hKU)).measurableSet).mpr
  apply ae_iff.mpr
  apply measure_mono_null _ himage
  rintro y hy
  simp only [mem_ofPred_eq, not_imp] at hy
  obtain ⟨x, hx, rfl⟩ := hy.1
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  simpa only [e.left_inv (hKU hx)] using hy.2

private theorem chartEnergy_comp_sublevels
    (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ e.source)
    {u : ℂ → ℝ} {G : ℂ → ℂ} (hu : AEStronglyMeasurable u (volume.restrict K))
    (hG : AEStronglyMeasurable G (volume.restrict K))
    (hE : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (K ∩ {x | |u x| < (m : ℝ)}) volume ∧
      (∫ x in K ∩ {x | |u x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      IntegrableOn (fun y ↦ ‖(fderiv ℝ e.symm y).adjoint (G (e.symm y))‖ ^ 2)
        (e '' K ∩ {y | |u (e.symm y)| < (m : ℝ)}) volume ∧
      (∫ y in e '' K ∩ {y | |u (e.symm y)| < (m : ℝ)},
        ‖(fderiv ℝ e.symm y).adjoint (G (e.symm y))‖ ^ 2) ≤ C * (m : ℝ) := by
  let v := hu.mk u
  have hv : Measurable v := hu.stronglyMeasurable_mk.measurable
  have huv : u =ᵐ[volume.restrict K] v := hu.ae_eq_mk
  have hsets (m : ℕ) : (K ∩ {x | |u x| < (m : ℝ)}) =ᵐ[volume]
      (K ∩ {x | |v x| < (m : ℝ)}) := by
    filter_upwards [(ae_restrict_iff' hK.measurableSet).mp huv] with x hx
    by_cases hxK : x ∈ K
    · simp only [mem_inter_iff, mem_ofPred_eq, hxK, hx hxK]
    · simp only [mem_inter_iff, hxK, false_and]
  have hEv : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (K ∩ {x | |v x| < (m : ℝ)}) volume ∧
      (∫ x in K ∩ {x | |v x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ) := by
    obtain ⟨C, hC, hE⟩ := hE
    refine ⟨C, hC, fun m hm ↦ ?_⟩
    rw [← integrableOn_congr_set_ae (hsets m), ← setIntegral_congr_set (hsets m)]
    exact hE m hm
  obtain ⟨C, hC, hE'⟩ := chartEnergy_comp_sublevels_measurable e he hes hK hKU hv hG hEv
  refine ⟨C, hC, fun m hm ↦ ?_⟩
  have htarget := chartEnergy_ae_comp e he hK hKU huv
  have hKi := (hK.image_of_continuousOn (e.continuousOn.mono hKU)).measurableSet
  have hsets' : (e '' K ∩ {y | |u (e.symm y)| < (m : ℝ)}) =ᵐ[volume]
      (e '' K ∩ {y | |v (e.symm y)| < (m : ℝ)}) := by
    filter_upwards [(ae_restrict_iff' hKi).mp htarget] with y hy
    by_cases hyK : y ∈ e '' K
    · simp only [mem_inter_iff, mem_ofPred_eq, hyK, hy hyK]
    · simp only [mem_inter_iff, hyK, false_and]
  rw [integrableOn_congr_set_ae hsets', setIntegral_congr_set hsets']
  exact hE' m hm

private theorem chartEnergy_shift_weak_gradient
    {Ω : TopologicalSpace.Opens ℂ} {σ : ℂ → ℝ}
    (hσ : ContDiffOn ℝ ∞ σ (Ω : Set ℂ)) :
    ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      Integrable (fun x ↦ σ x * fderiv ℝ (ψ : ℂ → ℝ) x v) volume ∧
      Integrable (fun x ↦ inner ℝ ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ x)) v * ψ x) volume ∧
      (∫ x in (Ω : Set ℂ), σ x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ),
          inner ℝ ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ x)) v * ψ x) := by
  intro v ψ
  have hD : ContinuousOn (fderiv ℝ σ) (Ω : Set ℂ) :=
    hσ.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)
  have hprod (a b : ℂ → ℝ) (ha : ContinuousOn a (Ω : Set ℂ)) (hb : Continuous b)
      (hbs : tsupport b ⊆ (Ω : Set ℂ)) (hbk : HasCompactSupport b) :
      Integrable (fun x ↦ a x * b x) volume := by
    have hs : tsupport (fun x ↦ a x * b x) ⊆ tsupport b := tsupport_mul_subset_right
    have hc : Continuous (fun x ↦ a x * b x) :=
      (ha.mul hb.continuousOn).continuous_of_tsupport_subset Ω.isOpen (hs.trans hbs)
    exact hc.integrable_of_hasCompactSupport (hbk.mul_left)
  have htestD : Continuous (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) :=
    (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have htestDs : tsupport (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) ⊆ tsupport (ψ : ℂ → ℝ) :=
    tsupport_fderiv_apply_subset ℝ _
  have htestDk : HasCompactSupport (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) :=
    ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) htestDs
  have hL := hprod σ _ hσ.continuousOn htestD (htestDs.trans ψ.tsupport_subset) htestDk
  have hR := hprod (fun x ↦ fderiv ℝ σ x v) _
    (hD.clm_apply continuousOn_const) ψ.contDiff.continuous ψ.tsupport_subset ψ.hasCompactSupport
  have hM := hprod σ (ψ : ℂ → ℝ) hσ.continuousOn ψ.contDiff.continuous
    ψ.tsupport_subset ψ.hasCompactSupport
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hR hL hM
    (fun x hx ↦ (hσ.contDiffAt (Ω.isOpen.mem_nhds (ψ.tsupport_subset hx))).differentiableAt (by simp))
    (fun x _ ↦ ψ.contDiff.differentiable (by simp) x)
  have hset (a : ℂ → ℝ) (hs : tsupport a ⊆ tsupport (ψ : ℂ → ℝ)) :
      (∫ x in (Ω : Set ℂ), a x) = ∫ x, a x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (ψ.tsupport_subset (hs h)))
  refine ⟨hL, by simpa only [InnerProductSpace.toDual_symm_apply] using hR, ?_⟩
  rw [hset _ ((tsupport_mul_subset_right).trans htestDs),
    hset _ tsupport_mul_subset_right]
  simpa only [InnerProductSpace.toDual_symm_apply] using h

private theorem chartEnergy_shift_local_energy
    {Ω : TopologicalSpace.Opens ℂ} {f σ : ℂ → ℝ} {G H : ℂ → ℂ}
    (c : ℂ) (r : ℝ)
    (hGm : AEStronglyMeasurable G (volume.restrict (ball c r)))
    (hσ : ContinuousOn σ (Ω : Set ℂ)) (hH : ContinuousOn H (Ω : Set ℂ))
    {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball c r ∩ {x | |f x| < (m : ℝ)}) volume ∧
      (∫ x in ball c r ∩ {x | |f x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ))
    (hclosed : closedBall c r ⊆ (Ω : Set ℂ)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x + H x‖ ^ 2)
        (ball c r ∩ {x | |f x + σ x| < (m : ℝ)}) volume ∧
      (∫ x in ball c r ∩ {x | |f x + σ x| < (m : ℝ)}, ‖G x + H x‖ ^ 2) ≤ C' * (m : ℝ) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn (hσ.mono hclosed)
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have hK : IntegrableOn (fun x ↦ ‖H x‖ ^ 2) (closedBall c r) volume :=
    ((hH.mono hclosed).norm.pow 2).integrableOn_compact (isCompact_closedBall c r)
  let A : ℝ := ∫ x in closedBall c r, ‖H x‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨2 * C * (k + 1 : ℝ) + 2 * A, by positivity, ?_⟩
  intro m hm
  let S : Set ℂ := ball c r ∩ {x | |f x + σ x| < (m : ℝ)}
  have hSball : S ⊆ closedBall c r := inter_subset_left.trans ball_subset_closedBall
  have hSlevel : S ⊆ ball c r ∩ {x | |f x| < ((m + k : ℕ) : ℝ)} := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hx' : |f x + σ x| < (m : ℝ) := hx.2
    have hσB : |σ x| ≤ B := hB x (hSball hx)
    have htri : |f x| ≤ |f x + σ x| + |σ x| := by
      simpa only [add_neg_cancel_right, Real.norm_eq_abs, norm_neg] using
        norm_add_le (f x + σ x) (-σ x)
    change |f x| < ((m + k : ℕ) : ℝ)
    push_cast
    linarith
  have hL := (hE (m + k) (by omega)).1.mono_set hSlevel
  have hR := hK.mono_set hSball
  have hHm : AEStronglyMeasurable H (volume.restrict S) :=
    ((hH.mono hclosed).aestronglyMeasurable isClosed_closedBall.measurableSet).mono_measure
      (Measure.restrict_mono hSball le_rfl)
  have hsum : IntegrableOn (fun x ↦ ‖G x + H x‖ ^ 2) S volume := by
    apply ((hL.const_mul 2).add (hR.const_mul 2)).mono'
      (((hGm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).add hHm).norm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖G x + H x‖ ^ 2 ≤ 2 * ‖G x‖ ^ 2 + 2 * ‖H x‖ ^ 2
    have h := pow_le_pow_left₀ (norm_nonneg (G x + H x)) (norm_add_le (G x) (H x)) 2
    nlinarith [sq_nonneg (‖G x‖ - ‖H x‖)]
  refine ⟨hsum, ?_⟩
  calc
    (∫ x in S, ‖G x + H x‖ ^ 2) ≤ ∫ x in S, 2 * ‖G x‖ ^ 2 + 2 * ‖H x‖ ^ 2 := by
      apply integral_mono_ae hsum ((hL.const_mul 2).add (hR.const_mul 2))
      filter_upwards [] with x
      change ‖G x + H x‖ ^ 2 ≤ 2 * ‖G x‖ ^ 2 + 2 * ‖H x‖ ^ 2
      have h := pow_le_pow_left₀ (norm_nonneg (G x + H x)) (norm_add_le (G x) (H x)) 2
      nlinarith [sq_nonneg (‖G x‖ - ‖H x‖)]
    _ = 2 * (∫ x in S, ‖G x‖ ^ 2) + 2 * (∫ x in S, ‖H x‖ ^ 2) := by
      rw [integral_add (hL.const_mul 2) (hR.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (C * ((m + k : ℕ) : ℝ)) + 2 * A := by
      gcongr
      · exact (setIntegral_mono_set (hE (m + k) (by omega)).1
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hSlevel)).trans
            (hE (m + k) (by omega)).2
      · exact setIntegral_mono_set hK (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hSball)
    _ ≤ (2 * C * (k + 1 : ℝ) + 2 * A) * (m : ℝ) := by
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      push_cast
      nlinarith [mul_nonneg hC (show (0 : ℝ) ≤ k by positivity),
        mul_nonneg hA (sub_nonneg.mpr hm'),
        mul_nonneg (mul_nonneg hC (show (0 : ℝ) ≤ k by positivity)) (sub_nonneg.mpr hm')]

private theorem chartEnergy_continuous_memLp_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens ℂ} {F : ℂ → E}
    (hF : ContinuousOn F (Ω : Set ℂ)) (c : ℂ) (r : ℝ)
    (hclosed : closedBall c r ⊆ (Ω : Set ℂ)) (p : ℝ≥0∞) :
    MemLp F p (volume.restrict (ball c r)) := by
  have : IsFiniteMeasure (volume.restrict (ball c r : Set ℂ)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (measure_ball_lt_top (x := c) (r := r))⟩
  obtain ⟨B, hB⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn (hF.mono hclosed)
  have hm : AEStronglyMeasurable F (volume.restrict (ball c r)) :=
    ((hF.mono hclosed).aestronglyMeasurable isClosed_closedBall.measurableSet).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  apply (memLp_top_of_bound hm B ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  exact hB x (ball_subset_closedBall hx)

private theorem chartEnergy_compact_data
    {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hlocal : ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ U →
      MemLp u (3/2) (volume.restrict (ball c r)) ∧
      MemLp G (3/2) (volume.restrict (ball c r)))
    (henergy : ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ U →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball c r ∩ {x | |u x| < (m : ℝ)}) volume ∧
        (∫ x in ball c r ∩ {x | |u x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    MemLp u (3/2) (volume.restrict K) ∧ MemLp G (3/2) (volume.restrict K) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (K ∩ {x | |u x| < (m : ℝ)}) volume ∧
        (∫ x in K ∩ {x | |u x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ) := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · simp only [Measure.restrict_empty, memLp_measure_zero, empty_inter, integrableOn_empty,
      true_and]
    exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  · intro S T hST hT
    obtain ⟨huT, hGT, C, hC, hET⟩ := hT
    refine ⟨huT.mono_measure (Measure.restrict_mono hST le_rfl),
      hGT.mono_measure (Measure.restrict_mono hST le_rfl), C, hC, fun m hm ↦ ?_⟩
    have hsub := inter_subset_inter_left {x | |u x| < (m : ℝ)} hST
    exact ⟨(hET m hm).1.mono_set hsub,
      (setIntegral_mono_set (hET m hm).1 (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hsub)).trans (hET m hm).2⟩
  · intro S T hS hT
    obtain ⟨huS, hGS, A, hA, hES⟩ := hS
    obtain ⟨huT, hGT, B, hB, hET⟩ := hT
    refine ⟨(huS.add_measure huT).mono_measure (Measure.restrict_union_le S T),
      (hGS.add_measure hGT).mono_measure (Measure.restrict_union_le S T),
      A + B, add_nonneg hA hB, fun m hm ↦ ?_⟩
    rw [union_inter_distrib_right]
    have hI := Integrable.add_measure (hES m hm).1 (hET m hm).1
    refine ⟨hI.mono_measure (Measure.restrict_union_le _ _), ?_⟩
    calc
      _ ≤ ∫ x, ‖G x‖ ^ 2 ∂(volume.restrict (S ∩ {x | |u x| < (m : ℝ)}) +
          volume.restrict (T ∩ {x | |u x| < (m : ℝ)})) :=
        integral_mono_measure (Measure.restrict_union_le _ _)
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hI
      _ = (∫ x in S ∩ {x | |u x| < (m : ℝ)}, ‖G x‖ ^ 2) +
          ∫ x in T ∩ {x | |u x| < (m : ℝ)}, ‖G x‖ ^ 2 :=
        integral_add_measure (hES m hm).1 (hET m hm).1
      _ ≤ A * (m : ℝ) + B * (m : ℝ) := add_le_add (hES m hm).2 (hET m hm).2
      _ = _ := (add_mul _ _ _).symm
  · intro x hx
    obtain ⟨r, hr, hclosed⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (hKU hx))
    exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),
      (hlocal x r hr hclosed).1, (hlocal x r hr hclosed).2, henergy x r hr hclosed⟩

/-- A smooth planar chart change and a smooth additive shift preserve the genuine
weak gradient, local L3/2 data, and linear strict-integer-sublevel energy. -/
theorem local_truncated_energy_comp_openPartialHomeomorph
    (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hu : IntegrableOn u e.source volume) (hG : IntegrableOn G e.source volume)
    (hgrad : ∀ (a : ℂ) (ψ : TestFunction ⟨e.source, e.open_source⟩ ℝ ⊤),
      (∫ x in e.source, u x * fderiv ℝ (ψ : ℂ → ℝ) x a) =
        -(∫ x in e.source, inner ℝ (G x) a * ψ x))
    (hlocal : ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ e.source →
      MemLp u (3/2) (volume.restrict (ball c r)) ∧
      MemLp G (3/2) (volume.restrict (ball c r)))
    (henergy : ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ e.source →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball c r ∩ {x | |u x| < (m : ℝ)}) volume ∧
        (∫ x in ball c r ∩ {x | |u x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ))
    (σ : ℂ → ℝ) (hσ : ContDiffOn ℝ ∞ σ e.target) :
    let w : ℂ → ℝ := fun y ↦ u (e.symm y) + σ y
    let Gw : ℂ → ℂ := fun y ↦ (fderiv ℝ e.symm y).adjoint (G (e.symm y)) +
      (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ y)
    (∀ (a : ℂ) (ψ : TestFunction ⟨e.target, e.open_target⟩ ℝ ⊤),
      IntegrableOn (fun y ↦ w y * fderiv ℝ (ψ : ℂ → ℝ) y a) e.target volume ∧
      IntegrableOn (fun y ↦ inner ℝ (Gw y) a * ψ y) e.target volume ∧
      (∫ y in e.target, w y * fderiv ℝ (ψ : ℂ → ℝ) y a) =
        -(∫ y in e.target, inner ℝ (Gw y) a * ψ y)) ∧
    ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ e.target →
      MemLp w (3/2) (volume.restrict (ball c r)) ∧
      MemLp Gw (3/2) (volume.restrict (ball c r)) ∧
      IntegrableOn w (ball c r) volume ∧ IntegrableOn Gw (ball c r) volume ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun y ↦ ‖Gw y‖ ^ 2) (ball c r ∩ {y | |w y| < (m : ℝ)}) volume ∧
        (∫ y in ball c r ∩ {y | |w y| < (m : ℝ)}, ‖Gw y‖ ^ 2) ≤ C * (m : ℝ) := by
  dsimp only
  let F : ℂ → ℝ := fun y ↦ u (e.symm y)
  let V : ℂ → ℂ := fun y ↦ (fderiv ℝ e.symm y).adjoint (G (e.symm y))
  let H : ℂ → ℂ := fun y ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ y)
  have hH : ContinuousOn H e.target :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_continuousOn
      (hσ.continuousOn_fderiv_of_isOpen e.open_target (by simp))
  constructor
  · intro a ψ
    obtain ⟨hL, hR, hEq⟩ := weak_gradient_comp_openPartialHomeomorph e he hes hu hG hgrad a ψ
    have hR' : IntegrableOn (fun y ↦ inner ℝ (V y) a * ψ y) e.target volume := by
      simpa only [V, ContinuousLinearMap.adjoint_inner_left] using hR
    have hEq' : (∫ y in e.target, F y * fderiv ℝ (ψ : ℂ → ℝ) y a) =
        -(∫ y in e.target, inner ℝ (V y) a * ψ y) := by
      simpa only [F, V, ContinuousLinearMap.adjoint_inner_left] using hEq
    obtain ⟨hσL, hσR, hσEq⟩ := chartEnergy_shift_weak_gradient (Ω := ⟨e.target, e.open_target⟩) hσ a ψ
    change (∫ y in e.target, σ y * fderiv ℝ (ψ : ℂ → ℝ) y a) =
      -(∫ y in e.target, inner ℝ (H y) a * ψ y) at hσEq
    have hLi := hL.add hσL.integrableOn
    have hRi := hR'.add hσR.integrableOn
    refine ⟨?_, ?_, ?_⟩
    · convert hLi using 1
      ext y
      exact add_mul _ _ _
    · convert hRi using 1
      ext y
      exact (congrArg (fun t : ℝ ↦ t * ψ y) (inner_add_left _ _ _)).trans (add_mul _ _ _)
    · change (∫ y in e.target, (F y + σ y) * fderiv ℝ (ψ : ℂ → ℝ) y a) =
        -(∫ y in e.target, inner ℝ (V y + H y) a * ψ y)
      simp_rw [inner_add_left, add_mul]
      rw [integral_add hL hσL.integrableOn, integral_add hR' hσR.integrableOn, hEq', hσEq]
      ring
  · intro c r _hr hclosed
    let K := e.symm '' closedBall c r
    have hK : IsCompact K := (isCompact_closedBall c r).image_of_continuousOn
      (e.continuousOn_symm.mono hclosed)
    have hKU : K ⊆ e.source := by
      rintro x ⟨y, hy, rfl⟩
      exact e.map_target (hclosed hy)
    have himage : e '' K = closedBall c r := by
      ext y
      constructor
      · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
        rwa [e.right_inv (hclosed hz)]
      · intro hy
        exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.right_inv (hclosed hy)⟩
    have hp : (1 : ℝ≥0∞) ≤ 3/2 := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    have hptop : (3/2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    obtain ⟨huK, hGK, hEK⟩ := chartEnergy_compact_data e.open_source hlocal henergy hK hKU
    have hF : MemLp F (3/2) (volume.restrict (closedBall c r)) := by
      simpa only [himage] using chartEnergy_memLp_comp e he hK hKU hp hptop huK
    have hGcomp : MemLp (fun y ↦ G (e.symm y)) (3/2)
        (volume.restrict (closedBall c r)) := by
      simpa only [himage] using chartEnergy_memLp_comp e he hK hKU hp hptop hGK
    have hV : MemLp V (3/2) (volume.restrict (closedBall c r)) :=
      chartEnergy_adjoint_memLp e.open_target (isCompact_closedBall c r) hclosed hes hGcomp
    have hFb := hF.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
    have hVb := hV.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
    have hw : MemLp (fun y ↦ F y + σ y) (3/2) (volume.restrict (ball c r)) :=
      hFb.add (chartEnergy_continuous_memLp_ball (Ω := ⟨e.target, e.open_target⟩)
        hσ.continuousOn c r hclosed _)
    have hGw : MemLp (fun y ↦ V y + H y) (3/2) (volume.restrict (ball c r)) :=
      hVb.add (chartEnergy_continuous_memLp_ball (Ω := ⟨e.target, e.open_target⟩) hH c r hclosed _)
    have : IsFiniteMeasure (volume.restrict (ball c r : Set ℂ)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using (measure_ball_lt_top (x := c) (r := r))⟩
    refine ⟨hw, hGw, hw.integrable hp, hGw.integrable hp, ?_⟩
    obtain ⟨C, hC, hE⟩ := chartEnergy_comp_sublevels e he hes hK hKU
      huK.aestronglyMeasurable hGK.aestronglyMeasurable hEK
    rw [himage] at hE
    have hEb : ∀ m : ℕ, 0 < m →
        IntegrableOn (fun y ↦ ‖V y‖ ^ 2) (ball c r ∩ {y | |F y| < (m : ℝ)}) volume ∧
        (∫ y in ball c r ∩ {y | |F y| < (m : ℝ)}, ‖V y‖ ^ 2) ≤ C * (m : ℝ) := by
      intro m hm
      have hsub : ball c r ∩ {y | |F y| < (m : ℝ)} ⊆
          closedBall c r ∩ {y | |F y| < (m : ℝ)} := inter_subset_inter_left _ ball_subset_closedBall
      exact ⟨(hE m hm).1.mono_set hsub,
        (setIntegral_mono_set (hE m hm).1 (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hsub)).trans (hE m hm).2⟩
    exact chartEnergy_shift_local_energy (Ω := ⟨e.target, e.open_target⟩) c r
      hVb.aestronglyMeasurable hσ.continuousOn hH hC hEb hclosed

end CriticalPoint
