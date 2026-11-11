module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import CriticalPoint.Analysis.CompactH1TestDensity
import CriticalPoint.Analysis.WeakGradientL1Compactness
import CriticalPoint.Analysis.L1L3Interpolation
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


/-!
# Strong L2 compactness for finite-dimensional weak H1 fields

Let functions on the native Euclidean model plane take values in an arbitrary
finite-dimensional real normed space. Suppose both the functions and their
actual operator-valued weak derivatives belong to the original planar L2 spaces,
with fixed finite L2 bounds and a common compact almost-everywhere support for
both. If every continuous linear scalar component satisfies genuine native
compact-test integration by parts in every constant direction, the original
functions have a strictly increasing subsequence converging strongly in L2 to
an actual L2 function. No higher-Lp, translation, smoothing compactness or
extraction hypothesis is supplied. Both support assumptions are explicit; no
derivative-locality conclusion from scalar support alone is claimed.

This is the finite-component Rellich step for the actual localized endomorphism
fields in Gu–Yau, `critical-points.pdf`, Proposition 4.1 and the tensor compactness
used in Theorem 3.6/Proposition 4.3. The target can be the actual normed space of
endomorphisms of the model plane, with its existing operator norm. No artificial
Hilbert norm, Hilbert–Schmidt/operator-norm identification, or global tensor
compactness assumption is introduced. Construction of the geometric chart maps
and their actual weak derivatives remains separate.

For a scalar pair, genuine compact H1 test density gives smooth approximants
inside one fixed finite-volume ball. The native smooth Sobolev inequality with
exponents 12/7 and 12, a finite-volume decrease from L2 for their derivatives,
and almost-everywhere convergence derive a common finite L12 bound from the
original L2 derivative bound. The radius and constants are chosen before a
sequence index. Existing weak-gradient L1 compactness and L1/L12 interpolation
then give strong L3 convergence; the inherited common support decreases this
to strong L2. The actual volume-preserving linear isometry between the native
model plane and the complex plane transports the existing scalar compactness
interface, including its genuine tests and gradients.

Finally choose finitely many continuous scalar coordinates of the given target.
Their actual Riesz gradients are continuous linear images of the given operator
weak derivatives, so all L2, support and compact-test hypotheses follow from the
original data. Successive extractions give simultaneous scalar L2 convergence.
Reconstruction by the original finite basis and the finite L2 triangle inequality
produce the advertised actual normed-space-valued L2 limit. Only this L2
compactness conclusion is public; intermediate higher integrability is private.
-/

public section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace CriticalPoint

private theorem compact_lp_compare
    {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} {K : Set ℂ}
    (hK : IsCompact K) (hf : AEStronglyMeasurable f volume)
    (hs : ∀ᵐ x ∂volume, x ∉ K → f x = 0) {p q : ℝ≥0∞} (hpq : p ≤ q) :
    eLpNorm f p volume ≤ eLpNorm f q volume *
      volume K ^ (1 / p.toReal - 1 / q.toReal) := by
  have heq : K.indicator f =ᵐ[volume] f := by
    filter_upwards [hs] with x hx
    by_cases hxK : x ∈ K
    · simp [hxK]
    · simp [hxK, hx hxK]
  calc
    _ = eLpNorm (K.indicator f) p volume := (eLpNorm_congr_ae heq).symm
    _ = eLpNorm f p (volume.restrict K) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet
    _ ≤ eLpNorm f q (volume.restrict K) *
        (volume.restrict K) univ ^ (1 / p.toReal - 1 / q.toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hf.restrict
    _ = _ := by
      rw [Measure.restrict_apply_univ, ← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet,
        eLpNorm_congr_ae heq]

private theorem scalar_h1_smooth_bound
    {R : ℝ} (ψ : TestFunction (⟨ball (0 : ℂ) R, isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤) :
    eLpNorm (ψ : ℂ → ℝ) 12 volume ≤
      (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure ℂ) (12/7 : ℝ) : ℝ≥0∞) *
      (eLpNorm (fderiv ℝ (ψ : ℂ → ℝ)) 2 volume *
        volume (closedBall (0 : ℂ) R) ^ (1/12 : ℝ)) := by
  have hd : AEStronglyMeasurable (fderiv ℝ (ψ : ℂ → ℝ)) volume :=
    (ψ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
  have hs : ∀ᵐ x ∂volume, x ∉ closedBall (0 : ℂ) R →
      fderiv ℝ (ψ : ℂ → ℝ) x = 0 := by
    filter_upwards [] with x hx
    exact fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (ball_subset_closedBall (ψ.tsupport_subset h)))
  have hp : (12/7 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  have hcompare := compact_lp_compare (isCompact_closedBall (0 : ℂ) R) hd hs hp
  have hSob := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure ℂ)
    (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport
    (p := (12/7 : NNReal)) (p' := 12) (by exact_mod_cast (show (1 : ℝ) ≤ 12/7 by norm_num))
    (by norm_num [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex])
  have he : (1 / (12/7 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1/12 : ℝ) := by
    norm_num
  rw [he] at hcompare
  have hSob' : eLpNorm (ψ : ℂ → ℝ) 12 volume ≤
      (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure ℂ) (12/7 : ℝ) : ℝ≥0∞) *
        eLpNorm (fderiv ℝ (ψ : ℂ → ℝ)) (12/7) volume := by
    simpa only [NNReal.coe_div, NNReal.coe_ofNat, ENNReal.coe_div (by norm_num : (7 : NNReal) ≠ 0),
      ENNReal.coe_ofNat] using hSob
  exact hSob'.trans (mul_le_mul_right hcompare _)

private theorem scalar_h1_bound
    {K : Set ℂ} (hK : IsCompact K) {R : ℝ} (hKR : K ⊆ ball (0 : ℂ) R)
    {w : ℂ → ℝ} {G : ℂ → ℂ} {B : ℝ≥0∞}
    (hw : MemLp w 2 volume) (hG : MemLp G 2 volume)
    (hws : ∀ᵐ x ∂volume, x ∉ K → w x = 0)
    (hGs : ∀ᵐ x ∂volume, x ∉ K → G x = 0)
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ x, w x * fderiv ℝ (ψ : ℂ → ℝ) x v) = -(∫ x, inner ℝ (G x) v * ψ x))
    (hbound : eLpNorm G 2 volume ≤ B) :
    eLpNorm w 12 volume ≤
      (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure ℂ) (12/7 : ℝ) : ℝ≥0∞) *
      ((B+1) * volume (closedBall (0 : ℂ) R) ^ (1/12 : ℝ)) := by
  let Ω : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) R, isOpen_ball⟩
  obtain ⟨ψ, hwlim, hGlim⟩ := exists_testFunction_L2_approx_of_compact_weak_gradient
    (Ω := Ω) hK hKR hw hG hws hGs hgrad
  obtain ⟨φ, hφ, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hwlim).exists_seq_tendsto_ae
  have hsmall : ∀ᶠ n in atTop,
      eLpNorm (fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ n : ℂ → ℝ) x) - G x)
        2 volume ≤ 1 :=
    (hGlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).mono (fun _ h ↦ h.le)
  have hDnorm (n : ℕ) : eLpNorm (fderiv ℝ (ψ n : ℂ → ℝ)) 2 volume =
      eLpNorm (fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ n : ℂ → ℝ) x)) 2 volume := by
    apply eLpNorm_congr_norm_ae
      (((ψ n).contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
      (((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
        ((ψ n).contDiff.continuous_fderiv (by simp))).aestronglyMeasurable)
    exact ae_of_all _ (fun x ↦ ((InnerProductSpace.toDual ℝ ℂ).symm.norm_map _).symm)
  have hb : ∀ᶠ n in atTop, eLpNorm (ψ n : ℂ → ℝ) 12 volume ≤
      (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure ℂ) (12/7 : ℝ) : ℝ≥0∞) *
      ((B+1) * volume (closedBall (0 : ℂ) R) ^ (1/12 : ℝ)) := by
    filter_upwards [hsmall] with n hn
    apply (scalar_h1_smooth_bound (ψ n)).trans
    gcongr
    rw [hDnorm n]
    calc
      _ ≤ eLpNorm G 2 volume + eLpNorm
          (fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ n : ℂ → ℝ) x) - G x) 2 volume := by
        simpa only [Pi.add_def, add_sub_cancel] using
          (eLpNorm_add_le (p := (2 : ℝ≥0∞)) (μ := volume)
            (f := G) (g := fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ n : ℂ → ℝ) x) - G x)
            (by norm_num))
      _ ≤ B + 1 := add_le_add hbound hn
  exact Lp.eLpNorm_le_of_ae_tendsto (hφ.tendsto_atTop.eventually hb)
    (fun n ↦ (ψ (φ n)).continuous.aestronglyMeasurable) hw.aestronglyMeasurable hae


private theorem scalar_h1_compact
    {K : Set ℂ} (hK : IsCompact K)
    (w : ℕ → ℂ → ℝ) (G : ℕ → ℂ → ℂ) {A B : ℝ≥0∞}
    (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hw : ∀ n, MemLp (w n) 2 volume) (hG : ∀ n, MemLp (G n) 2 volume)
    (hws : ∀ n, ∀ᵐ x ∂volume, x ∉ K → w n x = 0)
    (hGs : ∀ n, ∀ᵐ x ∂volume, x ∉ K → G n x = 0)
    (hgrad : ∀ (n : ℕ) (v : ℂ) (ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ x, w n x * fderiv ℝ (ψ : ℂ → ℝ) x v) = -(∫ x, inner ℝ (G n x) v * ψ x))
    (hwb : ∀ n, eLpNorm (w n) 2 volume ≤ A)
    (hGb : ∀ n, eLpNorm (G n) 2 volume ≤ B) :
    ∃ u : ℂ → ℝ, MemLp u 2 volume ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ eLpNorm (w (φ n) - u) 2 volume) atTop (𝓝 0) := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let T : ℝ≥0∞ :=
    (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure ℂ) (12/7 : ℝ) : ℝ≥0∞) *
      ((B+1) * volume (closedBall (0 : ℂ) R) ^ (1/12 : ℝ))
  have hT : T ≠ ⊤ := by
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top
      (ENNReal.add_ne_top.mpr ⟨hB, by simp⟩)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_closedBall_lt_top.ne)))
  have h12 (n : ℕ) : eLpNorm (w n) 12 volume ≤ T :=
    scalar_h1_bound hK hKR (hw n) (hG n) (hws n) (hGs n) (hgrad n) (hGb n)
  have hvol : volume K ^ (1/2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  have hw1b (n : ℕ) : eLpNorm (w n) 1 volume ≤ A * volume K ^ (1/2 : ℝ) := by
    have h := compact_lp_compare hK (hw n).aestronglyMeasurable (hws n)
      (p := (1 : ℝ≥0∞)) (q := 2) (by norm_num)
    norm_num at h
    exact h.trans (mul_le_mul' (hwb n) le_rfl)
  have hG1b (n : ℕ) : eLpNorm (G n) 1 volume ≤ B * volume K ^ (1/2 : ℝ) := by
    have h := compact_lp_compare hK (hG n).aestronglyMeasurable (hGs n)
      (p := (1 : ℝ≥0∞)) (q := 2) (by norm_num)
    norm_num at h
    exact h.trans (mul_le_mul' (hGb n) le_rfl)
  have hwi (n : ℕ) : Integrable (w n) volume :=
    memLp_one_iff_integrable.mp ((hw1b n).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hA hvol)))
  have hGi (n : ℕ) : Integrable (G n) volume :=
    memLp_one_iff_integrable.mp ((hG1b n).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hB hvol)))
  have hAi (n : ℕ) : (∫ x, ‖w n x‖) ≤ (A * volume K ^ (1/2 : ℝ)).toReal := by
    rw [integral_norm_eq_lintegral_enorm (hwi n).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm (hwi n).aestronglyMeasurable]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hA hvol) (hw1b n)
  have hBi (n : ℕ) : (∫ x, ‖G n x‖) ≤ (B * volume K ^ (1/2 : ℝ)).toReal := by
    rw [integral_norm_eq_lintegral_enorm (hGi n).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm (hGi n).aestronglyMeasurable]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hB hvol) (hG1b n)
  have hsball (n : ℕ) : ∀ᵐ x ∂volume, x ∉ closedBall (0 : ℂ) R → w n x = 0 := by
    filter_upwards [hws n] with x hx hnot
    exact hx (fun h ↦ hnot (ball_subset_closedBall (hKR h)))
  obtain ⟨u, hui, φ, hφ, hlim1⟩ := exists_subseq_tendsto_L1_of_weak_gradient w G
    hwi hGi hgrad hsball hAi hBi
  obtain ⟨hu12, _, hlim3⟩ := memLp_twelve_and_tendsto_three_of_tendsto_one
    (memLp_one_iff_integrable.mpr hui)
    (fun n ↦ (h12 (φ n)).trans_lt (lt_top_iff_ne_top.mpr hT))
    (lt_top_iff_ne_top.mpr hT) (fun n ↦ h12 (φ n)) hlim1
  obtain ⟨ρ, _, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≠ 0) hlim1).exists_seq_tendsto_ae
  have hus : ∀ᵐ x ∂volume, x ∉ K → u x = 0 := by
    filter_upwards [ae_all_iff.mpr hws, hae] with x hxs hx huK
    have hz : (fun n ↦ w (φ (ρ n)) x) = (fun _ : ℕ ↦ (0 : ℝ)) :=
      funext (fun n ↦ hxs _ huK)
    rw [hz] at hx
    exact tendsto_nhds_unique hx tendsto_const_nhds
  have hu2 : MemLp u 2 volume := by
    have h := compact_lp_compare hK hu12.aestronglyMeasurable hus
      (p := (2 : ℝ≥0∞)) (q := 12) (by norm_num)
    apply h.trans_lt
    apply ENNReal.mul_lt_top hu12.eLpNorm_lt_top
    exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne)
  refine ⟨u, hu2, φ, hφ, ?_⟩
  have hfactor : volume K ^ (1/6 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  have hlim := ENNReal.Tendsto.mul_const hlim3 (Or.inr hfactor)
  simp only [zero_mul] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
  intro n
  have hdiff : ∀ᵐ x ∂volume, x ∉ K → (w (φ n) - u) x = 0 := by
    filter_upwards [hws (φ n), hus] with x hwx hux hx
    simp [hwx hx, hux hx]
  have h := compact_lp_compare hK ((hw (φ n)).aestronglyMeasurable.sub hu2.aestronglyMeasurable)
    hdiff (p := (2 : ℝ≥0∞)) (q := 3) (by norm_num)
  norm_num at h
  exact h

private theorem compactness_isometry_weak_gradient
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {f : Plane → ℝ} {G : Plane → Plane}
    (hgrad : ∀ (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ x, f x * fderiv ℝ (ψ : Plane → ℝ) x v) =
        -(∫ x, inner ℝ (G x) v * ψ x)) :
    ∀ (v : ℂ) (ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤),
      (∫ x, f (J.symm x) * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x, inner ℝ (J (G (J.symm x))) v * ψ x) := by
  intro v ψ
  let η : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ :=
    ⟨(ψ : ℂ → ℝ) ∘ J, ψ.contDiff.comp J.contDiff,
      ψ.hasCompactSupport.comp_homeomorph J.toHomeomorph, subset_univ _⟩
  have hD (x : Plane) : fderiv ℝ (η : Plane → ℝ) x (J.symm v) =
      fderiv ℝ (ψ : ℂ → ℝ) (J x) v := by
    have h := ((ψ.contDiff.differentiable (by simp) (J x)).hasFDerivAt.comp x
      J.hasFDerivAt).fderiv
    change fderiv ℝ ((ψ : ℂ → ℝ) ∘ J) x (J.symm v) = _
    rw [h]
    simp
  have hinner (x : Plane) : inner ℝ (G x) (J.symm v) = inner ℝ (J (G x)) v := by
    rw [← J.inner_map_map]
    simp
  have h := hgrad (J.symm v) η
  simp_rw [hD, hinner] at h
  change (∫ x, f x * fderiv ℝ (ψ : ℂ → ℝ) (J x) v) =
    -(∫ x, inner ℝ (J (G x)) v * ψ (J x)) at h
  have hJ : MeasurePreserving J.symm (volume : Measure ℂ) (volume : Measure Plane) :=
    J.symm.measurePreserving
  rw [← hJ.integral_comp J.symm.toMeasurableEquiv.measurableEmbedding
    (fun x : Plane ↦ f x * fderiv ℝ (ψ : ℂ → ℝ) (J x) v),
    ← hJ.integral_comp J.symm.toMeasurableEquiv.measurableEmbedding
      (fun x : Plane ↦ inner ℝ (J (G x)) v * ψ (J x))] at h
  simpa only [LinearIsometryEquiv.apply_symm_apply, η, Function.comp_apply] using h

private theorem scalar_plane_h1_compact
    {K : Set Plane} (hK : IsCompact K)
    (w : ℕ → Plane → ℝ) (G : ℕ → Plane → Plane) {A B : ℝ≥0∞}
    (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hw : ∀ n, MemLp (w n) 2 volume) (hG : ∀ n, MemLp (G n) 2 volume)
    (hws : ∀ n, ∀ᵐ x ∂volume, x ∉ K → w n x = 0)
    (hGs : ∀ n, ∀ᵐ x ∂volume, x ∉ K → G n x = 0)
    (hgrad : ∀ (n : ℕ) (v : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ x, w n x * fderiv ℝ (ψ : Plane → ℝ) x v) = -(∫ x, inner ℝ (G n x) v * ψ x))
    (hwb : ∀ n, eLpNorm (w n) 2 volume ≤ A)
    (hGb : ∀ n, eLpNorm (G n) 2 volume ≤ B) :
    ∃ u : Plane → ℝ, MemLp u 2 volume ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ eLpNorm (w (φ n) - u) 2 volume) atTop (𝓝 0) := by
  let J : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let F : ℕ → ℂ → ℝ := fun n x ↦ w n (J.symm x)
  let V : ℕ → ℂ → ℂ := fun n x ↦ J (G n (J.symm x))
  have hF (n : ℕ) : MemLp (F n) 2 volume :=
    (hw n).comp_measurePreserving J.symm.measurePreserving
  have hV (n : ℕ) : MemLp (V n) 2 volume :=
    J.toContinuousLinearMap.comp_memLp' ((hG n).comp_measurePreserving J.symm.measurePreserving)
  have hFs (n : ℕ) : ∀ᵐ x ∂volume, x ∉ J '' K → F n x = 0 := by
    filter_upwards [J.symm.measurePreserving.quasiMeasurePreserving.ae (hws n)] with x hx hnot
    exact hx (fun h ↦ hnot ⟨J.symm x, h, J.apply_symm_apply x⟩)
  have hVs (n : ℕ) : ∀ᵐ x ∂volume, x ∉ J '' K → V n x = 0 := by
    filter_upwards [J.symm.measurePreserving.quasiMeasurePreserving.ae (hGs n)] with x hx hnot
    change J (G n (J.symm x)) = 0
    rw [hx (fun h ↦ hnot ⟨J.symm x, h, J.apply_symm_apply x⟩), map_zero]
  have hFb (n : ℕ) : eLpNorm (F n) 2 volume ≤ A := by
    exact (eLpNorm_comp_measurePreserving (hw n).aestronglyMeasurable J.symm.measurePreserving).trans_le (hwb n)
  have hVb (n : ℕ) : eLpNorm (V n) 2 volume ≤ B := by
    have he : eLpNorm (V n) 2 volume = eLpNorm (fun x ↦ G n (J.symm x)) 2 volume := by
      apply eLpNorm_congr_norm_ae (hV n).aestronglyMeasurable
        ((hG n).comp_measurePreserving J.symm.measurePreserving).aestronglyMeasurable
      exact ae_of_all _ (fun x ↦ J.norm_map _)
    exact he.trans_le ((eLpNorm_comp_measurePreserving (hG n).aestronglyMeasurable
      J.symm.measurePreserving).trans_le (hGb n))
  obtain ⟨u, hu, φ, hφ, hlim⟩ := scalar_h1_compact (hK.image J.continuous) F V hA hB hF hV hFs hVs
    (fun n ↦ compactness_isometry_weak_gradient J (hgrad n)) hFb hVb
  refine ⟨fun x ↦ u (J x), hu.comp_measurePreserving J.measurePreserving, φ, hφ, ?_⟩
  have he (n : ℕ) : eLpNorm (w (φ n) - (fun x ↦ u (J x))) 2 volume =
      eLpNorm (F (φ n) - u) 2 volume := by
    have h := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
      ((hF (φ n)).sub hu).aestronglyMeasurable J.measurePreserving
    simpa only [Function.comp_def, Pi.sub_def, F, LinearIsometryEquiv.symm_apply_apply] using h
  simpa only [he] using hlim


private theorem compactness_clm_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : Plane → E} (hf : MemLp f 2 volume) :
    eLpNorm (L ∘ f) 2 volume ≤ ENNReal.ofReal ‖L‖ * eLpNorm f 2 volume :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (L.comp_memLp' hf).aestronglyMeasurable
    (ae_of_all _ (fun x ↦ L.le_opNorm (f x))) 2

private theorem compactness_finite_cauchy {E : Type*} [UniformSpace E]
    {k : ℕ} (f : Fin k → ℕ → E)
    (h : ∀ i (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ CauchySeq (fun n ↦ f i (φ (ψ n)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, CauchySeq (fun n ↦ f i (φ n)) := by
  induction k with
  | zero => exact ⟨id, strictMono_id, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨φ, hφ, hc⟩ := ih (fun i ↦ f i.castSucc) (fun i ↦ h i.castSucc)
    obtain ⟨ψ, hψ, hlast⟩ := h (Fin.last k) φ hφ
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    intro i
    refine Fin.lastCases hlast (fun j ↦ ?_) i
    exact (hc j).comp_tendsto hψ.tendsto_atTop

theorem exists_subseq_tendsto_L2_of_finiteDim_weak_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set Plane} (hK : IsCompact K)
    (f : ℕ → Plane → E) (D : ℕ → Plane → (Plane →L[ℝ] E)) {A B : ℝ≥0∞}
    (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hf : ∀ n, MemLp (f n) 2 volume) (hD : ∀ n, MemLp (D n) 2 volume)
    (hfs : ∀ n, ∀ᵐ x ∂volume, x ∉ K → f n x = 0)
    (hDs : ∀ n, ∀ᵐ x ∂volume, x ∉ K → D n x = 0)
    (hgrad : ∀ (n : ℕ) (ell : E →L[ℝ] ℝ) (v : Plane)
      (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ x, ell (f n x) * fderiv ℝ (ψ : Plane → ℝ) x v) =
        -(∫ x, ell (D n x v) * ψ x))
    (hfb : ∀ n, eLpNorm (f n) 2 volume ≤ A)
    (hDb : ∀ n, eLpNorm (D n) 2 volume ≤ B) :
    ∃ u : Plane → E, MemLp u 2 volume ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ eLpNorm (f (φ n) - u) 2 volume) atTop (𝓝 0) := by
  classical
  let b := Module.finBasis ℝ E
  let ell : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  let T : Fin (Module.finrank ℝ E) → (Plane →L[ℝ] E) →L[ℝ] Plane := fun i ↦
    (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.compL ℝ Plane E ℝ (ell i))
  let w : Fin (Module.finrank ℝ E) → ℕ → Plane → ℝ := fun i n ↦ ell i ∘ f n
  let G : Fin (Module.finrank ℝ E) → ℕ → Plane → Plane := fun i n ↦ T i ∘ D n
  have hw (i) (n) : MemLp (w i n) 2 volume := (ell i).comp_memLp' (hf n)
  have hG (i) (n) : MemLp (G i n) 2 volume := (T i).comp_memLp' (hD n)
  have hws (i) (n) : ∀ᵐ x ∂volume, x ∉ K → w i n x = 0 := by
    filter_upwards [hfs n] with x hx hxK
    change ell i (f n x) = 0
    rw [hx hxK, map_zero]
  have hGs (i) (n) : ∀ᵐ x ∂volume, x ∉ K → G i n x = 0 := by
    filter_upwards [hDs n] with x hx hxK
    change T i (D n x) = 0
    rw [hx hxK, map_zero]
  have hgradw (i) (n) (v) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
      (∫ x, w i n x * fderiv ℝ (ψ : Plane → ℝ) x v) =
        -(∫ x, inner ℝ (G i n x) v * ψ x) := by
    have ht (x : Plane) : inner ℝ (G i n x) v = ell i (D n x v) := by
      change inner ℝ ((InnerProductSpace.toDual ℝ Plane).symm ((ell i).comp (D n x))) v = _
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    simpa only [w, Function.comp_apply, ht] using hgrad n (ell i) v ψ
  have hwb (i) (n) : eLpNorm (w i n) 2 volume ≤ ENNReal.ofReal ‖ell i‖ * A :=
    (compactness_clm_bound (ell i) (hf n)).trans (mul_le_mul' le_rfl (hfb n))
  have hGb (i) (n) : eLpNorm (G i n) 2 volume ≤ ENNReal.ofReal ‖T i‖ * B :=
    (compactness_clm_bound (T i) (hD n)).trans (mul_le_mul' le_rfl (hDb n))
  let W : Fin (Module.finrank ℝ E) → ℕ → Lp ℝ 2 (volume : Measure Plane) :=
    fun i n ↦ (hw i n).toLp (w i n)
  have hsub (i) (φ : ℕ → ℕ) (_hφ : StrictMono φ) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ CauchySeq (fun n ↦ W i (φ (ψ n))) := by
    obtain ⟨u, hu, ψ, hψ, hlim⟩ := scalar_plane_h1_compact hK
      (fun n ↦ w i (φ n)) (fun n ↦ G i (φ n))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)
      (fun n ↦ hw i (φ n)) (fun n ↦ hG i (φ n))
      (fun n ↦ hws i (φ n)) (fun n ↦ hGs i (φ n))
      (fun n ↦ hgradw i (φ n)) (fun n ↦ hwb i (φ n)) (fun n ↦ hGb i (φ n))
    refine ⟨ψ, hψ, ?_⟩
    exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ w i (φ (ψ n)))
      (fun n ↦ hw i (φ (ψ n))) u hu).2 hlim).cauchySeq
  obtain ⟨φ, hφ, hc⟩ := compactness_finite_cauchy W hsub
  have hex (i) : ∃ U : Lp ℝ 2 (volume : Measure Plane),
      Tendsto (fun n ↦ W i (φ n)) atTop (𝓝 U) := cauchySeq_tendsto_of_complete (hc i)
  choose U hU using hex
  let ui : Fin (Module.finrank ℝ E) → Plane → ℝ := fun i ↦ (U i : Plane → ℝ)
  have hui (i) : MemLp (ui i) 2 volume := Lp.memLp (U i)
  have hlimi (i) : Tendsto (fun n ↦ eLpNorm (w i (φ n) - ui i) 2 volume) atTop (𝓝 0) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ w i (φ n))
      (fun n ↦ hw i (φ n)) (ui i) (hui i)).1
    simpa only [ui, W, Lp.toLp_coeFn] using hU i
  let V : Fin (Module.finrank ℝ E) → ℝ →L[ℝ] E := fun i ↦
    ContinuousLinearMap.toSpanSingleton ℝ (b i)
  let u : Plane → E := fun x ↦ ∑ i, V i (ui i x)
  have hu : MemLp u 2 volume := memLp_finsetSum Finset.univ (fun i _ ↦ (V i).comp_memLp' (hui i))
  refine ⟨u, hu, φ, hφ, ?_⟩
  have hsum : Tendsto (fun n ↦ ∑ i, ENNReal.ofReal ‖V i‖ * eLpNorm (w i (φ n) - ui i) 2 volume)
      atTop (𝓝 0) := by
    have hi (i) : Tendsto (fun n ↦ ENNReal.ofReal ‖V i‖ * eLpNorm (w i (φ n) - ui i) 2 volume)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖V i‖)
        (hlimi i) (Or.inr ENNReal.ofReal_ne_top)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ hi i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
  intro n
  dsimp only
  have heq : f (φ n) - u = ∑ i, (V i) ∘ (w i (φ n) - ui i) := by
    ext x
    simp only [Pi.sub_apply, Finset.sum_apply, Function.comp_apply, u]
    simp only [map_sub, Finset.sum_sub_distrib]
    congr 1
    simpa only [V, ell, w, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.toSpanSingleton_apply, Module.Basis.equivFunL_apply] using
      (b.sum_repr (f (φ n) x)).symm
  rw [heq]
  apply (eLpNorm_sum_le (p := (2 : ℝ≥0∞)) (μ := volume) (by norm_num)).trans
  exact Finset.sum_le_sum (fun i _ ↦ compactness_clm_bound (V i) ((hw i (φ n)).sub (hui i)))

end CriticalPoint
