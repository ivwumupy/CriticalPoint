module

public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Genuine L2 convergence of vector-valued mollifications

On a finite-dimensional real inner product space with its original volume,
let `w` take values in a complete real Hilbert space and belong to L1 and L2.
Let `κ n` be continuous compactly supported nonnegative real kernels with
integral one, supported in positive radii tending to zero. If the actual
convolutions `κ n ⋆ w` belong to L2, their L2 errors tend to zero. The intended
compact-support consumer establishes this membership directly from smooth
kernels; the theorem assumes no convergence conclusion.

The proof first uses native measure-preserving translations to construct a
continuous map into the original L2 space. Schwartz test functions separate
L2 classes. Integrable Fubini pairings with these tests identify each actual
convolution's L2 class with the Bochner average of the translated L2 class.
The native continuous-function approximate identity theorem then gives
convergence of those averages to the original class. The native L2 norm
formula transfers this to the actual eLpNorm-two convolution error.

Source role: the standard translation-and-Bochner-integral argument for
mollifier approximation, used to approximate compactly supported H1 fields
by genuine smooth compact tests in the geometric elliptic realization. This
is analytic groundwork for the spectral input used in Gu–Yau,
`critical-points.pdf`, Theorem 1.2.
-/

@[expose] public section

open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution SchwartzMap

noncomputable section
namespace CriticalPoint
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private def lpTranslation (w : Lp F 2 (volume : Measure E)) (y : E) :
    Lp F 2 (volume : Measure E) :=
  Lp.compMeasurePreserving (fun x ↦ x + y) (measurePreserving_add_right volume y) w

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
private theorem lpTranslation_continuous (w : Lp F 2 (volume : Measure E)) :
    Continuous (lpTranslation w) := by
  let τ : C(E, C(E, E)) :=
    (ContinuousMap.mk (fun p : E × E ↦ p.2 + p.1)
      (continuous_snd.add continuous_fst)).curry
  exact continuous_const.compMeasurePreservingLp τ.continuous
    (fun y ↦ measurePreserving_add_right volume y) (by simp)

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
private theorem lpTranslation_coe (w : Lp F 2 (volume : Measure E)) (y : E) :
    (lpTranslation w y : E → F) =ᵐ[volume] (fun x ↦ w (x + y)) :=
  Lp.coeFn_compMeasurePreserving _ _

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
private theorem lpTranslation_zero (w : Lp F 2 (volume : Measure E)) :
    lpTranslation w 0 = w := by
  apply Lp.ext
  filter_upwards [lpTranslation_coe w 0] with x hx
  simpa using hx

omit [CompleteSpace F] in
private theorem lpTranslation_inner (w : Lp F 2 (volume : Measure E))
    (φ : 𝓢(E, F)) (y : E) :
    inner ℝ (φ.toLp 2) (lpTranslation w y) =
      ∫ x, inner ℝ (φ x) (w (x + y)) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.coeFn_toLp 2, lpTranslation_coe w y] with x hφ hw
  rw [hφ, hw]

private theorem convolution_L2_pairing {w : E → F} {κ : E → ℝ}
    (hw : Integrable w volume) (hκ : Integrable κ volume)
    (φ : 𝓢(E, F)) :
    (∫ x, inner ℝ (φ x) ((κ ⋆[lsmul ℝ ℝ, volume] w) x)) =
      ∫ y, κ y * ∫ x, inner ℝ (φ x) (w (x - y)) := by
  have hi : Integrable (fun p : E × E ↦ κ p.2 • w (p.1 - p.2)) (volume.prod volume) :=
    hκ.convolution_integrand (lsmul ℝ ℝ) hw
  have him : Integrable (fun p : E × E ↦
      inner ℝ (φ p.1) (κ p.2 • w (p.1 - p.2))) (volume.prod volume) := by
    apply (hi.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
    · exact (φ.continuous.comp continuous_fst).aestronglyMeasurable.inner
        hi.aestronglyMeasurable
    · filter_upwards with p
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (φ.norm_le_seminorm ℝ p.1) (norm_nonneg _))
  calc
    _ = ∫ x, ∫ y, inner ℝ (φ x) (κ y • w (x - y)) := by
      apply integral_congr_ae
      filter_upwards [hκ.ae_convolution_exists (lsmul ℝ ℝ) hw] with x hx
      exact ((innerSL ℝ (φ x)).integral_comp_comm hx).symm
    _ = ∫ y, ∫ x, inner ℝ (φ x) (κ y • w (x - y)) := integral_integral_swap him
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [inner_smul_right, integral_const_mul]

private theorem convolution_eq_L2_integral {w : E → F} {κ : E → ℝ}
    (hw : Integrable w volume) (hw2 : MemLp w 2 volume)
    (hκc : Continuous κ) (hκs : HasCompactSupport κ)
    (hc2 : MemLp (κ ⋆[lsmul ℝ ℝ, volume] w) 2 volume) :
    hc2.toLp _ = ∫ y, κ y • lpTranslation (hw2.toLp w) (-y) := by
  have hκ : Integrable κ volume := hκc.integrable_of_hasCompactSupport hκs
  have hTI : Integrable (fun y ↦ κ y • lpTranslation (hw2.toLp w) (-y)) volume :=
    (hκc.smul ((lpTranslation_continuous _).comp continuous_neg)).integrable_of_hasCompactSupport
      hκs.smul_right
  apply (SchwartzMap.denseRange_toLpCLM (F := F) (p := 2) (by simp)).eq_of_inner_right ℝ
  intro φ
  change inner ℝ (φ.toLp 2) (hc2.toLp _) =
    (innerSL ℝ (φ.toLp 2)) (∫ y, κ y • lpTranslation (hw2.toLp w) (-y))
  rw [← (innerSL ℝ (φ.toLp 2 (volume : Measure E))).integral_comp_comm hTI]
  have hlhs : inner ℝ (φ.toLp 2) (hc2.toLp _) =
      ∫ x, inner ℝ (φ x) ((κ ⋆[lsmul ℝ ℝ, volume] w) x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [φ.coeFn_toLp 2, hc2.coeFn_toLp] with x hφ hc
    rw [hφ, hc]
  rw [hlhs, convolution_L2_pairing hw hκ φ]
  apply integral_congr_ae
  filter_upwards with y
  rw [innerSL_apply_apply, inner_smul_right, lpTranslation_inner]
  congr 1
  apply integral_congr_ae
  filter_upwards [(measurePreserving_add_right volume (-y)).quasiMeasurePreserving.ae hw2.coeFn_toLp] with x hx
  simpa only [sub_eq_add_neg] using congrArg (inner ℝ (φ x)) hx.symm

/-- Normalized shrinking compact kernels converge to the original integrable L2
field in actual eLpNorm two, provided the actual convolutions belong to L2. -/
theorem tendsto_eLpNorm_convolution_two_of_compact
    {w : E → F} {κ : ℕ → E → ℝ} {ε : ℕ → ℝ}
    (hw : Integrable w volume) (hw2 : MemLp w 2 volume)
    (hκc : ∀ n, Continuous (κ n)) (hκs : ∀ n, HasCompactSupport (κ n))
    (hκnonneg : ∀ n y, 0 ≤ κ n y) (hκmass : ∀ n, ∫ y, κ n y = 1)
    (hκsupport : ∀ n, tsupport (κ n) ⊆ closedBall (0 : E) (ε n))
    (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hc2 : ∀ n, MemLp (κ n ⋆[lsmul ℝ ℝ, volume] w) 2 volume) :
    Tendsto (fun n ↦ eLpNorm ((κ n ⋆[lsmul ℝ ℝ, volume] w) - w) 2 volume)
      atTop (𝓝 0) := by
  have hsmall : Tendsto (fun n ↦ Function.support (κ n)) atTop (𝓝 (0 : E)).smallSets := by
    simp_rw [NormedAddGroup.tendsto_nhds_zero, Real.norm_eq_abs,
      abs_of_pos (hεpos _)] at hε
    rw [nhds_basis_ball.smallSets.tendsto_right_iff]
    intro δ hδ
    filter_upwards [hε δ hδ] with n hn
    exact (subset_tsupport (κ n)).trans ((hκsupport n).trans (closedBall_subset_ball hn))
  have hlim : Tendsto (fun n ↦ (κ n ⋆[lsmul ℝ ℝ, volume]
      lpTranslation (hw2.toLp w)) 0) atTop (𝓝 (hw2.toLp w)) := by
    simpa only [lpTranslation_zero] using
      (convolution_tendsto_right (g := fun _ : ℕ ↦ lpTranslation (hw2.toLp w))
        (k := fun _ ↦ (0 : E))
        (Eventually.of_forall hκnonneg) (Eventually.of_forall hκmass) hsmall
        (Eventually.of_forall fun _ ↦ (lpTranslation_continuous _).aestronglyMeasurable)
        (((lpTranslation_continuous _).tendsto 0).comp tendsto_snd) tendsto_const_nhds)
  have heq (n : ℕ) : (κ n ⋆[lsmul ℝ ℝ, volume] lpTranslation (hw2.toLp w)) 0 =
      (hc2 n).toLp _ := by
    rw [convolution_eq_L2_integral hw hw2 (hκc n) (hκs n) (hc2 n)]
    simp only [convolution_lsmul, zero_sub]
  simp_rw [heq] at hlim
  have hn := (hlim.sub_const (hw2.toLp w)).norm
  simp only [sub_self, norm_zero] at hn
  have he (n : ℕ) : eLpNorm ((κ n ⋆[lsmul ℝ ℝ, volume] w) - w) 2 volume =
      ENNReal.ofReal (‖(hc2 n).toLp _ - hw2.toLp w‖) := by
    rw [← MemLp.toLp_sub (hc2 n) hw2]
    simpa only [ofReal_norm] using (Lp.enorm_toLp ((hc2 n).sub hw2)).symm
  simp_rw [he]
  simpa only [ENNReal.ofReal_zero, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hn

end CriticalPoint
