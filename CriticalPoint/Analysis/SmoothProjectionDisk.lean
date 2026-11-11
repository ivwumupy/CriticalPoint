module

import CriticalPoint.Analysis.SmoothL2WeakJet

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

public import CriticalPoint.Analysis.ProjectionHarmonicDisk
import CriticalPoint.Analysis.WeakHarmonic
import CriticalPoint.Analysis.Weyl
import CriticalPoint.Analysis.WeakProjectionSmoothRepresentative
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A nonempty smooth disk for the original weak projection data

On a nonempty open subset of the complex plane, take the original L1 scalar
`w` and its L1 weak gradient `G`, together with measurable real unit data `a,b`
satisfying the genuine compact-test coupled equations. The original strict
sublevel truncated L2 gradient energy is locally O(m) at integer levels.
There is a positive-radius disk with closure in the original domain on which
all three original scalar fields have smooth representatives. The ORIGINAL
rough gradient agrees almost everywhere with the Riesz dual of the smooth
scalar's actual Fréchet derivative. The smooth projection representatives
have unit norm pointwise and satisfy the literal classical coupled equations
with that same gradient.

The genuine weak-harmonic-disk theorem first selects a disk from precisely
these original weak equations and truncated-energy hypotheses. Restriction of
the actual weak gradient, followed by the weak-gradient/divergence-to-Laplacian
transfer, supplies the native Weyl-test premise. Weyl regularity on a smaller
contained doubled disk gives a globally smooth scalar representative `W`.

Crucially, the original `G` is only L1. Integration by parts for `W` and native
compact smooth test separation identify every orthonormal component of `G`
with the corresponding true derivative of `W` almost everywhere. This uses
local L1 integrability, with no L2 estimate or continuity hypothesis on `G`.
Transfer the original coupled projection tests along this equality. The
proved smooth weak-projection representative theorem then constructs the
smooth original-data representatives of `a,b` on a further contained disk,
including their actual derivative equations and pointwise unit constraint.

Source: Gu–Yau, `critical-points.pdf`, Theorem 5.4, pp. 18–19, the weak harmonic
disk, Weyl invocation and final scalar projection bootstrap. This module
assembles those analytic steps. The geometric tensor reconstruction and native
Killing-field conclusion are subsequent consequences.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

namespace CriticalPoint

private theorem smoothDisk_restrict_test
    {Ω U : TopologicalSpace.Opens ℂ} (hU : U ≤ Ω)
    {f : ℂ → ℝ} {H : ℂ → ℂ}
    (hweak : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (H x) v * ψ x)) :
    ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ (H x) v * ψ x) := by
  intro v ψ
  let ψΩ : TestFunction Ω ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hU⟩
  have hL (s : Set ℂ) (hs : (U : Set ℂ) ⊆ s) :
      (∫ x in s, f x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        ∫ x : ℂ, f x * fderiv ℝ (ψ : ℂ → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hs (ψ.tsupport_subset h))),
      zero_apply, mul_zero]
  have hR (s : Set ℂ) (hs : (U : Set ℂ) ⊆ s) :
      (∫ x in s, inner ℝ (H x) v * ψ x) = ∫ x : ℂ, inner ℝ (H x) v * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [ψ.zero_on_compl (fun h ↦ hx (hs h)), Pi.zero_apply, mul_zero]
  have h := hweak v ψΩ
  change (∫ x in (Ω : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
    -(∫ x in (Ω : Set ℂ), inner ℝ (H x) v * ψ x) at h
  rwa [hL _ hU, hR _ hU, ← hL _ Subset.rfl, ← hR _ Subset.rfl] at h


/-- Weak and classical gradients agree on the open domain of a smooth representative. -/
theorem gradient_ae_of_local_smooth_representative
    {U : TopologicalSpace.Opens ℂ} {w W : ℂ → ℝ} {G : ℂ → ℂ}
    (hW : ContDiffOn ℝ ∞ W (U : Set ℂ)) (hWae : W =ᵐ[volume.restrict (U : Set ℂ)] w)
    (hG : IntegrableOn G (U : Set ℂ) volume)
    (hweak : ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (U : Set ℂ), inner ℝ (G x) v * ψ x)) :
    (fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ W x))
      =ᵐ[volume.restrict (U : Set ℂ)] G := by
  let e := stdOrthonormalBasis ℝ ℂ
  have hi (i : Fin (Module.finrank ℝ ℂ)) :
      (fun x ↦ fderiv ℝ W x (e i)) =ᵐ[volume.restrict (U : Set ℂ)]
        (fun x ↦ inner ℝ (G x) (e i)) := by
    have hdl : LocallyIntegrableOn (fun x ↦ fderiv ℝ W x (e i)) (U : Set ℂ) volume :=
      ((hW.continuousOn_fderiv_of_isOpen U.isOpen (by simp)).clm_apply continuousOn_const)
        |>.locallyIntegrableOn U.isOpen.measurableSet
    have hgl : LocallyIntegrableOn (fun x ↦ inner ℝ (G x) (e i)) (U : Set ℂ) volume :=
      IntegrableOn.locallyIntegrableOn (hG.inner_const (𝕜 := ℝ) (e i))
    have hz : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ (U : Set ℂ) →
        fderiv ℝ W x (e i) - inner ℝ (G x) (e i) = 0 := by
      apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hdl.sub hgl)
      intro κ hκ hκc hκU
      let ψ : TestFunction U ℝ ⊤ := ⟨κ, hκ, hκc, hκU⟩
      have hI₁ : Integrable (fun x ↦ ψ x * fderiv ℝ W x (e i)) volume := by
        simpa only [smul_eq_mul] using ψ.integrable_smul hdl
      have hI₂ : Integrable (fun x ↦ ψ x * inner ℝ (G x) (e i)) volume := by
        simpa only [smul_eq_mul] using ψ.integrable_smul hgl
      have he : (∫ x in (U : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x (e i)) =
          ∫ x in (U : Set ℂ), W x * fderiv ℝ (ψ : ℂ → ℝ) x (e i) := by
        apply integral_congr_ae
        filter_upwards [hWae] with x hx
        rw [hx]
      have hp : (∫ x in (U : Set ℂ), fderiv ℝ W x (e i) * ψ x) =
          ∫ x in (U : Set ℂ), inner ℝ (G x) (e i) * ψ x :=
        neg_inj.mp ((integral_mul_fderiv_test_on_open hW ψ (e i)).symm.trans (he.symm.trans (hweak (e i) ψ)))
      have hD : (∫ x in (U : Set ℂ), fderiv ℝ W x (e i) * ψ x) =
          ∫ x, fderiv ℝ W x (e i) * ψ x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
      have hR : (∫ x in (U : Set ℂ), inner ℝ (G x) (e i) * ψ x) =
          ∫ x, inner ℝ (G x) (e i) * ψ x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
      rw [hD, hR] at hp
      change (∫ x, ψ x * (fderiv ℝ W x (e i) - inner ℝ (G x) (e i))) = 0
      simp_rw [mul_sub]
      rw [integral_sub hI₁ hI₂, sub_eq_zero]
      simpa only [mul_comm] using hp
    filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).mpr hz] with x hx
    exact sub_eq_zero.mp hx
  filter_upwards [ae_all_iff.mpr hi] with x hx
  apply InnerProductSpace.ext_inner_right_basis e.toBasis
  intro i
  exact (show inner ℝ ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ W x)) (e i) =
    fderiv ℝ W x (e i) from InnerProductSpace.toDual_symm_apply).trans (hx i)

/-- A disk with zero weak divergence has smooth representatives on a smaller
concentric disk. The scalar representative is harmonic there. -/
theorem smooth_projection_at_harmonic_center
    {Ω : TopologicalSpace.Opens ℂ}
    {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ω : Set ℂ)))
    (hunit : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hgradw : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    (hgrada : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((2*b x) • (Complex.I * G x)) v * ψ x))
    (hgradb : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (-(2*a x) • (Complex.I * G x)) v * ψ x))
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hclosed : closedBall c R ⊆ (Ω : Set ℂ))
    (hdiv : ∀ φ : TestFunction (⟨ball c R, isOpen_ball⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤,
      (∫ z in ball c R, fderiv ℝ (φ : ℂ → ℝ) z (G z)) = 0) :
    ∃ r : ℝ, 0 < r ∧ closedBall c r ⊆ (Ω : Set ℂ) ∧
      ∃ W α β : ℂ → ℝ,
        InnerProductSpace.HarmonicOnNhd W (ball c r) ∧ ContDiffOn ℝ ∞ W (ball c r) ∧
        ContDiffOn ℝ ∞ α (ball c r) ∧ ContDiffOn ℝ ∞ β (ball c r) ∧
        W =ᵐ[volume.restrict (ball c r)] w ∧
        α =ᵐ[volume.restrict (ball c r)] a ∧ β =ᵐ[volume.restrict (ball c r)] b ∧
        G =ᵐ[volume.restrict (ball c r)]
          (fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ W x)) ∧
        ∀ x ∈ ball c r, α x ^ 2 + β x ^ 2 = 1 ∧
          HasFDerivAt α (InnerProductSpace.toDual ℝ ℂ
            ((2 * β x) • (Complex.I * ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ W x))))) x ∧
          HasFDerivAt β (InnerProductSpace.toDual ℝ ℂ
            (-(2 * α x) • (Complex.I * ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ W x))))) x := by
  let D : TopologicalSpace.Opens ℂ := ⟨ball c R, isOpen_ball⟩
  have hDΩ : D ≤ Ω := ball_subset_closedBall.trans hclosed
  have hweakΔ := integral_laplacian_eq_zero_of_weak_gradient_divergence
    (hw.mono_set hDΩ) (hG.mono_set hDΩ) (smoothDisk_restrict_test hDΩ hgradw) hdiv
  have hWmargin : closedBall c (2 * (R / 4)) ⊆ (D : Set ℂ) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨W, hW, hhar, hWae⟩ := exists_smooth_harmonicOn_ball_ae_eq_of_weak_laplacian
    (hw.mono_set hDΩ) hweakΔ (by positivity : 0 < R / 4) hWmargin
  let S : TopologicalSpace.Opens ℂ := ⟨ball c (R / 4), isOpen_ball⟩
  have hSΩ : S ≤ Ω :=
    ((ball_subset_ball (by linarith)).trans ball_subset_closedBall).trans hclosed
  let H : ℂ → ℂ := fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ W x)
  have hHae : H =ᵐ[volume.restrict (S : Set ℂ)] G :=
    gradient_ae_of_local_smooth_representative hW.contDiffOn hWae (hG.mono_set hSΩ)
      (smoothDisk_restrict_test hSΩ hgradw)
  have hH : ContDiff ℝ ∞ H :=
    (InnerProductSpace.toDual ℝ ℂ).symm.contDiff.comp (hW.fderiv_right (m := ∞) (by simp))
  have hwaH : ∀ (v : ℂ) (ψ : TestFunction S ℝ ⊤),
      (∫ x in (S : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (S : Set ℂ), inner ℝ ((2 * b x) • (Complex.I * H x)) v * ψ x) := by
    intro v ψ
    rw [smoothDisk_restrict_test hSΩ hgrada v ψ]
    congr 1
    apply integral_congr_ae
    filter_upwards [hHae] with x hx
    rw [hx]
  have hwbH : ∀ (v : ℂ) (ψ : TestFunction S ℝ ⊤),
      (∫ x in (S : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (S : Set ℂ), inner ℝ (-(2 * a x) • (Complex.I * H x)) v * ψ x) := by
    intro v ψ
    rw [smoothDisk_restrict_test hSΩ hgradb v ψ]
    congr 1
    apply integral_congr_ae
    filter_upwards [hHae] with x hx
    rw [hx]
  let r : ℝ := R / 16
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrepMargin : closedBall c (2 * r) ⊆ (S : Set ℂ) :=
    closedBall_subset_ball (by dsimp only [r]; linarith)
  obtain ⟨α, β, hα, hβ, hαae, hβae, hunit', hderiv⟩ :=
    exists_smooth_ae_eq_of_weak_projection_system
      (ha.mono_measure (Measure.restrict_mono hSΩ le_rfl))
      (hb.mono_measure (Measure.restrict_mono hSΩ le_rfl)) hH.contDiffOn
      (ae_restrict_of_ae_restrict_of_subset hSΩ hunit) hwaH hwbH hr hrepMargin
  have hsmall : ball c r ⊆ (S : Set ℂ) := ball_subset_ball (by dsimp only [r]; linarith)
  refine ⟨r, hr, ?_, W, α, β, hhar.mono hsmall, hW.contDiffOn, hα, hβ,
    ae_restrict_of_ae_restrict_of_subset hsmall hWae, hαae, hβae,
    Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsmall hHae), ?_⟩
  · exact ((closedBall_subset_closedBall (by dsimp only [r]; linarith)).trans hclosed)
  · intro x hx
    exact ⟨hunit' x hx, (hderiv x hx).1, (hderiv x hx).2⟩

/-- The genuine weak projection system and original local truncated-energy
bounds give a nonempty smooth disk with all original-data identifications,
including the original L1 gradient and the actual classical coupled system. -/
theorem exists_nonempty_smooth_projection_disk
    {Ω : TopologicalSpace.Opens ℂ} (hne : (Ω : Set ℂ).Nonempty)
    {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ω : Set ℂ)))
    (hunit : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hgradw : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    (hgrada : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((2*b x) • (Complex.I * G x)) v * ψ x))
    (hgradb : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (-(2*a x) • (Complex.I * G x)) v * ψ x))
    (henergy : ∀ (c : ℂ) (ρ : ℝ), 0 < ρ → closedBall c ρ ⊆ (Ω : Set ℂ) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball c ρ ∩ {x | |w x| < (m : ℝ)}) volume ∧
        (∫ x in ball c ρ ∩ {x | |w x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ)) :
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ closedBall c r ⊆ (Ω : Set ℂ) ∧
      ∃ W α β : ℂ → ℝ,
        ContDiffOn ℝ ∞ W (ball c r) ∧
        ContDiffOn ℝ ∞ α (ball c r) ∧ ContDiffOn ℝ ∞ β (ball c r) ∧
        W =ᵐ[volume.restrict (ball c r)] w ∧
        α =ᵐ[volume.restrict (ball c r)] a ∧ β =ᵐ[volume.restrict (ball c r)] b ∧
        G =ᵐ[volume.restrict (ball c r)]
          (fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ W x)) ∧
        ∀ x ∈ ball c r, α x ^ 2 + β x ^ 2 = 1 ∧
          HasFDerivAt α (InnerProductSpace.toDual ℝ ℂ
            ((2 * β x) • (Complex.I * ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ W x))))) x ∧
          HasFDerivAt β (InnerProductSpace.toDual ℝ ℂ
            (-(2 * α x) • (Complex.I * ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ W x))))) x := by
  obtain ⟨c, R, hR, hclosed, hdiv⟩ := exists_nonempty_disk_weakly_harmonic
    hne hw hG ha hb hunit hgradw hgrada hgradb henergy
  obtain ⟨r, hr, hsub, W, α, β, _, hsmooth⟩ := smooth_projection_at_harmonic_center
    hw hG ha hb hunit hgradw hgrada hgradb hR hclosed hdiv
  exact ⟨c, r, hr, hsub, W, α, β, hsmooth⟩

/-- Regular centers for the shifted isothermal system have a harmonic scalar
and smooth representatives of both unit-circle components on one disk. -/
def IsRegularProjectionCenter (U : Set ℂ) (w a b : ℂ → ℝ) (c : ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ closedBall c r ⊆ U ∧ ∃ W α β : ℂ → ℝ,
    InnerProductSpace.HarmonicOnNhd W (ball c r) ∧ ContDiffOn ℝ ∞ W (ball c r) ∧
    ContDiffOn ℝ ∞ α (ball c r) ∧ ContDiffOn ℝ ∞ β (ball c r) ∧
    W =ᵐ[volume.restrict (ball c r)] w ∧ α =ᵐ[volume.restrict (ball c r)] a ∧
    β =ᵐ[volume.restrict (ball c r)] b

/-- The local finiteness assertion of Proposition 5.5 in an isothermal patch
with a common truncated-energy budget. -/
theorem finite_irregular_projection_centers
    {Ω : TopologicalSpace.Opens ℂ} (hvol : volume (Ω : Set ℂ) < ⊤)
    {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ω : Set ℂ)))
    (hunit : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hgradw : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    (hgrada : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((2*b x) • (Complex.I * G x)) v * ψ x))
    (hgradb : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (-(2*a x) • (Complex.I * G x)) v * ψ x))
    {C : ℝ}
    (hE : ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) ((Ω : Set ℂ) ∩ {x | |w x| < (m : ℝ)}) volume ∧
      (∫ x in (Ω : Set ℂ) ∩ {x | |w x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ)) :
    {z ∈ (Ω : Set ℂ) | ¬ IsRegularProjectionCenter Ω w a b z}.Finite := by
  classical
  obtain ⟨N, hN⟩ := exists_regular_center_of_disjoint_disks hvol hw hG ha hb hunit
    hgradw hgrada hgradb hE
  by_contra hinf
  let bad := {z ∈ (Ω : Set ℂ) | ¬ IsRegularProjectionCenter Ω w a b z}
  let points := Set.Infinite.natEmbedding bad (show bad.Infinite from hinf)
  let c (i : Fin N) : ℂ := (points i.val).val
  have hc (i : Fin N) : c i ∈ (Ω : Set ℂ) := (points i.val).property.1
  have hinj : Function.Injective c := fun i j h ↦
    Fin.ext (points.injective (Subtype.ext h))
  have hsub (i : Fin N) : ∀ᶠ r in 𝓝 (0 : ℝ), closedBall (c i) r ⊆ (Ω : Set ℂ) := by
    obtain ⟨t, ht, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds (hc i))
    filter_upwards [gt_mem_nhds ht] with r hr using (closedBall_subset_closedBall hr.le).trans hball
  have hsep (i j : Fin N) : ∀ᶠ r in 𝓝 (0 : ℝ), i ≠ j →
      Disjoint (closedBall (c i) r) (closedBall (c j) r) := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn ↦ (hn hij).elim
    · have hd := dist_pos.mpr (hinj.ne hij)
      filter_upwards [gt_mem_nhds (half_pos hd)] with r hr _
      exact closedBall_disjoint_closedBall (by linarith)
  have hall := (Filter.eventually_all.mpr hsub).and (Filter.eventually_all.mpr
    (fun i ↦ Filter.eventually_all.mpr (hsep i)))
  obtain ⟨s, hh, hs⟩ := ((hall.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  obtain ⟨i, hdiv⟩ := hN c s hs hh.1 (fun {i j} hij ↦ hh.2 i j hij)
  obtain ⟨r, hr, hclosed, W, α, β, hW, hWs, hα, hβ, hWe, hαe, hβe, _⟩ :=
    smooth_projection_at_harmonic_center hw hG ha hb hunit hgradw hgrada hgradb
      hs (hh.1 i) hdiv
  exact (points i.val).property.2 ⟨r, hr, hclosed, W, α, β, hW, hWs, hα, hβ, hWe, hαe, hβe⟩

/-- Restrict the weak equations to a disk on which the local energy
hypothesis supplies one budget for all truncations. -/
theorem finite_irregular_projection_centers_on_ball
    {Ω : TopologicalSpace.Opens ℂ}
    {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set ℂ)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ω : Set ℂ)))
    (hunit : ∀ᵐ x ∂volume.restrict (Ω : Set ℂ), a x ^ 2 + b x ^ 2 = 1)
    (hgradw : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    (hgrada : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((2*b x) • (Complex.I * G x)) v * ψ x))
    (hgradb : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (-(2*a x) • (Complex.I * G x)) v * ψ x))
    (henergy : ∀ c r, 0 < r → closedBall c r ⊆ (Ω : Set ℂ) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball c r ∩ {x | |w x| < (m : ℝ)}) volume ∧
        (∫ x in ball c r ∩ {x | |w x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ K * (m : ℝ))
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : closedBall c r ⊆ (Ω : Set ℂ)) :
    {z ∈ ball c r | ¬ IsRegularProjectionCenter (ball c r) w a b z}.Finite := by
  let U : TopologicalSpace.Opens ℂ := ⟨ball c r, isOpen_ball⟩
  have hU : U ≤ Ω := ball_subset_closedBall.trans hc
  obtain ⟨K, _, hK⟩ := henergy c r hr hc
  exact finite_irregular_projection_centers (Ω := U) measure_ball_lt_top
    (hw.mono_set hU) (hG.mono_set hU)
    (ha.mono_measure (Measure.restrict_mono hU le_rfl))
    (hb.mono_measure (Measure.restrict_mono hU le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hU hunit) (smoothDisk_restrict_test hU hgradw)
    (smoothDisk_restrict_test hU hgrada) (smoothDisk_restrict_test hU hgradb) hK

end CriticalPoint
