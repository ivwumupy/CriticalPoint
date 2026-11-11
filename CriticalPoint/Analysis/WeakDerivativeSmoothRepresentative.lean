module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Original weak derivatives of smooth representatives

On an open subset of the native model plane, a finite-dimensional real
normed-space-valued field has an original locally L1 operator-valued weak
derivative `H`. The weak derivative is specified by the actual compact scalar
test equations for every continuous linear functional and constant direction.
If a smooth local representative equals the original field almost everywhere,
then `H` equals its actual Fréchet derivative almost everywhere on that same
open set, with respect to the original Lebesgue volume.

Compact support and local smoothness justify integration by parts without
extending the representative or imposing global integrability. Scalar test
separation then identifies each component of the original derivative. Finite
bases of the domain and target make the componentwise exceptional sets a
single null set and recover equality of the continuous linear maps. The target
keeps its original norm; no inner product on the target is introduced.

This is the derivative-identification step needed to retain both original
projection balances from Gu–Yau, `critical-points.pdf`, Propositions 4.4–4.5,
pp. 14–15, after the smooth representative construction of Theorem 5.4 and at
the start of §5.3, p. 19. The native metric, Levi-Civita divergence and
Riemannian volume belong to the geometric consumers; this lemma preserves
their original coordinate fields and jets.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace CriticalPoint

private theorem smoothRepresentative_ibp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens Plane} {u : Plane → E}
    (hu : ContDiffOn ℝ ∞ u (Ω : Set Plane))
    (ell : E →L[ℝ] ℝ) (ψ : TestFunction Ω ℝ ⊤) (v : Plane) :
    (∫ x in (Ω : Set Plane), ell (u x) * fderiv ℝ (ψ : Plane → ℝ) x v) =
      -(∫ x in (Ω : Set Plane), ell (fderiv ℝ u x v) * ψ x) := by
  have hD : ContinuousOn (fderiv ℝ u) (Ω : Set Plane) :=
    hu.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)
  have hprod (a b : Plane → ℝ) (ha : ContinuousOn a (Ω : Set Plane))
      (hb : Continuous b) (hbs : tsupport b ⊆ (Ω : Set Plane))
      (hbk : HasCompactSupport b) : Integrable (fun x ↦ a x * b x) volume := by
    have hs : tsupport (fun x ↦ a x * b x) ⊆ tsupport b := tsupport_mul_subset_right
    have hc : Continuous (fun x ↦ a x * b x) :=
      (ha.mul hb.continuousOn).continuous_of_tsupport_subset Ω.isOpen (hs.trans hbs)
    exact hc.integrable_of_hasCompactSupport hbk.mul_left
  have htestD : Continuous (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x v) :=
    (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have htestDs : tsupport (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x v) ⊆
      tsupport (ψ : Plane → ℝ) := tsupport_fderiv_apply_subset ℝ _
  have htestDk : HasCompactSupport (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x v) :=
    ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) htestDs
  have hL := hprod (fun x ↦ ell (u x)) _
    (ell.continuous.comp_continuousOn hu.continuousOn) htestD
    (htestDs.trans ψ.tsupport_subset) htestDk
  have hR := hprod (fun x ↦ ell (fderiv ℝ u x v)) _
    (ell.continuous.comp_continuousOn (hD.clm_apply continuousOn_const))
    ψ.continuous ψ.tsupport_subset ψ.hasCompactSupport
  have hM := hprod (fun x ↦ ell (u x)) (ψ : Plane → ℝ)
    (ell.continuous.comp_continuousOn hu.continuousOn)
    ψ.continuous ψ.tsupport_subset ψ.hasCompactSupport
  have hfull : (∫ x, ell (u x) * fderiv ℝ (ψ : Plane → ℝ) x v) =
      -(∫ x, ell (fderiv ℝ u x v) * ψ x) := by
    apply integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ)
      (f' := fun x ↦ ell.comp (fderiv ℝ u x))
      (g' := fderiv ℝ (ψ : Plane → ℝ)) hR hL hM
    · intro x hx
      exact ell.hasFDerivAt.comp x
        ((hu.contDiffAt (Ω.isOpen.mem_nhds (ψ.tsupport_subset hx))).differentiableAt
          (by simp)).hasFDerivAt
    · intro x _
      exact (ψ.contDiff.differentiable (by simp) x).hasFDerivAt
  have hset (a : Plane → ℝ) (hs : tsupport a ⊆ tsupport (ψ : Plane → ℝ)) :
      (∫ x in (Ω : Set Plane), a x) = ∫ x, a x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (ψ.tsupport_subset (hs h)))
  rw [hset _ (tsupport_mul_subset_right.trans htestDs), hset _ tsupport_mul_subset_right]
  exact hfull

/-- The original locally integrable operator-valued weak derivative agrees almost
 everywhere with the actual derivative of any smooth local AE representative.
 The target retains its given finite-dimensional norm, including operator norms. -/
theorem weak_derivative_ae_eq_fderiv_of_ae_eq_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : TopologicalSpace.Opens Plane} {f u : Plane → E}
    {H : Plane → Plane →L[ℝ] E}
    (hH : LocallyIntegrableOn H (Ω : Set Plane) volume)
    (hu : ContDiffOn ℝ ∞ u (Ω : Set Plane))
    (hueq : u =ᵐ[volume.restrict (Ω : Set Plane)] f)
    (hweak : ∀ (ell : E →L[ℝ] ℝ) (v : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set Plane), ell (f x) * fderiv ℝ (ψ : Plane → ℝ) x v) =
        -(∫ x in (Ω : Set Plane), ell (H x v) * ψ x)) :
    H =ᵐ[volume.restrict (Ω : Set Plane)] fderiv ℝ u := by
  classical
  have hD : ContinuousOn (fderiv ℝ u) (Ω : Set Plane) :=
    hu.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)
  have heq (ell : E →L[ℝ] ℝ) (v : Plane) :
      (fun x ↦ ell (H x v)) =ᵐ[volume.restrict (Ω : Set Plane)]
        (fun x ↦ ell (fderiv ℝ u x v)) := by
    have hHl : LocallyIntegrableOn (fun x ↦ ell (H x v)) (Ω : Set Plane) volume :=
      (ell.comp (ContinuousLinearMap.apply ℝ E v)).locallyIntegrableOn_comp hH
    have hDl : LocallyIntegrableOn (fun x ↦ ell (fderiv ℝ u x v))
        (Ω : Set Plane) volume :=
      (ell.continuous.comp_continuousOn (hD.clm_apply continuousOn_const)).locallyIntegrableOn
        Ω.isOpen.measurableSet
    have hz : ∀ᵐ x ∂(volume : Measure Plane), x ∈ (Ω : Set Plane) →
        ell (H x v) - ell (fderiv ℝ u x v) = 0 := by
      apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hHl.sub hDl)
      intro κ hκ hκc hκΩ
      let ψ : TestFunction Ω ℝ ⊤ := ⟨κ, hκ, hκc, hκΩ⟩
      have hI₁ : Integrable (fun x ↦ ψ x * ell (H x v)) volume := by
        simpa only [smul_eq_mul] using ψ.integrable_smul hHl
      have hI₂ : Integrable (fun x ↦ ψ x * ell (fderiv ℝ u x v)) volume := by
        simpa only [smul_eq_mul] using ψ.integrable_smul hDl
      have hleft : (∫ x in (Ω : Set Plane), ell (f x) * fderiv ℝ (ψ : Plane → ℝ) x v) =
          ∫ x in (Ω : Set Plane), ell (u x) * fderiv ℝ (ψ : Plane → ℝ) x v := by
        apply integral_congr_ae
        filter_upwards [hueq] with x hx
        rw [hx]
      have hp : (∫ x in (Ω : Set Plane), ell (H x v) * ψ x) =
          ∫ x in (Ω : Set Plane), ell (fderiv ℝ u x v) * ψ x :=
        neg_inj.mp ((hweak ell v ψ).symm.trans
          (hleft.trans (smoothRepresentative_ibp hu ell ψ v)))
      have hset (a : Plane → ℝ) :
          (∫ x in (Ω : Set Plane), a x * ψ x) = ∫ x, a x * ψ x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
      rw [hset, hset] at hp
      change (∫ x, ψ x * (ell (H x v) - ell (fderiv ℝ u x v))) = 0
      simp_rw [mul_sub]
      rw [integral_sub hI₁ hI₂, sub_eq_zero]
      simpa only [mul_comm] using hp
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mpr hz] with x hx
    exact sub_eq_zero.mp hx
  let a := Module.finBasis ℝ Plane
  let b := Module.finBasis ℝ E
  let ell : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  have hcoords : ∀ᵐ x ∂volume.restrict (Ω : Set Plane), ∀ i j,
      ell i (H x (a j)) = ell i (fderiv ℝ u x (a j)) :=
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (fun j ↦ heq (ell i) (a j)))
  filter_upwards [hcoords] with x hx
  apply ContinuousLinearMap.coe_injective
  apply a.ext
  intro j
  apply b.equivFunL.injective
  funext i
  exact hx i j

end CriticalPoint
