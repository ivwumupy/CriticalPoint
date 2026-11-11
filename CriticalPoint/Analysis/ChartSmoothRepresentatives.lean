module

public import CriticalPoint.Analysis.WeakTensorChartChange
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic

/-!
# Smooth representatives pulled back through tensor conjugation

Let `e` be a genuine smooth open partial homeomorphism between finite-dimensional
real inner product spaces, with smooth inverse. If a scalar `fhat` and an
endomorphism `Chat` are smooth on a nonempty open set `V` compactly contained in
`e.target`, and agree almost everywhere with the actual scalar transform and
conjugated original endomorphism, they give smooth representatives of the
original fields on `U = e.source ∩ e ⁻¹' V`. This open set is nonempty and its
closure is compact and contained in the true source.

The representatives are literally `fhat ∘ e` and
`D(e.symm)(e x) ∘ Chat(e x) ∘ De(x)`. Smoothness follows from smooth derivatives,
composition and operator composition. Differentiating the actual partial inverse
law cancels the conjugation. The inverse chart sends exceptional null sets to
null sets by the differentiable-null-image theorem from the Jacobian API. For
different coordinate models, its invertible derivative first gives equality of
dimensions; orthonormal bases then supply a volume-preserving linear isometry
used only in this null-set argument. Thus the theorem applies directly to the
model plane and the complex plane, without assuming the chart itself is an
isometry. The measures are their original Euclidean volumes.

This is the coordinate representative transfer needed after the smooth disk of
Gu--Yau, `critical-points.pdf`, Theorem 5.4, before using Propositions 4.4--4.5
pointwise in Section 5.3 (pp. 14--15, 18--20). For complex coordinates the tensor
hypothesis is the literal `chartConjugateEndomorphism` from
`WeakTensorChartChange`. The original scalar and tensor AE identifications are
retained for the subsequent transfer of their genuine weak equations to smooth
balances for the original metric.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace CriticalPoint

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
private theorem representatives_inverse_derivative
    (e : OpenPartialHomeomorph E F)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {x : E} (hx : x ∈ e.source) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E := by
  have hD := ((hes.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt
    (by simp)).hasFDerivAt.comp x
      (((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
  have heq : (e.symm ∘ e : E → E) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  exact hD.unique ((hasFDerivAt_id x).congr_of_eventuallyEq heq)

private theorem representatives_ae_pullback
    (J : E ≃ₗᵢ[ℝ] F) (e : OpenPartialHomeomorph E F)
    (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {V : Set F} (hV : IsOpen V) (hVt : V ⊆ e.target)
    {P : F → Prop} (hP : ∀ᵐ y ∂volume.restrict V, P y) :
    ∀ᵐ x ∂volume.restrict (e.source ∩ e ⁻¹' V), P (e x) := by
  have hzero : volume {y | y ∈ V ∧ ¬ P y} = 0 := by
    simpa only [not_imp] using ae_iff.mp ((ae_restrict_iff' hV.measurableSet).mp hP)
  have himage : volume ((fun y ↦ J (e.symm y)) '' {y | y ∈ V ∧ ¬ P y}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((J.toContinuousLinearEquiv.contDiff.comp_contDiffOn hes).differentiableOn
        (by simp) |>.mono (fun _ hy ↦ hVt hy.1)) hzero
  have hinv : J ⁻¹' ((fun y ↦ J (e.symm y)) '' {y | y ∈ V ∧ ¬ P y}) =
      e.symm '' {y | y ∈ V ∧ ¬ P y} := by
    ext x
    simp only [mem_preimage, mem_image, J.injective.eq_iff]
  have hnull : volume (e.symm '' {y | y ∈ V ∧ ¬ P y}) = 0 := by
    rw [← hinv]
    exact le_antisymm ((J.measurePreserving.measure_preimage_le _).trans_eq himage) bot_le
  apply (ae_restrict_iff' (e.isOpen_inter_preimage hV).measurableSet).mpr
  apply ae_iff.mpr
  apply measure_mono_null _ hnull
  intro x hx
  simp only [mem_ofPred_eq, not_imp] at hx
  exact ⟨e x, ⟨hx.1.2, hx.2⟩, e.left_inv hx.1.1⟩

/-- Smooth chart representatives pull back to smooth representatives of the original fields
on the actual source patch, with compact containment and both AE identifications. -/
theorem exists_smooth_representatives_of_conjugate_chart_ae
    (e : OpenPartialHomeomorph E F)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {V : Set F} (hV : IsOpen V) (hne : V.Nonempty)
    (hcompact : IsCompact (closure V)) (hVt : closure V ⊆ e.target)
    (f : E → ℝ) (C : E → E →L[ℝ] E)
    (fhat : F → ℝ) (Chat : F → F →L[ℝ] F)
    (hfhat : ContDiffOn ℝ ∞ fhat V) (hChat : ContDiffOn ℝ ∞ Chat V)
    (hf : fhat =ᵐ[volume.restrict V] (fun y ↦ f (e.symm y)))
    (hC : Chat =ᵐ[volume.restrict V] (fun y ↦
      (fderiv ℝ e (e.symm y)).comp ((C (e.symm y)).comp (fderiv ℝ e.symm y)))) :
    let U := e.source ∩ e ⁻¹' V
    IsOpen U ∧ U.Nonempty ∧ IsCompact (closure U) ∧ closure U ⊆ e.source ∧
      ∃ (ftilde : E → ℝ) (Ctilde : E → E →L[ℝ] E),
        ContDiffOn ℝ ∞ ftilde U ∧ ContDiffOn ℝ ∞ Ctilde U ∧
        ftilde =ᵐ[volume.restrict U] f ∧ Ctilde =ᵐ[volume.restrict U] C ∧
        (∀ x ∈ U, ftilde x = fhat (e x)) ∧
        (∀ x ∈ U, Ctilde x =
          (fderiv ℝ e.symm (e x)).comp ((Chat (e x)).comp (fderiv ℝ e x))) := by
  let U := e.source ∩ e ⁻¹' V
  have hVt' : V ⊆ e.target := subset_closure.trans hVt
  have hU : IsOpen U := e.isOpen_inter_preimage hV
  have hUne : U.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    refine ⟨e.symm y, e.map_target (hVt' hy), ?_⟩
    change e (e.symm y) ∈ V
    rwa [e.right_inv (hVt' hy)]
  obtain ⟨x₀, hx₀⟩ := hUne
  have hinverse := representatives_inverse_derivative e he hes hx₀.1
  have hinverse' : (fderiv ℝ e x₀).comp (fderiv ℝ e.symm (e x₀)) =
      ContinuousLinearMap.id ℝ F := by
    simpa only [OpenPartialHomeomorph.symm_symm, e.left_inv hx₀.1] using
      representatives_inverse_derivative e.symm hes he (e.map_source hx₀.1)
  let L : E ≃ₗ[ℝ] F :=
    { (fderiv ℝ e x₀).toLinearMap with
      invFun := fderiv ℝ e.symm (e x₀)
      left_inv := fun v ↦ congrArg (fun T : E →L[ℝ] E ↦ T v) hinverse
      right_inv := fun v ↦ congrArg (fun T : F →L[ℝ] F ↦ T v) hinverse' }
  let J : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).repr.trans
    (((stdOrthonormalBasis ℝ F).reindex (finCongr L.finrank_eq.symm)).repr.symm)
  have hK : IsCompact (e.symm '' closure V) :=
    hcompact.image_of_continuousOn (e.continuousOn_symm.mono hVt)
  have hUK : U ⊆ e.symm '' closure V := by
    intro x hx
    exact ⟨e x, subset_closure hx.2, e.left_inv hx.1⟩
  have hclUK : closure U ⊆ e.symm '' closure V := closure_minimal hUK hK.isClosed
  have hclUs : closure U ⊆ e.source := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hclUK hx
    exact e.map_target (hVt hy)
  let ftilde : E → ℝ := fun x ↦ fhat (e x)
  let Ctilde : E → E →L[ℝ] E := fun x ↦
    (fderiv ℝ e.symm (e x)).comp ((Chat (e x)).comp (fderiv ℝ e x))
  have hftilde : ContDiffOn ℝ ∞ ftilde U :=
    hfhat.comp (he.mono inter_subset_left) (fun _ hx ↦ hx.2)
  have hCtilde : ContDiffOn ℝ ∞ Ctilde U := by
    apply ((hes.fderiv_of_isOpen e.open_target (m := ∞) (by simp)).comp
      (he.mono inter_subset_left) (fun _ hx ↦ e.map_source hx.1)).clm_comp
    exact (hChat.comp (he.mono inter_subset_left) (fun _ hx ↦ hx.2)).clm_comp
      ((he.fderiv_of_isOpen e.open_source (m := ∞) (by simp)).mono inter_subset_left)
  refine ⟨hU, ⟨x₀, hx₀⟩, hK.of_isClosed_subset isClosed_closure hclUK, hclUs,
    ftilde, Ctilde, hftilde, hCtilde, ?_, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · filter_upwards [representatives_ae_pullback J e hes hV hVt' hf,
      ae_restrict_mem hU.measurableSet] with x hx hxu
    simpa only [ftilde, e.left_inv hxu.1] using hx
  · filter_upwards [representatives_ae_pullback J e hes hV hVt' hC,
      ae_restrict_mem hU.measurableSet] with x hx hxu
    dsimp only [Ctilde]
    rw [hx, e.left_inv hxu.1]
    have hderiv := representatives_inverse_derivative e he hes hxu.1
    ext v
    have hinv (w : E) : fderiv ℝ e.symm (e x) (fderiv ℝ e x w) = w :=
      congrArg (fun L : E →L[ℝ] E ↦ L w) hderiv
    simp only [ContinuousLinearMap.comp_apply, hinv]

end CriticalPoint
