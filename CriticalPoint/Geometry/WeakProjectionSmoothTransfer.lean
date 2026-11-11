module

public import CriticalPoint.Analysis.WeakDerivativeSmoothRepresentative
public import CriticalPoint.Geometry.KillingFromCoordinateProjection
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Retaining both original weak projection balances after smoothing

On a nonempty open subset of an actual canonical chart, let `v,G,C,H` be the
original locally integrable scalar, Euclidean gradient, coordinate endomorphism
and operator-valued derivative. The scalar and tensor derivatives satisfy the
genuine compact-test equations. Assume almost-everywhere membership in the
original metric's projection fiber and both actual coordinate balances: gradient
alignment and negative projected-gradient divergence. Smooth local representatives
of `v` and `C`, equal to those same fields almost everywhere on the same restricted
Lebesgue measure, then yield a nonzero local Killing field for the original metric.

Weak-derivative uniqueness identifies `toDual G` and `H` with the actual
Fréchet derivatives of the representatives. Continuity and full support upgrade
the transferred balances, idempotence and trace to pointwise identities. For
metric self-adjointness, expand the actual inverse-frame inner product using the
smooth metric components and upgrade the scalar equality for each fixed pair
of vectors. This takes no uncountable intersection of exceptional sets. The
inverse metric and Levi-Civita correction are the production coordinate formulas;
positive determinant and metric smoothness establish their continuity. The native
`hasLocalKillingField_of_coordinate_projection_balances` then applies with exactly
the original metric instance and constructs the genuine tangent Killing field.

Source: Gu–Yau, `critical-points.pdf`, Propositions 4.4–4.5, pp. 14–15, and the
opening of §5.3, p. 19, after Theorem 5.4. This module proves the transfer after
smooth representatives are supplied. Their construction and the original weak
balance/energy limits remain the responsibility of the preceding source steps.
-/

public section

open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint

local instance smoothTransferEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance smoothTransferEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance smoothTransferDerivativeEndNormed : NormedAddCommGroup (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance smoothTransferDerivativeEndSpace : NormedSpace ℝ (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem smoothTransfer_coefficients_continuous (g : SmoothMetric M) (p : M) :
    (∀ i j, ContinuousOn (fun z ↦ coordinateMetricInverse g p z i j)
      (extChartAt model p).target) ∧
    ContinuousOn (endomorphismConnectionCoordinate g p) (extChartAt model p).target := by
  let S := (extChartAt model p).target
  have hmetric (i j : Fin 2) : ContDiffOn ℝ ∞ (metricComponent g p i j) S :=
    metricComponent_contDiffOn g p i j
  have hD : ContinuousOn (fun z ↦ Matrix.det (fun i j : Fin 2 ↦ metricComponent g p i j z)) S := by
    have heq : (fun z ↦ Matrix.det (fun i j : Fin 2 ↦ metricComponent g p i j z)) =
        fun z ↦ metricComponent g p 0 0 z * metricComponent g p 1 1 z -
          metricComponent g p 0 1 z * metricComponent g p 1 0 z := by
      funext z
      exact Matrix.det_fin_two _
    rw [heq]
    exact ((hmetric 0 0).continuousOn.mul (hmetric 1 1).continuousOn).sub
      ((hmetric 0 1).continuousOn.mul (hmetric 1 0).continuousOn)
  have hDi := hD.inv₀ (fun z hz ↦ (metricComponent_posDef g p hz).det_pos.ne')
  have hinv (k l : Fin 2) : ContinuousOn (fun z ↦ coordinateMetricInverse g p z k l) S := by
    fin_cases k <;> fin_cases l
    · change ContinuousOn (fun z ↦ _ * metricComponent g p 1 1 z) S
      exact hDi.mul (hmetric 1 1).continuousOn
    · change ContinuousOn (fun z ↦ _ * -metricComponent g p 0 1 z) S
      exact hDi.mul (hmetric 0 1).continuousOn.neg
    · change ContinuousOn (fun z ↦ _ * -metricComponent g p 1 0 z) S
      exact hDi.mul (hmetric 1 0).continuousOn.neg
    · change ContinuousOn (fun z ↦ _ * metricComponent g p 0 0 z) S
      exact hDi.mul (hmetric 0 0).continuousOn
  refine ⟨hinv, ?_⟩
  have hpartial (i j k : Fin 2) : ContinuousOn
      (fun z ↦ coordinatePartial (metricComponent g p i j) z k) S :=
    ((hmetric i j).continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target p)
      (by simp)).clm_apply continuousOn_const
  have hΓ (k i j : Fin 2) : ContinuousOn (fun z ↦ coordinateChristoffel g p z k i j) S :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun l _ ↦
      (hinv k l).mul (((hpartial j l i).add (hpartial i l j)).sub (hpartial i j l)))
  apply continuousOn_finsetSum
  intro i _
  apply (ContinuousLinearMap.smulRightL ℝ Plane (Plane →L[ℝ] Plane)
    (EuclideanSpace.proj i)).continuous.comp_continuousOn
  apply continuousOn_finsetSum
  intro j _
  apply (ContinuousLinearMap.smulRightL ℝ Plane Plane
    (EuclideanSpace.proj j)).continuous.comp_continuousOn
  exact continuousOn_finsetSum _ fun k _ ↦ (hΓ k i j).smul continuousOn_const

private theorem smoothTransfer_pairing_continuous (g : SmoothMetric M) (p : M)
    {Ω : Set Plane} (htarget : Ω ⊆ (extChartAt model p).target)
    {a b : Plane → Plane} (ha : ContinuousOn a Ω) (hb : ContinuousOn b Ω) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    ContinuousOn (fun z ↦ inner ℝ
      (τ.symmL ℝ ((extChartAt model p).symm z) (a z))
      (τ.symmL ℝ ((extChartAt model p).symm z) (b z))) Ω := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hsum : ContinuousOn (fun z ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      a z i * (b z j * metricComponent g p i j z)) Ω := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact ((EuclideanSpace.proj i).continuous.comp_continuousOn ha).mul
      (((EuclideanSpace.proj j).continuous.comp_continuousOn hb).mul
        ((metricComponent_contDiffOn g p i j).continuousOn.mono htarget))
  apply hsum.congr
  intro z hz
  have hrepr (v : Plane) : v = ∑ i : Fin 2, v i • EuclideanSpace.single i 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v).symm
  conv_lhs => dsimp only; rw [hrepr (a z), hrepr (b z)]
  simp only [map_sum, map_smul]
  rw [sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [metricComponent_eq_coordinateFrame_inner g p i j (htarget hz)]
  dsimp only [coordinateFrame]

/-- Smooth AE representatives preserve the original weak projection balances and
 yield a nonzero local Killing field for the original metric. -/
public theorem pointwise_balances_of_smooth_ae_weak_coordinate_balances
    (g : SmoothMetric M) (p : M) {Ω : TopologicalSpace.Opens Plane}
    (htarget : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (v : Plane → ℝ) (G : Plane → Plane)
    (C : Plane → Plane →L[ℝ] Plane) (H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane)
    (_hv : LocallyIntegrableOn v (Ω : Set Plane) volume)
    (hG : LocallyIntegrableOn G (Ω : Set Plane) volume)
    (_hC : LocallyIntegrableOn C (Ω : Set Plane) volume)
    (hH : LocallyIntegrableOn H (Ω : Set Plane) volume)
    (hweakv : ∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), v z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), inner ℝ (G z) a * ψ z))
    (hweakC : ∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane)
        (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (C z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (H z a) * ψ z))
    (hfiber : ∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z)
    (halign : ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z))) =
        canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z)))
    (hbalance : ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      canonicalEndomorphismDivergence g p z (C z) (H z) =
        -(C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z)))))
    (f : Plane → ℝ) (Chat : Plane → Plane →L[ℝ] Plane)
    (hf : ContDiffOn ℝ ∞ f (Ω : Set Plane))
    (hChat : ContDiffOn ℝ ∞ Chat (Ω : Set Plane))
    (hfeq : f =ᵐ[volume.restrict (Ω : Set Plane)] v)
    (hChateq : Chat =ᵐ[volume.restrict (Ω : Set Plane)] C) :
    (∀ z ∈ Ω, Chat z ∈ chartProjectionFiber g p z) ∧
    (∀ z ∈ Ω, Chat z (canonicalMetricGradient g p z (fderiv ℝ f z)) =
      canonicalMetricGradient g p z (fderiv ℝ f z)) ∧
    ∀ z ∈ Ω, canonicalEndomorphismDivergence g p z (Chat z) (fderiv ℝ Chat z) =
      -(Chat z (canonicalMetricGradient g p z (fderiv ℝ f z))) := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hGder : (fun z ↦ InnerProductSpace.toDual ℝ Plane (G z))
      =ᵐ[volume.restrict (Ω : Set Plane)] fderiv ℝ f := by
    have hGD : LocallyIntegrableOn (fun z ↦ InnerProductSpace.toDual ℝ Plane (G z))
        (Ω : Set Plane) volume :=
      (InnerProductSpace.toDual ℝ Plane).toContinuousLinearEquiv.toContinuousLinearMap.locallyIntegrableOn_comp hG
    apply weak_derivative_ae_eq_fderiv_of_ae_eq_contDiffOn hGD hf hfeq
    intro ell a ψ
    have hel (r : ℝ) : ell r = ell 1 * r := by
      simpa only [smul_eq_mul, mul_one, mul_comm] using ell.map_smul r 1
    have hell : ell = (ell 1) • ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro r
      exact hel r
    rw [hell]
    simp only [InnerProductSpace.toDual_apply_apply]
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_assoc, integral_const_mul]
    rw [hweakv a ψ, mul_neg]
  have hHder := weak_derivative_ae_eq_fderiv_of_ae_eq_contDiffOn hH hChat hChateq hweakC
  have hdata : ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      Chat z ∈ chartProjectionFiber g p z ∧
      Chat z (canonicalMetricGradient g p z (fderiv ℝ f z)) =
        canonicalMetricGradient g p z (fderiv ℝ f z) ∧
      canonicalEndomorphismDivergence g p z (Chat z) (fderiv ℝ Chat z) =
        -(Chat z (canonicalMetricGradient g p z (fderiv ℝ f z))) := by
    filter_upwards [hGder, hHder, hChateq, hfiber, halign, hbalance]
      with z hGz hHz hCz hFz hAz hBz
    rw [← hCz] at hFz hAz hBz
    rw [hGz] at hAz hBz
    rw [hHz] at hBz
    exact ⟨hFz, hAz, hBz⟩
  obtain ⟨hinv, hΓ⟩ := smoothTransfer_coefficients_continuous g p
  have hDf := hf.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)
  have hDC := hChat.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)
  have hgrad : ContinuousOn (fun z ↦ canonicalMetricGradient g p z (fderiv ℝ f z))
      (Ω : Set Plane) := by
    apply continuousOn_finsetSum
    intro i _
    exact (continuousOn_finsetSum _ fun j _ ↦
      ((hinv i j).mono htarget).mul (hDf.clm_apply continuousOn_const)).smul (continuousOn_const (c := EuclideanSpace.single i (1 : ℝ)))
  have hprojected := hChat.continuousOn.clm_apply hgrad
  have hdiv : ContinuousOn
      (fun z ↦ canonicalEndomorphismDivergence g p z (Chat z) (fderiv ℝ Chat z))
      (Ω : Set Plane) := by
    apply continuousOn_finsetSum
    intro k _
    refine (continuousOn_finsetSum _ (fun l _ ↦ ((hinv k l).mono htarget).mul ?_)).smul
      (continuousOn_const (c := EuclideanSpace.single k (1 : ℝ)))
    apply continuousOn_finsetSum
    intro i _
    have hterm : ContinuousOn (fun z ↦
        fderiv ℝ Chat z (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) +
        endomorphismConnectionCoordinate g p z (EuclideanSpace.single i 1)
          (Chat z (EuclideanSpace.single l 1)) -
        Chat z (endomorphismConnectionCoordinate g p z (EuclideanSpace.single i 1)
          (EuclideanSpace.single l 1))) (Ω : Set Plane) :=
      (((hDC.clm_apply continuousOn_const).clm_apply continuousOn_const).add
        (((hΓ.mono htarget).clm_apply continuousOn_const).clm_apply
          (hChat.continuousOn.clm_apply continuousOn_const))).sub
        (hChat.continuousOn.clm_apply
          (((hΓ.mono htarget).clm_apply continuousOn_const).clm_apply continuousOn_const))
    exact (EuclideanSpace.proj i).continuous.comp_continuousOn hterm
  refine ⟨?_, ?_, ?_⟩
  · have hidem := Measure.eqOn_open_of_ae_eq (hdata.mono fun z hz ↦ hz.1.1) Ω.isOpen
      (hChat.continuousOn.clm_comp hChat.continuousOn) hChat.continuousOn
    let tr : (Plane →L[ℝ] Plane) →ₗ[ℝ] ℝ :=
      (LinearMap.trace ℝ Plane).comp (ContinuousLinearMap.coeLM ℝ)
    have htrace := Measure.eqOn_open_of_ae_eq (hdata.mono fun z hz ↦ hz.1.2.1) Ω.isOpen
      (tr.continuous_of_finiteDimensional.comp_continuousOn hChat.continuousOn)
      continuousOn_const
    intro z hz
    refine ⟨hidem hz, htrace hz, ?_⟩
    intro a b
    have heq := Measure.eqOn_open_of_ae_eq (hdata.mono fun w hw ↦ hw.1.2.2 a b) Ω.isOpen
      (smoothTransfer_pairing_continuous g p htarget
        (hChat.continuousOn.clm_apply continuousOn_const) continuousOn_const)
      (smoothTransfer_pairing_continuous g p htarget continuousOn_const
        (hChat.continuousOn.clm_apply continuousOn_const))
    exact heq hz
  · exact Measure.eqOn_open_of_ae_eq (hdata.mono fun z hz ↦ hz.2.1) Ω.isOpen
      hprojected hgrad
  · exact Measure.eqOn_open_of_ae_eq (hdata.mono fun z hz ↦ hz.2.2) Ω.isOpen
      hdiv hprojected.neg

/-- Smooth representatives of the weak chart balances give a local Killing field. -/
public theorem hasLocalKillingField_of_smooth_ae_weak_coordinate_balances
    (g : SmoothMetric M) (p : M) {Ω : TopologicalSpace.Opens Plane}
    (hne : (Ω : Set Plane).Nonempty) (htarget : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (v : Plane → ℝ) (G : Plane → Plane)
    (C : Plane → Plane →L[ℝ] Plane) (H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane)
    (_hv : LocallyIntegrableOn v (Ω : Set Plane) volume)
    (hG : LocallyIntegrableOn G (Ω : Set Plane) volume)
    (_hC : LocallyIntegrableOn C (Ω : Set Plane) volume)
    (hH : LocallyIntegrableOn H (Ω : Set Plane) volume)
    (hweakv : ∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), v z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), inner ℝ (G z) a * ψ z))
    (hweakC : ∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane)
        (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (C z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (H z a) * ψ z))
    (hfiber : ∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z)
    (halign : ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z))) =
        canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z)))
    (hbalance : ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      canonicalEndomorphismDivergence g p z (C z) (H z) =
        -(C z (canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z)))))
    (f : Plane → ℝ) (Chat : Plane → Plane →L[ℝ] Plane)
    (hf : ContDiffOn ℝ ∞ f (Ω : Set Plane))
    (hChat : ContDiffOn ℝ ∞ Chat (Ω : Set Plane))
    (hfeq : f =ᵐ[volume.restrict (Ω : Set Plane)] v)
    (hChateq : Chat =ᵐ[volume.restrict (Ω : Set Plane)] C) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    HasLocalKillingField (M := M) := by
  obtain ⟨hF, hA, hB⟩ := pointwise_balances_of_smooth_ae_weak_coordinate_balances g p htarget
    v G C H _hv hG _hC hH hweakv hweakC hfiber halign hbalance f Chat hf hChat hfeq hChateq
  exact hasLocalKillingField_of_coordinate_projection_balances g p Ω.isOpen hne htarget
    Chat f hChat hf hF hA hB

end CriticalPoint
