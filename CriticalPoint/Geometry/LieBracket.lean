module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Directional derivatives and the scalar Lie-bracket identity

A smooth scalar function differentiated along a smooth vector field is smooth.
The actual manifold Lie bracket acts on scalar functions as the commutator of
the two directional derivatives. The scalar and both vector fields need be
smooth only at the evaluation point. The global scalar version is a direct
wrapper with its original API. No metric assumptions are needed: these facts
hold on the boundaryless smooth surface underlying the development.

For the commutator, transfer the function and vector fields to `extChartAt`.
The chain rule and invertibility of the chart differential identify the
coordinate directional derivatives. Local scalar differentiability near the
point follows from eventual C1, transported by the continuous inverse chart;
no eventual C∞ assertion is used. Equality near the chart center then
identifies the second derivatives, and Mathlib's normed-space Lie-bracket
identity proves the result. The model has no boundary, so the chart computation
uses ordinary rather than one-sided derivatives.

These are the standard differential-calculus identities needed for the
symmetric Hessian and smooth Levi-Civita calculus used in Gu–Yau,
`critical-points.pdf`, §2. The normed-space identity is Mathlib's
`VectorField.fderiv_apply_lieBracket`.
-/

@[expose] public section

open Bundle Filter Set VectorField
open scoped Manifold ContDiff Topology

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- Differentiation of a smooth scalar function along a smooth field is smooth. -/
theorem directional_contMDiffAt {u : M → ℝ} {X : ∀ y : M, TangentSpace model y}
    {x : M} (hu : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ u x)
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x) :
    ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (fun y ↦ mvfderiv model u y (X y)) x := by
  have ht := hu.contMDiffAt_tangentMap (X := (X x : TangentBundle model M))
    (m := ∞) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).contMDiffAt.comp x
    (ht.comp x hX)

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold model ∞ M] in
private lemma scalar_mvfderiv_chart {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u x) :
    mvfderiv model u x =
      fderiv ℝ (u ∘ (extChartAt model x).symm) (extChartAt model x x) := by
  simpa [writtenInExtChartAt, model] using hu.mvfderiv

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold model ∞ M] in
private lemma scalar_contDiff_chart {u : M → ℝ} {x : M}
    (hu : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ u x) :
    ContDiffAt ℝ ∞ (u ∘ (extChartAt model x).symm) (extChartAt model x x) := by
  simpa [model, contDiffWithinAt_univ] using (contMDiffAt_iff.mp hu).2

set_option backward.isDefEq.respectTransparency false in
private lemma scalar_deriv_pullback {u : M → ℝ}
    (X : ∀ y : M, TangentSpace model y) (x : M) {y : Plane}
    (hy : y ∈ (extChartAt model x).target)
    (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u ((extChartAt model x).symm y)) :
    fderiv ℝ (u ∘ (extChartAt model x).symm) y
        (mpullbackWithin model model (extChartAt model x).symm X (range model) y) =
      mvfderiv model u ((extChartAt model x).symm y) (X ((extChartAt model x).symm y)) := by
  have hc : MDifferentiableAt model model (extChartAt model x).symm y := by
    simpa [model, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm hy)
  have hi : (mfderiv model model (extChartAt model x).symm y).IsInvertible := by
    simpa [model] using isInvertible_mfderivWithin_extChartAt_symm hy
  have hd := mvfderiv_comp y hu hc
  have hde := congrArg (fun L ↦ L
    (mpullbackWithin model model (extChartAt model x).symm X (range model) y)) hd
  have hr : range model = (univ : Set Plane) := by simp [model]
  simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    mpullbackWithin, hr, mfderivWithin_univ] at hde
  change fderiv ℝ (u ∘ (extChartAt model x).symm) y
      ((mfderiv model model (extChartAt model x).symm y).inverse
        (X ((extChartAt model x).symm y))) =
    mvfderiv model u ((extChartAt model x).symm y)
      ((mfderiv model model (extChartAt model x).symm y)
        ((mfderiv model model (extChartAt model x).symm y).inverse
          (X ((extChartAt model x).symm y)))) at hde
  rw [hi.self_apply_inverse] at hde
  simpa [mpullbackWithin, model] using hde

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
set_option backward.isDefEq.respectTransparency false in
/-- The scalar Lie-bracket commutator requires smoothness only at the point. -/
theorem mvfderiv_mlieBracketAt {u : M → ℝ}
    {V W : ∀ y : M, TangentSpace model y} {x : M}
    (hu : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ u x)
    (hV : ContMDiffAt model model.tangent ∞ (fun y ↦ (V y : TangentBundle model M)) x)
    (hW : ContMDiffAt model model.tangent ∞ (fun y ↦ (W y : TangentBundle model M)) x) :
    mvfderiv model u x (mlieBracket model V W x) =
      mvfderiv model (fun y ↦ mvfderiv model u y (W y)) x (V x) -
        mvfderiv model (fun y ↦ mvfderiv model u y (V y)) x (W x) := by
  let V' : Plane → Plane := mpullbackWithin model model (extChartAt model x).symm V (range model)
  let W' : Plane → Plane := mpullbackWithin model model (extChartAt model x).symm W (range model)
  have hr : range model = (univ : Set Plane) := by simp [model]
  have ht : (extChartAt model x).target ∈ 𝓝 (extChartAt model x x) := by
    simpa only [hr, nhdsWithin_univ] using extChartAt_target_mem_nhdsWithin (I := model) x
  have hucM : ∀ᶠ y in 𝓝 x, ContMDiffAt model 𝓘(ℝ, ℝ) 1 u y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hu.of_le (by simp))
  have hc : Tendsto (extChartAt model x).symm
      (𝓝 (extChartAt model x x)) (𝓝 x) := by
    simpa only [ContinuousAt, extChartAt_to_inv] using
      (continuousAt_extChartAt_symm (I := model) x)
  have huc : ∀ᶠ y in 𝓝 (extChartAt model x x),
      MDifferentiableAt model 𝓘(ℝ, ℝ) u ((extChartAt model x).symm y) := by
    filter_upwards [hc.eventually hucM] with y hy
    exact hy.mdifferentiableAt one_ne_zero
  have hVp : DifferentiableAt ℝ V' (extChartAt model x x) := by
    simpa only [V', hr, preimage_univ, univ_inter, differentiableWithinAt_univ] using
      (hV.mdifferentiableAt (by simp)).mdifferentiableWithinAt
        (s := univ) |>.differentiableWithinAt_mpullbackWithin_vectorField
  have hWp : DifferentiableAt ℝ W' (extChartAt model x x) := by
    simpa only [W', hr, preimage_univ, univ_inter, differentiableWithinAt_univ] using
      (hW.mdifferentiableAt (by simp)).mdifferentiableWithinAt
        (s := univ) |>.differentiableWithinAt_mpullbackWithin_vectorField
  have hcoord (Y : ∀ y : M, TangentSpace model y)
      (hY : ContMDiffAt model model.tangent ∞
        (fun y ↦ (Y y : TangentBundle model M)) x) :
      fderiv ℝ (fun y ↦ fderiv ℝ (u ∘ (extChartAt model x).symm) y
          (mpullbackWithin model model (extChartAt model x).symm Y (range model) y))
          (extChartAt model x x) =
        mvfderiv model (fun y ↦ mvfderiv model u y (Y y)) x := by
    have he : (fun y ↦ fderiv ℝ (u ∘ (extChartAt model x).symm) y
          (mpullbackWithin model model (extChartAt model x).symm Y (range model) y))
        =ᶠ[𝓝 (extChartAt model x x)]
          (fun y ↦ mvfderiv model u ((extChartAt model x).symm y)
            (Y ((extChartAt model x).symm y))) := by
      filter_upwards [ht, huc] with y hy hdy
      exact scalar_deriv_pullback Y x hy hdy
    rw [he.fderiv_eq]
    exact (scalar_mvfderiv_chart
      ((directional_contMDiffAt hu hY).mdifferentiableAt (by simp))).symm
  have hv : V' (extChartAt model x x) = V x := by
    simp only [V', mpullbackWithin, hr, mfderivWithin_univ]
    change ((mfderiv model model (extChartAt model x).symm
      (extChartAt model x x)).inverse : Plane → Plane)
        ((fun y : M ↦ (V y : Plane)) ((extChartAt model x).symm (extChartAt model x x))) = _
    rw [extChartAt_to_inv]
    have hc := mfderivWithin_extChartAt_symm_inverse_apply (V x)
    simpa only [hr, mfderivWithin_univ] using! hc
  have hw : W' (extChartAt model x x) = W x := by
    simp only [W', mpullbackWithin, hr, mfderivWithin_univ]
    change ((mfderiv model model (extChartAt model x).symm
      (extChartAt model x x)).inverse : Plane → Plane)
        ((fun y : M ↦ (W y : Plane)) ((extChartAt model x).symm (extChartAt model x x))) = _
    rw [extChartAt_to_inv]
    have hc := mfderivWithin_extChartAt_symm_inverse_apply (W x)
    simpa only [hr, mfderivWithin_univ] using! hc
  have hb : mlieBracket model V W x = lieBracket ℝ V' W' (extChartAt model x x) := by
    rw [← mlieBracketWithin_univ]
    simp only [mlieBracketWithin_apply, mfderiv_extChartAt_self,
      ContinuousLinearMap.inverse_id, preimage_univ, univ_inter, V', W', hr,
      lieBracketWithin_univ]
    rfl
  rw [hb, scalar_mvfderiv_chart (hu.mdifferentiableAt (by simp))]
  change (fderiv ℝ (u ∘ (extChartAt model x).symm) (extChartAt model x x))
      (lieBracket ℝ V' W' (extChartAt model x x)) = _
  rw [fderiv_apply_lieBracket (scalar_contDiff_chart hu) (by simp) hWp hVp]
  rw [show (fun y ↦ fderiv ℝ (u ∘ (extChartAt model x).symm) y (W' y)) =
      (fun y ↦ fderiv ℝ (u ∘ (extChartAt model x).symm) y
        (mpullbackWithin model model (extChartAt model x).symm W (range model) y)) from rfl]
  rw [hcoord W hW, hcoord V hV, hv, hw]
  rfl

/-- The global smooth-function version of the local scalar commutator. -/
theorem mvfderiv_mlieBracket {u : M → ℝ}
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    {V W : ∀ y : M, TangentSpace model y} {x : M}
    (hV : ContMDiffAt model model.tangent ∞ (fun y ↦ (V y : TangentBundle model M)) x)
    (hW : ContMDiffAt model model.tangent ∞ (fun y ↦ (W y : TangentBundle model M)) x) :
    mvfderiv model u x (mlieBracket model V W x) =
      mvfderiv model (fun y ↦ mvfderiv model u y (W y)) x (V x) -
        mvfderiv model (fun y ↦ mvfderiv model u y (V y)) x (W x) :=
  mvfderiv_mlieBracketAt (hu x) hV hW

end CriticalPoint
