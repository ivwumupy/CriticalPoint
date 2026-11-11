module

public import CriticalPoint.Spectral.ConformalResolventDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# C2 regularity of the actual finite conformal resolvent

For finitely many smooth real scalars `φ i`, `finiteConformalScalar φ t` is their
linear combination `∑ i, t i * φ i`. The literal smooth metric
`finiteConformalMetric g φ t` has inner product `exp (2 * ∑ i, t i * φ i) * g`.
The metric and scalar constructions use the original manifold and need no
compactness assumption.

On a compact Hausdorff smooth Borel surface, `finiteConformalL2Equiv` is the
actual conformal L2 isometry from this metric's Riemannian volume to that of `g`.
Its almost-everywhere representative is multiplication by `exp (∑ i, t i * φ i)`.
`finiteConformalGeometricResolvent` conjugates the geometric resolvent of exactly
that metric by exactly this isometry. Its value at zero is `geometricResolvent g`.
The principal theorem `contDiffAt_finiteConformalGeometricResolvent` proves joint
C2 regularity at zero in the operator norm, for any finite index type.

Proof sketch: the finite sum of multiplication operators is a continuous linear
map of the parameters. Apply the exact public identity
`fixedConformalGeometricResolvent_eq` to the combined smooth scalar at scalar
parameter 1. The resulting expression uses Banach-algebra exponentials, bounded
operator compositions and inversion of a Gram operator which is the identity
at zero. Analyticity of the exponential and smoothness of inversion at the unit
therefore establish the claimed regularity of the actual geometric family.

Source: the finite-parameter conformal perturbation input to Uhlenbeck's
Theorem 8, cited by Gu–Yau, `critical-points.pdf`, p. 2, Theorem 1.2.
The shared family definitions also support the separate joint spatial
regularity and C-infinity metric-topology continuity obligations.
-/

public section

open Bundle MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {P H L : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

private lemma resolvent_expression_zero (J : H →L[ℝ] L)
    (F : P →L[ℝ] (L →L[ℝ] L)) :
    (let S := NormedSpace.exp (F 0)
     let A := (1 : H →L[ℝ] H) + J.adjoint.comp
       ((NormedSpace.exp ((2 : ℝ) • F 0) - 1).comp J)
     S.comp (J.comp ((Ring.inverse A).comp (J.adjoint.comp S)))) =
      J.comp J.adjoint := by
  have hinv : Ring.inverse (ContinuousLinearMap.id ℝ H) = ContinuousLinearMap.id ℝ H :=
    Ring.inverse_one _
  simp only [map_zero, smul_zero, NormedSpace.exp_zero, sub_self,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero,
    ContinuousLinearMap.one_def, hinv, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id]

private lemma contDiffAt_resolvent_expression (J : H →L[ℝ] L) (F : P →L[ℝ] (L →L[ℝ] L)) :
    ContDiffAt ℝ 2 (fun t : P ↦
      let S := NormedSpace.exp (F t)
      let A := (1 : H →L[ℝ] H) + J.adjoint.comp
        ((NormedSpace.exp ((2 : ℝ) • F t) - 1).comp J)
      S.comp (J.comp ((Ring.inverse A).comp (J.adjoint.comp S)))) 0 := by
  let S : P → L →L[ℝ] L := fun t ↦ NormedSpace.exp (F t)
  let A : P → H →L[ℝ] H := fun t ↦ 1 + J.adjoint.comp
    ((NormedSpace.exp ((2 : ℝ) • F t) - 1).comp J)
  have he : ContDiff ℝ 2 (NormedSpace.exp : (L →L[ℝ] L) → L →L[ℝ] L) :=
    AnalyticOnNhd.contDiff (fun x _ ↦ NormedSpace.exp_analytic (𝕂 := ℝ) x)
  have hF₂ : ContDiff ℝ 2 (fun t ↦ (2 : ℝ) • F t) := ((2 : ℝ) • F).contDiff
  have hS : ContDiff ℝ 2 S := he.comp F.contDiff
  have hE : ContDiff ℝ 2 (fun t ↦ NormedSpace.exp ((2 : ℝ) • F t) - 1) :=
    (he.comp hF₂).sub contDiff_const
  have hA : ContDiff ℝ 2 A :=
    contDiff_const.add (contDiff_const.clm_comp (hE.clm_comp contDiff_const))
  have hA₀ : A 0 = 1 := by simp [A]
  have hI : ContDiffAt ℝ 2 (fun t ↦ Ring.inverse (A t)) 0 := by
    have hi := contDiffAt_ringInverse ℝ (n := 2) (1 : (H →L[ℝ] H)ˣ)
    rw [Units.val_one, ← hA₀] at hi
    exact hi.comp 0 hA.contDiffAt
  exact hS.contDiffAt.clm_comp (contDiffAt_const.clm_comp
    (hI.clm_comp (contDiffAt_const.clm_comp hS.contDiffAt)))
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {ι : Type*} [Fintype ι]

/-- The smooth scalar obtained from finitely many genuine conformal directions. -/
@[expose] def finiteConformalScalar (φ : ι → C^∞⟮model, M; ℝ⟯) (t : ι → ℝ) :
    C^∞⟮model, M; ℝ⟯ :=
  ⟨fun x ↦ ∑ i, t i * φ i x,
    ContMDiff.sum (fun i _ ↦ contMDiff_const.mul (φ i).contMDiff)⟩

@[simp] theorem finiteConformalScalar_apply (φ : ι → C^∞⟮model, M; ℝ⟯)
    (t : ι → ℝ) (x : M) : finiteConformalScalar φ t x = ∑ i, t i * φ i x := rfl

@[simp] theorem finiteConformalScalar_zero (φ : ι → C^∞⟮model, M; ℝ⟯) :
    finiteConformalScalar φ 0 = 0 := by
  ext x
  simp

variable [IsManifold model ∞ M]

/-- The literal smooth metric `exp (2 * ∑ i, t i * φ i) g`. -/
@[expose] def finiteConformalMetric (g : SmoothMetric M)
    (φ : ι → C^∞⟮model, M; ℝ⟯) (t : ι → ℝ) : SmoothMetric M :=
  expConformalMetric g (finiteConformalScalar φ t) (finiteConformalScalar φ t).contMDiff 1

@[simp] theorem finiteConformalMetric_inner (g : SmoothMetric M)
    (φ : ι → C^∞⟮model, M; ℝ⟯) (t : ι → ℝ) (x : M)
    (v w : TangentSpace model x) :
    (finiteConformalMetric g φ t).inner x v w =
      Real.exp (2 * ∑ i, t i * φ i x) * g.inner x v w := by
  simp only [finiteConformalMetric, expConformalMetric_inner,
    finiteConformalScalar_apply, mul_one]

@[simp] theorem finiteConformalMetric_zero (g : SmoothMetric M)
    (φ : ι → C^∞⟮model, M; ℝ⟯) : finiteConformalMetric g φ 0 = g := by
  have h : finiteConformalMetric g φ 0 =
      expConformalMetric g (0 : C^∞⟮model, M; ℝ⟯) (0 : C^∞⟮model, M; ℝ⟯).contMDiff 0 := by
    simp only [finiteConformalMetric, finiteConformalScalar_zero, expConformalMetric,
      ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero]
  exact h.trans (expConformalMetric_zero g _ _)

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The actual conformal L² isometry to the original metric's L² space. -/
@[expose] def finiteConformalL2Equiv (g : SmoothMetric M)
    (φ : ι → C^∞⟮model, M; ℝ⟯) (t : ι → ℝ) :
    Lp ℝ 2 (riemannianVolume (finiteConformalMetric g φ t)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (riemannianVolume g) :=
  (exists_conformalL2LinearIsometryEquiv g
    (fun x ↦ Real.exp (2 * 1 * finiteConformalScalar φ t x))
    (expConformalFactor_contMDiff _ (finiteConformalScalar φ t).contMDiff 1)
    (fun x ↦ Real.exp_pos (2 * 1 * finiteConformalScalar φ t x))).choose

/-- The chosen isometry has the actual square-root-volume representative. -/
theorem finiteConformalL2Equiv_ae (g : SmoothMetric M)
    (φ : ι → C^∞⟮model, M; ℝ⟯) (t : ι → ℝ)
    (f : Lp ℝ 2 (riemannianVolume (finiteConformalMetric g φ t))) :
    (finiteConformalL2Equiv g φ t f : M → ℝ) =ᵐ[riemannianVolume g]
      fun x ↦ Real.exp (∑ i, t i * φ i x) * f x := by
  have h := (exists_conformalL2LinearIsometryEquiv g
    (fun x ↦ Real.exp (2 * 1 * finiteConformalScalar φ t x))
    (expConformalFactor_contMDiff _ (finiteConformalScalar φ t).contMDiff 1)
    (fun x ↦ Real.exp_pos (2 * 1 * finiteConformalScalar φ t x))).choose_spec.1 f
  filter_upwards [h] with x hx
  calc
    _ = Real.sqrt (Real.exp (2 * 1 * finiteConformalScalar φ t x)) * f x := hx
    _ = Real.exp (∑ i, t i * φ i x) * f x := by
      rw [← Real.exp_half]
      congr 2
      simp only [finiteConformalScalar_apply]
      ring

/-- The geometric resolvent of the literal metric, conjugated by its actual L² isometry. -/
@[expose] def finiteConformalGeometricResolvent (g : SmoothMetric M)
    (φ : ι → C^∞⟮model, M; ℝ⟯) (t : ι → ℝ) :
    Lp ℝ 2 (riemannianVolume g) →L[ℝ] Lp ℝ 2 (riemannianVolume g) :=
  let U := finiteConformalL2Equiv g φ t
  (U : _ →L[ℝ] _).comp ((geometricResolvent (finiteConformalMetric g φ t)).comp
    (U.symm : _ →L[ℝ] _))

theorem finiteConformalGeometricResolvent_eq_fixed (g : SmoothMetric M)
    (φ : ι → C^∞⟮model, M; ℝ⟯) (t : ι → ℝ) :
    finiteConformalGeometricResolvent g φ t =
      fixedConformalGeometricResolvent g (finiteConformalScalar φ t) 1 := rfl

private def finiteMultiplier (g : SmoothMetric M) (φ : ι → C^∞⟮model, M; ℝ⟯) :
    (ι → ℝ) →L[ℝ] (Lp ℝ 2 (riemannianVolume g) →L[ℝ] Lp ℝ 2 (riemannianVolume g)) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight
    (continuousL2Multiplier (riemannianVolume g) ⟨φ i, (φ i).contMDiff.continuous⟩)

private lemma finiteMultiplier_apply (g : SmoothMetric M)
    (φ : ι → C^∞⟮model, M; ℝ⟯) (t : ι → ℝ) :
    finiteMultiplier g φ t = continuousL2Multiplier (riemannianVolume g)
      ⟨finiteConformalScalar φ t, (finiteConformalScalar φ t).contMDiff.continuous⟩ := by
  have h : (⟨finiteConformalScalar φ t,
      (finiteConformalScalar φ t).contMDiff.continuous⟩ : C(M, ℝ)) =
      ∑ i, t i • (⟨φ i, (φ i).contMDiff.continuous⟩ : C(M, ℝ)) := by
    ext x
    simp [finiteConformalScalar]
  rw [h, map_sum]
  simp [finiteMultiplier, map_smul]

private lemma finiteConformalGeometricResolvent_expression (g : SmoothMetric M)
    (φ : ι → C^∞⟮model, M; ℝ⟯) (t : ι → ℝ) :
    finiteConformalGeometricResolvent g φ t =
      let J := h1ToL2 g
      let S := NormedSpace.exp (finiteMultiplier g φ t)
      let A := (1 : H1 g →L[ℝ] H1 g) + J.adjoint.comp
        ((NormedSpace.exp ((2 : ℝ) • finiteMultiplier g φ t) - 1).comp J)
      S.comp (J.comp ((Ring.inverse A).comp (J.adjoint.comp S))) := by
  rw [finiteConformalGeometricResolvent_eq_fixed, fixedConformalGeometricResolvent_eq]
  simp only [one_smul, finiteMultiplier_apply]

@[simp] theorem finiteConformalGeometricResolvent_zero (g : SmoothMetric M)
    (φ : ι → C^∞⟮model, M; ℝ⟯) :
    finiteConformalGeometricResolvent g φ 0 = geometricResolvent g := by
  rw [finiteConformalGeometricResolvent_expression]
  exact resolvent_expression_zero (h1ToL2 g) (finiteMultiplier g φ)

/-- Joint C² operator-norm regularity at zero of the actual finite conformal family. -/
theorem contDiffAt_finiteConformalGeometricResolvent (g : SmoothMetric M)
    (φ : ι → C^∞⟮model, M; ℝ⟯) :
    ContDiffAt ℝ 2 (finiteConformalGeometricResolvent g φ) 0 := by
  simpa only [← finiteConformalGeometricResolvent_expression] using
    contDiffAt_resolvent_expression (h1ToL2 g) (finiteMultiplier g φ)

end CriticalPoint
