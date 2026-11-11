module

public import CriticalPoint.Spectral.GeometricResolvent
public import CriticalPoint.Spectral.ConformalH1
public import CriticalPoint.Analysis.ConformalL2
public import CriticalPoint.Analysis.ContinuousL2Multiplier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-!
# Operator-norm regularity of the actual conformal geometric resolvent

For the original smooth metric `g` on a compact Hausdorff smooth Borel surface,
`fixedConformalGeometricResolvent g φ t` is the literal geometric resolvent for
`conformalMetric g (exp (2*t*φ))`, conjugated to the original L2 space by the
proved actual conformal L2 isometry. Its representative action is multiplication
by `sqrt (exp (2*t*φ)) = exp (t*φ)`. No replacement resolvent, metric, measure,
norm or H1 realization is used. The derivative theorem proves a true
`HasDerivAt` in the space of bounded endomorphisms of the original L2 space:

`R'(0) = Mφ R + R Mφ - 2 R Mφ R`,

where `R` is the actual `geometricResolvent g` and `Mφ` is the proved continuous
scalar multiplier on that same native L2 space. This is operator-norm
differentiability, not pointwise differentiation of a smooth Laplacian.

Here is the genuine fixed-Hilbert identification behind the proof. Let `J` be
the original H1-to-L2 inclusion, `E` the proved actual conformal H1 equivalence,
and `C = E⁻¹`. The exact conformal Dirichlet form and density of native smooth
functions identify `C†C` with `A = I + J† M_(ρ-1) J`. The native inverse is
`EE†`, proved by both inverse laws, rather than supplied as an assumption.
The actual L2 isometry and its AE representative law likewise identify the
conjugated inclusion `U J_ρ C` with `S J`, where `S = M_(sqrt ρ)`. Adjoints
therefore identify the actual conjugated resolvent with
`S J A⁻¹ J† S`.

For `ρ = exp (2*t*φ)`, the unital multiplier algebra and uniform Banach-algebra
exponential identify `S` with `exp (t*Mφ)` and `Mρ` with `exp (2*t*Mφ)`.
Native Banach-algebra inverse differentiation at the unit identity and the
operator product rule now give the displayed derivative. This proof requires
no elliptic regularity, connectedness, nonempty surface, orientation, supplied
operator representation, inverse, differentiability or eigenbranch hypothesis.

For finitely many smooth directions `φ i`, the same expression with
`φ = ∑ i, t i • φ i` at scalar time 1 is jointly C² at zero in the Euclidean
parameter `t`. The sum of native multipliers is a continuous linear map of
`t`; analyticity of the Banach-algebra exponential and smoothness of inversion
at the identity Gram operator establish this finite-parameter regularity,
including all mixed parameter derivatives.

The final pairing theorem identifies the derivative compression on a literal
resolvent eigenspace as `2*μ*(1-μ)` times multiplication compression. In
particular the coefficient vanishes at `μ = 1`; nonscalar splitting from this
formula concerns positive Laplacian eigenvalues, not the zero eigenspace.
Source role: the fixed-Hilbert conformal perturbation input for the spectral
genericity route in Uhlenbeck, *Generic properties of eigenfunctions* (1976),
cited by Gu–Yau, `critical-points.pdf`, p. 2, Theorem 1.2. Eigenbranches,
cluster splitting, and genericity are separate later results.
-/

public section

open Bundle MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

private lemma inverse_gram (e : K ≃L[ℝ] H) :
    Ring.inverse (e.symm.toContinuousLinearMap.adjoint.comp e.symm.toContinuousLinearMap) =
      e.toContinuousLinearMap.comp e.toContinuousLinearMap.adjoint := by
  let C := e.symm.toContinuousLinearMap
  let E := e.toContinuousLinearMap
  have hEC : E.comp C = ContinuousLinearMap.id ℝ H := by
    ext x
    exact e.apply_symm_apply x
  have hCE : C.comp E = ContinuousLinearMap.id ℝ K := by
    ext x
    exact e.symm_apply_apply x
  have hL : (C.adjoint.comp C).comp (E.comp E.adjoint) = ContinuousLinearMap.id ℝ H := by
    calc
      _ = C.adjoint.comp ((C.comp E).comp E.adjoint) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = C.adjoint.comp E.adjoint := by rw [hCE, ContinuousLinearMap.id_comp]
      _ = (E.comp C).adjoint := (ContinuousLinearMap.adjoint_comp E C).symm
      _ = ContinuousLinearMap.id ℝ H := by rw [hEC, ContinuousLinearMap.adjoint_id]
  have hR : (E.comp E.adjoint).comp (C.adjoint.comp C) = ContinuousLinearMap.id ℝ H := by
    calc
      _ = E.comp ((E.adjoint.comp C.adjoint).comp C) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = E.comp ((C.comp E).adjoint.comp C) := by rw [ContinuousLinearMap.adjoint_comp]
      _ = E.comp C := by rw [hCE, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp]
      _ = ContinuousLinearMap.id ℝ H := hEC
  have hunit : IsUnit (C.adjoint.comp C) := isUnit_iff_exists.mpr ⟨E.comp E.adjoint, hL, hR⟩
  calc
    Ring.inverse (C.adjoint.comp C) =
        Ring.inverse (C.adjoint.comp C) * ((C.adjoint.comp C) * (E.comp E.adjoint)) := by
      rw [show (C.adjoint.comp C) * (E.comp E.adjoint) = 1 from hL, mul_one]
    _ = E.comp E.adjoint := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hunit, one_mul]

variable {L N : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [CompleteSpace N]

private lemma conjugated_resolvent (e : K ≃L[ℝ] H) (U : N ≃ₗᵢ[ℝ] L)
    (J : K →L[ℝ] N) :
    (U : N →L[ℝ] L).comp ((J.comp J.adjoint).comp (U.symm : L →L[ℝ] N)) =
      let Q := (U : N →L[ℝ] L).comp (J.comp e.symm.toContinuousLinearMap)
      Q.comp ((Ring.inverse (e.symm.toContinuousLinearMap.adjoint.comp
        e.symm.toContinuousLinearMap)).comp Q.adjoint) := by
  dsimp only
  rw [inverse_gram]
  simp only [ContinuousLinearMap.adjoint_comp, U.adjoint_eq_symm,
    ContinuousLinearMap.comp_assoc]
  have hCE : e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ K := by ext x; exact e.symm_apply_apply x
  have hEC : e.toContinuousLinearMap.comp e.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ H := by ext x; exact e.apply_symm_apply x
  have hAdj : e.toContinuousLinearMap.adjoint.comp e.symm.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ K := by
    rw [← ContinuousLinearMap.adjoint_comp, hCE, ContinuousLinearMap.adjoint_id]
  simp only [← ContinuousLinearMap.comp_assoc, hCE, hAdj,
    ContinuousLinearMap.id_comp]

private lemma hasDerivAt_resolvent_expression (J : H →L[ℝ] L) (M : L →L[ℝ] L) :
    HasDerivAt (fun t : ℝ ↦
      let S := NormedSpace.exp (t • M)
      let A := (1 : H →L[ℝ] H) + J.adjoint.comp
        ((NormedSpace.exp (t • ((2 : ℝ) • M)) - 1).comp J)
      S.comp (J.comp ((Ring.inverse A).comp (J.adjoint.comp S))))
      (M.comp (J.comp J.adjoint) + (J.comp J.adjoint).comp M -
        (2 : ℝ) • ((J.comp J.adjoint).comp (M.comp (J.comp J.adjoint)))) 0 := by
  let S : ℝ → L →L[ℝ] L := fun t ↦ NormedSpace.exp (t • M)
  let A : ℝ → H →L[ℝ] H := fun t ↦ 1 + J.adjoint.comp
    ((NormedSpace.exp (t • ((2 : ℝ) • M)) - 1).comp J)
  have hS : HasDerivAt S M 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const M (0 : ℝ)
  have hS₂ : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • ((2 : ℝ) • M)) - 1) ((2 : ℝ) • M) 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      (hasDerivAt_exp_smul_const ((2 : ℝ) • M) (0 : ℝ)).sub_const 1
  have hA : HasDerivAt A ((2 : ℝ) • (J.adjoint.comp (M.comp J))) 0 := by
    simpa only [A, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero, zero_add] using
      ((hasDerivAt_const (0 : ℝ) J.adjoint).clm_comp
        (hS₂.clm_comp (hasDerivAt_const (0 : ℝ) J))).const_add 1
  have hA₀ : A 0 = 1 := by simp [A]
  have hI : HasDerivAt (fun t ↦ Ring.inverse (A t))
      (-((2 : ℝ) • (J.adjoint.comp (M.comp J)))) 0 := by
    have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (H →L[ℝ] H)ˣ))
    rw [Units.val_one, ← hA₀] at hi
    simpa only [Function.comp_def, inv_one, Units.val_one,
      neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      one_mul, mul_one] using hi.comp_hasDerivAt 0 hA
  have hinvId : Ring.inverse (ContinuousLinearMap.id ℝ H) = ContinuousLinearMap.id ℝ H :=
    Ring.inverse_one _
  have hd := hS.clm_comp ((hasDerivAt_const (0 : ℝ) J).clm_comp
    (hI.clm_comp ((hasDerivAt_const (0 : ℝ) J.adjoint).clm_comp hS)))
  simp only [S, A, zero_smul, NormedSpace.exp_zero, sub_self,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero, zero_add,
    ContinuousLinearMap.one_def, hinvId, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_add] at hd
  convert hd using 1
  simp only [sub_eq_add_neg, ← ContinuousLinearMap.comp_assoc, add_assoc, add_comm]

section ActualGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private def conformalL2Equiv (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x) :
    Lp ℝ 2 (riemannianVolume (conformalMetric g ρ hρ hρpos)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (riemannianVolume g) :=
  (exists_conformalL2LinearIsometryEquiv g ρ hρ hρpos).choose

private lemma conformalL2Equiv_ae (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x)
    (f : Lp ℝ 2 (riemannianVolume (conformalMetric g ρ hρ hρpos))) :
    (conformalL2Equiv g ρ hρ hρpos f : M → ℝ) =ᵐ[riemannianVolume g]
      fun x ↦ Real.sqrt (ρ x) * f x :=
  (exists_conformalL2LinearIsometryEquiv g ρ hρ hρpos).choose_spec.1 f

private def conformalH1Equiv (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x) :
    H1 (conformalMetric g ρ hρ hρpos) ≃L[ℝ] H1 g :=
  (exists_conformalH1ContinuousLinearEquiv g ρ hρ hρpos).choose

private lemma conformalH1Equiv_smooth (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x)
    (u : C^∞⟮model, M; ℝ⟯) :
    conformalH1Equiv g ρ hρ hρpos (smoothToH1 _ u) = smoothToH1 g u :=
  (exists_conformalH1ContinuousLinearEquiv g ρ hρ hρpos).choose_spec u

private lemma conformalH1Equiv_symm_smooth (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x)
    (u : C^∞⟮model, M; ℝ⟯) :
    (conformalH1Equiv g ρ hρ hρpos).symm (smoothToH1 g u) = smoothToH1 _ u := by
  apply (conformalH1Equiv g ρ hρ hρpos).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, conformalH1Equiv_smooth]

private lemma conformalVolume_ac (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x) :
    riemannianVolume g ≪ riemannianVolume (conformalMetric g ρ hρ hρpos) := by
  rw [riemannianVolume_conformalMetric]
  exact withDensity_absolutelyContinuous' hρ.continuous.measurable.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hρpos x)).ne')

/-- The original conformal metric geometric resolvent, transported by the actual
L2 isometry to the original fixed metric L2 space. -/
@[expose] def fixedConformalGeometricResolvent (g : SmoothMetric M) (φ : C^∞⟮model, M; ℝ⟯) (t : ℝ) :
    Lp ℝ 2 (riemannianVolume g) →L[ℝ] Lp ℝ 2 (riemannianVolume g) :=
  let U := (exists_conformalL2LinearIsometryEquiv g (fun x ↦ Real.exp (2 * t * φ x))
    (expConformalFactor_contMDiff φ φ.contMDiff t) (fun x ↦ Real.exp_pos (2 * t * φ x))).choose
  (U : _ →L[ℝ] _).comp ((geometricResolvent
    (conformalMetric g (fun x ↦ Real.exp (2 * t * φ x))
      (expConformalFactor_contMDiff φ φ.contMDiff t) (fun x ↦ Real.exp_pos (2 * t * φ x)))).comp
    (U.symm : _ →L[ℝ] _))

private lemma multiplier_adjoint (g : SmoothMetric M) (a : C(M, ℝ)) :
    (continuousL2Multiplier (riemannianVolume g) a).adjoint =
      continuousL2Multiplier (riemannianVolume g) a := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℝ
  intro k
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [continuousL2Multiplier_ae (riemannianVolume g) a f,
    continuousL2Multiplier_ae (riemannianVolume g) a k] with x hf hk
  simp only [hf, hk, Real.inner_apply]
  ring

private lemma inner_multiplier_smooth (g : SmoothMetric M) (a : C(M, ℝ))
    (u v : C^∞⟮model, M; ℝ⟯) :
    inner ℝ (continuousL2Multiplier (riemannianVolume g) a
      (h1ToL2 g (smoothToH1 g u))) (h1ToL2 g (smoothToH1 g v)) =
      ∫ x, a x * u x * v x ∂riemannianVolume g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [continuousL2Multiplier_ae (riemannianVolume g) a
    (h1ToL2 g (smoothToH1 g u)), h1ToL2_coeFn g u, h1ToL2_coeFn g v] with x h₁ h₂ h₃
  simp only [h₁, h₂, h₃, Real.inner_apply]

set_option maxHeartbeats 1000000 in
private lemma conformal_gram (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x) :
    let C := (conformalH1Equiv g ρ hρ hρpos).symm.toContinuousLinearMap
    C.adjoint.comp C = 1 + (h1ToL2 g).adjoint.comp
      ((continuousL2Multiplier (riemannianVolume g) (⟨ρ, hρ.continuous⟩ - 1)).comp (h1ToL2 g)) := by
  dsimp only
  let C := (conformalH1Equiv g ρ hρ hρpos).symm.toContinuousLinearMap
  let B := (1 : H1 g →L[ℝ] H1 g) + (h1ToL2 g).adjoint.comp
    ((continuousL2Multiplier (riemannianVolume g) (⟨ρ, hρ.continuous⟩ - 1)).comp (h1ToL2 g))
  apply ContinuousLinearMap.ext
  intro z
  refine (smoothToH1_denseRange g).induction_on z ?_ ?_
  · exact isClosed_eq ((C.adjoint.comp C).continuous) B.continuous
  · intro u
    apply (smoothToH1_denseRange g).eq_of_inner_left ℝ
    intro v
    change inner ℝ (C.adjoint (C (smoothToH1 g u))) (smoothToH1 g v) = _
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ ((conformalH1Equiv g ρ hρ hρpos).symm (smoothToH1 g u))
      ((conformalH1Equiv g ρ hρ hρpos).symm (smoothToH1 g v)) = _
    rw [conformalH1Equiv_symm_smooth, conformalH1Equiv_symm_smooth, smoothToH1_inner,
      dirichletForm_conformalMetric]
    change _ = inner ℝ (smoothToH1 g u + (h1ToL2 g).adjoint
      (continuousL2Multiplier (riemannianVolume g) (⟨ρ, hρ.continuous⟩ - 1)
        (h1ToL2 g (smoothToH1 g u)))) (smoothToH1 g v)
    rw [inner_add_left, smoothToH1_inner, ContinuousLinearMap.adjoint_inner_left,
      inner_multiplier_smooth]
    rfl

set_option maxHeartbeats 1000000 in
private lemma conformal_Q (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x) :
    (conformalL2Equiv g ρ hρ hρpos : _ →L[ℝ] _).comp
      ((h1ToL2 (conformalMetric g ρ hρ hρpos)).comp
        (conformalH1Equiv g ρ hρ hρpos).symm.toContinuousLinearMap) =
      (continuousL2Multiplier (riemannianVolume g)
        ⟨fun x ↦ Real.sqrt (ρ x), hρ.continuous.sqrt⟩).comp (h1ToL2 g) := by
  apply ContinuousLinearMap.ext
  intro z
  let h := conformalMetric g ρ hρ hρpos
  let U := conformalL2Equiv g ρ hρ hρpos
  let C := (conformalH1Equiv g ρ hρ hρpos).symm.toContinuousLinearMap
  let S := continuousL2Multiplier (riemannianVolume g)
    ⟨fun x ↦ Real.sqrt (ρ x), hρ.continuous.sqrt⟩
  refine (smoothToH1_denseRange g).induction_on z ?_ ?_
  · exact isClosed_eq (U.continuous.comp ((h1ToL2 h).continuous.comp C.continuous))
      (S.continuous.comp (h1ToL2 g).continuous)
  · intro u
    change U (h1ToL2 h ((conformalH1Equiv g ρ hρ hρpos).symm (smoothToH1 g u))) = _
    rw [conformalH1Equiv_symm_smooth]
    change U (h1ToL2 h (smoothToH1 h u)) =
      continuousL2Multiplier (riemannianVolume g)
        ⟨fun x ↦ Real.sqrt (ρ x), hρ.continuous.sqrt⟩ (h1ToL2 g (smoothToH1 g u))
    apply Lp.ext
    filter_upwards [conformalL2Equiv_ae g ρ hρ hρpos (h1ToL2 h (smoothToH1 h u)),
      (conformalVolume_ac g ρ hρ hρpos).ae_eq (h1ToL2_coeFn h u),
      continuousL2Multiplier_ae (riemannianVolume g)
        ⟨fun x ↦ Real.sqrt (ρ x), hρ.continuous.sqrt⟩ (h1ToL2 g (smoothToH1 g u)),
      h1ToL2_coeFn g u] with x h₁ h₂ h₃ h₄
    exact h₁.trans (by rw [h₂, h₃, h₄]; rfl)

set_option maxHeartbeats 1000000 in
private lemma conformal_resolvent_representation (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x) :
    let U := conformalL2Equiv g ρ hρ hρpos
    let J := h1ToL2 g
    let S := continuousL2Multiplier (riemannianVolume g)
      ⟨fun x ↦ Real.sqrt (ρ x), hρ.continuous.sqrt⟩
    let A := (1 : H1 g →L[ℝ] H1 g) + J.adjoint.comp
      ((continuousL2Multiplier (riemannianVolume g) (⟨ρ, hρ.continuous⟩ - 1)).comp J)
    (U : _ →L[ℝ] _).comp ((geometricResolvent (conformalMetric g ρ hρ hρpos)).comp
      (U.symm : _ →L[ℝ] _)) = S.comp (J.comp ((Ring.inverse A).comp (J.adjoint.comp S))) := by
  have h := conjugated_resolvent (conformalH1Equiv g ρ hρ hρpos)
    (conformalL2Equiv g ρ hρ hρpos) (h1ToL2 (conformalMetric g ρ hρ hρpos))
  rw [conformal_gram, conformal_Q] at h
  simp only [ContinuousLinearMap.adjoint_comp, multiplier_adjoint,
    ContinuousLinearMap.comp_assoc] at h
  exact h

omit [ChartedSpace Plane M] [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private lemma continuous_exp_apply (a : C(M, ℝ)) (x : M) :
    NormedSpace.exp a x = Real.exp (a x) := by
  have h := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
    (continuous_eval_const x) a
  simpa only [ContinuousMap.evalAlgHom_apply, Real.exp_eq_exp_ℝ] using h

private lemma multiplier_exp (g : SmoothMetric M) (a : C(M, ℝ)) :
    continuousL2Multiplier (riemannianVolume g) (NormedSpace.exp a) =
      NormedSpace.exp (continuousL2Multiplier (riemannianVolume g) a) := by
  exact NormedSpace.map_exp (continuousL2Multiplier (riemannianVolume g))
    (continuousL2MultiplierCLM (riemannianVolume g)).continuous a

set_option maxHeartbeats 1000000 in
/-- The exact fixed-Hilbert expression also applies to finite smooth linear
combinations of conformal directions, before differentiating in parameters. -/
lemma fixedConformalGeometricResolvent_eq (g : SmoothMetric M)
    (φ : C^∞⟮model, M; ℝ⟯) (t : ℝ) :
    fixedConformalGeometricResolvent g φ t =
      let J := h1ToL2 g
      let Mφ := continuousL2Multiplier (riemannianVolume g) ⟨φ, φ.contMDiff.continuous⟩
      let S := NormedSpace.exp (t • Mφ)
      let A := (1 : H1 g →L[ℝ] H1 g) + J.adjoint.comp
        ((NormedSpace.exp (t • ((2 : ℝ) • Mφ)) - 1).comp J)
      S.comp (J.comp ((Ring.inverse A).comp (J.adjoint.comp S))) := by
  let a : C(M, ℝ) := ⟨φ, φ.contMDiff.continuous⟩
  let ρ : M → ℝ := fun x ↦ Real.exp (2 * t * φ x)
  let hρ := expConformalFactor_contMDiff φ φ.contMDiff t
  let hρpos := fun x ↦ Real.exp_pos (2 * t * φ x)
  have hsqrt : (⟨fun x ↦ Real.sqrt (ρ x), hρ.continuous.sqrt⟩ : C(M, ℝ)) =
      NormedSpace.exp (t • a) := by
    ext x
    rw [continuous_exp_apply]
    change Real.sqrt (Real.exp (2 * t * φ x)) = Real.exp (t * φ x)
    rw [← Real.exp_half]
    congr 1
    ring
  have hρcoeff : (⟨ρ, hρ.continuous⟩ : C(M, ℝ)) = NormedSpace.exp (t • ((2 : ℝ) • a)) := by
    ext x
    rw [continuous_exp_apply]
    change Real.exp (2 * t * φ x) = Real.exp (t * (2 * φ x))
    congr 1
    ring
  have hrep := conformal_resolvent_representation g ρ hρ hρpos
  dsimp only at hrep
  rw [hsqrt, hρcoeff, map_sub, map_one, multiplier_exp, multiplier_exp, map_smul,
    map_smul, map_smul] at hrep
  exact hrep

/-- Joint C² operator-norm regularity of the actual finite conformal family. -/
theorem contDiffAt_fixedConformalGeometricResolvent_finite (g : SmoothMetric M)
    (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯) :
    ContDiffAt ℝ 2 (fun t : EuclideanSpace ℝ (Fin n) ↦
      fixedConformalGeometricResolvent g (∑ i, t i • φ i) 1) 0 := by
  let E : Type _ := Lp ℝ 2 (riemannianVolume g)
  let F : EuclideanSpace ℝ (Fin n) →L[ℝ] (E →L[ℝ] E) :=
    ∑ i, (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).smulRight
      (continuousL2Multiplier (riemannianVolume g) ⟨φ i, (φ i).contMDiff.continuous⟩)
  have hF (t : EuclideanSpace ℝ (Fin n)) :
      continuousL2Multiplier (riemannianVolume g)
        ⟨(∑ i, t i • φ i : C^∞⟮model, M; ℝ⟯),
          (∑ i, t i • φ i).contMDiff.continuous⟩ = F t := by
    have h : (⟨(∑ i, t i • φ i : C^∞⟮model, M; ℝ⟯),
        (∑ i, t i • φ i).contMDiff.continuous⟩ : C(M, ℝ)) =
        ∑ i, t i • (⟨φ i, (φ i).contMDiff.continuous⟩ : C(M, ℝ)) := by
      ext x
      change (ContMDiffMap.evalRingHom x) (∑ i, t i • φ i) = _
      simp [map_sum, ContMDiffMap.evalRingHom]
    rw [h, map_sum]
    simp [F, map_smul]
  let J := h1ToL2 g
  let S : EuclideanSpace ℝ (Fin n) → E →L[ℝ] E := fun t ↦ NormedSpace.exp (F t)
  let A : EuclideanSpace ℝ (Fin n) → H1 g →L[ℝ] H1 g := fun t ↦
    1 + J.adjoint.comp ((NormedSpace.exp ((2 : ℝ) • F t) - 1).comp J)
  have hS : ContDiffAt ℝ 2 S 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (F 0)).contDiffAt.comp 0 F.contDiff.contDiffAt
  have hE : ContDiffAt ℝ 2
      (fun t ↦ NormedSpace.exp ((2 : ℝ) • F t) - 1) 0 :=
    ((NormedSpace.exp_analytic (𝕂 := ℝ) ((2 : ℝ) • F 0)).contDiffAt.comp 0
      ((2 : ℝ) • F).contDiff.contDiffAt).sub contDiffAt_const
  have hA : ContDiffAt ℝ 2 A 0 :=
    contDiffAt_const.add (contDiffAt_const.clm_comp (hE.clm_comp contDiffAt_const))
  have hA₀ : A 0 = 1 := by
    change 1 + J.adjoint.comp ((NormedSpace.exp (((2 : ℝ) • F) 0) - 1).comp J) = 1
    rw [map_zero, NormedSpace.exp_zero, sub_self, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, add_zero]
  have hI : ContDiffAt ℝ 2 (fun t ↦ Ring.inverse (A t)) 0 := by
    have hi := contDiffAt_ringInverse ℝ (R := H1 g →L[ℝ] H1 g) (n := 2)
      (1 : (H1 g →L[ℝ] H1 g)ˣ)
    rw [Units.val_one, ← hA₀] at hi
    exact hi.comp 0 hA
  have hR := hS.clm_comp (contDiffAt_const (c := J).clm_comp
    (hI.clm_comp (contDiffAt_const (c := J.adjoint).clm_comp hS)))
  simpa only [fixedConformalGeometricResolvent_eq, one_smul, hF, S, A, J] using hR

set_option maxHeartbeats 1000000 in
/-- The conjugated actual geometric resolvent is differentiable in operator norm
at the original metric, with the conformal multiplication derivative. -/
theorem hasDerivAt_fixedConformalGeometricResolvent_zero (g : SmoothMetric M)
    (φ : C^∞⟮model, M; ℝ⟯) :
    let Mφ := continuousL2Multiplier (riemannianVolume g) ⟨φ, φ.contMDiff.continuous⟩
    let R := geometricResolvent g
    HasDerivAt (fixedConformalGeometricResolvent g φ)
      (Mφ.comp R + R.comp Mφ - (2 : ℝ) • (R.comp (Mφ.comp R))) 0 := by
  have h := hasDerivAt_resolvent_expression (h1ToL2 g)
    (continuousL2Multiplier (riemannianVolume g) ⟨φ, φ.contMDiff.continuous⟩)
  simpa only [← fixedConformalGeometricResolvent_eq, geometricResolvent,
    h1RieszSolution] using h

/-- On a resolvent eigenspace, the actual derivative pairs as multiplication
with the exact factor `2 * μ * (1 - μ)`; this factor vanishes at `μ = 1`. -/
theorem conformalResolventDerivative_eigenspace_pairing (g : SmoothMetric M)
    (φ : C^∞⟮model, M; ℝ⟯) {μ : ℝ} (f k : Lp ℝ 2 (riemannianVolume g))
    (hf : geometricResolvent g f = μ • f) (hk : geometricResolvent g k = μ • k) :
    let Mφ := continuousL2Multiplier (riemannianVolume g) ⟨φ, φ.contMDiff.continuous⟩
    let R := geometricResolvent g
    inner ℝ ((Mφ.comp R + R.comp Mφ - (2 : ℝ) • (R.comp (Mφ.comp R))) f) k =
      2 * μ * (1 - μ) * inner ℝ (Mφ f) k := by
  dsimp only
  let Mφ := continuousL2Multiplier (riemannianVolume g) ⟨φ, φ.contMDiff.continuous⟩
  have hsym (w : Lp ℝ 2 (riemannianVolume g)) :
      inner ℝ (geometricResolvent g w) k = inner ℝ w (geometricResolvent g k) :=
    geometricResolvent_isSymmetric g w k
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, smul_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left, hf, map_smul, hsym, hk, real_inner_smul_right]
  ring

end ActualGeometry
end CriticalPoint
