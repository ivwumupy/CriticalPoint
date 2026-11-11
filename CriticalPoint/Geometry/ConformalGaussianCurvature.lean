module

public import CriticalPoint.Geometry.ConformalMetric
public import CriticalPoint.Geometry.GaussianCurvature
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CriticalPoint.Algebra.ConformalCorrection
import CriticalPoint.Geometry.ConformalConnection
import CriticalPoint.Geometry.ConnectionCommutator
import CriticalPoint.Geometry.LogLaplacian
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gaussian curvature of an actual smooth conformal surface metric

For a smooth surface, a given smooth metric `g`, and a globally smooth positive
function `ρ`, the actual metrics satisfy
`K_(ρg) = ρ⁻¹ (K_g - (1/2) Δ_g(log ρ))`.
The theorem explicitly installs each metric's own Riemannian bundle. It does not
assume a background metric in its public context, an abstract curvature value,
a supplied connection/curvature law, orientation, compactness or a normal frame.

The actual conformal connection formula and Riesz duality give the literal
correction `C_G`, where `G = (2ρ)⁻¹ grad_g ρ`. Metric compatibility and the native
LC product rules differentiate this correction while retaining every derivative
of the vector fields. Center extensions need be smooth only at the evaluation
point: genuine finite-C¹ germs, not eventual C∞, justify substitution under the
outer connection. Native torsion then cancels the field-derivative terms, and
`conformalCorrection_commute` cancels the quadratic terms in the same actual
two-dimensional inner product.

The actual h-metric Gauss form is evaluated on a g-orthonormal basis at the
point, so its g-component is `ρ K_h`, without constructing an h-normal frame.
The remaining contraction is minus the trace of `LC_g G`. Native rank-one trace,
scalar differentiation and `laplacian_log` identify that trace as `(1/2) Δ_g(log ρ)`;
positivity permits division by `ρ`. No Hessian-symmetry premise is needed for this
trace contraction.

Source: the standard conformal surface-curvature identity supporting the
curvature-invariant perturbation discussion of Gu–Yau,
[critical-points.pdf](<critical-points.pdf>), p. 2. This module proves that geometric
identity, not curvature-jet realization, transversality or open density.
-/

open Bundle Filter Set VectorField
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

section Ambient
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance conformalGaussianMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma conformalGaussian_trace_drift
    (f : M → ℝ) (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f)
    (hpos : ∀ y, 0 < f y) (x : M) :
    LinearMap.trace ℝ (TangentSpace model x)
      (∇ (fun y ↦ (2 * f y)⁻¹ • gradient f y) x).toLinearMap =
        (1 / 2 : ℝ) * laplacian (fun y ↦ Real.log (f y)) x := by
  let F : ∀ y : M, TangentSpace model y := fun y ↦ (f y)⁻¹ • gradient f y
  have hg := (gradient_contMDiff f hf).mdifferentiableAt (x := x) (by simp)
  have hi := (hf.inv₀ (fun y ↦ (hpos y).ne')).mdifferentiableAt (x := x) (by simp)
  have hF : MDifferentiableAt model model.tangent (fun y ↦ (F y : TangentBundle model M)) x :=
    hi.smul_section hg
  have he : (fun y ↦ (2 * f y)⁻¹ • gradient f y) = (1 / 2 : ℝ) • F := by
    funext y
    change (2 * f y)⁻¹ • gradient f y = (1 / 2 : ℝ) • ((f y)⁻¹ • gradient f y)
    rw [mul_inv_rev, mul_smul, smul_comm]
    norm_num
  rw [he, (∇).isCovariantDerivativeOnUniv.smul_const (σ := F) (1 / 2 : ℝ) hF]
  change LinearMap.trace ℝ (TangentSpace model x)
      ((1 / 2 : ℝ) • (∇ F x).toLinearMap) = _
  rw [map_smul]
  change (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace model x) (∇ F x).toLinearMap = _
  congr 1
  have hp : ∇ (fun y ↦ (f y)⁻¹ • gradient f y) x =
      (f x)⁻¹ • ∇ (gradient f) x +
        (mvfderiv model (fun y ↦ (f y)⁻¹) x).smulRight (gradient f x) :=
    (∇).isCovariantDerivativeOnUniv.leibniz hg hi
  change LinearMap.trace ℝ (TangentSpace model x)
      (∇ (fun y ↦ (f y)⁻¹ • gradient f y) x).toLinearMap = _
  rw [hp]
  change LinearMap.trace ℝ (TangentSpace model x)
      ((f x)⁻¹ • (∇ (gradient f) x).toLinearMap +
        (mvfderiv model (fun y ↦ (f y)⁻¹) x).toLinearMap.smulRight (gradient f x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  change (f x)⁻¹ * laplacian f x +
      mvfderiv model (fun y ↦ (f y)⁻¹) x (gradient f x) = _
  have hd : mvfderiv model (fun y ↦ (f y)⁻¹) x (gradient f x) =
      -((f x)⁻¹)^2 * mvfderiv model f x (gradient f x) := by
    change mvfderiv model ((fun t : ℝ ↦ t⁻¹) ∘ f) x (gradient f x) = _
    rw [mvfderiv_comp x (hasDerivAt_inv (hpos x).ne').differentiableAt.mdifferentiableAt
      (hf.mdifferentiableAt (by simp))]
    simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
    change fderiv ℝ (fun t : ℝ ↦ t⁻¹) (f x) (mvfderiv model f x (gradient f x)) = _
    rw [(hasDerivAt_inv (hpos x).ne').hasFDerivAt.fderiv]
    change mvfderiv model f x (gradient f x) * (-((f x)^2)⁻¹) = _
    simp only [inv_pow]
    ring
  have hn : mvfderiv model f x (gradient f x) = ‖gradient f x‖^2 := by
    rw [← InnerProductSpace.toDual_symm_apply]
    exact real_inner_self_eq_norm_sq _
  rw [hd, hn, laplacian_log f hf hpos x]
  ring

private lemma conformalGaussian_cov_sub (P Q : ∀ y : M, TangentSpace model y) {x : M}
    (hP : MDifferentiableAt model model.tangent (fun y ↦ (P y : TangentBundle model M)) x)
    (hQ : MDifferentiableAt model model.tangent (fun y ↦ (Q y : TangentBundle model M)) x) :
    ∇ (fun y ↦ P y - Q y) x = ∇ P x - ∇ Q x := by
  have hc : MDifferentiableAt model 𝓘(ℝ, ℝ) (fun _ : M ↦ (-1 : ℝ)) x :=
    mdifferentiableAt_const
  have hn : MDifferentiableAt model model.tangent
      (fun y ↦ (⟨y, (-1 : ℝ) • Q y⟩ : TangentBundle model M)) x := hc.smul_section hQ
  have ha : ∇ (fun y ↦ P y + (-1 : ℝ) • Q y) x = ∇ P x + ∇ ((-1 : ℝ) • Q) x :=
    (∇).isCovariantDerivativeOnUniv.add hP hn
  have he : (fun y ↦ P y - Q y) = (fun y ↦ P y + (-1 : ℝ) • Q y) := by
    funext y
    simp only [neg_smul, one_smul, sub_eq_add_neg]
  rw [he, ha, (∇).isCovariantDerivativeOnUniv.smul_const (σ := Q) (-1 : ℝ) hQ]
  simp only [neg_smul, one_smul, sub_eq_add_neg]

private lemma conformalGaussian_cov_inner_smul
    (G Y Z : ∀ y : M, TangentSpace model y) {x : M}
    (hG : MDifferentiableAt model model.tangent (fun y ↦ (G y : TangentBundle model M)) x)
    (hY : MDifferentiableAt model model.tangent (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : MDifferentiableAt model model.tangent (fun y ↦ (Z y : TangentBundle model M)) x)
    (v : TangentSpace model x) :
    ∇ (fun y ↦ inner ℝ (G y) (Y y) • Z y) x v =
      inner ℝ (G x) (Y x) • ∇ Z x v +
        (inner ℝ (∇ G x v) (Y x) + inner ℝ (G x) (∇ Y x v)) • Z x := by
  have hi := hG.inner_bundle hY
  have hd : mvfderiv model (fun y ↦ inner ℝ (G y) (Y y)) x v =
      inner ℝ (∇ G x v) (Y x) + inner ℝ (G x) (∇ Y x v) := by
    have h := (CovariantDerivative.isMetricCompatible_leviCivitaConnection model).mvfderiv_inner_eq
      (FiberBundle.extend Plane v) hG hY
    simpa only [FiberBundle.extend_apply_self] using h
  have hp : ∇ (fun y ↦ inner ℝ (G y) (Y y) • Z y) x =
      inner ℝ (G x) (Y x) • ∇ Z x +
        (mvfderiv model (fun y ↦ inner ℝ (G y) (Y y)) x).smulRight (Z x) :=
    (∇).isCovariantDerivativeOnUniv.leibniz hZ hi
  have hv := congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A v) hp
  simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hd] using hv

private lemma conformalGaussian_cov_correction_literal
    (G Y Z : ∀ y : M, TangentSpace model y) {x : M}
    (hG : MDifferentiableAt model model.tangent (fun y ↦ (G y : TangentBundle model M)) x)
    (hY : MDifferentiableAt model model.tangent (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : MDifferentiableAt model model.tangent (fun y ↦ (Z y : TangentBundle model M)) x)
    (v : TangentSpace model x) :
    ∇ (fun y ↦ inner ℝ (G y) (Y y) • Z y + inner ℝ (G y) (Z y) • Y y -
        inner ℝ (Y y) (Z y) • G y) x v =
      (inner ℝ (∇ G x v) (Y x) • Z x + inner ℝ (∇ G x v) (Z x) • Y x -
        inner ℝ (Y x) (Z x) • ∇ G x v) +
      (inner ℝ (G x) (∇ Y x v) • Z x + inner ℝ (G x) (Z x) • ∇ Y x v -
        inner ℝ (∇ Y x v) (Z x) • G x) +
      (inner ℝ (G x) (Y x) • ∇ Z x v + inner ℝ (G x) (∇ Z x v) • Y x -
        inner ℝ (Y x) (∇ Z x v) • G x) := by
  have h1 : MDifferentiableAt model model.tangent
      (fun y ↦ (⟨y, inner ℝ (G y) (Y y) • Z y⟩ : TangentBundle model M)) x :=
    (hG.inner_bundle hY).smul_section hZ
  have h2 : MDifferentiableAt model model.tangent
      (fun y ↦ (⟨y, inner ℝ (G y) (Z y) • Y y⟩ : TangentBundle model M)) x :=
    (hG.inner_bundle hZ).smul_section hY
  have h3 : MDifferentiableAt model model.tangent
      (fun y ↦ (⟨y, inner ℝ (Y y) (Z y) • G y⟩ : TangentBundle model M)) x :=
    (hY.inner_bundle hZ).smul_section hG
  have hs : MDifferentiableAt model model.tangent
      (fun y ↦ (⟨y, inner ℝ (G y) (Y y) • Z y + inner ℝ (G y) (Z y) • Y y⟩ :
        TangentBundle model M)) x := mdifferentiableAt_add_section h1 h2
  have ha : ∇ (fun y ↦ inner ℝ (G y) (Y y) • Z y + inner ℝ (G y) (Z y) • Y y) x =
      ∇ (fun y ↦ inner ℝ (G y) (Y y) • Z y) x +
        ∇ (fun y ↦ inner ℝ (G y) (Z y) • Y y) x :=
    (∇).isCovariantDerivativeOnUniv.add h1 h2
  rw [conformalGaussian_cov_sub
    (fun y ↦ inner ℝ (G y) (Y y) • Z y + inner ℝ (G y) (Z y) • Y y)
    (fun y ↦ inner ℝ (Y y) (Z y) • G y) hs h3, ha]
  simp only [sub_apply, add_apply]
  rw [conformalGaussian_cov_inner_smul G Y Z hG hY hZ v,
    conformalGaussian_cov_inner_smul G Z Y hG hZ hY v,
    conformalGaussian_cov_inner_smul Y Z G hY hZ hG v]
  module

private lemma conformalGaussian_drift_contMDiff
    (f : M → ℝ) (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ y, 0 < f y) :
    ContMDiff model model.tangent ∞
      (fun y ↦ (⟨y, (2 * f y)⁻¹ • gradient f y⟩ : TangentBundle model M)) := by
  have hm : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ 2 * f y) :=
    ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hf
  exact (hm.inv₀ (fun y ↦ mul_ne_zero (by norm_num) (hpos y).ne')).smul_section
    (gradient_contMDiff f hf)

private lemma conformalGaussian_correction_contMDiffAt
    (G Y Z : ∀ y : M, TangentSpace model y) {x : M}
    (hG : ContMDiffAt model model.tangent ∞ (fun y ↦ (G y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ (⟨y, inner ℝ (G y) (Y y) • Z y + inner ℝ (G y) (Z y) • Y y -
        inner ℝ (Y y) (Z y) • G y⟩ : TangentBundle model M)) x := by
  exact (((hG.inner_bundle hY).smul_section hZ).add_section
    ((hG.inner_bundle hZ).smul_section hY)).sub_section
      ((hY.inner_bundle hZ).smul_section hG)

omit [IsManifold model ∞ M]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma conformalGaussian_trace_two {x : M}
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (A : TangentSpace model x →L[ℝ] TangentSpace model x) :
    LinearMap.trace ℝ (TangentSpace model x) A.toLinearMap =
      inner ℝ (A (b 0)) (b 0) + inner ℝ (A (b 1)) (b 1) := by
  simpa [Fin.sum_univ_two, real_inner_comm] using LinearMap.trace_eq_sum_inner A.toLinearMap b

end Ambient

private lemma conformalGaussian_connection_drift (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ y, 0 < ρ y)
    (X : ∀ y : M, TangentSpace model y) {x : M}
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M)) x)
    (v : TangentSpace model x) :
    (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
      CovariantDerivative.leviCivitaConnection model M X x v) =
    (letI _conformalGaussianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      let W : TangentSpace model x := (2 * ρ x)⁻¹ • gradient ρ x;
      CovariantDerivative.leviCivitaConnection model M X x v +
        (inner ℝ W v • X x + inner ℝ W (X x) • v - inner ℝ v (X x) • W)) := by
  let _conformalGaussianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [leviCivitaConnection_conformal g ρ hρ hρpos X hX v]
  have hd : ∀ w : TangentSpace model x,
      mvfderiv model ρ x w = inner ℝ (gradient ρ x) w := fun w ↦
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (E := TangentSpace model x) (x := w) (y := mfderiv model 𝓘(ℝ, ℝ) ρ x)).symm
  change CovariantDerivative.leviCivitaConnection model M X x v +
      (2 * ρ x)⁻¹ • (mvfderiv model ρ x v • X x + mvfderiv model ρ x (X x) • v -
        inner ℝ (X x) v • gradient ρ x) = _
  rw [hd v, hd (X x)]
  simp only [real_inner_smul_left, smul_add, smul_sub, mul_smul]
  rw [real_inner_comm (X x) v]
  module

private lemma conformalGaussian_cov_twice (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ y, 0 < ρ y)
    (Y Z : ∀ y : M, TangentSpace model y) {x : M}
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x)
    (v : TangentSpace model x) :
    (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
      CovariantDerivative.leviCivitaConnection model M
        (fun y ↦ CovariantDerivative.leviCivitaConnection model M Z y (Y y)) x v) =
    (letI _conformalGaussianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      let G : ∀ y : M, TangentSpace model y := fun y ↦ (2 * ρ y)⁻¹ • gradient ρ y;
      let A : ∀ y : M, TangentSpace model y :=
        fun y ↦ CovariantDerivative.leviCivitaConnection model M Z y (Y y);
      let B : ∀ y : M, TangentSpace model y :=
        fun y ↦ inner ℝ (G y) (Y y) • Z y + inner ℝ (G y) (Z y) • Y y -
          inner ℝ (Y y) (Z y) • G y;
      CovariantDerivative.leviCivitaConnection model M A x v +
        CovariantDerivative.leviCivitaConnection model M B x v +
        (inner ℝ (G x) v • A x + inner ℝ (G x) (A x) • v - inner ℝ v (A x) • G x) +
        (inner ℝ (G x) v • B x + inner ℝ (G x) (B x) • v - inner ℝ v (B x) • G x)) := by
  let _conformalGaussianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let D := CovariantDerivative.leviCivitaConnection model M
  let G : ∀ y : M, TangentSpace model y := fun y ↦ (2 * ρ y)⁻¹ • gradient ρ y
  let A : ∀ y : M, TangentSpace model y := fun y ↦ D Z y (Y y)
  let B : ∀ y : M, TangentSpace model y :=
    fun y ↦ inner ℝ (G y) (Y y) • Z y + inner ℝ (G y) (Z y) • Y y -
      inner ℝ (Y y) (Z y) • G y
  let Ah : ∀ y : M, TangentSpace model y :=
    letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
    fun y ↦ CovariantDerivative.leviCivitaConnection model M Z y (Y y)
  have hG : ContMDiff model model.tangent ∞ (fun y ↦ (G y : TangentBundle model M)) :=
    conformalGaussian_drift_contMDiff ρ hρ hρpos
  have hA : ContMDiffAt model model.tangent ∞ (fun y ↦ (A y : TangentBundle model M)) x :=
    leviCivita_contMDiffAt Y Z hY hZ
  have hB : ContMDiffAt model model.tangent ∞ (fun y ↦ (B y : TangentBundle model M)) x :=
    conformalGaussian_correction_contMDiffAt G Y Z hG.contMDiffAt hY hZ
  have hAh : ContMDiffAt model model.tangent ∞ (fun y ↦ (Ah y : TangentBundle model M)) x := by
    let _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩
    exact leviCivita_contMDiffAt Y Z hY hZ
  have hsum : ContMDiffAt model model.tangent ∞
      (fun y ↦ (⟨y, A y + B y⟩ : TangentBundle model M)) x := hA.add_section hB
  -- Only finite C¹ regularity is propagated to a neighborhood.
  have hZ₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt model model.tangent 1
      (fun z ↦ (Z z : TangentBundle model M)) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hZ.of_le (by simp))
  have he : ∀ᶠ y in 𝓝 x, Ah y = A y + B y := by
    filter_upwards [hZ₁] with y hZy
    exact conformalGaussian_connection_drift g ρ hρ hρpos Z
      (hZy.mdifferentiableAt one_ne_zero) (Y y)
  have hl : D Ah x = D (fun y ↦ A y + B y) x :=
    D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hAh.mdifferentiableAt (by simp)) (hsum.mdifferentiableAt (by simp)) (by simp) he
  have ha : D (fun y ↦ A y + B y) x = D A x + D B x :=
    D.isCovariantDerivativeOnUniv.add
      (hA.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))
  have hp : Ah x = A x + B x :=
    conformalGaussian_connection_drift g ρ hρ hρpos Z (hZ.mdifferentiableAt (by simp)) (Y x)
  have ho :
      (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
        CovariantDerivative.leviCivitaConnection model M Ah x v) =
      D Ah x v +
        (inner ℝ (G x) v • Ah x + inner ℝ (G x) (Ah x) • v - inner ℝ v (Ah x) • G x) :=
    conformalGaussian_connection_drift g ρ hρ hρpos Ah (hAh.mdifferentiableAt (by simp)) v
  change
    (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
      CovariantDerivative.leviCivitaConnection model M Ah x v) =
    D A x v + D B x v +
      (inner ℝ (G x) v • A x + inner ℝ (G x) (A x) • v - inner ℝ v (A x) • G x) +
      (inner ℝ (G x) v • B x + inner ℝ (G x) (B x) • v - inner ℝ v (B x) • G x)
  rw [ho, hl, ha]
  simp only [add_apply]
  rw [hp]
  simp only [inner_add_right, smul_add, add_smul]
  module

private lemma conformalGaussian_gauss_h (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ y, 0 < ρ y) (x : M)
    (b : letI _conformalGaussianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
      curvatureTensor x (b 0) (b 1) (b 1)) =
    (ρ x *
      (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
        gaussianCurvature x)) • b 0 := by
  let _conformalGaussianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h11 : g.inner x (b 1) (b 1) = 1 := by
    change inner ℝ (b 1) (b 1) = 1
    simp only [b.inner_eq_ite, ite_true]
  have h01 : g.inner x (b 0) (b 1) = 0 := by
    change inner ℝ (b 0) (b 1) = 0
    simp [b.inner_eq_ite]
  let _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩
  have h := curvatureTensor_eq_gauss_form x (b 0) (b 1) (b 1)
  change curvatureTensor x (b 0) (b 1) (b 1) =
    gaussianCurvature x • ((ρ x * g.inner x (b 1) (b 1)) • b 0 -
      (ρ x * g.inner x (b 0) (b 1)) • b 1) at h
  simpa only [h11, h01, mul_one, mul_zero, zero_smul, sub_zero, smul_smul, mul_comm] using h

/-- Compare the actual curvatures through the native connections and genuine center
extensions. Torsion cancels all field derivatives, and the proved same-basis correction
commutation cancels the quadratic terms. No normal frame or supplied law is used. -/
private lemma conformalGaussian_curvature_trace
    (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ y, 0 < ρ y) (x : M)
    (b : letI _conformalGaussianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    ρ x *
      (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
        gaussianCurvature x) =
    (letI _conformalGaussianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      gaussianCurvature x - LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M
          (fun y ↦ (2 * ρ y)⁻¹ • gradient ρ y) x).toLinearMap) := by
  let _conformalGaussianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let D := CovariantDerivative.leviCivitaConnection model M
  let G : ∀ y : M, TangentSpace model y := fun y ↦ (2 * ρ y)⁻¹ • gradient ρ y
  let C : ∀ y : M, TangentSpace model y → TangentSpace model y →
      TangentSpace model y → TangentSpace model y :=
    fun y ↦ conformalCorrection (E := TangentSpace model y)
  let X : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane (b 0)
  let Y : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane (b 1)
  have hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x :=
    FiberBundle.contMDiffAt_extend model Plane (b 0)
  have hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x :=
    FiberBundle.contMDiffAt_extend model Plane (b 1)
  have hx : X x = b 0 := by simp only [X, FiberBundle.extend_apply_self]
  have hy : Y x = b 1 := by simp only [Y, FiberBundle.extend_apply_self]
  have hG : ContMDiff model model.tangent ∞ (fun y ↦ (G y : TangentBundle model M)) :=
    conformalGaussian_drift_contMDiff ρ hρ hρpos
  have hxd := hX.mdifferentiableAt (by simp)
  have hyd := hY.mdifferentiableAt (by simp)
  have hgd := hG.mdifferentiableAt (x := x) (by simp)
  have h1 :
      (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
        CovariantDerivative.leviCivitaConnection model M
          (fun y ↦ CovariantDerivative.leviCivitaConnection model M Y y (Y y)) x (X x)) =
      D (fun y ↦ D Y y (Y y)) x (X x) +
        D (fun y ↦ C y (G y) (Y y) (Y y)) x (X x) +
        C x (G x) (X x) (D Y x (Y x)) +
        C x (G x) (X x) (C x (G x) (Y x) (Y x)) :=
    conformalGaussian_cov_twice g ρ hρ hρpos Y Y hY hY (X x)
  have h2 :
      (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
        CovariantDerivative.leviCivitaConnection model M
          (fun y ↦ CovariantDerivative.leviCivitaConnection model M Y y (X y)) x (Y x)) =
      D (fun y ↦ D Y y (X y)) x (Y x) +
        D (fun y ↦ C y (G y) (X y) (Y y)) x (Y x) +
        C x (G x) (Y x) (D Y x (X x)) +
        C x (G x) (Y x) (C x (G x) (X x) (Y x)) :=
    conformalGaussian_cov_twice g ρ hρ hρpos X Y hX hY (Y x)
  have hbr :
      (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
        CovariantDerivative.leviCivitaConnection model M Y x (mlieBracket model X Y x)) =
      D Y x (mlieBracket model X Y x) + C x (G x) (mlieBracket model X Y x) (Y x) :=
    conformalGaussian_connection_drift g ρ hρ hρpos Y hyd (mlieBracket model X Y x)
  have hd1 : D (fun y ↦ C y (G y) (Y y) (Y y)) x (X x) =
      C x (D G x (X x)) (Y x) (Y x) +
        C x (G x) (D Y x (X x)) (Y x) + C x (G x) (Y x) (D Y x (X x)) :=
    conformalGaussian_cov_correction_literal G Y Y hgd hyd hyd (X x)
  have hd2 : D (fun y ↦ C y (G y) (X y) (Y y)) x (Y x) =
      C x (D G x (Y x)) (X x) (Y x) +
        C x (G x) (D X x (Y x)) (Y x) + C x (G x) (X x) (D Y x (Y x)) :=
    conformalGaussian_cov_correction_literal G X Y hgd hxd hyd (Y x)
  have hquad : C x (G x) (b 0) (C x (G x) (b 1) (b 1)) =
      C x (G x) (b 1) (C x (G x) (b 0) (b 1)) :=
    conformalCorrection_commute b (G x) (b 0) (b 1) (b 1)
  have hq : C x (G x) (X x) (C x (G x) (Y x) (Y x)) =
      C x (G x) (Y x) (C x (G x) (X x) (Y x)) := by
    simpa only [hx, hy] using hquad
  have ht := (CovariantDerivative.torsion_eq_zero_iff D).mp
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero model (M := M)) hxd hyd
  -- Every derivative of the center extension fields is retained until torsion cancels it.
  have hcompare :
      (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
        curvature X Y Y x) =
      curvature X Y Y x + C x (D G x (X x)) (Y x) (Y x) -
        C x (D G x (Y x)) (X x) (Y x) := by
    simp only [curvature]
    rw [h1, h2, hbr, hd1, hd2, hq]
    rw [← ht]
    simp only [C, conformalCorrection, inner_sub_left, inner_sub_right, smul_sub, sub_smul]
    module
  have hcth :
      (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
        curvatureTensor x (X x) (Y x) (Y x)) =
      (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
        curvature X Y Y x) := by
    let _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩
    exact curvatureTensor_apply X Y Y hX hY hY
  have eh :
      (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
        curvature X Y Y x) =
      (ρ x *
        (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
            ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
          gaussianCurvature x)) • b 0 := by
    rw [← hcth, hx, hy]
    exact conformalGaussian_gauss_h g ρ hρ hρpos x b
  have eg : curvature X Y Y x = gaussianCurvature x • b 0 := by
    rw [← curvatureTensor_apply X Y Y hX hY hY, hx, hy]
    simpa [b.inner_eq_ite] using curvatureTensor_eq_gauss_form x (b 0) (b 1) (b 1)
  have hc := congrArg (fun q : TangentSpace model x ↦ inner ℝ q (b 0)) hcompare
  rw [eh, eg] at hc
  simp [C, conformalCorrection, hx, hy, inner_add_left, inner_sub_left,
    real_inner_smul_left, b.inner_eq_ite] at hc
  change ρ x *
      (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
        gaussianCurvature x) =
    gaussianCurvature x - LinearMap.trace ℝ (TangentSpace model x) (D G x).toLinearMap
  rw [conformalGaussian_trace_two b (D G x)]
  linarith

/-- Gaussian curvature under the actual positive smooth conformal metric `ρg`.
Both curvature operators and the logarithmic Laplacian use the indicated actual metric. -/
public theorem gaussianCurvature_conformalMetric (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ y, 0 < ρ y) (x : M) :
    (letI _conformalGaussianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(conformalMetric g ρ hρ hρpos).toRiemannianMetric⟩;
      gaussianCurvature x) =
    (ρ x)⁻¹ *
      (letI _conformalGaussianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨g.toRiemannianMetric⟩;
        gaussianCurvature x - (1 / 2 : ℝ) * laplacian (fun y ↦ Real.log (ρ y)) x) := by
  let _conformalGaussianMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x) :=
    (stdOrthonormalBasis ℝ (TangentSpace model x)).reindex (finCongr hdim)
  have ht := conformalGaussian_curvature_trace g ρ hρ hρpos x b
  rw [conformalGaussian_trace_drift ρ hρ hρpos x] at ht
  rw [← ht]
  simp [(hρpos x).ne']

end CriticalPoint
