module

public import CriticalPoint.Geometry.KillingDerivative
public import CriticalPoint.Geometry.EndomorphismCurvature
public import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Actual local Killing fields preserve Gaussian curvature

An actual field satisfying `IsKillingOn X U` on an open set annihilates the
actual Gaussian curvature at every point of U. The metric, tangent norms and
Levi-Civita connection are the caller's. No global field smoothness, flow,
normal frame or invariant-preservation premise is required.

Write A = ∇X. The proved finite-type equation gives D_A[Y] = R(Y,X), hence
D_A[X] = 0 on the genuine U; this does not say A(X) = 0. Differentiate the first
identity by the actual evaluation, scalar-product and metric-compatibility
rules, using a genuine smooth test extension. Its connection derivatives are
retained until they cancel. The actual Hom-curvature commutator with first
direction X, together with zero torsion, removes derivatives of Y. Actual
skewness of A and the Gauss formula identify the remaining K*A terms with the
same actual curvature commutator; no commutator-vanishing lemma is assumed.

Thus dK(X) annihilates the Gauss wedge with X. Contracting in a pointwise
orthonormal basis for the actual metric gives dK(X) = 0 when X is nonzero;
the zero case follows from linearity. No regularity of the basis choice is
used. Auxiliary fields need only pointwise smoothness, and the neighborhood
identities come from the actual open U, not an inference of eventual C∞.
The local C1 certificate changes only a smoothness proof, not metric data.

Source role: finite-type Killing integrability and curvature-invariant
preservation behind the Beig–Chruściel–Schoen no-local-Killing input to Gu–Yau,
`critical-points.pdf`, Theorem 1.2. Neither preservation of the Laplacian of K
nor genericity itself is asserted here.
-/

@[expose] public section

open Bundle Filter Set VectorField
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

private theorem killingCurvature_contract
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (u : E) (c : ℝ) (hu : u ≠ 0)
    (h : ∀ v w : E, c • (inner ℝ u w • v - inner ℝ v w • u) = 0) : c = 0 := by
  let b : OrthonormalBasis (Fin 2) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  have hb : inner ℝ u (b 0) • b 0 + inner ℝ u (b 1) • b 1 = u := by
    simpa only [Fin.sum_univ_two, real_inner_comm] using b.sum_repr' u
  have h0 : c • (inner ℝ u (b 0) • b 0 - u) = 0 := by
    simpa [b.inner_eq_ite] using h (b 0) (b 0)
  have h1 : c • (inner ℝ u (b 1) • b 1 - u) = 0 := by
    simpa [b.inner_eq_ite] using h (b 1) (b 1)
  have hs : c • (inner ℝ u (b 0) • b 0 - u) +
      c • (inner ℝ u (b 1) • b 1 - u) = 0 := by rw [h0, h1, zero_add]
  have he : c • (inner ℝ u (b 0) • b 0 - u) +
      c • (inner ℝ u (b 1) • b 1 - u) = -(c • u) := by
    calc
      _ = c • ((inner ℝ u (b 0) • b 0 + inner ℝ u (b 1) • b 1) - u - u) := by module
      _ = -(c • u) := by rw [hb]; module
  rw [he] at hs
  exact (smul_eq_zero.mp (neg_eq_zero.mp hs)).resolve_right hu

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance killingCurvatureMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private theorem killingCurvature_covD_sub
    (P Q : ∀ y : M, TangentSpace model y) {x : M}
    (hP : MDifferentiableAt model model.tangent (fun y ↦ (P y : TangentBundle model M)) x)
    (hQ : MDifferentiableAt model model.tangent (fun y ↦ (Q y : TangentBundle model M)) x) :
    ∇ (P - Q) x = ∇ P x - ∇ Q x := by
  have hn : MDifferentiableAt model model.tangent
      (fun y ↦ ((((-1 : ℝ) • Q) y) : TangentBundle model M)) x :=
    (mdifferentiableAt_const (c := (-1 : ℝ))).smul_section hQ
  have h := (∇).isCovariantDerivativeOnUniv.add hP hn
  rw [(∇).isCovariantDerivativeOnUniv.smul_const (-1) hQ] at h
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h

private theorem killingCurvature_inner_smul
    (V P Q R : ∀ y : M, TangentSpace model y) {x : M}
    (hP : MDifferentiableAt model model.tangent (fun y ↦ (P y : TangentBundle model M)) x)
    (hQ : MDifferentiableAt model model.tangent (fun y ↦ (Q y : TangentBundle model M)) x)
    (hR : MDifferentiableAt model model.tangent (fun y ↦ (R y : TangentBundle model M)) x) :
    ∇ (fun y ↦ inner ℝ (P y) (Q y) • R y) x (V x) =
      inner ℝ (P x) (Q x) • ∇ R x (V x) +
        (inner ℝ (∇ P x (V x)) (Q x) + inner ℝ (P x) (∇ Q x (V x))) • R x := by
  let f : M → ℝ := fun y ↦ inner ℝ (P y) (Q y)
  have hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f x := hP.inner_bundle hQ
  change ∇ (f • R) x (V x) = _
  rw [(∇).isCovariantDerivativeOnUniv.leibniz hR hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [(CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)).mvfderiv_inner_eq
    V hP hQ]

private theorem killingCurvature_endo_zero_of_germ
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (hz : ∀ᶠ y in 𝓝 x, Q y = 0) (v w : TangentSpace model x) :
    endomorphismDerivative Q x v w = 0 := by
  let W : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane w
  have hW : MDifferentiableAt model model.tangent (fun y ↦ (W y : TangentBundle model M)) x :=
    FiberBundle.mdifferentiableAt_extend model Plane w
  have hWx : W x = w := FiberBundle.extend_apply_self Plane w
  have hQW := hQ.clm_bundle_apply hW
  have h0 : MDifferentiableAt model model.tangent
      (fun y ↦ ((0 : TangentSpace model y) : TangentBundle model M)) x :=
    mdifferentiableAt_zeroSection ℝ (TangentSpace model : M → Type _)
  have he : (fun y ↦ Q y (W y)) =ᶠ[𝓝 x] (0 : ∀ y : M, TangentSpace model y) := by
    filter_upwards [hz] with y hy
    simp only [hy, zero_apply, Pi.zero_apply]
    rfl
  have hcov := (∇).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hQW h0 (by simp) he
  have hzeroField : (fun y : M ↦ (0 : TangentSpace model y)) =
      (0 : ∀ y : M, TangentSpace model y) := by
    funext y
    exact (Pi.zero_apply y).symm
  rw [hzeroField, (∇).isCovariantDerivativeOnUniv.zero] at hcov
  have h := endomorphismDerivative_apply Q hQ W hW v
  rw [hWx, hcov, hz.self_of_nhds] at h
  simpa only [zero_apply, sub_zero] using h

private theorem killingCurvature_iterated
    (X Y : ∀ y : M, TangentSpace model y) {U : Set M} (hU : IsOpen U)
    (hKill : IsKillingOn X U) {x : M} (hx : x ∈ U)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (v : TangentSpace model x) :
    endomorphismDerivative (fun y ↦ endomorphismDerivative (fun z ↦ ∇ X z) y (Y y))
        x (X x) v =
      mvfderiv model gaussianCurvature x (X x) •
          (inner ℝ (X x) v • Y x - inner ℝ (Y x) v • X x) +
        gaussianCurvature x •
          (inner ℝ (∇ X x (X x)) v • Y x + inner ℝ (X x) v • ∇ Y x (X x) -
            inner ℝ (∇ Y x (X x)) v • X x - inner ℝ (Y x) v • ∇ X x (X x)) := by
  have hX := hKill.1.contMDiffAt (hU.mem_nhds hx)
  let A : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y := fun y ↦ ∇ X y
  let Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ endomorphismDerivative A y (Y y)
  have hA := leviCivita_hom_contMDiffAt X hX
  have hQ := endomorphismDerivative_hom_contMDiffAt A Y hA hY
  have hQd := hQ.mdifferentiableAt (by simp)
  let W : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane v
  have hWs : ContMDiffAt model model.tangent ∞ (fun y ↦ (W y : TangentBundle model M)) x :=
    FiberBundle.contMDiffAt_extend model Plane v
  have hW := hWs.mdifferentiableAt (by simp)
  have hWx : W x = v := FiberBundle.extend_apply_self Plane v
  have hXd := hX.mdifferentiableAt (by simp)
  have hYd := hY.mdifferentiableAt (by simp)
  let f : M → ℝ := fun y ↦ inner ℝ (X y) (W y)
  let g : M → ℝ := fun y ↦ inner ℝ (Y y) (W y)
  have hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f x := hXd.inner_bundle hW
  have hg : MDifferentiableAt model 𝓘(ℝ, ℝ) g x := hYd.inner_bundle hW
  let P : ∀ y : M, TangentSpace model y := f • Y - g • X
  have hfp := hf.smul_section hYd
  have hgp := hg.smul_section hXd
  have hP : MDifferentiableAt model model.tangent (fun y ↦ (P y : TangentBundle model M)) x :=
    (((hX.inner_bundle (IB := model) hWs).smul_section hY).sub_section
      ((hY.inner_bundle (IB := model) hWs).smul_section hX)).mdifferentiableAt (by simp)
  have hK : MDifferentiableAt model 𝓘(ℝ, ℝ) gaussianCurvature x :=
    (gaussianCurvature_contMDiff (M := M) x).mdifferentiableAt (by simp)
  have he : (fun y ↦ Q y (W y)) =ᶠ[𝓝 x] (gaussianCurvature (M := M) • P) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact endomorphismDerivative_leviCivita_of_isKillingOn X hU hKill hy (Y y) (W y)
  have hcov := (∇).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hQd.clm_bundle_apply hW) (hK.smul_section hP) (by simp) he
  have heval := endomorphismDerivative_apply Q hQd W hW (X x)
  rw [hWx] at heval
  rw [heval, hcov]
  change ∇ (gaussianCurvature (M := M) • P) x (X x) - Q x (∇ W x (X x)) = _
  rw [(∇).isCovariantDerivativeOnUniv.leibniz hP hK]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [killingCurvature_covD_sub (f • Y) (g • X) hfp hgp]
  simp only [sub_apply]
  have hfY : f • Y = fun y ↦ inner ℝ (X y) (W y) • Y y := by
    funext y
    simp only [Pi.smul_apply', f]
  have hgX : g • X = fun y ↦ inner ℝ (Y y) (W y) • X y := by
    funext y
    simp only [Pi.smul_apply', g]
  rw [hfY, hgX, killingCurvature_inner_smul X X W Y hXd hW hYd,
    killingCurvature_inner_smul X Y W X hYd hW hXd]
  dsimp only [Q, A]
  rw [endomorphismDerivative_leviCivita_of_isKillingOn X hU hKill hx
    (Y x) (∇ W x (X x))]
  simp only [P, Pi.sub_apply, Pi.smul_apply', f, g, hWx]
  module

private theorem killingCurvature_wedge_zero
    (X Y : ∀ y : M, TangentSpace model y) {U : Set M} (hU : IsOpen U)
    (hKill : IsKillingOn X U) {x : M} (hx : x ∈ U)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (v : TangentSpace model x) :
    mvfderiv model gaussianCurvature x (X x) •
      (inner ℝ (X x) v • Y x - inner ℝ (Y x) v • X x) = 0 := by
  have hX := hKill.1.contMDiffAt (hU.mem_nhds hx)
  let A : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y := fun y ↦ ∇ X y
  have hA := leviCivita_hom_contMDiffAt X hX
  have hself : ∀ᶠ y in 𝓝 x, endomorphismDerivative A y (X y) = 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    ext w
    simpa only [A, zero_apply, sub_self, smul_zero] using
      endomorphismDerivative_leviCivita_of_isKillingOn X hU hKill hy (X y) w
  have hzero := killingCurvature_endo_zero_of_germ
    (fun y ↦ endomorphismDerivative A y (X y))
    ((endomorphismDerivative_hom_contMDiffAt A X hA hX).mdifferentiableAt (by simp))
    hself (Y x) v
  have hcomm := endomorphismDerivative_commutator A X Y hA hX hY v
  have ht := (CovariantDerivative.torsion_eq_zero_iff (∇)).mp
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero model (M := M))
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  have hskX : inner ℝ (X x) (∇ X x v) = -inner ℝ (∇ X x (X x)) v := by
    have h := hKill.2 x hx (X x) v
    linarith
  have hskY : inner ℝ (Y x) (∇ X x v) = -inner ℝ (∇ X x (Y x)) v := by
    have h := hKill.2 x hx (Y x) v
    linarith
  let C : TangentSpace model x :=
    curvatureTensor x (X x) (Y x) (A x v) - A x (curvatureTensor x (X x) (Y x) v)
  have hcancel :
      mvfderiv model gaussianCurvature x (X x) •
          (inner ℝ (X x) v • Y x - inner ℝ (Y x) v • X x) + C =
        endomorphismDerivative (fun y ↦ endomorphismDerivative A y (Y y)) x (X x) v -
          endomorphismDerivative (fun y ↦ endomorphismDerivative A y (X y)) x (Y x) v -
          endomorphismDerivative A x (mlieBracket model X Y x) v := by
    rw [killingCurvature_iterated X Y hU hKill hx hY v, hzero, sub_zero,
      endomorphismDerivative_leviCivita_of_isKillingOn X hU hKill hx
        (mlieBracket model X Y x) v]
    dsimp only [C, A]
    rw [curvatureTensor_eq_gauss_form, curvatureTensor_eq_gauss_form]
    simp only [map_smul, map_sub]
    rw [← ht]
    simp only [inner_sub_left]
    rw [hskX, hskY]
    module
  exact add_right_cancel ((hcancel.trans hcomm).trans (zero_add C).symm)

/-- An actual smooth local Killing field annihilates the actual Gaussian curvature. -/
theorem mvfderiv_gaussianCurvature_of_isKillingOn
    (X : ∀ y : M, TangentSpace model y) {U : Set M} (hU : IsOpen U)
    (hKill : IsKillingOn X U) {x : M} (hx : x ∈ U) :
    mvfderiv model gaussianCurvature x (X x) = 0 := by
  by_cases hzero : X x = 0
  · rw [hzero, map_zero]
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  apply killingCurvature_contract hdim (X x)
    (mvfderiv model gaussianCurvature x (X x)) hzero
  intro v w
  let Y : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane v
  have hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x :=
    FiberBundle.contMDiffAt_extend model Plane v
  have h := killingCurvature_wedge_zero X Y hU hKill hx hY w
  simpa only [Y, FiberBundle.extend_apply_self] using h

end CriticalPoint
