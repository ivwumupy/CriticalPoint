module

public import CriticalPoint.Geometry.ConformalGaussianCurvature
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import CriticalPoint.Geometry.Energy
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import CriticalPoint.Geometry.GradientInner
import CriticalPoint.Geometry.LaplacianExponential
import CriticalPoint.Geometry.LaplacianLinearity
import CriticalPoint.Geometry.LaplacianProduct
import CriticalPoint.Geometry.LaplacianSmoothness
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Ring

/-!
# Finite conformal changes of curvature-invariant differentials

For the actual smooth metric g and globally smooth real φ, set h = exp(2tφ)g.
At a point p where φ, its scalar differential, and its entire g-Hessian vanish,
the actual covectors satisfy the paired exact identities
`dK_h = dK_g - t dΔ_gφ` and
`d(Δ_hK_h) = d(Δ_gK_g) - t (d(Δ_g²φ) + 2K_g(p) dΔ_gφ)`.
These hold for every real t, including negative t, not merely as a parameter
variation at zero. No compactness, separation, orientation, PDE, or smallness
hypothesis is used. Each right-hand operator remains in the original metric.

Put s = exp(-2tφ) and q = K_g - tΔ_gφ. The proved actual conformal curvature
and Laplacian formulas give K_h = s*q and Δ_hK_h = s*Δ_g(s*q). Native scalar
exponential differentiation, real Riesz duality and Levi-Civita Leibniz derive
s(p)=1, ds(p)=grad s(p)=Hess s(p)=Δ_gs(p)=0. The proved exponential/linear
Laplacian laws and genuine smooth bundle-inner calculus give
`dΔ_gs(p) = -2t dΔ_gφ(p)`. The gradient-inner formula kills the differentiated
cross term in the actual Laplacian product rule. Finally Δ_gφ(p)=0, obtained
from the entire zero Hessian, makes q(p)=K_g(p) and cancels the quadratic term.
The sole infinity-to-C1 metric certificate changes no geometric data.

Source role: standard finite conformal calculus derived from the existing
actual curvature, Laplacian and metric-compatibility theorems, supporting the
curvature-jet branch toward Gu–Yau, `critical-points.pdf`, p. 2. This is not
supported jet realization, continuity of metric jets, openness, density,
no-Killing genericity, or either final paper theorem.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma conformalInvariantDifferential_mvfderiv_scale
    (u : M → ℝ) (p : M) (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u p) (a : ℝ) :
    mvfderiv model (fun y ↦ a * u y) p = a • mvfderiv model u p := by
  simpa only [mvfderiv_const, smul_zero, add_zero] using
    mvfderiv_fun_mul (mdifferentiableAt_const (c := a)) hu

private lemma conformalInvariantDifferential_mvfderiv_exp
    (u : M → ℝ) (p : M) (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u p) :
    mvfderiv model (fun y ↦ Real.exp (u y)) p = Real.exp (u p) • mvfderiv model u p := by
  ext v
  change mvfderiv model (Real.exp ∘ u) p v = Real.exp (u p) * mvfderiv model u p v
  rw [mvfderiv_comp p (Real.hasDerivAt_exp (u p)).differentiableAt.mdifferentiableAt hu]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ Real.exp (u p) (mvfderiv model u p v) = _
  rw [(Real.hasDerivAt_exp (u p)).hasFDerivAt.fderiv]
  change mvfderiv model u p v * Real.exp (u p) = _
  exact mul_comm _ _

section Ambient
variable [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]

private lemma conformalInvariantDifferential_gradient_scale
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (a : ℝ) :
    gradient (fun y ↦ a * u y) = a • gradient u := by
  funext p
  apply ext_inner_right ℝ
  intro v
  have hpair (f : M → ℝ) : inner ℝ (gradient f p) v = mvfderiv model f p v :=
    InnerProductSpace.toDual_symm_apply
  change inner ℝ (gradient (fun y ↦ a * u y) p) v = inner ℝ (a • gradient u p) v
  rw [hpair, real_inner_smul_left, hpair,
    conformalInvariantDifferential_mvfderiv_scale u p (hu.mdifferentiableAt (x := p) (by simp)) a]
  rfl

private lemma conformalInvariantDifferential_gradient_factor
    (φ : M → ℝ) (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (a : ℝ) :
    gradient (fun y ↦ Real.exp (a * φ y)) =
      (fun y ↦ a * Real.exp (a * φ y)) • gradient φ := by
  funext p
  apply ext_inner_right ℝ
  intro v
  have hpair (f : M → ℝ) : inner ℝ (gradient f p) v = mvfderiv model f p v :=
    InnerProductSpace.toDual_symm_apply
  have ha : MDifferentiableAt model 𝓘(ℝ, ℝ) (fun y ↦ a * φ y) p :=
    mdifferentiableAt_const.mul (hφ.mdifferentiableAt (x := p) (by simp))
  change inner ℝ (gradient (fun y ↦ Real.exp (a * φ y)) p) v =
    inner ℝ ((a * Real.exp (a * φ p)) • gradient φ p) v
  rw [hpair, real_inner_smul_left, hpair,
    conformalInvariantDifferential_mvfderiv_exp _ p ha,
    conformalInvariantDifferential_mvfderiv_scale φ p (hφ.mdifferentiableAt (x := p) (by simp)) a]
  simp only [smul_apply, smul_eq_mul]
  ring

variable [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private lemma conformalInvariantDifferential_mvfderiv_inner_zero
    (u v : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v) (p : M)
    (hgu : gradient u p = 0) (hhu : hessian u p = 0) :
    mvfderiv model (fun y ↦ inner ℝ (gradient u y) (gradient v y)) p = 0 := by
  apply (gradient_eq_zero_iff _ p).mp
  rw [gradient_inner_eq_adjoint (gradient u) (gradient v)
    (gradient_contMDiff u hu p) (gradient_contMDiff v hv p)]
  change (hessian u p).adjoint (gradient v p) + (hessian v p).adjoint (gradient u p) = 0
  simp [hhu, hgu]

private lemma conformalInvariantDifferential_laplacian_factor
    (φ : M → ℝ) (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (a : ℝ) (p : M) :
    laplacian (fun y ↦ Real.exp (a * φ y)) p =
      Real.exp (a * φ p) * (a * laplacian φ p + a ^ 2 * ‖gradient φ p‖ ^ 2) := by
  have hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ a * φ y) := contMDiff_const.mul hφ
  have hL : laplacian (fun y ↦ a * φ y) p = a * laplacian φ p := by
    simpa only [zero_mul, add_zero] using
      laplacian_linearCombination φ φ hφ hφ a 0 p
  have hN : ‖gradient (fun y ↦ a * φ y) p‖ ^ 2 = a ^ 2 * ‖gradient φ p‖ ^ 2 := by
    rw [conformalInvariantDifferential_gradient_scale φ hφ a]
    change ‖a • gradient φ p‖ ^ 2 = _
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simpa only [hL, hN] using laplacian_exp (fun y ↦ a * φ y) hu p

private lemma conformalInvariantDifferential_factor_jets
    (φ : M → ℝ) (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (a : ℝ) (p : M)
    (hφ0 : φ p = 0) (hdφ : mvfderiv model φ p = 0) (hhφ : hessian φ p = 0) :
    let s : M → ℝ := fun y ↦ Real.exp (a * φ y)
    s p = 1 ∧ mvfderiv model s p = 0 ∧ gradient s p = 0 ∧ hessian s p = 0 ∧
      laplacian φ p = 0 ∧ laplacian s p = 0 ∧
      mvfderiv model (laplacian s) p = a • mvfderiv model (laplacian φ) p := by
  let : IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let D := CovariantDerivative.leviCivitaConnection model M
  let s : M → ℝ := fun y ↦ Real.exp (a * φ y)
  have hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ a * φ y) := contMDiff_const.mul hφ
  have hs : ContMDiff model 𝓘(ℝ, ℝ) ∞ s := Real.contDiff_exp.contMDiff.comp hu
  have hs0 : s p = 1 := by simp only [s, hφ0, mul_zero, Real.exp_zero]
  have hds : mvfderiv model s p = 0 := by
    change mvfderiv model (fun y ↦ Real.exp (a * φ y)) p = 0
    rw [conformalInvariantDifferential_mvfderiv_exp _ p (hu.mdifferentiableAt (x := p) (by simp)),
      conformalInvariantDifferential_mvfderiv_scale φ p (hφ.mdifferentiableAt (x := p) (by simp)) a,
      hdφ, smul_zero, smul_zero]
  have hgs : gradient s p = 0 := (gradient_eq_zero_iff s p).mpr hds
  have hgφ : gradient φ p = 0 := (gradient_eq_zero_iff φ p).mpr hdφ
  have hhs : hessian s p = 0 := by
    have hgg := (gradient_contMDiff φ hφ).mdifferentiableAt (x := p) (by simp)
    have hcoeff : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ a * s y) := contMDiff_const.mul hs
    change D (gradient (fun y ↦ Real.exp (a * φ y))) p = 0
    rw [conformalInvariantDifferential_gradient_factor φ hφ a,
      D.isCovariantDerivativeOnUniv.leibniz hgg (hcoeff.mdifferentiableAt (x := p) (by simp))]
    change (a * s p) • hessian φ p +
      (mvfderiv model (fun y ↦ a * s y) p).smulRight (gradient φ p) = 0
    simp [hhφ, hgφ]
  have hL0 : laplacian φ p = 0 := by
    change LinearMap.trace ℝ (TangentSpace model p) (hessian φ p).toLinearMap = 0
    rw [hhφ]
    simp
  have hLs0 : laplacian s p = 0 := by
    change LinearMap.trace ℝ (TangentSpace model p) (hessian s p).toLinearMap = 0
    rw [hhs]
    simp
  have hL : ContMDiff model 𝓘(ℝ, ℝ) ∞ (laplacian φ) := laplacian_contMDiff φ hφ
  have hN : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ ‖gradient φ y‖ ^ 2) := by
    intro y
    simpa only [real_inner_self_eq_norm_sq] using
      (gradient_contMDiff φ hφ y).inner_bundle (IB := model) (gradient_contMDiff φ hφ y)
  have hdN : mvfderiv model (fun y ↦ ‖gradient φ y‖ ^ 2) p = 0 := by
    simpa only [real_inner_self_eq_norm_sq] using
      conformalInvariantDifferential_mvfderiv_inner_zero φ φ hφ hφ p hgφ hhφ
  have hA : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ a * laplacian φ y) :=
    contMDiff_const.mul hL
  have hB : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ a ^ 2 * ‖gradient φ y‖ ^ 2) :=
    contMDiff_const.mul hN
  have hC : ContMDiff model 𝓘(ℝ, ℝ) ∞
      (fun y ↦ a * laplacian φ y + a ^ 2 * ‖gradient φ y‖ ^ 2) := hA.add hB
  have hLs : laplacian s =
      fun y ↦ s y * (a * laplacian φ y + a ^ 2 * ‖gradient φ y‖ ^ 2) := by
    funext y
    exact conformalInvariantDifferential_laplacian_factor φ hφ a y
  have hdLs : mvfderiv model (laplacian s) p = a • mvfderiv model (laplacian φ) p := by
    rw [hLs, mvfderiv_fun_mul (hs.mdifferentiableAt (x := p) (by simp))
      (hC.mdifferentiableAt (x := p) (by simp)), hs0, hds,
      one_smul, smul_zero, add_zero,
      mvfderiv_fun_add (hA.mdifferentiableAt (x := p) (by simp)) (hB.mdifferentiableAt (x := p) (by simp)),
      conformalInvariantDifferential_mvfderiv_scale _ p (hL.mdifferentiableAt (x := p) (by simp)) a,
      conformalInvariantDifferential_mvfderiv_scale _ p (hN.mdifferentiableAt (x := p) (by simp)) (a ^ 2),
      hdN, smul_zero, add_zero]
  exact ⟨hs0, hds, hgs, hhs, hL0, hLs0, hdLs⟩

end Ambient

variable [IsManifold model ∞ M]

/-- Exact finite-parameter differentials of the two actual conformal curvature invariants
at a point where the conformal exponent has vanishing value, differential, and Hessian.
Every operator on the right uses the original metric `g`. -/
public theorem mvfderiv_invariants_expConformalMetric
    (g : SmoothMetric M) (φ : M → ℝ) (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ)
    (t : ℝ) (p : M) (hφ0 : φ p = 0) (hdφ : mvfderiv model φ p = 0)
    (hhφ : (letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      hessian φ p) = 0) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let K := gaussianCurvature (M := M)
    let L := laplacian φ
    (letI _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(expConformalMetric g φ hφ t).toRiemannianMetric⟩;
      mvfderiv model (gaussianCurvature (M := M)) p) =
        mvfderiv model K p - t • mvfderiv model L p ∧
    (letI _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(expConformalMetric g φ hφ t).toRiemannianMetric⟩;
      mvfderiv model (laplacian (gaussianCurvature (M := M))) p) =
        mvfderiv model (laplacian K) p - t •
          (mvfderiv model (laplacian L) p + (2 * K p) • mvfderiv model L p) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let K : M → ℝ := gaussianCurvature
  let L : M → ℝ := laplacian φ
  let h := expConformalMetric g φ hφ t
  let Kt : M → ℝ :=
    letI _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨h.toRiemannianMetric⟩;
    gaussianCurvature
  let DtKt : M → ℝ :=
    letI _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨h.toRiemannianMetric⟩;
    laplacian gaussianCurvature
  let s : M → ℝ := fun y ↦ Real.exp (-2 * t * φ y)
  let q : M → ℝ := fun y ↦ K y - t * L y
  have hK : ContMDiff model 𝓘(ℝ, ℝ) ∞ K := gaussianCurvature_contMDiff
  have hL : ContMDiff model 𝓘(ℝ, ℝ) ∞ L := laplacian_contMDiff φ hφ
  have hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ -2 * t * φ y) :=
    contMDiff_const.mul hφ
  have hs : ContMDiff model 𝓘(ℝ, ℝ) ∞ s := Real.contDiff_exp.contMDiff.comp hu
  have htL : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ t * L y) := contMDiff_const.mul hL
  have hq : ContMDiff model 𝓘(ℝ, ℝ) ∞ q := hK.sub htL
  have hsq : ContMDiff model 𝓘(ℝ, ℝ) ∞ (s * q) := hs.mul hq
  obtain ⟨hs0, hds, hgs, hhs, hL0, hLs0, hdLs⟩ :=
    conformalInvariantDifferential_factor_jets φ hφ (-2 * t) p hφ0 hdφ hhφ
  change s p = 1 at hs0
  change mvfderiv model s p = 0 at hds
  change gradient s p = 0 at hgs
  change hessian s p = 0 at hhs
  change L p = 0 at hL0
  change laplacian s p = 0 at hLs0
  change mvfderiv model (laplacian s) p = (-2 * t) • mvfderiv model L p at hdLs
  have hqp : q p = K p := by simp only [q, hL0, mul_zero, sub_zero]
  have hKt : Kt = s * q := by
    funext y
    have hc := gaussianCurvature_conformalMetric g (fun z ↦ Real.exp (2 * t * φ z))
      (expConformalFactor_contMDiff φ hφ t) (fun z ↦ Real.exp_pos (2 * t * φ z)) y
    have hlog : laplacian (fun z ↦ Real.log (Real.exp (2 * t * φ z))) y = (2 * t) * L y := by
      simpa only [Real.log_exp, zero_mul, add_zero, L] using
        laplacian_linearCombination φ φ hφ hφ (2 * t) 0 y
    change Kt y = (Real.exp (2 * t * φ y))⁻¹ *
      (K y - (1 / 2 : ℝ) * laplacian (fun z ↦ Real.log (Real.exp (2 * t * φ z))) y) at hc
    rw [hlog] at hc
    change Kt y = s y * q y
    rw [hc]
    simp only [s, q, neg_mul, Real.exp_neg]
    ring
  have hKtSmooth : ContMDiff model 𝓘(ℝ, ℝ) ∞ Kt := by rw [hKt]; exact hsq
  have hDtKt : DtKt = s * laplacian (s * q) := by
    funext y
    change DtKt y = s y * laplacian (s * q) y
    calc
      DtKt y = (Real.exp (2 * t * φ y))⁻¹ * laplacian Kt y := by
        exact laplacian_conformal g h (fun z ↦ Real.exp (2 * t * φ z))
          (expConformalFactor_contMDiff φ hφ t) (fun z ↦ Real.exp_pos (2 * t * φ z))
          (expConformalMetric_inner g φ hφ t) Kt hKtSmooth y
      _ = s y * laplacian (s * q) y := by
        rw [hKt]
        simp only [s, neg_mul, Real.exp_neg]
  have hd_mul (f : M → ℝ) (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f) :
      mvfderiv model (s * f) p = mvfderiv model f p := by
    rw [mvfderiv_mul (hs.mdifferentiableAt (x := p) (by simp))
      (hf.mdifferentiableAt (x := p) (by simp)), hs0, hds,
      one_smul, smul_zero, add_zero]
  have hdq : mvfderiv model q p = mvfderiv model K p - t • mvfderiv model L p := by
    change mvfderiv model (fun y ↦ K y - t * L y) p = _
    rw [mvfderiv_fun_sub (hK.mdifferentiableAt (x := p) (by simp))
      (htL.mdifferentiableAt (x := p) (by simp)),
      conformalInvariantDifferential_mvfderiv_scale L p (hL.mdifferentiableAt (x := p) (by simp)) t]
  have hLK := laplacian_contMDiff K hK
  have hLL := laplacian_contMDiff L hL
  have hLq := laplacian_contMDiff q hq
  have hLs := laplacian_contMDiff s hs
  have htLL : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ t * laplacian L y) :=
    contMDiff_const.mul hLL
  have hΔq : laplacian q = fun y ↦ laplacian K y - t * laplacian L y := by
    funext y
    simpa only [q, one_mul, neg_mul, sub_eq_add_neg] using
      laplacian_linearCombination K L hK hL 1 (-t) y
  have hdLq : mvfderiv model (laplacian q) p =
      mvfderiv model (laplacian K) p - t • mvfderiv model (laplacian L) p := by
    rw [hΔq, mvfderiv_fun_sub (hLK.mdifferentiableAt (x := p) (by simp))
      (htLL.mdifferentiableAt (x := p) (by simp)),
      conformalInvariantDifferential_mvfderiv_scale _ p (hLL.mdifferentiableAt (x := p) (by simp)) t]
  let B : M → ℝ := fun y ↦ inner ℝ (gradient s y) (gradient q y)
  have hB : ContMDiff model 𝓘(ℝ, ℝ) ∞ B := by
    intro y
    exact (gradient_contMDiff s hs y).inner_bundle (IB := model) (gradient_contMDiff q hq y)
  have hdB : mvfderiv model B p = 0 :=
    conformalInvariantDifferential_mvfderiv_inner_zero s q hs hq p hgs hhs
  have hT1 : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ s y * laplacian q y) := hs.mul hLq
  have hT2 : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ q y * laplacian s y) := hq.mul hLs
  have hT12 : ContMDiff model 𝓘(ℝ, ℝ) ∞
      (fun y ↦ s y * laplacian q y + q y * laplacian s y) := hT1.add hT2
  have hT3 : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ 2 * B y) := contMDiff_const.mul hB
  have hΔsq : laplacian (s * q) =
      fun y ↦ s y * laplacian q y + q y * laplacian s y + 2 * B y := by
    funext y
    exact laplacian_mul s q hs hq y
  change (mvfderiv model Kt p = mvfderiv model K p - t • mvfderiv model L p) ∧
    mvfderiv model DtKt p = mvfderiv model (laplacian K) p - t •
      (mvfderiv model (laplacian L) p + (2 * K p) • mvfderiv model L p)
  constructor
  · rw [hKt, hd_mul q hq, hdq]
  · rw [hDtKt, hd_mul (laplacian (s * q)) (laplacian_contMDiff (s * q) hsq), hΔsq,
      mvfderiv_fun_add (hT12.mdifferentiableAt (x := p) (by simp))
        (hT3.mdifferentiableAt (x := p) (by simp)),
      mvfderiv_fun_add (hT1.mdifferentiableAt (x := p) (by simp))
        (hT2.mdifferentiableAt (x := p) (by simp)),
      mvfderiv_fun_mul (hs.mdifferentiableAt (x := p) (by simp))
        (hLq.mdifferentiableAt (x := p) (by simp)),
      mvfderiv_fun_mul (hq.mdifferentiableAt (x := p) (by simp))
        (hLs.mdifferentiableAt (x := p) (by simp)),
      conformalInvariantDifferential_mvfderiv_scale B p (hB.mdifferentiableAt (x := p) (by simp)) 2,
      hs0, hds, hLs0, hdB]
    simp only [one_smul, smul_zero, zero_smul, add_zero]
    rw [hdLq, hdLs, hqp]
    ext v
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring

end CriticalPoint
