module

public import CriticalPoint.Geometry.Gradient
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Conformal change of the surface Laplacian

For two actual smooth metrics `g` and `h` on the same real surface with
`h = ρ g`, where `ρ` is smooth and positive, the geometric Laplacians satisfy
`Δ_h u = ρ⁻¹ Δ_g u` for every smooth real function `u`. The theorem installs
exactly the Riemannian bundle supplied by each metric on the corresponding
side; no abstract replacement for the geometric Laplacian is used.

Metric duality first gives `grad_g u = ρ grad_h u`. Comparing the two public
Koszul formulas gives a scalar connection correction. Evaluate it with the
same unit vector in the directional and testing slots: the mixed terms
cancel. Summing over a `g`-orthonormal basis yields the trace correction
`ρ⁻¹ dρ(Y)`, since the tangent space has dimension two. Finally, apply the
connection Leibniz rule to `grad_g u = ρ grad_h u` and take its trace. Its
rank-one term cancels that trace correction.

This is the standard conformal-change identity for the Laplace–Beltrami
operator, proved here directly from Mathlib's Koszul formula and metric
duality. It is a genuine geometric prerequisite for conformal eigenpair
perturbations in Uhlenbeck's genericity branch, cited by Gu–Yau,
`critical-points.pdf`, p. 2. No spectral, transversality, or genericity theorem
is assumed or concluded. Compactness and connectedness are not needed.
-/

public section

open Bundle VectorField ContinuousLinearMap
open scoped Manifold ContDiff RealInnerProductSpace

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private noncomputable def gradFor (g : SmoothMetric M) (u : M → ℝ) (x : M) :
    TangentSpace model x :=
  letI _conformalLaplacianMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  gradient u x

private noncomputable def connFor (g : SmoothMetric M) :
    CovariantDerivative model Plane (TangentSpace model : M → Type _) :=
  letI _conformalLaplacianMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  CovariantDerivative.leviCivitaConnection model M

private lemma gradFor_inner (g : SmoothMetric M) (u : M → ℝ) (x : M)
    (v : TangentSpace model x) :
    g.inner x (gradFor g u x) v = mvfderiv model u x v := by
  let _conformalLaplacianMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  change inner ℝ (gradient u x) v = _
  exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
    (E := TangentSpace model x) (x := v) (y := mfderiv model 𝓘(ℝ, ℝ) u x)

private lemma gradFor_conformal (g h : SmoothMetric M) (u : M → ℝ) (x : M)
    {c : ℝ} (hc : c ≠ 0)
    (hgh : ∀ v w : TangentSpace model x, h.inner x v w = c * g.inner x v w) :
    gradFor h u x = c⁻¹ • gradFor g u x := by
  let _conformalLaplacianMetricH :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨h.toRiemannianMetric⟩
  apply (InnerProductSpace.toDual ℝ (TangentSpace model x)).injective
  ext v
  change h.inner x (gradFor h u x) v = h.inner x (c⁻¹ • gradFor g u x) v
  rw [gradFor_inner, hgh, map_smul, _root_.smul_apply, smul_eq_mul,
    gradFor_inner]
  field_simp

private lemma gradFor_contMDiff (g : SmoothMetric M) (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff model model.tangent ∞
      (fun x ↦ (gradFor g u x : TangentBundle model M)) := by
  let _conformalLaplacianMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact gradient_contMDiff u hu

private lemma metric_inner_mdifferentiableAt (g : SmoothMetric M)
    {X Y : ∀ x : M, TangentSpace model x} {x : M}
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : MDifferentiableAt model model.tangent (fun y ↦ (Y y : TangentBundle model M)) x) :
    MDifferentiableAt model 𝓘(ℝ, ℝ) (fun y ↦ g.inner y (X y) (Y y)) x := by
  let _conformalLaplacianMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact MDifferentiableAt.inner_bundle (IB := model) hX hY

private lemma connFor_koszul (g : SmoothMetric M)
    {X Y Z : ∀ x : M, TangentSpace model x} {x : M}
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : MDifferentiableAt model model.tangent (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : MDifferentiableAt model model.tangent (fun y ↦ (Z y : TangentBundle model M)) x) :
    g.inner x (connFor g Y x (X x)) (Z x) =
      (mvfderiv model (fun y ↦ g.inner y (Y y) (Z y)) x (X x) +
       mvfderiv model (fun y ↦ g.inner y (Z y) (X y)) x (Y x) -
       mvfderiv model (fun y ↦ g.inner y (X y) (Y y)) x (Z x) -
       g.inner x (Y x) (mlieBracket model X Z x) -
       g.inner x (Z x) (mlieBracket model Y X x) +
       g.inner x (X x) (mlieBracket model Z Y x)) / 2 := by
  let _conformalLaplacianMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection model).apply_eq
    model hX hY hZ

private lemma connFor_conformal_inner (g h : SmoothMetric M) (ρ : M → ℝ)
    (hgh : ∀ y (v w : TangentSpace model y),
      h.inner y v w = ρ y * g.inner y v w)
    {X Y Z : ∀ x : M, TangentSpace model x} {x : M}
    (hρ : MDifferentiableAt model 𝓘(ℝ, ℝ) ρ x) (hρx : ρ x ≠ 0)
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : MDifferentiableAt model model.tangent (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : MDifferentiableAt model model.tangent (fun y ↦ (Z y : TangentBundle model M)) x) :
    g.inner x (connFor h Y x (X x)) (Z x) =
      g.inner x (connFor g Y x (X x)) (Z x) +
      (mvfderiv model ρ x (X x) * g.inner x (Y x) (Z x) +
       mvfderiv model ρ x (Y x) * g.inner x (Z x) (X x) -
       mvfderiv model ρ x (Z x) * g.inner x (X x) (Y x)) / (2 * ρ x) := by
  have hh := connFor_koszul h hX hY hZ
  have hg := connFor_koszul g hX hY hZ
  simp_rw [hgh] at hh
  rw [mvfderiv_fun_mul hρ (metric_inner_mdifferentiableAt g hY hZ),
    mvfderiv_fun_mul hρ (metric_inner_mdifferentiableAt g hZ hX),
    mvfderiv_fun_mul hρ (metric_inner_mdifferentiableAt g hX hY)] at hh
  simp only [add_apply, _root_.smul_apply, smul_eq_mul] at hh
  apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hρx))
  field_simp
  linear_combination 2 * hh - 2 * ρ x * hg

private lemma connFor_conformal_trace (g h : SmoothMetric M) (ρ : M → ℝ)
    (hgh : ∀ y (v w : TangentSpace model y),
      h.inner y v w = ρ y * g.inner y v w)
    {Y : ∀ x : M, TangentSpace model x} {x : M}
    (hρ : MDifferentiableAt model 𝓘(ℝ, ℝ) ρ x) (hρx : ρ x ≠ 0)
    (hY : MDifferentiableAt model model.tangent (fun y ↦ (Y y : TangentBundle model M)) x) :
    LinearMap.trace ℝ (TangentSpace model x) (connFor h Y x).toLinearMap =
      LinearMap.trace ℝ (TangentSpace model x) (connFor g Y x).toLinearMap +
      (ρ x)⁻¹ * mvfderiv model ρ x (Y x) := by
  classical
  let _conformalLaplacianMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace model x)
  have hdiag (i : Fin (Module.finrank ℝ (TangentSpace model x))) :
      inner ℝ (b i) (connFor h Y x (b i)) =
        inner ℝ (b i) (connFor g Y x (b i)) +
        mvfderiv model ρ x (Y x) / (2 * ρ x) := by
    have hh := connFor_conformal_inner g h ρ hgh hρ hρx
      (FiberBundle.mdifferentiableAt_extend model Plane (b i)) hY
      (FiberBundle.mdifferentiableAt_extend model Plane (b i))
    simp only [FiberBundle.extend_apply_self] at hh
    have hunit : g.inner x (b i) (b i) = 1 := by
      change inner ℝ (b i) (b i) = 1
      simp
    rw [g.symm x (Y x) (b i), hunit] at hh
    change g.inner x (b i) (connFor h Y x (b i)) =
      g.inner x (b i) (connFor g Y x (b i)) + _
    rw [g.symm x (b i) (connFor h Y x (b i)),
      g.symm x (b i) (connFor g Y x (b i)), hh]
    ring
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b]
  simp_rw [ContinuousLinearMap.coe_coe, hdiag]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp

/-- In dimension two the scalar Laplacian scales by the inverse conformal factor.
Both sides use the actual geometric Laplacian with the indicated metric's bundle. -/
theorem laplacian_conformal (g h : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x)
    (hgh : ∀ x (v w : TangentSpace model x),
      h.inner x v w = ρ x * g.inner x v w)
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    (letI _conformalLaplacianMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨h.toRiemannianMetric⟩;
      laplacian u x) =
    (ρ x)⁻¹ *
      (letI _conformalLaplacianMetricG :
          RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
        laplacian u x) := by
  have hρx := (hρpos x).ne'
  have hρd := hρ.mdifferentiable (by simp) x
  have hY := (gradFor_contMDiff h u hu).mdifferentiable (by simp) x
  have hgrad : gradFor g u = ρ • gradFor h u := by
    funext y
    change gradFor g u y = ρ y • gradFor h u y
    rw [gradFor_conformal g h u y (hρpos y).ne' (hgh y), smul_smul,
      mul_inv_cancel₀ (hρpos y).ne', one_smul]
  have hprod := (connFor g).isCovariantDerivativeOnUniv.leibniz hY hρd
  have htrace := congrArg
    (fun L : TangentSpace model x →L[ℝ] TangentSpace model x ↦
      LinearMap.trace ℝ (TangentSpace model x) L.toLinearMap) hprod
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, smul_eq_mul] at htrace
  change LinearMap.trace ℝ (TangentSpace model x)
      (connFor g (ρ • gradFor h u) x).toLinearMap =
    ρ x * LinearMap.trace ℝ (TangentSpace model x) (connFor g (gradFor h u) x).toLinearMap +
      LinearMap.trace ℝ (TangentSpace model x)
        ((mvfderiv model ρ x).toLinearMap.smulRight (gradFor h u x)) at htrace
  rw [LinearMap.trace_smulRight, ← hgrad] at htrace
  change LinearMap.trace ℝ (TangentSpace model x) (connFor h (gradFor h u) x).toLinearMap =
    (ρ x)⁻¹ * LinearMap.trace ℝ (TangentSpace model x)
      (connFor g (gradFor g u) x).toLinearMap
  rw [connFor_conformal_trace g h ρ hgh hρd hρx hY, htrace]
  field_simp
  rfl

end CriticalPoint
