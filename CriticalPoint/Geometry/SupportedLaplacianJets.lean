module

public import CriticalPoint.Geometry.LaplacianPowerJets
public import CriticalPoint.Geometry.ChartSupportedDifferential
public import Mathlib.Topology.Algebra.Support
import CriticalPoint.Geometry.Energy
import CriticalPoint.Geometry.Gradient
import CriticalPoint.Geometry.LaplacianLinearity
import CriticalPoint.Geometry.LaplacianSmoothness
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Compact chart-supported jets of the original metric Laplacian

For an actual smooth metric `g` on a Hausdorff smooth surface, at any point `p`
and for any two continuous tangent covectors `a,b`, construct a globally smooth
real scalar `φ` with compact closed support inside the true chart source. Its
value, differential and entire `g`-Hessian vanish at `p`, while
`dΔ_gφ(p)=a` and `dΔ_g²φ(p)=b` independently. Every operator, tangent norm and
metric dual in the construction uses exactly the bundle induced by `g`.
No compactness of the whole surface, orientation, normal coordinates, or
assumed jet-surjectivity hypothesis is needed.

First realize `a` as the differential of a compact chart-supported scalar `u`
vanishing at `p`. The actual cubic power formula normalizes `c*u³` to give
`dΔ_g(c*u³)=a`. Let `A=dΔ_g²(u³)(p)` be its genuine bi-Laplacian differential,
including all original metric-derivative contributions. Realize the residual
`b-c*A` as `dv(p)` for another supported centered scalar `v`. The actual quintic
formula normalizes `d*v⁵` to correct exactly that residual without changing
the first Laplacian differential. Thus `φ=c*u³+d*v⁵` has the prescribed jets.
Zero covectors cause no division assumption: the corresponding normalization
identity holds because the covector itself vanishes. Native scalar, Hessian
and Laplacian linearity complete the construction; the support stays in the
union of the two compact chart-supported scalar supports.

Source role: the surface-supported jet perturbation behind Beig–Chruściel–Schoen,
*KIDs are non-generic*, Theorem 3.1 and the opening of §4. Together with the
exact finite conformal invariant differential formula, this realizes arbitrary
actual curvature-invariant response directions. Metric-topology continuity,
density, residuality and absence of local Killing fields remain separate.
-/

@[expose] public section

open Bundle Set
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma slj_dscale (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (a : ℝ) (p : M) :
    mvfderiv model (fun y ↦ a * u y) p = a • mvfderiv model u p := by
  simpa only [mvfderiv_const, smul_zero, add_zero] using
    mvfderiv_fun_mul (mdifferentiableAt_const (c := a))
      (hu.mdifferentiableAt (x := p) (by simp))

private lemma slj_dlinear (u v : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (a b : ℝ) (p : M) :
    mvfderiv model (fun y ↦ a * u y + b * v y) p =
      a • mvfderiv model u p + b • mvfderiv model v p := by
  have ha : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ a * u y) := contMDiff_const.mul hu
  have hb : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ b * v y) := contMDiff_const.mul hv
  rw [mvfderiv_fun_add (ha.mdifferentiableAt (x := p) (by simp))
    (hb.mdifferentiableAt (x := p) (by simp)),
    slj_dscale u hu a p, slj_dscale v hv b p]

section Ambient
variable [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]

private lemma slj_glinear (u v : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (a b : ℝ) :
    gradient (fun y ↦ a * u y + b * v y) = a • gradient u + b • gradient v := by
  funext p
  apply ext_inner_right ℝ
  intro w
  have hpair (f : M → ℝ) : inner ℝ (gradient f p) w = mvfderiv model f p w :=
    InnerProductSpace.toDual_symm_apply
  change inner ℝ (gradient (fun y ↦ a * u y + b * v y) p) w =
    inner ℝ (a • gradient u p + b • gradient v p) w
  rw [hpair, inner_add_left, real_inner_smul_left, real_inner_smul_left, hpair, hpair,
    slj_dlinear u v hu hv a b p]
  rfl

private lemma slj_normalize (u : M → ℝ) (p : M) (k : ℝ) (hk : k ≠ 0) (n : ℕ) :
    (k * ‖gradient u p‖ ^ n)⁻¹ • ((k * ‖gradient u p‖ ^ n) • mvfderiv model u p) =
      mvfderiv model u p := by
  by_cases hd : mvfderiv model u p = 0
  · simp only [hd, smul_zero]
  · have hg : gradient u p ≠ 0 := fun h ↦ hd ((gradient_eq_zero_iff u p).mp h)
    have hn : ‖gradient u p‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hk (pow_ne_zero n hn)), one_smul]

variable [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private lemma slj_hlinear (u v : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (a b : ℝ) (p : M) :
    hessian (fun y ↦ a * u y + b * v y) p = a • hessian u p + b • hessian v p := by
  let : IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let D := CovariantDerivative.leviCivitaConnection model M
  have hdgu := (gradient_contMDiff u hu).mdifferentiableAt (x := p) (by simp)
  have hdgv := (gradient_contMDiff v hv).mdifferentiableAt (x := p) (by simp)
  have hdga : MDifferentiableAt model model.tangent
      (fun y ↦ ((a • gradient u) y : TangentBundle model M)) p :=
    (mdifferentiableAt_const (c := a)).smul_section hdgu
  have hdgb : MDifferentiableAt model model.tangent
      (fun y ↦ ((b • gradient v) y : TangentBundle model M)) p :=
    (mdifferentiableAt_const (c := b)).smul_section hdgv
  change D (gradient (fun y ↦ a * u y + b * v y)) p = _
  rw [slj_glinear u v hu hv a b, D.isCovariantDerivativeOnUniv.add hdga hdgb,
    D.isCovariantDerivativeOnUniv.smul_const a hdgu,
    D.isCovariantDerivativeOnUniv.smul_const b hdgv]
  rfl

private lemma slj_Llinear (u v : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (a b : ℝ) :
    laplacian (fun y ↦ a * u y + b * v y) =
      fun y ↦ a * laplacian u y + b * laplacian v y := by
  funext y
  exact laplacian_linearCombination u v hu hv a b y

private lemma slj_dLlinear (u v : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (a b : ℝ) (p : M) :
    mvfderiv model (laplacian (fun y ↦ a * u y + b * v y)) p =
      a • mvfderiv model (laplacian u) p + b • mvfderiv model (laplacian v) p := by
  rw [slj_Llinear u v hu hv a b,
    slj_dlinear (laplacian u) (laplacian v) (laplacian_contMDiff u hu)
      (laplacian_contMDiff v hv) a b p]

private lemma slj_dLLlinear (u v : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (a b : ℝ) (p : M) :
    mvfderiv model (laplacian (laplacian (fun y ↦ a * u y + b * v y))) p =
      a • mvfderiv model (laplacian (laplacian u)) p +
        b • mvfderiv model (laplacian (laplacian v)) p := by
  rw [slj_Llinear u v hu hv a b,
    slj_dLlinear (laplacian u) (laplacian v) (laplacian_contMDiff u hu)
      (laplacian_contMDiff v hv) a b p]

end Ambient

variable [IsManifold model ∞ M] [T2Space M]

/-- Smooth compact chart-supported scalars realize independently prescribed
original-metric Laplacian differential jets, with flat value, differential and Hessian. -/
theorem exists_supported_laplacian_jets
    (g : SmoothMetric M) (p : M) (a b : TangentSpace model p →L[ℝ] ℝ) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ φ : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (extChartAt model p).source ∧ φ p = 0 ∧
      mvfderiv model φ p = 0 ∧ hessian φ p = 0 ∧
      mvfderiv model (laplacian φ) p = a ∧
      mvfderiv model (laplacian (laplacian φ)) p = b := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨u, hu, hcu, hsu, hu0, hdu⟩ := exists_chartSupported_scalar_prescribed_differential p a
  let c : ℝ := (6 * ‖gradient u p‖ ^ 2)⁻¹
  let A : TangentSpace model p →L[ℝ] ℝ :=
    mvfderiv model (laplacian (laplacian (fun y ↦ u y ^ 3))) p
  let β : TangentSpace model p →L[ℝ] ℝ := b - c • A
  obtain ⟨v, hv, hcv, hsv, hv0, hdv⟩ := exists_chartSupported_scalar_prescribed_differential p β
  let d : ℝ := (120 * ‖gradient v p‖ ^ 4)⁻¹
  let φ : M → ℝ := fun y ↦ c * u y ^ 3 + d * v y ^ 5
  have hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ :=
    (contMDiff_const.mul (hu.pow 3)).add (contMDiff_const.mul (hv.pow 5))
  have hcompact : HasCompactSupport φ :=
    hcu.comp₂_left hcv (m := fun s t : ℝ ↦ c * s ^ 3 + d * t ^ 5) (by simp)
  have hsupp : tsupport φ ⊆ (extChartAt model p).source :=
    (tsupport_binop_subset (fun s t : ℝ ↦ c * s ^ 3 + d * t ^ 5) (by simp) u v).trans
      (Set.union_subset hsu hsv)
  obtain ⟨⟨_, hdu3, hhu3, hLu3⟩, _⟩ := laplacian_cubic_quintic_jets u hu p hu0
  obtain ⟨_, ⟨_, hdv5, hhv5, hLv5, hLLv5⟩⟩ := laplacian_cubic_quintic_jets v hv p hv0
  have hc : c • ((6 * ‖gradient u p‖ ^ 2) • mvfderiv model u p) = a :=
    (slj_normalize u p 6 (by norm_num) 2).trans hdu
  have hd : d • ((120 * ‖gradient v p‖ ^ 4) • mvfderiv model v p) = β :=
    (slj_normalize v p 120 (by norm_num) 4).trans hdv
  refine ⟨φ, hφ, hcompact, hsupp, by simp [φ, hu0, hv0], ?_, ?_, ?_, ?_⟩
  · change mvfderiv model (fun y ↦ c * u y ^ 3 + d * v y ^ 5) p = 0
    rw [slj_dlinear (fun y ↦ u y ^ 3) (fun y ↦ v y ^ 5) (hu.pow 3) (hv.pow 5) c d p,
      hdu3, hdv5, smul_zero, smul_zero, add_zero]
  · change hessian (fun y ↦ c * u y ^ 3 + d * v y ^ 5) p = 0
    rw [slj_hlinear (fun y ↦ u y ^ 3) (fun y ↦ v y ^ 5) (hu.pow 3) (hv.pow 5) c d p,
      hhu3, hhv5, smul_zero, smul_zero, add_zero]
  · change mvfderiv model (laplacian (fun y ↦ c * u y ^ 3 + d * v y ^ 5)) p = a
    rw [slj_dLlinear (fun y ↦ u y ^ 3) (fun y ↦ v y ^ 5) (hu.pow 3) (hv.pow 5) c d p,
      hLu3, hLv5, smul_zero, add_zero]
    exact hc
  · change mvfderiv model (laplacian (laplacian (fun y ↦ c * u y ^ 3 + d * v y ^ 5))) p = b
    rw [slj_dLLlinear (fun y ↦ u y ^ 3) (fun y ↦ v y ^ 5) (hu.pow 3) (hv.pow 5) c d p,
      hLLv5, hd]
    change c • A + (b - c • A) = b
    abel

end CriticalPoint
