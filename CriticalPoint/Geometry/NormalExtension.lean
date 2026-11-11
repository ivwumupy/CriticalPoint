module

public import CriticalPoint.Geometry.Surface
import CriticalPoint.Geometry.ChartSupportedDifferential
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# A smooth tangent extension with zero covariant derivative

Every tangent vector at a point of a Hausdorff smooth Riemannian surface extends
into an ambient tangent field that is smooth at that point and whose actual
Levi-Civita derivative vanishes there. The given metric instance, tangent norms,
and Levi-Civita connection are retained throughout the construction.

Start with the native smooth local extension of the vector. In an orthonormal
basis of the actual tangent fiber, represent the negative of its covariant
derivative by two scalar covectors. The supported scalar construction realizes
these covectors as differentials of smooth functions vanishing at the point.
Add each scalar times the native extension of its basis vector. The correction
has zero value, and the connection's actual Leibniz rule gives exactly the
required change in derivative. This constructs the normal first jet directly.

Source role: the intrinsic second-derivative contractions in the tracefree
endomorphism identity underlying Gu–Yau, `critical-points.pdf`, Theorem 3.6.
-/

@[expose] public section

open Bundle FiberBundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance normalExtensionMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- Extend an actual tangent vector smoothly near its base point with zero
actual Levi-Civita derivative there, using the original metric instance. -/
theorem exists_smooth_tangentField_value_covDeriv_eq_zero (x : M)
    (v : TangentSpace model x) :
    ∃ X : ∀ y : M, TangentSpace model y,
      X x = v ∧
      ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x ∧
      ∇ X x = 0 := by
  classical
  let V := FiberBundle.extend Plane v
  have hV : ContMDiffAt model model.tangent ∞
      (fun y ↦ (V y : TangentBundle model M)) x :=
    FiberBundle.contMDiffAt_extend model Plane v
  let A := ∇ V x
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x) :=
    (stdOrthonormalBasis ℝ (TangentSpace model x)).reindex (finCongr hdim)
  let S (i : Fin 2) := FiberBundle.extend Plane (b i)
  have hS (i : Fin 2) : ContMDiffAt model model.tangent ∞
      (fun y ↦ (S i y : TangentBundle model M)) x :=
    FiberBundle.contMDiffAt_extend model Plane (b i)
  let a (i : Fin 2) : TangentSpace model x →L[ℝ] ℝ := (innerSL ℝ (b i)).comp (-A)
  obtain ⟨f₀, hf₀, _, _, hf₀x, hdf₀⟩ :=
    exists_chartSupported_scalar_prescribed_differential x (a 0)
  obtain ⟨f₁, hf₁, _, _, hf₁x, hdf₁⟩ :=
    exists_chartSupported_scalar_prescribed_differential x (a 1)
  let C : ∀ y : M, TangentSpace model y := f₀ • S 0 + f₁ • S 1
  have hC : ContMDiffAt model model.tangent ∞
      (fun y ↦ (C y : TangentBundle model M)) x :=
    ((hf₀ x).smul_section (hS 0)).add_section ((hf₁ x).smul_section (hS 1))
  have hCx : C x = 0 := by simp [C, hf₀x, hf₁x]
  have hcovC : ∇ C x = -A := by
    change ∇ (f₀ • S 0 + f₁ • S 1) x = -A
    rw [(∇).isCovariantDerivativeOnUniv.add
      (((hf₀ x).mdifferentiableAt (by simp)).smul_section
        ((hS 0).mdifferentiableAt (by simp)))
      (((hf₁ x).mdifferentiableAt (by simp)).smul_section
        ((hS 1).mdifferentiableAt (by simp))),
      (∇).isCovariantDerivativeOnUniv.leibniz ((hS 0).mdifferentiableAt (by simp))
        ((hf₀ x).mdifferentiableAt (by simp)),
      (∇).isCovariantDerivativeOnUniv.leibniz ((hS 1).mdifferentiableAt (by simp))
        ((hf₁ x).mdifferentiableAt (by simp))]
    simp only [hf₀x, hf₁x, zero_smul, zero_add, hdf₀, hdf₁]
    ext w
    change a 0 w • S 0 x + a 1 w • S 1 x = -A w
    simp only [S, FiberBundle.extend_apply_self]
    have hb := b.sum_repr (-A w)
    simpa only [Fin.sum_univ_two, OrthonormalBasis.repr_apply_apply, a,
      ContinuousLinearMap.comp_apply, neg_apply, innerSL_apply_apply] using hb
  refine ⟨V + C, ?_, hV.add_section hC, ?_⟩
  · simp [hCx, V]
  · rw [(∇).isCovariantDerivativeOnUniv.add
      (hV.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp)), hcovC]
    exact add_neg_cancel A

end CriticalPoint
