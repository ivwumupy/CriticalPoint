module

public import CriticalPoint.Defs
public import CriticalPoint.Geometry.ConformalConnection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Unit Killing directions of the Euclidean conformal metric in Proposition 5.5. -/

public section
open Set Filter
open scoped Topology
namespace CriticalPoint

/-- A unit Euclidean Killing field on a plane domain has zero derivative. -/
theorem fderiv_eq_zero_of_unit_plane_killing {X : Plane → Plane} {x : Plane}
    (hd : DifferentiableAt ℝ X x) (hunit : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (hkill : ∀ a b : Plane, inner ℝ (fderiv ℝ X x a) b +
      inner ℝ a (fderiv ℝ X x b) = 0) : fderiv ℝ X x = 0 := by
  let L := fderiv ℝ X x
  have hnorm : (fun y ↦ inner ℝ (X y) (X y)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hunit] with y hy
    simp [hy]
  have hperp (a : Plane) : inner ℝ (X x) (L a) = 0 := by
    have h := congrArg (fun D : Plane →L[ℝ] ℝ ↦ D a) (hnorm.fderiv_eq (𝕜 := ℝ))
    change fderiv ℝ (fun y ↦ inner ℝ (X y) (X y)) x a = _ at h
    rw [fderiv_inner_apply ℝ hd hd, real_inner_comm (X x) (fderiv ℝ X x a)] at h
    simp only [fderiv_const_apply, zero_apply] at h
    change inner ℝ (X x) (fderiv ℝ X x a) = 0
    linarith
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let R := (ℝ ∙ (e 0 - X x))ᗮ.reflection
  have hR : R (e 0) = X x := Submodule.reflection_sub
    ((e.norm_eq_one 0).trans hunit.self_of_nhds.symm)
  let b := e.map R
  have hb : b 0 = X x := hR
  have he (i j : Fin 2) : inner ℝ (b i) (L (b j)) = 0 := by
    fin_cases i <;> fin_cases j
    · exact hb ▸ hperp _
    · exact hb ▸ hperp _
    · have h := hkill (b 1) (b 0)
      rw [real_inner_comm (b 0) (fderiv ℝ X x (b 1)), hb] at h
      dsimp [L] at hperp ⊢
      rw [hperp, zero_add] at h
      simpa only [hb] using h
    · have h := hkill (b 1) (b 1)
      rw [real_inner_comm (b 1) (fderiv ℝ X x (b 1))] at h
      change inner ℝ (b 1) (fderiv ℝ X x (b 1)) = 0
      linarith
  have hz (j : Fin 2) : L (b j) = 0 := by
    apply b.repr.injective
    ext i
    simpa [OrthonormalBasis.repr_apply_apply] using he i j
  ext v : 1
  change L v = 0
  rw [← b.sum_repr' v]
  simp [hz]

/-- On a connected open domain the lifted unit Killing direction is constant. -/
theorem exists_const_of_unit_plane_killing {U : Set Plane} (hU : IsOpen U)
    (hconn : IsPreconnected U) {X : Plane → Plane} (hd : DifferentiableOn ℝ X U)
    (hunit : ∀ x ∈ U, ‖X x‖ = 1)
    (hkill : ∀ x ∈ U, ∀ a b : Plane, inner ℝ (fderiv ℝ X x a) b +
      inner ℝ a (fderiv ℝ X x b) = 0) : ∃ e, ∀ x ∈ U, X x = e := by
  apply hU.exists_is_const_of_fderiv_eq_zero hconn hd
  intro x hx
  exact fderiv_eq_zero_of_unit_plane_killing ((hd x hx).differentiableAt (hU.mem_nhds hx))
    (Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy ↦ hunit y hy)) (hkill x hx)

open Bundle VectorField
open scoped ContDiff Manifold

/-- A Killing field preserving a positive conformal factor remains Killing
for the rescaled metric. -/
theorem isKillingOn_conformal_of_invariant {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] [IsManifold model ∞ M] (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hpos : ∀ x, 0 < ρ x)
    {U : Set M} (hU : IsOpen U) (X : ∀ x : M, TangentSpace model x)
    (hkill : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      IsKillingOn X U) (hinv : ∀ x ∈ U, mvfderiv model ρ x (X x) = 0) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨(conformalMetric g ρ hρ hpos).toRiemannianMetric⟩
    IsKillingOn X U := by
  let _ : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine ⟨hkill.1, ?_⟩
  intro x hx v w
  have hX := (hkill.1.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  let H := conformalMetric g ρ hρ hpos
  let DH := letI : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨H.toRiemannianMetric⟩
    CovariantDerivative.leviCivitaConnection model M X x
  change H.inner x (DH v) w + H.inner x v (DH w) = 0
  have hD (v : TangentSpace model x) := leviCivitaConnection_conformal g ρ hρ hpos X hX v
  change ∀ v, DH v = _ at hD
  have hbase := hkill.2 x hx v w
  change g.inner x _ w + g.inner x v _ = 0 at hbase
  have hg (a : TangentSpace model x) : g.inner x (gradient ρ x) a = mvfderiv model ρ x a :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (E := TangentSpace model x) (x := a) (y := mfderiv model 𝓘(ℝ, ℝ) ρ x)
  simp only [H, conformalMetric_inner, hD, hinv x hx, zero_smul, add_zero,
    map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [hg, g.symm x v (gradient ρ x), hg, g.symm x v (X x)]
  linear_combination ρ x * hbase

end CriticalPoint
