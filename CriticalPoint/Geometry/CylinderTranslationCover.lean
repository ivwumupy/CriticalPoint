module

public import CriticalPoint.RevisedStatements
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

/-! The complex coordinate on a rank-one translation quotient of the plane. -/

public section
noncomputable section
open Filter Function Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint

/-- Exponentiation in Euclidean coordinates descends to a diffeomorphism of a
rank-one translation quotient with the punctured complex plane. -/
theorem cylinder_of_translation_cover {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    {p : Plane → M} (hp : IsLocalDiffeomorph model model ∞ p) (hs : Surjective p)
    {a : Plane} (ha : a ≠ 0) (hf : ∀ z w, p z = p w ↔ z - w ∈ ℤ ∙ a) :
    ∃ H : Diffeomorph model 𝓘(ℝ, ℂ) M ℂˣ ∞, ∀ z : Plane,
      (H (p z) : ℂ) = Complex.exp ((2 * Real.pi * Complex.I /
        Complex.orthonormalBasisOneI.repr.symm a) * Complex.orthonormalBasisOneI.repr.symm z) := by
  classical
  let J := Complex.orthonormalBasisOneI.repr.symm
  let t := (2 * Real.pi * Complex.I : ℂ)
  let k := t / J a
  have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hJa : J a ≠ 0 := fun h ↦ ha (J.injective (h.trans J.map_zero.symm))
  have hk : k ≠ 0 := div_ne_zero ht hJa
  have hka : k * J a = t := div_mul_cancel₀ _ hJa
  let q (z : Plane) : ℂˣ := Units.mk0 (Complex.exp (k * J z)) (Complex.exp_ne_zero _)
  have hq (z w : Plane) : q z = q w ↔ z - w ∈ ℤ ∙ a := by
    rw [Units.ext_iff, Submodule.mem_span_singleton]
    change Complex.exp (k * J z) = Complex.exp (k * J w) ↔ _
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine exists_congr (fun n ↦ ?_)
    change k * J z = k * J w + n * t ↔ n • a = z - w
    rw [← hka, ← J.injective.eq_iff, map_zsmul, map_sub, zsmul_eq_mul]
    constructor
    · intro h
      apply mul_left_cancel₀ hk
      linear_combination -h
    · intro h
      linear_combination -k * h
  have hqs : ContMDiff model 𝓘(ℝ, ℂ) ∞ q := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (fun z : Plane ↦ Complex.exp (k * J z))
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
      (contDiff_const.mul J.toContinuousLinearEquiv.contDiff)
  let s (x : Plane) (y : ℂˣ) := J.symm (J x + Complex.log ((y : ℂ) / q x) / k)
  have hsq (x : Plane) (y : ℂˣ) : q (s x y) = y := by
    apply Units.ext
    change Complex.exp (k * J (J.symm _)) = y
    rw [J.apply_symm_apply, mul_add, mul_div_cancel₀ _ hk, Complex.exp_add,
      Complex.exp_log (div_ne_zero y.ne_zero (q x).ne_zero)]
    change (q x : ℂ) * ((y : ℂ) / q x) = y
    exact mul_div_cancel₀ _ (q x).ne_zero
  have hss (x : Plane) : ContMDiffAt 𝓘(ℝ, ℂ) model ∞ (s x) (q x) := by
    have hd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : ℂˣ ↦ (y : ℂ) / q x) :=
      (ContDiff.contMDiff (contDiff_id.div_const _)).comp Units.contMDiff_val
    have hslit : (q x : ℂ) / q x ∈ Complex.slitPlane := by simp [(q x).ne_zero]
    have hlog := ((Complex.contDiffAt_log hslit).restrict_scalars ℝ).contMDiffAt.comp
      (q x) (hd (q x))
    have hin : ContMDiff 𝓘(ℝ, ℂ) model ∞ (fun u : ℂ ↦ J.symm (J x + u / k)) :=
      (J.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_const.add (contDiff_id.div_const k))).contMDiff
    exact (hin _).comp _ hlog
  let F (m : M) := q (hs m).choose
  have hF (x : Plane) : F (p x) = q x := (hq _ _).mpr ((hf _ _).mp (hs (p x)).choose_spec)
  have hbij : Bijective F := by
    constructor
    · intro x y he
      obtain ⟨x, rfl⟩ := hs x
      obtain ⟨y, rfl⟩ := hs y
      exact (hf x y).mpr ((hq x y).mp (by simpa only [hF] using he))
    · exact fun y ↦ ⟨p (s 0 y), (hF _).trans (hsq 0 y)⟩
  let e := Equiv.ofBijective F hbij
  refine ⟨{ toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }, fun z ↦ ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    apply ((hqs _).comp _ (hp x).contMDiffAt_localInverse).congr_of_eventuallyEq
    filter_upwards [(hp x).localInverse_eventuallyEq_right] with m hm
    exact (congrArg F hm.symm).trans (hF _)
  · intro y
    let x := s 0 y
    have hxy : q x = y := hsq 0 y
    have he : (e.symm : ℂˣ → M) = p ∘ s x := by
      funext w
      apply e.injective
      exact (e.apply_symm_apply w).trans ((hF _).trans (hsq x w)).symm
    rw [he, ← hxy]
    exact (hp.contMDiff _).comp _ (hss x)
  · exact congrArg Units.val (hF z)

end CriticalPoint
