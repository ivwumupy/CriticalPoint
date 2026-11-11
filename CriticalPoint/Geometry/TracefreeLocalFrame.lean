module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Analysis.InnerProductSpace.Trace
import CriticalPoint.Geometry.MetricChristoffel
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An actual smooth local symmetric tracefree frame

For the original smooth metric g, every actual tangent chart source admits two
smooth tangent-endomorphism fields that are g-self-adjoint, tracefree and
Hilbert–Schmidt orthonormal. Every symmetric tracefree endomorphism in each
fiber is the sum of those two fields multiplied by its literal Hilbert–Schmidt
coefficients. The pairing and coefficients may be computed in any actual
metric orthonormal tangent basis; that auxiliary basis needs no regularity.
No compactness, Borel structure, orientation or global frame is assumed.

Apply Gram–Schmidt to the two genuine coordinate tangent fields. The inverse
chart trivialization is a linear equivalence at every true source point, so
the first field and the second orthogonal residual are nonzero there. Smooth
metric inner products, positive square roots and inversion give a smooth
orthonormal tangent pair on the whole chart source. Its normalized diagonal
and mixed rank-one tensors are the required two tracefree fields. Genuine
Hom-bundle smoothness follows in coordinates from the actual metric pairing
and finite linear operations. Pointwise two-dimensional algebra proves trace,
symmetry, orthonormality and the exact coefficient reconstruction; it does not
install an alternative Hilbert metric on coordinate endomorphisms.

This is the local bundle-frame prerequisite for the scalar-principal elliptic
system behind the smooth mass-only dual problem in Gu–Yau,
`critical-points.pdf`, Theorem 3.6. Compactly supported admissible frame tests,
the polarized actual coercive identity, and the native completed solution's
component weak PDE require separate results. Arbitrary four raw Hom components
are not declared freely testable, and no L2-forced solution is asserted smooth.
-/

@[expose] public section

open Bundle Filter Set InnerProductSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint.TracefreeLocalFrameProof
section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def hsPair (b : OrthonormalBasis (Fin 2) ℝ E) (A B : E →L[ℝ] E) : ℝ :=
  ∑ i, inner ℝ (A (b i)) (B (b i))

private lemma hsPair_rankOne_right (b : OrthonormalBasis (Fin 2) ℝ E)
    (A : E →L[ℝ] E) (u v : E) :
    hsPair b A (rankOne ℝ u v) = inner ℝ (A v) u := by
  change (∑ i, inner ℝ (A (b i)) (inner ℝ v (b i) • u)) = _
  simp only [real_inner_smul_right]
  conv_rhs => rw [← b.sum_repr' v]
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm v (b i)]

private lemma hsPair_add_right (b : OrthonormalBasis (Fin 2) ℝ E) (A B C : E →L[ℝ] E) :
    hsPair b A (B+C) = hsPair b A B + hsPair b A C := by
  simp only [hsPair, add_apply, inner_add_right, Finset.sum_add_distrib]

private lemma hsPair_sub_right (b : OrthonormalBasis (Fin 2) ℝ E) (A B C : E →L[ℝ] E) :
    hsPair b A (B-C) = hsPair b A B - hsPair b A C := by
  simp only [hsPair, sub_apply, inner_sub_right, Finset.sum_sub_distrib]

private lemma hsPair_smul_right (b : OrthonormalBasis (Fin 2) ℝ E) (A B : E →L[ℝ] E) (r : ℝ) :
    hsPair b A (r • B) = r * hsPair b A B := by
  simp only [hsPair, smul_apply, inner_smul_right, ← Finset.mul_sum]

private def stfFrame (b : OrthonormalBasis (Fin 2) ℝ E) : Fin 2 → E →L[ℝ] E :=
  ![(Real.sqrt 2)⁻¹ • (rankOne ℝ (b 0) (b 0) - rankOne ℝ (b 1) (b 1)),
    (Real.sqrt 2)⁻¹ • (rankOne ℝ (b 0) (b 1) + rankOne ℝ (b 1) (b 0))]

private lemma stfFrame_apply_zero (b : OrthonormalBasis (Fin 2) ℝ E) :
    stfFrame b 0 (b 0) = (Real.sqrt 2)⁻¹ • b 0 ∧
    stfFrame b 0 (b 1) = -(Real.sqrt 2)⁻¹ • b 1 ∧
    stfFrame b 1 (b 0) = (Real.sqrt 2)⁻¹ • b 1 ∧
    stfFrame b 1 (b 1) = (Real.sqrt 2)⁻¹ • b 0 := by
  simp [stfFrame, b.inner_eq_ite]

private lemma stfFrame_symm (b : OrthonormalBasis (Fin 2) ℝ E) (i : Fin 2) (v w : E) :
    inner ℝ (stfFrame b i v) w = inner ℝ v (stfFrame b i w) := by
  fin_cases i <;> simp [stfFrame, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  all_goals rw [real_inner_comm v (b 0), real_inner_comm v (b 1)]; ring

private lemma stfFrame_trace [FiniteDimensional ℝ E] (b : OrthonormalBasis (Fin 2) ℝ E)
    (i : Fin 2) : LinearMap.trace ℝ E (stfFrame b i).toLinearMap = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_two]
  fin_cases i <;> simp [stfFrame, real_inner_smul_right, b.inner_eq_ite]

private lemma stfFrame_pair (b c : OrthonormalBasis (Fin 2) ℝ E) (i j : Fin 2) :
    hsPair c (stfFrame b i) (stfFrame b j) = if i=j then 1 else 0 := by
  have hq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
    rw [← mul_inv_rev, ← pow_two, Real.sq_sqrt (by norm_num)]
    norm_num
  fin_cases j
  · change hsPair c (stfFrame b i)
      ((Real.sqrt 2)⁻¹ • (rankOne ℝ (b 0) (b 0) - rankOne ℝ (b 1) (b 1))) = _
    rw [hsPair_smul_right, hsPair_sub_right, hsPair_rankOne_right, hsPair_rankOne_right]
    fin_cases i <;> simp [stfFrame,real_inner_smul_left,b.inner_eq_ite]
    all_goals nlinarith
  · change hsPair c (stfFrame b i)
      ((Real.sqrt 2)⁻¹ • (rankOne ℝ (b 0) (b 1) + rankOne ℝ (b 1) (b 0))) = _
    rw [hsPair_smul_right, hsPair_add_right, hsPair_rankOne_right, hsPair_rankOne_right]
    fin_cases i <;> simp [stfFrame,real_inner_smul_left,b.inner_eq_ite]
    all_goals nlinarith

private lemma stfFrame_span [FiniteDimensional ℝ E] (b c : OrthonormalBasis (Fin 2) ℝ E)
    (A : E →L[ℝ] E) (hsym : ∀ v w, inner ℝ (A v) w = inner ℝ v (A w))
    (htr : LinearMap.trace ℝ E A.toLinearMap = 0) :
    A = ∑ i, hsPair c A (stfFrame b i) • stfFrame b i := by
  have hq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
    rw [← mul_inv_rev, ← pow_two, Real.sq_sqrt (by norm_num)]
    norm_num
  have ht : inner ℝ (A (b 1)) (b 1) = -inner ℝ (A (b 0)) (b 0) := by
    rw [LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_two] at htr
    change inner ℝ (b 0) (A (b 0)) + inner ℝ (b 1) (A (b 1)) = 0 at htr
    rw [real_inner_comm (A (b 0)) (b 0), real_inner_comm (A (b 1)) (b 1)] at htr
    linarith
  have ho : inner ℝ (A (b 1)) (b 0) = inner ℝ (A (b 0)) (b 1) := by
    rw [hsym, real_inner_comm]
  have hc0 : hsPair c A (stfFrame b 0) =
      2*(Real.sqrt 2)⁻¹*inner ℝ (A (b 0)) (b 0) := by
    change hsPair c A ((Real.sqrt 2)⁻¹ •
      (rankOne ℝ (b 0) (b 0)-rankOne ℝ (b 1) (b 1))) = _
    rw [hsPair_smul_right, hsPair_sub_right, hsPair_rankOne_right, hsPair_rankOne_right, ht]
    ring
  have hc1 : hsPair c A (stfFrame b 1) =
      2*(Real.sqrt 2)⁻¹*inner ℝ (A (b 0)) (b 1) := by
    change hsPair c A ((Real.sqrt 2)⁻¹ •
      (rankOne ℝ (b 0) (b 1)+rankOne ℝ (b 1) (b 0))) = _
    rw [hsPair_smul_right, hsPair_add_right, hsPair_rankOne_right, hsPair_rankOne_right, ho]
    ring
  have hmul (r : ℝ) : (2*(Real.sqrt 2)⁻¹*r)*(Real.sqrt 2)⁻¹ = r := by
    calc
      _ = ((Real.sqrt 2)⁻¹*(Real.sqrt 2)⁻¹)*(2*r) := by ring
      _ = r := by rw [hq]; ring
  obtain ⟨h00,h01,h10,h11⟩ := stfFrame_apply_zero b
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  change A (b i) = (∑ j, hsPair c A (stfFrame b j) • stfFrame b j) (b i)
  rw [Fin.sum_univ_two, add_apply, smul_apply, smul_apply, hc0, hc1]
  fin_cases i
  · change A (b 0) = (2*(Real.sqrt 2)⁻¹*inner ℝ (A (b 0)) (b 0)) • stfFrame b 0 (b 0) +
      (2*(Real.sqrt 2)⁻¹*inner ℝ (A (b 0)) (b 1)) • stfFrame b 1 (b 0)
    rw [h00,h10,smul_smul,smul_smul,hmul,hmul]
    simpa only [Fin.sum_univ_two,real_inner_comm] using (b.sum_repr' (A (b 0))).symm
  · change A (b 1) = (2*(Real.sqrt 2)⁻¹*inner ℝ (A (b 0)) (b 0)) • stfFrame b 0 (b 1) +
      (2*(Real.sqrt 2)⁻¹*inner ℝ (A (b 0)) (b 1)) • stfFrame b 1 (b 1)
    rw [h01,h11,smul_smul,smul_smul]
    have hneg (r : ℝ) : (2*(Real.sqrt 2)⁻¹*r)*(-(Real.sqrt 2)⁻¹) = -r := by
      rw [mul_neg,hmul]
    rw [hneg,hmul]
    have he := (b.sum_repr' (A (b 1))).symm
    simp only [Fin.sum_univ_two] at he
    rw [real_inner_comm (A (b 1)) (b 0),real_inner_comm (A (b 1)) (b 1),ht,ho] at he
    simpa only [add_comm] using he


end Pointwise
section SmoothGeometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private lemma norm_smoothOn {U : Set M} (Y : ∀ x : M, TangentSpace model x)
    (hY : ContMDiffOn model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M)) U)
    (hne : ∀ x ∈ U, Y x ≠ 0) :
    ContMDiffOn model 𝓘(ℝ, ℝ) ∞ (fun x ↦ ‖Y x‖) U := by
  intro x hx
  have hs := (hY x hx).inner_bundle (hY x hx)
  have hpos : 0 < inner ℝ (Y x) (Y x) := real_inner_self_pos.mpr (hne x hx)
  have h := (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp_contMDiffWithinAt x hs
  simpa only [Function.comp_def, ← norm_eq_sqrt_real_inner] using h

private lemma normalize_smoothOn {U : Set M} (Y : ∀ x : M, TangentSpace model x)
    (hY : ContMDiffOn model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M)) U)
    (hne : ∀ x ∈ U, Y x ≠ 0) :
    ContMDiffOn model model.tangent ∞
      (fun x ↦ ((‖Y x‖⁻¹ • Y x : TangentSpace model x) : TangentBundle model M)) U := by
  exact ((norm_smoothOn Y hY hne).inv₀ (fun x hx ↦ norm_ne_zero_iff.mpr (hne x hx))).smul_section hY

private lemma normalize_inner_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {z : E} (hz : z ≠ 0) :
    inner ℝ (‖z‖⁻¹ • z) (‖z‖⁻¹ • z) = 1 := by
  have hn : ‖‖z‖⁻¹ • z‖ = 1 := by simpa using norm_smul_inv_norm (𝕜 := ℝ) hz
  rw [real_inner_self_eq_norm_sq, hn]
  norm_num

private lemma exists_chart_tangent_orthonormal_pair (p : M) :
    ∃ n e : ∀ x : M, TangentSpace model x,
      ContMDiffOn model model.tangent ∞ (fun x ↦ (n x : TangentBundle model M))
        (extChartAt model p).source ∧
      ContMDiffOn model model.tangent ∞ (fun x ↦ (e x : TangentBundle model M))
        (extChartAt model p).source ∧
      ∀ x ∈ (extChartAt model p).source,
        inner ℝ (n x) (n x) = 1 ∧ inner ℝ (e x) (e x) = 1 ∧ inner ℝ (n x) (e x) = 0 := by
  let X := coordinateFrame p 0
  let Y := coordinateFrame p 1
  let n : ∀ x : M, TangentSpace model x := fun x ↦ ‖X x‖⁻¹ • X x
  let Z : ∀ x : M, TangentSpace model x := fun x ↦ Y x - inner ℝ (n x) (Y x) • n x
  let e : ∀ x : M, TangentSpace model x := fun x ↦ ‖Z x‖⁻¹ • Z x
  have hX : ContMDiffOn model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))
      (extChartAt model p).source := fun x hx ↦ (coordinateFrame_contMDiffAt p 0 hx).contMDiffWithinAt
  have hY : ContMDiffOn model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M))
      (extChartAt model p).source := fun x hx ↦ (coordinateFrame_contMDiffAt p 1 hx).contMDiffWithinAt
  have hsource (x : M) (hx : x ∈ (extChartAt model p).source) :
      x ∈ (trivializationAt Plane (TangentSpace model : M → Type _) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  have hcoords (x : M) (hx : x ∈ (extChartAt model p).source) (i : Fin 2) :
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearEquivAt ℝ x
        (hsource x hx)) (coordinateFrame p i x) = EuclideanSpace.single i 1 := by
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let F := τ.continuousLinearEquivAt ℝ x (hsource x hx)
    change F (τ.symmL ℝ x (EuclideanSpace.single i 1)) = _
    simpa only [F,Trivialization.symm_continuousLinearEquivAt_eq] using
      (F.apply_symm_apply (EuclideanSpace.single i 1))
  have hX0 : ∀ x ∈ (extChartAt model p).source, X x ≠ 0 := by
    intro x hx hz
    have hh := hcoords x hx 0
    rw [show coordinateFrame p 0 x = 0 from hz, map_zero] at hh
    have ht := congrArg (fun w : Plane ↦ w 0) hh
    norm_num at ht
  have hn := normalize_smoothOn X hX hX0
  have hnn (x : M) (hx : x ∈ (extChartAt model p).source) : inner ℝ (n x) (n x) = 1 :=
    normalize_inner_self (hX0 x hx)
  have hZ : ContMDiffOn model model.tangent ∞ (fun x ↦ (Z x : TangentBundle model M))
      (extChartAt model p).source := hY.sub_section ((hn.inner_bundle hY).smul_section hn)
  have hZ0 : ∀ x ∈ (extChartAt model p).source, Z x ≠ 0 := by
    intro x hx hz
    have heq : Y x = inner ℝ (n x) (Y x) • n x := sub_eq_zero.mp hz
    let F := (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearEquivAt ℝ x
      (hsource x hx)
    have hh := congrArg F heq
    change F (coordinateFrame p 1 x) = F (inner ℝ (n x) (Y x) •
      (‖X x‖⁻¹ • coordinateFrame p 0 x)) at hh
    rw [map_smul, map_smul, hcoords x hx 1, hcoords x hx 0] at hh
    have ht := congrArg (fun w : Plane ↦ w 1) hh
    norm_num at ht
  refine ⟨n,e,hn,normalize_smoothOn Z hZ hZ0,?_⟩
  intro x hx
  refine ⟨hnn x hx,normalize_inner_self (hZ0 x hx),?_⟩
  change inner ℝ (n x) (‖Z x‖⁻¹ • Z x) = 0
  rw [real_inner_smul_right]
  have horth : inner ℝ (n x) (Z x) = 0 := by
    dsimp only [Z]
    rw [inner_sub_right,real_inner_smul_right,hnn x hx,mul_one,sub_self]
  rw [horth,mul_zero]

private lemma rankOne_smoothAt (Y Z : ∀ x : M, TangentSpace model x) {x : M}
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) y (rankOne ℝ (Y y) (Z y))) x := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
  have hYc : ContMDiffAt model 𝓘(ℝ,Plane) ∞ (fun y ↦ (τ ⟨y,Y y⟩).2) x :=
    (τ.contMDiffAt_section_iff hx).mp hY
  have hcoef (i : Fin 2) : ContMDiffAt model 𝓘(ℝ,ℝ) ∞
      (fun y ↦ inner ℝ (Z y) (coordinateFrame x i y)) x :=
    hZ.inner_bundle (coordinateFrame_contMDiffAt x i (mem_extChartAt_source (I := model) x))
  let a : M → Plane →L[ℝ] ℝ := fun y ↦
    inner ℝ (Z y) (coordinateFrame x 0 y) • EuclideanSpace.proj 0 +
    inner ℝ (Z y) (coordinateFrame x 1 y) • EuclideanSpace.proj 1
  have ha : ContMDiffAt model 𝓘(ℝ,Plane →L[ℝ] ℝ) ∞ a x :=
    ((hcoef 0).smul contMDiffAt_const).add ((hcoef 1).smul contMDiffAt_const)
  have hm : ContMDiffAt model 𝓘(ℝ,Plane →L[ℝ] Plane) ∞
      (fun y ↦ (a y).smulRight (τ ⟨y,Y y⟩).2) x :=
    ((smulRightL ℝ Plane Plane).contMDiffAt.comp x ha).clm_apply hYc
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, hm.congr_of_eventuallyEq ?_⟩
  filter_upwards [τ.open_baseSet.mem_nhds hx] with y hy
  change inCoordinates Plane (TangentSpace model : M → Type _) Plane
    (TangentSpace model : M → Type _) x y x y (rankOne ℝ (Y y) (Z y)) =
      (a y).smulRight (τ ⟨y,Y y⟩).2
  ext w : 1
  have hw : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  have hdec : τ.symmL ℝ y w = w 0 • coordinateFrame x 0 y + w 1 • coordinateFrame x 1 y := by
    change τ.symmL ℝ y w = w 0 • τ.symmL ℝ y (EuclideanSpace.single 0 1) +
      w 1 • τ.symmL ℝ y (EuclideanSpace.single 1 1)
    conv_lhs => rw [hw]
    rw [map_add,map_smul,map_smul]
  change τ.continuousLinearMapAt ℝ y (inner ℝ (Z y) (τ.symmL ℝ y w) • Y y) = _
  rw [map_smul,Trivialization.continuousLinearMapAt_apply_of_mem ℝ τ hy,hdec]
  simp only [a,smulRight_apply,add_apply,smul_apply,inner_add_right,real_inner_smul_right]
  congr 1
  change w 0 * inner ℝ (Z y) (coordinateFrame x 0 y) +
      w 1 * inner ℝ (Z y) (coordinateFrame x 1 y) =
    inner ℝ (Z y) (coordinateFrame x 0 y) * w 0 +
      inner ℝ (Z y) (coordinateFrame x 1 y) * w 1
  ring


end SmoothGeometry
end CriticalPoint.TracefreeLocalFrameProof

namespace CriticalPoint
open TracefreeLocalFrameProof
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- On the actual chart source, the original metric's symmetric tracefree tangent
endomorphisms have a smooth two-element Hilbert–Schmidt orthonormal frame. Every
such endomorphism is reconstructed by its literal Hilbert–Schmidt coefficients,
computed in any actual metric orthonormal tangent basis. -/
theorem exists_tracefree_local_orthonormal_frame (g : SmoothMetric M) (p : M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ T : Fin 2 → ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
      (∀ i, ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
        (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (T i x))
        (extChartAt model p).source) ∧
      ∀ x ∈ (extChartAt model p).source,
        (∀ i v w, inner ℝ (T i x v) w = inner ℝ v (T i x w)) ∧
        (∀ i, LinearMap.trace ℝ (TangentSpace model x) (T i x).toLinearMap = 0) ∧
        ∀ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x),
          (∀ i j, (∑ k, inner ℝ (T i x (b k)) (T j x (b k))) = if i=j then 1 else 0) ∧
          ∀ A : TangentSpace model x →L[ℝ] TangentSpace model x,
            (∀ v w, inner ℝ (A v) w = inner ℝ v (A w)) →
            LinearMap.trace ℝ (TangentSpace model x) A.toLinearMap = 0 →
            A = ∑ i, (∑ k, inner ℝ (A (b k)) (T i x (b k))) • T i x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨n,e,hn,he,hpair⟩ := exists_chart_tangent_orthonormal_pair (M := M) p
  let T : Fin 2 → ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x :=
    ![fun x ↦ (Real.sqrt 2)⁻¹ • (rankOne ℝ (n x) (n x)-rankOne ℝ (e x) (e x)),
      fun x ↦ (Real.sqrt 2)⁻¹ • (rankOne ℝ (n x) (e x)+rankOne ℝ (e x) (n x))]
  refine ⟨T,?_,?_⟩
  · intro i x hx
    have hnAt := (hn x hx).contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hx)
    have heAt := (he x hx).contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hx)
    fin_cases i
    · change ContMDiffWithinAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
        (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) y
          ((Real.sqrt 2)⁻¹ • (rankOne ℝ (n y) (n y)-rankOne ℝ (e y) (e y)))) _ x
      exact (((rankOne_smoothAt n n hnAt hnAt).sub_section
        (rankOne_smoothAt e e heAt heAt)).const_smul_section (a := (Real.sqrt 2)⁻¹)).contMDiffWithinAt
    · change ContMDiffWithinAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
        (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) y
          ((Real.sqrt 2)⁻¹ • (rankOne ℝ (n y) (e y)+rankOne ℝ (e y) (n y)))) _ x
      exact (((rankOne_smoothAt n e hnAt heAt).add_section
        (rankOne_smoothAt e n heAt hnAt)).const_smul_section (a := (Real.sqrt 2)⁻¹)).contMDiffWithinAt
  · intro x hx
    obtain ⟨hnn,hee,hne⟩ := hpair x hx
    let v : Fin 2 → TangentSpace model x := ![n x,e x]
    have hv : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j
      · exact hnn
      · exact hne
      · exact (real_inner_comm (n x) (e x)).trans hne
      · exact hee
    have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
      change Module.finrank ℝ Plane = 2
      simp [Plane]
    have htop : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
      rw [hv.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hdim])]
    let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x) := OrthonormalBasis.mk hv htop
    have hb0 : b 0 = n x := by simp [b,v,OrthonormalBasis.coe_mk]
    have hb1 : b 1 = e x := by simp [b,v,OrthonormalBasis.coe_mk]
    have hT (i : Fin 2) : T i x = stfFrame b i := by
      fin_cases i <;> simp [T,stfFrame,hb0,hb1]
    refine ⟨?_,?_,?_⟩
    · intro i u w
      rw [hT i]
      exact stfFrame_symm b i u w
    · intro i
      rw [hT i]
      exact stfFrame_trace b i
    · intro c
      refine ⟨?_,?_⟩
      · intro i j
        rw [hT i,hT j]
        exact stfFrame_pair b c i j
      · intro A hsym htr
        simp_rw [hT]
        exact stfFrame_span b c A hsym htr

end CriticalPoint
