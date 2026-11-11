module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CriticalPoint.Geometry.MetricChristoffel
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Smooth local orthonormal tangent frames

The actual smooth metric admits a smooth orthonormal tangent pair on each
canonical chart source. Gram–Schmidt is applied to the genuine coordinate
fields; the chart trivialization proves their pointwise independence.
No orientability, compactness or eigenfunction assumption is used.

The construction is extracted from `TracefreeLocalFrame`, where it was private.
-/

@[expose] public section

open Bundle Filter Set InnerProductSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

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

/-- Every canonical chart source admits a smooth orthonormal tangent pair for
the original metric. -/
theorem exists_chart_tangent_orthonormal_pair (p : M) :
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

omit [IsManifold model ∞ M]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
/-- An orthonormal tangent pair is the ordered pair of a genuine orthonormal
basis, in the original metric. -/
theorem exists_tangent_orthonormalBasis_of_pair (x : M)
    (n e : TangentSpace model x)
    (hnn : inner ℝ n n = 1) (hee : inner ℝ e e = 1)
    (hne : inner ℝ n e = 0) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x), b 0 = n ∧ b 1 = e := by
  let v : Fin 2 → TangentSpace model x := ![n, e]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · exact hnn
    · exact hne
    · exact (real_inner_comm n e).trans hne
    · exact hee
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [hv.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hdim])]
  refine ⟨OrthonormalBasis.mk hv htop, ?_, ?_⟩ <;> simp [v, OrthonormalBasis.coe_mk]

/-- An orthonormal basis can be chosen globally with both vectors smooth on
the canonical chart source. No regularity is claimed outside that source. -/
theorem exists_chart_tangent_orthonormalBasis (p : M) :
    ∃ b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x),
      ∀ i, ContMDiffOn model model.tangent ∞
        (fun x ↦ (b x i : TangentBundle model M)) (extChartAt model p).source := by
  classical
  obtain ⟨n,e,hn,he,ho⟩ := exists_chart_tangent_orthonormal_pair p
  have hB (x : M) : ∃ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x),
      x ∈ (extChartAt model p).source → b 0 = n x ∧ b 1 = e x := by
    by_cases hx : x ∈ (extChartAt model p).source
    · obtain ⟨b,hb0,hb1⟩ := exists_tangent_orthonormalBasis_of_pair x (n x) (e x)
        (ho x hx).1 (ho x hx).2.1 (ho x hx).2.2
      exact ⟨b,fun _ ↦ ⟨hb0,hb1⟩⟩
    · have hd : Module.finrank ℝ (TangentSpace model x) = 2 := by
        change Module.finrank ℝ Plane = 2
        simp [Plane]
      exact ⟨(stdOrthonormalBasis ℝ (TangentSpace model x)).reindex (finCongr hd),
        fun h ↦ (hx h).elim⟩
  choose b hb using hB
  refine ⟨b,?_⟩
  intro i
  fin_cases i
  · exact hn.congr (fun x hx ↦ by exact congrArg (fun v : TangentSpace model x ↦ (v : TangentBundle model M)) (hb x hx).1)
  · exact he.congr (fun x hx ↦ by exact congrArg (fun v : TangentSpace model x ↦ (v : TangentBundle model M)) (hb x hx).2)

end CriticalPoint
