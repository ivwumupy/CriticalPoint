module

public import CriticalPoint.Analysis.TracefreeChartRaw
public import Mathlib.Analysis.Distribution.TestFunction
import CriticalPoint.Geometry.TracefreeLocalFrame
import CriticalPoint.Geometry.MetricChartVolumeBochner
import CriticalPoint.Analysis.ChartLocalizationLp
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genuine smooth trace-free chart dual tests

Fix the original smooth metric on a compact Hausdorff smooth Borel surface, an
actual chart center, a native smooth scalar cutoff whose closed support lies
in the true chart source, and a continuous real-linear functional on coordinate
endomorphisms. Every native compactly supported smooth real plane test has a
genuine global smooth symmetric trace-free forcing whose original metric
mass pairing with every smooth tensor is exactly the plane test pairing with
the cutoff coordinate tensor. One positive constant, chosen before the plane
test, bounds the forcing's original Hilbert--Schmidt L3 norm by the test's L3
norm. The cutoff can have either sign. No arbitrary global measurable tensor
realization, supplied local frame, norm estimate, or PDE premise is assumed.

Use the proved genuine local Hilbert--Schmidt orthonormal trace-free frame.
The forcing on the source is the cutoff times the plane test at the chart
point, divided by the actual positive volume density, times the sum of the
frame elements weighted by the given coordinate functional. Native supported
section multiplication gives global smoothness, and vanishing outside the
cutoff support gives actual global symmetry and zero trace. Literal frame
reconstruction proves the pointwise pairing. The original Riemannian-volume
restriction and Bochner chart transport cancel the density and give the exact
integral identity. Compact bounds on frame coordinates and inverse density
control the original Hilbert--Schmidt norm; genuine scalar chart Lp comparison
then gives the uniform L3 bound. Coordinate operator and fiber HS norms are
never identified, and the chart trivialization is not assumed isometric.

This is the local admissible smooth mass-only forcing used in the duality
argument for Gu--Yau, `critical-points.pdf`, statement 3.6. Smooth dual solution
regularity, uniform derivative estimates, and the final L3/2 tensor estimate
are separate results; none is supplied as a hypothesis or claimed here.
-/

public section

open Bundle ContinuousLinearMap MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint

local instance : NormedAddCommGroup (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

private def dualCoord (p : M)
    (E : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) : Plane →L[ℝ] Plane :=
  inCoordinates Plane (TangentSpace model : M → Type _) Plane
    (TangentSpace model : M → Type _) p x p x (E x)

private lemma dualCoord_smoothOn (p : M)
    (E : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hE : ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (E x)) (extChartAt model p).source) :
    ContMDiffOn model 𝓘(ℝ, Plane →L[ℝ] Plane) ∞ (dualCoord p E) (extChartAt model p).source := by
  intro x hx
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun y : M ↦ TangentSpace model y →L[ℝ] TangentSpace model y) p
  have he : x ∈ e.baseSet := by
    simpa only [e, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
      extChartAt_source, mem_inter_iff, and_self] using hx
  exact ((e.contMDiffAt_section_iff (IB := model) (n := ∞) he).mp
    (hE.contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hx))).contMDiffWithinAt

private def dualCombo (p : M) (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (E : Fin 2 → ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    TangentSpace model x →L[ℝ] TangentSpace model x :=
  ∑ i, ell (dualCoord p (E i) x) • E i x

private def dualRaw (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (E : Fin 2 → ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) (x : M) : TangentSpace model x →L[ℝ] TangentSpace model x :=
  χ x • ((ψ (extChartAt model p x) / metricDensity g p (extChartAt model p x)) • dualCombo p ell E x)

private lemma dualRaw_smooth (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (E : Fin 2 → ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hE : ∀ i, ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (E i x)) (extChartAt model p).source)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (dualRaw g p χ ell E ψ x)) := by
  have he : ContMDiffOn model 𝓘(ℝ, Plane) ∞ (extChartAt model p)
      (extChartAt model p).source := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := model) (n := ∞) (x := p))
  have hψ : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ (fun x ↦ ψ (extChartAt model p x))
      (extChartAt model p).source := (contMDiff_iff_contDiff.mpr ψ.contDiff).comp_contMDiffOn he
  have hρ : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ (fun x ↦ metricDensity g p (extChartAt model p x))
      (extChartAt model p).source :=
    (contMDiffOn_iff_contDiffOn.mpr (metricDensity_pos_and_contDiffOn g p).2).comp he
      (fun x hx ↦ (extChartAt model p).map_source hx)
  have hquot : ContMDiffOn model 𝓘(ℝ, ℝ) ∞
      (fun x ↦ ψ (extChartAt model p x) / metricDensity g p (extChartAt model p x))
      (extChartAt model p).source := by
    apply (hψ.mul (hρ.inv₀ (fun x hx ↦
      ((metricDensity_pos_and_contDiffOn g p).1 _ ((extChartAt model p).map_source hx)).ne'))).congr
    intro x _
    exact (div_eq_mul_inv _ _).symm
  have hcombo : ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (dualCombo p ell E x))
      (extChartAt model p).source := by
    apply ContMDiffOn.sum_section
    intro i _
    exact (ell.contMDiff.comp_contMDiffOn (dualCoord_smoothOn p (E i) (hE i))).smul_section (hE i)
  exact χ.contMDiff.contMDiffOn.smul_section_of_tsupport (isOpen_extChartAt_source p) hs
    (hquot.smul_section hcombo)

private lemma dualRaw_zero (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (E : Fin 2 → ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) {x : M} (hx : x ∉ tsupport (χ : M → ℝ)) :
    dualRaw g p χ ell E ψ x = 0 := by
  have hz : χ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
  simp only [dualRaw, hz, zero_smul]

private def dualSmooth (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (E : Fin 2 → ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hE : ∀ i, ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (E i x)) (extChartAt model p).source)
    (hSTF : letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      ∀ x ∈ (extChartAt model p).source,
        (∀ i v w, inner ℝ (E i x v) w = inner ℝ v (E i x w)) ∧
        (∀ i, LinearMap.trace ℝ (TangentSpace model x) (E i x).toLinearMap = 0))
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) : TracefreeSmooth g := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine ⟨⟨dualRaw g p χ ell E ψ, dualRaw_smooth g p χ hs ell E hE ψ⟩, ?_, ?_⟩
  · intro x v w
    change inner ℝ (dualRaw g p χ ell E ψ x v) w = inner ℝ v (dualRaw g p χ ell E ψ x w)
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · simp only [dualRaw, dualCombo, sum_apply, smul_apply, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, (hSTF x (hs hx)).1]
    · simp only [dualRaw_zero g p χ ell E ψ hx, zero_apply, inner_zero_left, inner_zero_right]
  · intro x
    change LinearMap.trace ℝ (TangentSpace model x) (dualRaw g p χ ell E ψ x).toLinearMap = 0
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    ·
      simp only [dualRaw, dualCombo, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_sum, map_smul, map_sum, (hSTF x (hs hx)).2,
        smul_zero, Finset.sum_const_zero]
    · simp only [dualRaw_zero g p χ ell E ψ hx, ContinuousLinearMap.toLinearMap_zero, map_zero]


private def dualHS {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ F) (A B : F →L[ℝ] F) : ℝ :=
  ∑ k, inner ℝ (A (b k)) (B (b k))

private lemma dualHS_smul_left {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ F) (A B : F →L[ℝ] F) (c : ℝ) :
    dualHS b (c • A) B = c * dualHS b A B := by
  simp only [dualHS, smul_apply, real_inner_smul_left, ← Finset.mul_sum]

private lemma dualHS_sum_left {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ F) (A : Fin 2 → F →L[ℝ] F) (B : F →L[ℝ] F) :
    dualHS b (∑ i, A i) B = ∑ i, dualHS b (A i) B := by
  simp only [dualHS, sum_apply, sum_inner]
  exact Finset.sum_comm

private lemma dualHS_comm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ F) (A B : F →L[ℝ] F) : dualHS b A B = dualHS b B A := by
  exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

private lemma dualHS_combo_self {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ F) (E : Fin 2 → F →L[ℝ] F)
    (hE : ∀ i j, dualHS b (E i) (E j) = if i = j then 1 else 0) (a : Fin 2 → ℝ) :
    dualHS b (∑ i, a i • E i) (∑ i, a i • E i) = ∑ i, a i ^ 2 := by
  rw [dualHS_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [dualHS_smul_left, dualHS_comm, dualHS_sum_left]
  simp [dualHS_smul_left, hE, mul_ite, pow_two]

private lemma dualCombo_pair (g : SmoothMetric M) (p : M)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (E : Fin 2 → ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (U : TracefreeSmooth g) (x : M)
    (hspan : letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      U.1 x = ∑ i, (dualHS (tracefreeBasis g x) (U.1 x) (E i x)) • E i x) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    dualHS (tracefreeBasis g x) (dualCombo p ell E x) (U.1 x) = ell (dualCoord p U.1 x) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let L : (TangentSpace model x →L[ℝ] TangentSpace model x) → Plane →L[ℝ] Plane :=
    fun A ↦ (τ.continuousLinearMapAt ℝ x).comp (A.comp (τ.symmL ℝ x))
  have hL : L (U.1 x) = ∑ i, dualHS (tracefreeBasis g x) (U.1 x) (E i x) • L (E i x) := by
    conv_lhs => rw [hspan]
    apply ContinuousLinearMap.ext
    intro v
    simp only [L, comp_apply, sum_apply, smul_apply, map_sum, map_smul]
  have hell := congrArg ell hL
  simp only [map_sum, map_smul, smul_eq_mul] at hell
  change dualHS (tracefreeBasis g x) (∑ i, ell (dualCoord p (E i) x) • E i x) (U.1 x) = _
  rw [dualHS_sum_left]
  simp only [dualHS_smul_left]
  have hLU : L (U.1 x) = dualCoord p U.1 x := by apply ContinuousLinearMap.ext; intro v; rfl
  have hLE (i : Fin 2) : L (E i x) = dualCoord p (E i) x := by
    apply ContinuousLinearMap.ext; intro v; rfl
  simp only [hLU, hLE] at hell
  rw [hell]
  apply Finset.sum_congr rfl
  intro i _
  rw [dualHS_comm]
  exact mul_comm _ _

private lemma dualRaw_pair (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (E : Fin 2 → ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) (U : TracefreeSmooth g)
    (x : M) (hspan : letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      U.1 x = ∑ i, (dualHS (tracefreeBasis g x) (U.1 x) (E i x)) • E i x) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    dualHS (tracefreeBasis g x) (dualRaw g p χ ell E ψ x) (U.1 x) =
      χ x * (ψ (extChartAt model p x) / metricDensity g p (extChartAt model p x)) *
        ell (dualCoord p U.1 x) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  change dualHS (tracefreeBasis g x) (χ x • (_ • dualCombo p ell E x)) (U.1 x) = _
  rw [dualHS_smul_left, dualHS_smul_left, dualCombo_pair g p ell E U x hspan]
  ring


private def dualFrame (g : SmoothMetric M) (p : M) :
    Fin 2 → ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x :=
  Classical.choose (exists_tracefree_local_orthonormal_frame g p)

private lemma dualFrame_smooth (g : SmoothMetric M) (p : M) (i : Fin 2) :
    ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (dualFrame g p i x)) (extChartAt model p).source :=
  (Classical.choose_spec (exists_tracefree_local_orthonormal_frame g p)).1 i

private lemma dualFrame_stf (g : SmoothMetric M) (p : M) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ x ∈ (extChartAt model p).source,
      (∀ i v w, inner ℝ (dualFrame g p i x v) w = inner ℝ v (dualFrame g p i x w)) ∧
      (∀ i, LinearMap.trace ℝ (TangentSpace model x) (dualFrame g p i x).toLinearMap = 0) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro x hx
  exact ⟨((Classical.choose_spec (exists_tracefree_local_orthonormal_frame g p)).2 x hx).1,
    ((Classical.choose_spec (exists_tracefree_local_orthonormal_frame g p)).2 x hx).2.1⟩

private def actualDualTest (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) : TracefreeSmooth g :=
  dualSmooth g p χ hs ell (dualFrame g p) (dualFrame_smooth g p) (dualFrame_stf g p) ψ

private lemma actualDualTest_zero (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤)
    {x : M} (hx : x ∉ tsupport (χ : M → ℝ)) : (actualDualTest g p χ hs ell ψ).1 x = 0 :=
  dualRaw_zero g p χ ell (dualFrame g p) ψ hx

private lemma actualDualTest_pair_source (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) (U : TracefreeSmooth g)
    {x : M} (hx : x ∈ (extChartAt model p).source) :
    tracefreeMassIntegrand g (actualDualTest g p χ hs ell ψ) U x =
      (ψ (extChartAt model p x) / metricDensity g p (extChartAt model p x)) *
        ell (tracefreeMassChartRaw g p χ U (extChartAt model p x)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hspan : U.1 x = ∑ i, dualHS (tracefreeBasis g x) (U.1 x) (dualFrame g p i x) •
      dualFrame g p i x :=
    (((Classical.choose_spec (exists_tracefree_local_orthonormal_frame g p)).2 x hx).2.2
      (tracefreeBasis g x)).2 (U.1 x) (TracefreeSmooth.selfAdjoint g U x) (TracefreeSmooth.trace_zero g U x)
  have h := dualRaw_pair g p χ ell (dualFrame g p) ψ U x hspan
  rw [tracefreeMassChartRaw_on_source g p χ U hx, map_smul, smul_eq_mul]
  change dualHS (tracefreeBasis g x) (dualRaw g p χ ell (dualFrame g p) ψ x) (U.1 x) = _
  rw [h]
  simp only [dualCoord]
  ring

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private lemma actualDualTest_integral_pair (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) (U : TracefreeSmooth g) :
    (∫ x, tracefreeMassIntegrand g (actualDualTest g p χ hs ell ψ) U x ∂riemannianVolume g) =
      ∫ z, ψ z * ell (tracefreeMassChartRaw g p χ U z) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let T := actualDualTest g p χ hs ell ψ
  let F := tracefreeMassIntegrand g T U
  have hFc : Continuous F := tracefreeIntegrand_continuous g .mass T U
  have hFi : Integrable F (riemannianVolume g) := tracefreeIntegrand_integrable g .mass T U
  have hzero (x : M) (hx : x ∉ (extChartAt model p).source) : F x = 0 := by
    have hn : x ∉ tsupport (χ : M → ℝ) := fun h ↦ hx (hs h)
    change (∑ k, inner ℝ (T.1 x (tracefreeBasis g x k)) (U.1 x (tracefreeBasis g x k))) = 0
    simp only [T, actualDualTest_zero g p χ hs ell ψ hn, zero_apply, inner_zero_left,
      Finset.sum_const_zero]
  have hloc : (riemannianVolume g).restrict (extChartAt model p).source = metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hChartInt : Integrable F (metricChartVolume g p) := by rw [← hloc]; exact hFi.restrict
  have htr := (integral_metricChartVolume g p F hFc.measurable hChartInt).2
  rw [← hloc, setIntegral_eq_integral_of_forall_compl_eq_zero hzero] at htr
  rw [htr]
  calc
    _ = ∫ z in (extChartAt model p).target, ψ z * ell (tracefreeMassChartRaw g p χ U z) := by
      apply setIntegral_congr_fun (isOpen_extChartAt_target (I := model) p).measurableSet
      intro z hz
      have hx := (extChartAt model p).map_target hz
      change metricDensity g p z * tracefreeMassIntegrand g T U ((extChartAt model p).symm z) = _
      rw [actualDualTest_pair_source g p χ hs ell ψ U hx, (extChartAt model p).right_inv hz]
      have hρ := ((metricDensity_pos_and_contDiffOn g p).1 z hz).ne'
      field_simp
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
      rw [tracefreeMassChartRaw_off_target g p χ U hz, map_zero, mul_zero])


private lemma dualHS_smul_right {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ F) (A B : F →L[ℝ] F) (c : ℝ) :
    dualHS b A (c • B) = c * dualHS b A B := by
  rw [dualHS_comm, dualHS_smul_left, dualHS_comm b B A]

private def dualWeight (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (x : M) : ℝ :=
  ‖χ x‖ * ‖(metricDensity g p (extChartAt model p x))⁻¹‖ *
    (‖ell (dualCoord p (dualFrame g p 0) x)‖ + ‖ell (dualCoord p (dualFrame g p 1) x)‖)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma actualDualTest_pointwise_norm (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤)
    {x : M} (hx : x ∈ (extChartAt model p).source) :
    Real.sqrt (tracefreeMassIntegrand g (actualDualTest g p χ hs ell ψ)
      (actualDualTest g p χ hs ell ψ) x) ≤ dualWeight g p χ ell x * ‖ψ (extChartAt model p x)‖ := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := tracefreeBasis g x
  let a : Fin 2 → ℝ := fun i ↦ ell (dualCoord p (dualFrame g p i) x)
  have hon : ∀ i j, dualHS b (dualFrame g p i x) (dualFrame g p j x) = if i=j then 1 else 0 :=
    (((Classical.choose_spec (exists_tracefree_local_orthonormal_frame g p)).2 x hx).2.2 b).1
  have hself : tracefreeMassIntegrand g (actualDualTest g p χ hs ell ψ)
      (actualDualTest g p χ hs ell ψ) x =
      (χ x * (ψ (extChartAt model p x) / metricDensity g p (extChartAt model p x))) ^ 2 *
        (∑ i, a i ^ 2) := by
    have hT : (actualDualTest g p χ hs ell ψ).1 x = χ x •
        ((ψ (extChartAt model p x) / metricDensity g p (extChartAt model p x)) •
          ∑ i, a i • dualFrame g p i x) := rfl
    change dualHS b ((actualDualTest g p χ hs ell ψ).1 x) ((actualDualTest g p χ hs ell ψ).1 x) = _
    rw [hT, dualHS_smul_left, dualHS_smul_left, dualHS_smul_right, dualHS_smul_right,
      dualHS_combo_self b _ hon a]
    ring
  apply Real.sqrt_le_iff.mpr ⟨by dsimp only [dualWeight]; positivity, ?_⟩
  rw [hself, Fin.sum_univ_two]
  have hsquare : a 0 ^ 2 + a 1 ^ 2 ≤ (‖a 0‖ + ‖a 1‖) ^ 2 := by
    simp only [Real.norm_eq_abs]
    nlinarith [mul_nonneg (abs_nonneg (a 0)) (abs_nonneg (a 1)), sq_abs (a 0), sq_abs (a 1)]
  have h := mul_le_mul_of_nonneg_left hsquare
    (sq_nonneg (χ x * (ψ (extChartAt model p x) / metricDensity g p (extChartAt model p x))))
  convert h using 1
  simp only [dualWeight, a, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, inv_pow]
  ring

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma dualWeight_continuousOn (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) :
    ContinuousOn (dualWeight g p χ ell) (extChartAt model p).source := by
  have he : ContinuousOn (extChartAt model p) (extChartAt model p).source := continuousOn_extChartAt p
  have hρ : ContinuousOn (fun x ↦ metricDensity g p (extChartAt model p x))
      (extChartAt model p).source :=
    (metricDensity_pos_and_contDiffOn g p).2.continuousOn.comp he (fun x hx ↦
      (extChartAt model p).map_source hx)
  have hρi := hρ.inv₀ (fun x hx ↦
    ((metricDensity_pos_and_contDiffOn g p).1 _ ((extChartAt model p).map_source hx)).ne')
  have ha (i : Fin 2) := (ell.contMDiff.comp_contMDiffOn
    (dualCoord_smoothOn p (dualFrame g p i) (dualFrame_smooth g p i))).continuousOn.norm
  exact (χ.contMDiff.continuous.norm.continuousOn.mul hρi.norm).mul ((ha 0).add (ha 1))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private lemma actualDualTest_uniform_pointwise (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤)
      (x : M), x ∈ (extChartAt model p).source →
      Real.sqrt (tracefreeMassIntegrand g (actualDualTest g p χ hs ell ψ)
        (actualDualTest g p χ hs ell ψ) x) ≤ B * ‖ψ (extChartAt model p x)‖ := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨D, hD⟩ := ((HasCompactSupport.of_compactSpace χ).image_of_continuousOn
    ((dualWeight_continuousOn g p χ ell).mono hs)).bddAbove
  let B := max D 0 + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, fun ψ x hx ↦ ?_⟩
  by_cases hχx : x ∈ tsupport (χ : M → ℝ)
  · exact (actualDualTest_pointwise_norm g p χ hs ell ψ hx).trans
      (mul_le_mul_of_nonneg_right ((hD ⟨x, hχx, rfl⟩).trans (by dsimp only [B]; linarith [le_max_left D 0]))
        (norm_nonneg _))
  · have hz := actualDualTest_zero g p χ hs ell ψ hχx
    change Real.sqrt (∑ k, inner ℝ ((actualDualTest g p χ hs ell ψ).1 x (tracefreeBasis g x k))
      ((actualDualTest g p χ hs ell ψ).1 x (tracefreeBasis g x k))) ≤ _
    rw [hz]
    simp only [zero_apply, inner_zero_left, Finset.sum_const_zero, Real.sqrt_zero]
    positivity


omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma dualLocalization_on (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p f z = f ((extChartAt model p).symm z) := by
  dsimp only [chartScalarLocalization]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma dualLocalization_off (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∉ (extChartAt model p).target) : chartScalarLocalization p f z = 0 := by
  dsimp only [chartScalarLocalization]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨w, hw⟩
  exact hz (hw ▸ w.property)

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private lemma dualLocalization_regular (p : M) (χ : M → ℝ)
    (hs : tsupport χ ⊆ (extChartAt model p).source) (f : M → ℝ) (hf : Continuous f)
    (hfs : Function.support f ⊆ tsupport χ) :
    Continuous (chartScalarLocalization p f) ∧ HasCompactSupport (chartScalarLocalization p f) := by
  let e := extChartAt model p
  let V : TopologicalSpace.Opens Plane := ⟨e.target, isOpen_extChartAt_target p⟩
  let H : V → ℝ := fun z ↦ f (e.symm z)
  have hH : Continuous H := hf.comp (continuousOn_extChartAt_symm (I := model) p).domRestrict
  let K := tsupport χ
  let : CompactSpace K := isCompact_iff_compactSpace.mp (HasCompactSupport.of_compactSpace χ)
  let j : K → V := fun x ↦ ⟨e x, e.map_source (hs x.property)⟩
  have hj : Continuous j :=
    Continuous.subtype_mk (((continuousOn_extChartAt (I := model) p).mono hs).domRestrict) _
  have hcompact : HasCompactSupport H := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_range hj)
    intro z hz
    refine ⟨⟨e.symm z, hfs hz⟩, ?_⟩
    exact Subtype.ext (e.right_inv z.property)
  exact ⟨HasCompactSupport.continuous_extend_zero V.isOpen hH hcompact,
    hcompact.extend_zero continuous_subtype_val⟩

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma actualDualTest_norm_support (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    tsupport (fun x ↦ Real.sqrt (tracefreeMassIntegrand g (actualDualTest g p χ hs ell ψ)
      (actualDualTest g p χ hs ell ψ) x)) ⊆ tsupport (χ : M → ℝ) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply closure_minimal _ (isClosed_tsupport χ)
  intro x hx
  change Real.sqrt (tracefreeMassIntegrand g (actualDualTest g p χ hs ell ψ)
    (actualDualTest g p χ hs ell ψ) x) ≠ 0 at hx
  by_contra hn
  have hz := actualDualTest_zero g p χ hs ell ψ hn
  exact hx (by simp only [tracefreeMassIntegrand, hz, zero_apply, inner_zero_left,
    Finset.sum_const_zero, Real.sqrt_zero])

private lemma actualDualTest_uniform_L3 (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤,
      eLpNorm (fun x ↦ Real.sqrt (tracefreeMassIntegrand g (actualDualTest g p χ hs ell ψ)
        (actualDualTest g p χ hs ell ψ) x)) 3 (riemannianVolume g) ≤
        ENNReal.ofReal C * eLpNorm ψ 3 (volume : Measure Plane) := by
  let K := (extChartAt model p) '' tsupport (χ : M → ℝ)
  have hK : IsCompact K := (HasCompactSupport.of_compactSpace χ).image_of_continuousOn
    ((continuousOn_extChartAt (I := model) p).mono hs)
  have hKt : K ⊆ (extChartAt model p).target := by
    rintro z ⟨x, hx, rfl⟩
    exact (extChartAt model p).map_source (hs hx)
  obtain ⟨C, hC, hcompare⟩ := eLpNorm_chartScalarLocalization_compare g p K hK hKt 3 (by norm_num) (by norm_num)
  obtain ⟨B, hB, hbound⟩ := actualDualTest_uniform_pointwise g p χ hs ell
  refine ⟨C * B, mul_pos hC hB, fun ψ ↦ ?_⟩
  let T := actualDualTest g p χ hs ell ψ
  let f : M → ℝ := fun x ↦ Real.sqrt (tracefreeMassIntegrand g T T x)
  have hfc : Continuous f := (tracefreeIntegrand_continuous g .mass T T).sqrt
  have hfs : tsupport f ⊆ tsupport (χ : M → ℝ) := actualDualTest_norm_support g p χ hs ell ψ
  have hreg := dualLocalization_regular p χ hs f hfc (subset_tsupport f |>.trans hfs)
  have hmem : MemLp (chartScalarLocalization p f) 3 (volume : Measure Plane) :=
    hreg.1.memLp_of_hasCompactSupport hreg.2
  have hmajor : eLpNorm (chartScalarLocalization p f) 3 volume ≤
      ENNReal.ofReal B * eLpNorm ψ 3 (volume : Measure Plane) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmem.aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ (extChartAt model p).target
    · rw [dualLocalization_on p f hz]
      change ‖Real.sqrt (tracefreeMassIntegrand g T T ((extChartAt model p).symm z))‖ ≤ _
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h := hbound ψ ((extChartAt model p).symm z) ((extChartAt model p).map_target hz)
      rwa [(extChartAt model p).right_inv hz] at h
    · rw [dualLocalization_off p f hz, norm_zero]
      positivity
  have hglobal := (hcompare f hfc (hfs.trans hs) (image_mono hfs)).1
  have h := hglobal.trans (mul_le_mul_right hmajor _)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul hC.le] at h

/-- A compactly chart-supported coordinate scalar test is represented by a
genuine global smooth mass-only STF forcing, with a uniform original L3 bound. -/
theorem exists_tracefreeSmooth_chart_test (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤,
      ∃ T : TracefreeSmooth g,
        (∀ U : TracefreeSmooth g,
          (∫ x, tracefreeMassIntegrand g T U x ∂riemannianVolume g) =
            ∫ z, ψ z * ell (tracefreeMassChartRaw g p χ U z)) ∧
        eLpNorm (fun x ↦ Real.sqrt (tracefreeMassIntegrand g T T x)) 3 (riemannianVolume g) ≤
          ENNReal.ofReal C * eLpNorm ψ 3 (volume : Measure Plane) := by
  obtain ⟨C, hC, hbound⟩ := actualDualTest_uniform_L3 g p χ hs ell
  exact ⟨C, hC, fun ψ ↦ ⟨actualDualTest g p χ hs ell ψ,
    actualDualTest_integral_pair g p χ hs ell ψ, hbound ψ⟩⟩

end CriticalPoint
