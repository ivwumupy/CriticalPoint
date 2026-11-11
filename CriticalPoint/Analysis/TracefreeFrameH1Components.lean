module

public import CriticalPoint.Geometry.TracefreeFrameLocalForm
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

/-!
# Native H1 components in the actual tracefree frame

On the original compact Hausdorff smooth Borel surface, fix the smooth metric,
a true chart, and a smooth cutoff supported in that chart. On any open planar
subchart contained in a compact subset of the true target where the cutoff is
locally one, `tracefreeH1_frame_components` constructs bounded linear scalar and
gradient L2 maps for every native `TracefreeH1` tensor. Their representatives are
the literal trace components in the published frame and their product-rule
gradients. They satisfy compact-test weak differentiation, reconstruct the
original mass and Levi-Civita derivative chart maps almost everywhere, and agree
on smooth tensors with the actual components and their Frechet/Riesz gradients.

Restrict the existing native chart maps to the subchart. The frame matrices and
their derivatives are bounded on the compact set, so the trace and derivative
coefficient operators act continuously on L2 by the L-infinity/L2 Holder pairing.
The ordinary derivative uses the sum of `tracefreeDerivativeChart` and
`tracefreeMassChartCorrection`. The smooth chart identities and the unit plateau
identify this sum with the Frechet derivative of the original coordinate tensor;
the ordinary product rule then identifies the gradient coefficients.

Compact-test integration by parts first proves weak differentiation for smooth
tensors. Continuous L2 test pairings extend it through the native dense smooth
range. Bounded frame synthesis maps similarly extend the two smooth
reconstruction identities from `TracefreeFrameLocalForm` to the completion.
The original metric instance, Levi-Civita operators, and Riemannian-volume H1
completion are retained. Chart endomorphisms use their canonical operator norms.
The public `NativeFrameComponentsContract` preserves the supplied exact contract
and supplies the native component transfer for the separate dual-chart assembly.
No variational equation or regularity hypothesis on the H1 tensor is required.

Source: Gu--Yau, `critical-points.pdf`, Theorem 3.6, p. 11, the local Sobolev
realization of the tensor in (3.4) and its scalar-principal weak formulation.
-/

@[expose] public section
open Bundle ContinuousLinearMap MeasureTheory Set Filter
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

local instance tracefreeFrameH1EndNormedAddCommGroup : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance tracefreeFrameH1EndNormedSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance tracefreeFrameH1JetNormedAddCommGroup :
    NormedAddCommGroup (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance tracefreeFrameH1JetNormedSpace :
    NormedSpace ℝ (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  ContinuousLinearMap.toNormedSpace

private def restrictL2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set Plane) : Lp E 2 (volume : Measure Plane) →L[ℝ] Lp E 2 (volume.restrict U) := by
  let L : Lp E 2 (volume : Measure Plane) →ₗ[ℝ] Lp E 2 (volume.restrict U) :=
    { toFun := fun f ↦ ((Lp.memLp f).restrict U).toLp f
      map_add' := fun f h ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (Lp.coeFn_add f h))
      map_smul' := fun c f ↦ by
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (Lp.coeFn_smul c f)) }
  refine L.mkContinuous 1 fun f ↦ ?_
  change ‖((Lp.memLp f).restrict U).toLp f‖ ≤ 1 * ‖f‖
  rw [Lp.norm_toLp, one_mul, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).ne (eLpNorm_restrict_le f 2 volume U)

private theorem restrictL2_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set Plane) (f : Lp E 2 (volume : Measure Plane)) :
    restrictL2 U f =ᵐ[volume.restrict U] f :=
  ((Lp.memLp f).restrict U).coeFn_toLp

private theorem compact_memLp_top {E : Type*} [NormedAddCommGroup E]
    (U : TopologicalSpace.Opens Plane) {K : Set Plane} (hK : IsCompact K)
    (hUK : (U : Set Plane) ⊆ K) {f : Plane → E} (hf : ContinuousOn f K) :
    MemLp f ⊤ (volume.restrict U) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  apply memLp_top_of_bound ((hf.mono hUK).aestronglyMeasurable U.isOpen.measurableSet) B
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
  exact hB z (hUK hz)

private def applyField {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Plane}
    (A : Plane → E →L[ℝ] F) (hA : MemLp A ⊤ μ) : Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  (ContinuousLinearMap.apply ℝ F).flip.holderL μ ⊤ 2 2 (hA.toLp A)

private theorem applyField_coe {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Plane}
    (A : Plane → E →L[ℝ] F) (hA : MemLp A ⊤ μ) (f : Lp E 2 μ) :
    applyField A hA f =ᵐ[μ] fun z ↦ A z (f z) := by
  filter_upwards [(ContinuousLinearMap.apply ℝ F).flip.coeFn_holder (r := 2)
    (hA.toLp A) f, hA.coeFn_toLp] with z hz hAz
  exact hz.trans (by rw [hAz]; rfl)

private theorem coe_sum_L2 {E : Type*} [NormedAddCommGroup E] {μ : Measure Plane}
    {ι : Type*} [Fintype ι] (f : ι → Lp E 2 μ) :
    (∑ i, f i : Lp E 2 μ) =ᵐ[μ] fun z ↦ ∑ i, f i z := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ f] with z hz
  simpa only [Finset.sum_apply] using hz

private def tracePair : (Plane →L[ℝ] Plane) →L[ℝ] (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (Plane →L[ℝ] Plane) (Plane →L[ℝ] Plane) ℝ
    tracefreeChartTrace).comp (ContinuousLinearMap.compL ℝ Plane Plane Plane).flip

private theorem tracePair_apply (A B : Plane →L[ℝ] Plane) :
    tracePair B A = tracefreeChartTrace (A.comp B) := rfl

private def componentOperator (T : Plane →L[ℝ] Plane) : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  tracePair T

private def gradientMassOperator (dT : Plane →L[ℝ] (Plane →L[ℝ] Plane)) :
    (Plane →L[ℝ] Plane) →L[ℝ] Plane :=
  ∑ a : Fin 2, (toSpanSingleton ℝ (EuclideanSpace.single a 1)).comp
    (componentOperator (dT (EuclideanSpace.single a 1)))

private def gradientDerivativeOperator (T : Plane →L[ℝ] Plane) :
    (Plane →L[ℝ] (Plane →L[ℝ] Plane)) →L[ℝ] Plane :=
  ∑ a : Fin 2, (toSpanSingleton ℝ (EuclideanSpace.single a 1)).comp
    ((componentOperator T).comp (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane)
      (EuclideanSpace.single a 1)))

private theorem gradient_operators_apply (T : Plane →L[ℝ] Plane)
    (dT D : Plane →L[ℝ] (Plane →L[ℝ] Plane)) (C : Plane →L[ℝ] Plane) :
    gradientMassOperator dT C + gradientDerivativeOperator T D =
      ∑ a : Fin 2, (tracefreeChartTrace ((D (EuclideanSpace.single a 1)).comp T) +
        tracefreeChartTrace (C.comp (dT (EuclideanSpace.single a 1)))) •
          EuclideanSpace.single a 1 := by
  simp only [gradientMassOperator, gradientDerivativeOperator, sum_apply, comp_apply,
    toSpanSingleton_apply, componentOperator, tracePair_apply, apply_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [add_smul, add_comm]

private theorem gradientMassOperator_continuous : Continuous gradientMassOperator := by
  unfold gradientMassOperator componentOperator
  fun_prop

private theorem gradientDerivativeOperator_continuous : Continuous gradientDerivativeOperator := by
  unfold gradientDerivativeOperator componentOperator
  fun_prop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

namespace TracefreeDualChartContract

/-- Target contract for `tracefreeH1_frame_components`. The CLMs provide the
continuity required by final assembly; all representatives are explicitly tied
to the existing chart maps and the actual frame. -/
def NativeFrameComponents (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) : Prop :=
  let μ := (volume : Measure Plane).restrict U
  ∃ (u : Fin 2 → TracefreeH1 g →L[ℝ] Lp ℝ 2 μ)
    (G : Fin 2 → TracefreeH1 g →L[ℝ] Lp Plane 2 μ),
    (∀ (S : TracefreeH1 g) i,
      u i S =ᵐ[μ] tracefreeChartComponent g p i
        (tracefreeMassChart g p χ hs (tracefreeH1Mass g S))) ∧
    (∀ (S : TracefreeH1 g) i,
      G i S =ᵐ[μ] tracefreeChartComponentGradient g p i
        (tracefreeMassChart g p χ hs (tracefreeH1Mass g S))
        (fun z ↦ tracefreeDerivativeChart g p χ hs (tracefreeH1Derivative g S) z +
          tracefreeMassChartCorrection g p χ hs (tracefreeH1Mass g S) z)) ∧
    (∀ (S : TracefreeH1 g) i (v : Plane) (ψ : TestFunction U ℝ ⊤),
      (∫ z in U, u i S z * fderiv ℝ (ψ : Plane → ℝ) z v) =
        -(∫ z in U, inner ℝ (G i S z) v * ψ z)) ∧
    (∀ S : TracefreeH1 g, ∀ᵐ z ∂μ,
      tracefreeMassChart g p χ hs (tracefreeH1Mass g S) z =
        ∑ i, u i S z • tracefreeChartFrameMatrix g p i z) ∧
    (∀ S : TracefreeH1 g, ∀ᵐ z ∂μ, ∀ a : Fin 2,
      tracefreeDerivativeChart g p χ hs (tracefreeH1Derivative g S) z
        (EuclideanSpace.single a 1) =
      ∑ i, (inner ℝ (G i S z) (EuclideanSpace.single a 1) •
          tracefreeChartFrameMatrix g p i z +
        u i S z • tracefreeChartFrameDerivative g p i a z)) ∧
    (∀ (W : TracefreeSmooth g) i,
      u i (tracefreeSmoothToCompletion g .h1 W) =ᵐ[μ] smoothComponent g p W i) ∧
    ∀ (W : TracefreeSmooth g) i,
      G i (tracefreeSmoothToCompletion g .h1 W) =ᵐ[μ] smoothGradient g p W i

/-- Geometric hypotheses for the native transfer; no mass-dual equation occurs. -/
def NativeFrameComponentsContract (g : SmoothMetric M) (p : M) : Prop :=
  ∀ (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (K : Set Plane),
    IsCompact K → (U : Set Plane) ⊆ K → K ⊆ (extChartAt model p).target →
    (∀ z ∈ U, (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm z)] fun _ ↦ (1 : ℝ)) →
    NativeFrameComponents g p χ hs U

end TracefreeDualChartContract

private theorem component_maps (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (K : Set Plane)
    (hK : IsCompact K) (hUK : (U : Set Plane) ⊆ K)
    (hKt : K ⊆ (extChartAt model p).target) :
    ∃ (u : Fin 2 → TracefreeH1 g →L[ℝ] Lp ℝ 2 (volume.restrict U))
      (G : Fin 2 → TracefreeH1 g →L[ℝ] Lp Plane 2 (volume.restrict U)),
      (∀ S i, u i S =ᵐ[volume.restrict U] tracefreeChartComponent g p i
        (tracefreeMassChart g p χ hs (tracefreeH1Mass g S))) ∧
      (∀ S i, G i S =ᵐ[volume.restrict U] tracefreeChartComponentGradient g p i
        (tracefreeMassChart g p χ hs (tracefreeH1Mass g S))
        (fun z ↦ tracefreeDerivativeChart g p χ hs (tracefreeH1Derivative g S) z +
          tracefreeMassChartCorrection g p χ hs (tracefreeH1Mass g S) z)) := by
  let μ := (volume : Measure Plane).restrict U
  let T := tracefreeChartFrameMatrix g p
  let A := fun i z ↦ componentOperator (T i z)
  let B := fun i z ↦ gradientMassOperator (fderiv ℝ (T i) z)
  let E := fun i z ↦ gradientDerivativeOperator (T i z)
  have hT i : ContinuousOn (T i) K :=
    (tracefreeChartFrameMatrix_contDiffOn g p i).continuousOn.mono hKt
  have hdT i : ContinuousOn (fderiv ℝ (T i)) K :=
    ((tracefreeChartFrameMatrix_contDiffOn g p i).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target p) (by simp)).mono hKt
  have hA i : MemLp (A i) ⊤ μ := compact_memLp_top U hK hUK
    (tracePair.continuous.comp_continuousOn (hT i))
  have hB i : MemLp (B i) ⊤ μ := compact_memLp_top U hK hUK
    (gradientMassOperator_continuous.comp_continuousOn (hdT i))
  have hE i : MemLp (E i) ⊤ μ := compact_memLp_top U hK hUK
    (gradientDerivativeOperator_continuous.comp_continuousOn (hT i))
  let C := (tracefreeMassChart g p χ hs).comp (tracefreeH1Mass g)
  let N := (tracefreeDerivativeChart g p χ hs).comp (tracefreeH1Derivative g)
  let R := (tracefreeMassChartCorrection g p χ hs).comp (tracefreeH1Mass g)
  let c := (restrictL2 (U : Set Plane)).comp C
  let d := (restrictL2 (U : Set Plane)).comp (N + R)
  let u := fun i ↦ (applyField (A i) (hA i)).comp c
  let G := fun i ↦ (applyField (B i) (hB i)).comp c +
    (applyField (E i) (hE i)).comp d
  refine ⟨u, G, ?_, ?_⟩
  · intro S i
    filter_upwards [applyField_coe (A i) (hA i) (c S), restrictL2_coe U (C S)]
      with z hz hcz
    change c S z = C S z at hcz
    exact hz.trans (by rw [hcz]; rfl)
  · intro S i
    have hsum := Lp.coeFn_add (applyField (B i) (hB i) (c S))
      (applyField (E i) (hE i) (d S))
    filter_upwards [hsum, applyField_coe (B i) (hB i) (c S),
      applyField_coe (E i) (hE i) (d S), restrictL2_coe U (C S),
      restrictL2_coe U ((N + R) S), ae_restrict_of_ae (Lp.coeFn_add (N S) (R S))]
      with z hz hBz hEz hcz hdz hnr
    change (applyField (B i) (hB i) (c S) + applyField (E i) (hE i) (d S)) z = _
    change c S z = C S z at hcz
    change d S z = (N S + R S) z at hdz
    rw [hz]
    simp only [Pi.add_apply, hBz, hEz, hcz, hdz]
    change gradientMassOperator (fderiv ℝ (T i) z) (C S z) +
      gradientDerivativeOperator (T i z) ((N S + R S) z) = _
    rw [hnr]
    exact gradient_operators_apply _ _ _ _

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem component_gradient_smooth (g : SmoothMetric M) (p : M)
    (W : TracefreeSmooth g) (i : Fin 2) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    tracefreeChartComponentGradient g p i (endomorphismCoordinate p W.1)
      (fderiv ℝ (endomorphismCoordinate p W.1)) z =
      TracefreeDualChartContract.smoothGradient g p W i z := by
  have hC := ((endomorphismCoordinate_contDiffOn p W.1 W.1.contMDiff).contDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
  have hT := ((tracefreeChartFrameMatrix_contDiffOn g p i).contDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
  have hd := tracefreeChartTrace.hasFDerivAt.comp z (hC.hasFDerivAt.clm_comp hT.hasFDerivAt)
  have hderiv (v : Plane) :
      fderiv ℝ (TracefreeDualChartContract.smoothComponent g p W i) z v =
      tracefreeChartTrace ((fderiv ℝ (endomorphismCoordinate p W.1) z v).comp
        (tracefreeChartFrameMatrix g p i z)) +
      tracefreeChartTrace ((endomorphismCoordinate p W.1 z).comp
        (fderiv ℝ (tracefreeChartFrameMatrix g p i) z v)) := by
    rw [show fderiv ℝ (TracefreeDualChartContract.smoothComponent g p W i) z = _ from hd.fderiv]
    simp only [comp_apply, add_apply, compL_apply, flip_apply, map_add]
    exact add_comm _ _
  apply PiLp.ext
  intro a
  have hcoord := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Plane)
    (y := fderiv ℝ (TracefreeDualChartContract.smoothComponent g p W i) z)
    (x := EuclideanSpace.single a 1)
  simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] at hcoord
  change _ = TracefreeDualChartContract.smoothGradient g p W i z a
  rw [hcoord, hderiv]
  fin_cases a <;> simp [tracefreeChartComponentGradient, Fin.sum_univ_two]

private theorem smooth_mass_ae (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (hUt : (U : Set Plane) ⊆ (extChartAt model p).target)
    (hχ : ∀ z ∈ U, (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm z)] fun _ ↦ (1 : ℝ))
    (W : TracefreeSmooth g) :
    tracefreeMassChart g p χ hs (tracefreeH1Mass g (tracefreeSmoothToCompletion g .h1 W))
      =ᵐ[volume.restrict U] endomorphismCoordinate p W.1 := by
  rw [tracefreeH1Mass, tracefreeH1ToComponent_smooth]
  filter_upwards [ae_restrict_of_ae (tracefreeMassChart_smooth g p χ hs W),
    ae_restrict_mem U.isOpen.measurableSet] with z hz hUz
  rw [hz, tracefreeMassChartRaw_on_target g p χ W (hUt hUz),
    (hχ z hUz).self_of_nhds, one_smul]

private theorem smooth_ordinary_ae (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (hUt : (U : Set Plane) ⊆ (extChartAt model p).target)
    (hχ : ∀ z ∈ U, (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm z)] fun _ ↦ (1 : ℝ))
    (W : TracefreeSmooth g) :
    (fun z ↦ tracefreeDerivativeChart g p χ hs
      (tracefreeH1Derivative g (tracefreeSmoothToCompletion g .h1 W)) z +
      tracefreeMassChartCorrection g p χ hs
        (tracefreeH1Mass g (tracefreeSmoothToCompletion g .h1 W)) z)
      =ᵐ[volume.restrict U] fderiv ℝ (endomorphismCoordinate p W.1) := by
  rw [tracefreeH1Mass, tracefreeH1Derivative, tracefreeH1ToComponent_smooth,
    tracefreeH1ToComponent_smooth]
  filter_upwards [ae_restrict_of_ae (tracefreeDerivativeChart_smooth g p χ hs W),
    ae_restrict_of_ae (tracefreeMassChartCorrection_smooth g p χ hs W),
    ae_restrict_mem U.isOpen.measurableSet] with z hNz hRz hUz
  rw [hNz, hRz]
  change (tracefreeDerivativeChartRaw g p χ W + tracefreeMassChartCorrectionRaw g p χ W) z = _
  rw [← tracefreeChartRaw_fderiv]
  have he : tracefreeMassChartRaw g p χ W =ᶠ[𝓝 z] endomorphismCoordinate p W.1 := by
    filter_upwards [U.isOpen.mem_nhds hUz] with y hy
    rw [tracefreeMassChartRaw_on_target g p χ W (hUt hy), (hχ y hy).self_of_nhds, one_smul]
  exact he.fderiv_eq

private theorem smooth_covariant_ae (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (hUt : (U : Set Plane) ⊆ (extChartAt model p).target)
    (hχ : ∀ z ∈ U, (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm z)] fun _ ↦ (1 : ℝ))
    (W : TracefreeSmooth g) (a : Fin 2) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (fun z ↦ tracefreeDerivativeChart g p χ hs
      (tracefreeH1Derivative g (tracefreeSmoothToCompletion g .h1 W)) z
        (EuclideanSpace.single a 1)) =ᵐ[volume.restrict U]
      endomorphismCoordinate p (fun x ↦ endomorphismDerivative W.1 x (coordinateFrame p a x)) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [tracefreeH1Derivative, tracefreeH1ToComponent_smooth]
  filter_upwards [ae_restrict_of_ae (tracefreeDerivativeChart_smooth g p χ hs W),
    ae_restrict_mem U.isOpen.measurableSet] with z hNz hUz
  rw [hNz]
  ext w
  rw [tracefreeDerivativeChartRaw_on_target g p χ W (hUt hUz),
    (hχ z hUz).self_of_nhds, one_smul]
  rfl

private theorem smooth_local_ibp (U : TopologicalSpace.Opens Plane) (f : Plane → ℝ)
    (hf : ContDiffOn ℝ ∞ f (U : Set Plane)) (v : Plane) (ψ : TestFunction U ℝ ⊤) :
    (∫ z in U, f z * fderiv ℝ (ψ : Plane → ℝ) z v) =
      -(∫ z in U, inner ℝ ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f z)) v * ψ z) := by
  have hD := hf.continuousOn_fderiv_of_isOpen U.isOpen (by simp)
  have hprod (a b : Plane → ℝ) (ha : ContinuousOn a (U : Set Plane)) (hb : Continuous b)
      (hbs : tsupport b ⊆ (U : Set Plane)) (hbk : HasCompactSupport b) :
      Integrable (fun x ↦ a x * b x) volume := by
    have hs : tsupport (fun x ↦ a x * b x) ⊆ tsupport b := tsupport_mul_subset_right
    have hc : Continuous (fun x ↦ a x * b x) :=
      (ha.mul hb.continuousOn).continuous_of_tsupport_subset U.isOpen (hs.trans hbs)
    exact hc.integrable_of_hasCompactSupport hbk.mul_left
  have htestD : Continuous (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x v) :=
    (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have htestDs : tsupport (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x v) ⊆ tsupport (ψ : Plane → ℝ) :=
    tsupport_fderiv_apply_subset ℝ _
  have htestDk : HasCompactSupport (fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x v) :=
    ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) htestDs
  have hL := hprod f _ hf.continuousOn htestD (htestDs.trans ψ.tsupport_subset) htestDk
  have hR := hprod (fun x ↦ fderiv ℝ f x v) _
    (hD.clm_apply continuousOn_const) ψ.contDiff.continuous ψ.tsupport_subset ψ.hasCompactSupport
  have hM := hprod f (ψ : Plane → ℝ) hf.continuousOn ψ.contDiff.continuous
    ψ.tsupport_subset ψ.hasCompactSupport
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hR hL hM
    (fun x hx ↦ (hf.contDiffAt (U.isOpen.mem_nhds (ψ.tsupport_subset hx))).differentiableAt (by simp))
    (fun x _ ↦ ψ.contDiff.differentiable (by simp) x)
  have hset (a : Plane → ℝ) (hs : tsupport a ⊆ tsupport (ψ : Plane → ℝ)) :
      (∫ x in (U : Set Plane), a x) = ∫ x, a x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (ψ.tsupport_subset (hs h)))
  rw [hset _ (tsupport_mul_subset_right.trans htestDs), hset _ tsupport_mul_subset_right]
  simpa only [InnerProductSpace.toDual_symm_apply] using h

private def testPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Plane} (ell : E →L[ℝ] ℝ) (ψ : Plane → ℝ) (hψ : MemLp ψ 2 μ) :
    Lp E 2 μ →L[ℝ] ℝ :=
  (innerSL ℝ (hψ.toLp ψ)).comp (ell.compLpL 2 μ)

private theorem testPair_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Plane} (ell : E →L[ℝ] ℝ) (ψ : Plane → ℝ) (hψ : MemLp ψ 2 μ)
    (f : Lp E 2 μ) : testPair ell ψ hψ f = ∫ z, ell (f z) * ψ z ∂μ := by
  change inner ℝ (hψ.toLp ψ) (ell.compLpL 2 μ f) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hψ.coeFn_toLp, ell.coeFn_compLpL f] with z hψz hfz
  simp only [hψz, hfz, Real.inner_apply, mul_comm]

private theorem weak_gradient_transfer (g : SmoothMetric M) (p : M)
    (U : TopologicalSpace.Opens Plane) (hUt : (U : Set Plane) ⊆ (extChartAt model p).target)
    (u : Fin 2 → TracefreeH1 g →L[ℝ] Lp ℝ 2 (volume.restrict U))
    (G : Fin 2 → TracefreeH1 g →L[ℝ] Lp Plane 2 (volume.restrict U))
    (hu : ∀ W i, u i (tracefreeSmoothToCompletion g .h1 W) =ᵐ[volume.restrict U]
      TracefreeDualChartContract.smoothComponent g p W i)
    (hG : ∀ W i, G i (tracefreeSmoothToCompletion g .h1 W) =ᵐ[volume.restrict U]
      TracefreeDualChartContract.smoothGradient g p W i) :
    ∀ S i v (ψ : TestFunction U ℝ ⊤),
      (∫ z in U, u i S z * fderiv ℝ (ψ : Plane → ℝ) z v) =
        -(∫ z in U, inner ℝ (G i S z) v * ψ z) := by
  intro S i v ψ
  have hψ : MemLp (ψ : Plane → ℝ) 2 (volume.restrict U) :=
    (ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).restrict U
  have hdψ : MemLp (fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z v) 2 (volume.restrict U) :=
    (((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((ψ.hasCompactSupport.fderiv ℝ).comp_left (g := fun A : Plane →L[ℝ] ℝ ↦ A v) (by simp))).restrict U
  let L := (testPair (ContinuousLinearMap.id ℝ ℝ) _ hdψ).comp (u i)
  let R := (testPair (innerSL ℝ v) _ hψ).comp (G i)
  have h (w : TracefreeH1 g) : L w =
      ∫ z in U, u i w z * fderiv ℝ (ψ : Plane → ℝ) z v :=
    testPair_apply _ _ _ _
  have hr (w : TracefreeH1 g) : R w = ∫ z in U, inner ℝ (G i w z) v * ψ z := by
    rw [show R w = testPair (innerSL ℝ v) _ hψ (G i w) from rfl, testPair_apply]
    simp only [innerSL_apply_apply, real_inner_comm v]
  have he : L S = -R S := by
    refine (tracefreeSmoothToCompletion_denseRange g .h1).induction_on S
      (isClosed_eq L.continuous R.continuous.neg) ?_
    intro W
    rw [h, hr]
    calc
      _ = ∫ z in U, TracefreeDualChartContract.smoothComponent g p W i z *
          fderiv ℝ (ψ : Plane → ℝ) z v := by
        apply integral_congr_ae
        filter_upwards [hu W i] with z hz
        rw [hz]
      _ = -(∫ z in U, inner ℝ (TracefreeDualChartContract.smoothGradient g p W i z) v * ψ z) :=
        smooth_local_ibp U _ ((tracefreeChartComponent_contDiffOn g p W i).mono hUt) v ψ
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hG W i] with z hz
        rw [hz]
  rwa [h, hr] at he

private def synthesize {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Plane}
    (A : Fin 2 → Plane → E) (hA : ∀ i, MemLp (A i) ⊤ μ)
    (u : Fin 2 → H →L[ℝ] Lp ℝ 2 μ) : H →L[ℝ] Lp E 2 μ :=
  ∑ i, (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip.holderL μ ⊤ 2 2)
    ((hA i).toLp (A i))).comp (u i)

private theorem synthesize_coe {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Plane}
    (A : Fin 2 → Plane → E) (hA : ∀ i, MemLp (A i) ⊤ μ)
    (u : Fin 2 → H →L[ℝ] Lp ℝ 2 μ) (S : H) :
    synthesize A hA u S =ᵐ[μ] fun z ↦ ∑ i, u i S z • A i z := by
  let B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip
  have hi (i : Fin 2) : B.holder 2 ((hA i).toLp _) (u i S) =ᵐ[μ]
      fun z ↦ u i S z • A i z := by
    filter_upwards [B.coeFn_holder (r := 2) ((hA i).toLp _) (u i S),
      (hA i).coeFn_toLp] with z hz hAz
    exact hz.trans (by rw [hAz]; rfl)
  have hall := (ae_all_iff.mpr hi)
  have hsum := coe_sum_L2 (fun i ↦ B.holder 2 ((hA i).toLp _) (u i S))
  filter_upwards [hsum, hall] with z hz hiz
  change (∑ i, B.holder 2 ((hA i).toLp _) (u i S) : Lp E 2 μ) z = _
  rw [hz]
  exact Finset.sum_congr rfl fun i _ ↦ hiz i

private theorem mass_reconstruction_transfer (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (K : Set Plane) (hK : IsCompact K)
    (hUK : (U : Set Plane) ⊆ K) (hKt : K ⊆ (extChartAt model p).target)
    (hχ : ∀ z ∈ U, (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm z)] fun _ ↦ (1 : ℝ))
    (u : Fin 2 → TracefreeH1 g →L[ℝ] Lp ℝ 2 (volume.restrict U))
    (hu : ∀ W i, u i (tracefreeSmoothToCompletion g .h1 W) =ᵐ[volume.restrict U]
      TracefreeDualChartContract.smoothComponent g p W i) :
    ∀ S : TracefreeH1 g, ∀ᵐ z ∂volume.restrict U,
      tracefreeMassChart g p χ hs (tracefreeH1Mass g S) z =
        ∑ i, u i S z • tracefreeChartFrameMatrix g p i z := by
  let T := tracefreeChartFrameMatrix g p
  have hT i : MemLp (T i) ⊤ (volume.restrict U) := compact_memLp_top U hK hUK
    ((tracefreeChartFrameMatrix_contDiffOn g p i).continuousOn.mono hKt)
  let C := (restrictL2 (U : Set Plane)).comp
    ((tracefreeMassChart g p χ hs).comp (tracefreeH1Mass g))
  let R := synthesize T hT u
  have hc S : C S =ᵐ[volume.restrict U]
      tracefreeMassChart g p χ hs (tracefreeH1Mass g S) := restrictL2_coe U _
  have hr S : R S =ᵐ[volume.restrict U] fun z ↦ ∑ i, u i S z • T i z := synthesize_coe T hT u S
  intro S
  have he : C S = R S := by
    refine (tracefreeSmoothToCompletion_denseRange g .h1).induction_on S
      (isClosed_eq C.continuous R.continuous) ?_
    intro W
    apply Lp.ext
    filter_upwards [hc (tracefreeSmoothToCompletion g .h1 W),
      hr (tracefreeSmoothToCompletion g .h1 W), ae_all_iff.mpr (hu W),
      smooth_mass_ae g p χ hs U (hUK.trans hKt) hχ W,
      ae_restrict_mem U.isOpen.measurableSet] with z hcz hrz huz hmz hUz
    rw [hcz, hmz, hrz, tracefreeChartFrameMatrix_reconstruct g p W (hKt (hUK hUz))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [huz i]
  have hcS := hc S
  rw [he] at hcS
  exact hcS.symm.trans (hr S)

private theorem derivative_reconstruction_transfer (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (K : Set Plane) (hK : IsCompact K)
    (hUK : (U : Set Plane) ⊆ K) (hKt : K ⊆ (extChartAt model p).target)
    (hχ : ∀ z ∈ U, (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm z)] fun _ ↦ (1 : ℝ))
    (u : Fin 2 → TracefreeH1 g →L[ℝ] Lp ℝ 2 (volume.restrict U))
    (G : Fin 2 → TracefreeH1 g →L[ℝ] Lp Plane 2 (volume.restrict U))
    (hu : ∀ W i, u i (tracefreeSmoothToCompletion g .h1 W) =ᵐ[volume.restrict U]
      TracefreeDualChartContract.smoothComponent g p W i)
    (hG : ∀ W i, G i (tracefreeSmoothToCompletion g .h1 W) =ᵐ[volume.restrict U]
      TracefreeDualChartContract.smoothGradient g p W i) :
    ∀ S : TracefreeH1 g, ∀ᵐ z ∂volume.restrict U, ∀ a : Fin 2,
      tracefreeDerivativeChart g p χ hs (tracefreeH1Derivative g S) z
        (EuclideanSpace.single a 1) =
      ∑ i, (inner ℝ (G i S z) (EuclideanSpace.single a 1) • tracefreeChartFrameMatrix g p i z +
        u i S z • tracefreeChartFrameDerivative g p i a z) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let μ := (volume : Measure Plane).restrict U
  let T := tracefreeChartFrameMatrix g p
  have hT i : MemLp (T i) ⊤ μ := compact_memLp_top U hK hUK
    ((tracefreeChartFrameMatrix_contDiffOn g p i).continuousOn.mono hKt)
  intro S
  apply ae_all_iff.mpr
  intro a
  let e := EuclideanSpace.single a (1 : ℝ)
  let A := fun i ↦ tracefreeChartFrameDerivative g p i a
  have hA i : MemLp (A i) ⊤ μ := compact_memLp_top U hK hUK
    ((tracefreeChartFrameDerivative_contDiffOn g p i a).continuousOn.mono hKt)
  let N := (tracefreeDerivativeChart g p χ hs).comp (tracefreeH1Derivative g)
  let ell := ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) e
  let C := (ell.compLpL 2 μ).comp ((restrictL2 (U : Set Plane)).comp N)
  let v := fun i ↦ ((innerSL ℝ e).compLpL 2 μ).comp (G i)
  let R := synthesize T hT v + synthesize A hA u
  have hc w : C w =ᵐ[μ] fun z ↦ N w z e := by
    filter_upwards [ell.coeFn_compLpL (restrictL2 U (N w)), restrictL2_coe U (N w)]
      with z hz hnz
    exact hz.trans (by rw [hnz]; rfl)
  have hv w i : v i w =ᵐ[μ] fun z ↦ inner ℝ (G i w z) e := by
    filter_upwards [(innerSL ℝ e).coeFn_compLpL (G i w)] with z hz
    change v i w z = inner ℝ e (G i w z) at hz
    exact hz.trans (real_inner_comm _ _)
  have hr w : R w =ᵐ[μ] fun z ↦ ∑ i, (inner ℝ (G i w z) e • T i z + u i w z • A i z) := by
    filter_upwards [Lp.coeFn_add (synthesize T hT v w) (synthesize A hA u w),
      synthesize_coe T hT v w, synthesize_coe A hA u w, ae_all_iff.mpr (hv w)]
      with z hz hTz hAz hvz
    change (synthesize T hT v w + synthesize A hA u w) z = _
    rw [hz]
    simp only [Pi.add_apply, hTz, hAz]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hvz i]
  have he : C S = R S := by
    refine (tracefreeSmoothToCompletion_denseRange g .h1).induction_on S
      (isClosed_eq C.continuous R.continuous) ?_
    intro W
    apply Lp.ext
    filter_upwards [hc (tracefreeSmoothToCompletion g .h1 W),
      hr (tracefreeSmoothToCompletion g .h1 W), ae_all_iff.mpr (hu W), ae_all_iff.mpr (hG W),
      smooth_covariant_ae g p χ hs U (hUK.trans hKt) hχ W a,
      ae_restrict_mem U.isOpen.measurableSet] with z hcz hrz huz hGz hNz hUz
    change N (tracefreeSmoothToCompletion g .h1 W) z e = _ at hNz
    rw [hcz, hNz, hrz, tracefreeChartFrameDerivative_reconstruct g p W a (hKt (hUK hUz))]
    apply Finset.sum_congr rfl
    intro i _
    rw [huz i, hGz i]
    simp only [TracefreeDualChartContract.smoothGradient, InnerProductSpace.toDual_symm_apply]
    rfl
  have hcS := hc S
  rw [he] at hcS
  exact hcS.symm.trans (hr S)

/-- On every relatively compact true subchart where the cutoff is locally one,
the native H1 tensor has the actual frame components and weak gradients, with
bounded linear dependence and both original mass and covariant reconstruction. -/
theorem tracefreeH1_frame_components (g : SmoothMetric M) (p : M) :
    TracefreeDualChartContract.NativeFrameComponentsContract g p := by
  intro χ hs U K hK hUK hKt hχ
  obtain ⟨u, G, hu, hG⟩ := component_maps g p χ hs U K hK hUK hKt
  have hUt : (U : Set Plane) ⊆ (extChartAt model p).target := hUK.trans hKt
  have hsu W i : u i (tracefreeSmoothToCompletion g .h1 W) =ᵐ[volume.restrict U]
      TracefreeDualChartContract.smoothComponent g p W i := by
    filter_upwards [hu (tracefreeSmoothToCompletion g .h1 W) i,
      smooth_mass_ae g p χ hs U hUt hχ W] with z huz hCz
    rw [huz]
    unfold tracefreeChartComponent TracefreeDualChartContract.smoothComponent
    rw [hCz]
    rfl
  have hsG W i : G i (tracefreeSmoothToCompletion g .h1 W) =ᵐ[volume.restrict U]
      TracefreeDualChartContract.smoothGradient g p W i := by
    filter_upwards [hG (tracefreeSmoothToCompletion g .h1 W) i,
      smooth_mass_ae g p χ hs U hUt hχ W, smooth_ordinary_ae g p χ hs U hUt hχ W,
      ae_restrict_mem U.isOpen.measurableSet] with z hGz hCz hDz hUz
    rw [hGz]
    calc
      _ = tracefreeChartComponentGradient g p i (endomorphismCoordinate p W.1)
          (fderiv ℝ (endomorphismCoordinate p W.1)) z := by
        unfold tracefreeChartComponentGradient
        simp only [hCz, hDz]
      _ = _ := component_gradient_smooth g p W i (hUt hUz)
  exact ⟨u, G, hu, hG, weak_gradient_transfer g p U hUt u G hsu hsG,
    mass_reconstruction_transfer g p χ hs U K hK hUK hKt hχ u hsu,
    derivative_reconstruction_transfer g p χ hs U K hK hUK hKt hχ u G hsu hsG,
    hsu, hsG⟩

end CriticalPoint
