module

public import CriticalPoint.Analysis.TracefreeFrameH1Components
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-!
# Local weak equation of the native tracefree mass dual

On the original compact Hausdorff smooth Borel surface, fix a smooth metric and
an actual chart center. `tracefree_massDual_local_weak_system` chooses a smooth
cutoff, a chart ball and positive uniform ellipticity constants before either
the native H1 tensor or its smooth forcing. Every solution of the actual
mass-only variational equation then has the scalar-principal coupled weak system
in the published metric-orthonormal tracefree frame. Its literal L2 components
have genuine weak gradients and reconstruct both the native mass chart and the
Levi-Civita derivative chart almost everywhere.

The principal coefficient is half the actual densitized inverse metric. The
smooth frame energy formula already computes the first- and zeroth-order terms,
including the original curvature-plus-one potential, and transports the forcing
with the Riemannian volume density. On a compact subchart, these smooth
coefficients act boundedly on L2 by Holder multiplication. Pairing their outputs
with a compact scalar test and its gradient gives continuous functionals on the
native H1 completion, with integrability proved before any integral is split.
The dense smooth range extends the smooth energy identity to every native H1
tensor. The original mass-dual equation gives the weak PDE, and the native frame
component theorem identifies its literal representatives and both reconstruction
identities. A genuine chart-supported smooth cutoff supplies the unit plateau.

The published contracts preserve the exact saved statements. All coefficients,
frames, native chart maps, metric instances, connection and volume are the
production ones; the ordinary chart derivative includes its mass correction.
This module supplies the local equation for the separate smooth-dual regularity
assembly. It does not assume smoothness or an elliptic equation for the H1 input.

Source: Gu--Yau, `critical-points.pdf`, Theorem 3.6, p. 11, equation (3.4) and
the polarized rough-Laplacian weak formulation immediately following it.
-/

@[expose] public section

open Bundle ContinuousLinearMap MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

local instance tracefreeDualChartEndGroup : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance tracefreeDualChartEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance tracefreeDualChartJetGroup : NormedAddCommGroup (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance tracefreeDualChartJetSpace : NormedSpace ℝ (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

namespace TracefreeDualChartContract

/-- The final equation with its original mass and derivative reconstruction. -/
def LocalWeakSystem (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (S : TracefreeH1 g) (φ : TracefreeSmooth g) : Prop :=
  let C := tracefreeMassChart g p χ hs (tracefreeH1Mass g S)
  let N := tracefreeDerivativeChart g p χ hs (tracefreeH1Derivative g S)
  let D := fun z ↦ N z + tracefreeMassChartCorrection g p χ hs (tracefreeH1Mass g S) z
  let u := fun i ↦ tracefreeChartComponent g p i C
  let G := fun i ↦ tracefreeChartComponentGradient g p i C D
  (∀ i, MemLp (u i) 2 (volume.restrict U)) ∧
  (∀ i, MemLp (G i) 2 (volume.restrict U)) ∧
  (∀ i (v : Plane) (ψ : TestFunction U ℝ ⊤),
    (∫ z in U, u i z * fderiv ℝ (ψ : Plane → ℝ) z v) =
      -(∫ z in U, inner ℝ (G i z) v * ψ z)) ∧
  (∀ i (ψ : TestFunction U ℝ ⊤),
    (∫ z in U, inner ℝ (tracefreeChartPrincipal g p z (G i z))
      ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) z))) =
    ∫ z in U, (tracefreeChartForcing g p φ i z +
      ∑ j, ∑ k, tracefreeChartFirstOrder g p i j k z *
        inner ℝ (G j z) (stdOrthonormalBasis ℝ Plane k) +
      ∑ j, tracefreeChartZerothOrder g p i j z * u j z) * ψ z) ∧
  (∀ᵐ z ∂volume.restrict U, C z = ∑ i, u i z • tracefreeChartFrameMatrix g p i z) ∧
  (∀ᵐ z ∂volume.restrict U, ∀ a : Fin 2, N z (EuclideanSpace.single a 1) =
    ∑ i, (inner ℝ (G i z) (EuclideanSpace.single a 1) • tracefreeChartFrameMatrix g p i z +
      u i z • tracefreeChartFrameDerivative g p i a z))

/-- Exact final assembly contract: chart, cutoff and coercivity constants
depend only on the metric and chart center, and precede both unknown and forcing. -/
def MassDualLocalContract (g : SmoothMetric M) (p : M) : Prop :=
  ∃ (χ : C^∞⟮model, M; ℝ⟯) (r : ℝ), 0 < r ∧
    ∃ hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source,
      Metric.closedBall (extChartAt model p p) (2 * r) ⊆ (extChartAt model p).target ∧
      (∀ z ∈ Metric.ball (extChartAt model p p) (2 * r),
        (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm z)] fun _ ↦ (1 : ℝ)) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ z ∈ Metric.closedBall (extChartAt model p p) (2 * r), ∀ v : Plane,
          c * ‖v‖ ^ 2 ≤ inner ℝ (tracefreeChartPrincipal g p z v) v ∧
          ‖tracefreeChartPrincipal g p z v‖ ≤ C * ‖v‖) ∧
      ∀ (S : TracefreeH1 g) (φ : TracefreeSmooth g),
        (∀ V : TracefreeSmooth g,
          tracefreeH1DivergenceForm g S (tracefreeSmoothToCompletion g .h1 V) =
            ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g) →
        LocalWeakSystem g p χ hs
          ⟨Metric.ball (extChartAt model p p) (2 * r), Metric.isOpen_ball⟩ S φ

end TracefreeDualChartContract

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

private def pairL2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Plane} (t : Plane → E) (ht : MemLp t 2 μ) : Lp E 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (ht.toLp t)

private theorem pairL2_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Plane} (t : Plane → E) (ht : MemLp t 2 μ) (f : Lp E 2 μ) :
    pairL2 t ht f = ∫ z, inner ℝ (f z) (t z) ∂μ := by
  change inner ℝ (ht.toLp t) f = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht.coeFn_toLp] with z hz
  rw [hz, real_inner_comm]

private theorem pairL2_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Plane} (t : Plane → E) (ht : MemLp t 2 μ) (f : Lp E 2 μ) :
    Integrable (fun z ↦ inner ℝ (f z) (t z)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) f (ht.toLp t)).congr
  filter_upwards [ht.coeFn_toLp] with z hz
  rw [hz]

private def chartLower (g : SmoothMetric M) (p : M) (i : Fin 2)
    (u : Fin 2 → Plane → ℝ) (G : Fin 2 → Plane → Plane) (z : Plane) : ℝ :=
  (∑ j, ∑ k, tracefreeChartFirstOrder g p i j k z *
    inner ℝ (G j z) (stdOrthonormalBasis ℝ Plane k)) +
    ∑ j, tracefreeChartZerothOrder g p i j z * u j z

private theorem chart_energy_maps (g : SmoothMetric M) (p : M)
    (U : TopologicalSpace.Opens Plane) (K : Set Plane)
    (hK : IsCompact K) (hUK : (U : Set Plane) ⊆ K)
    (hKt : K ⊆ (extChartAt model p).target)
    (u : Fin 2 → TracefreeH1 g →L[ℝ] Lp ℝ 2 (volume.restrict U))
    (G : Fin 2 → TracefreeH1 g →L[ℝ] Lp Plane 2 (volume.restrict U)) (i : Fin 2) :
    ∃ (P : TracefreeH1 g →L[ℝ] Lp Plane 2 (volume.restrict U))
      (R : TracefreeH1 g →L[ℝ] Lp ℝ 2 (volume.restrict U)),
      (∀ S, P S =ᵐ[volume.restrict U] fun z ↦ tracefreeChartPrincipal g p z (G i S z)) ∧
      (∀ S, R S =ᵐ[volume.restrict U] chartLower g p i (fun j ↦ u j S) (fun j ↦ G j S)) := by
  let μ := (volume : Measure Plane).restrict U
  let A := tracefreeChartPrincipal g p
  let B := fun j z ↦ ∑ k, tracefreeChartFirstOrder g p i j k z •
    innerSL ℝ (stdOrthonormalBasis ℝ Plane k)
  let Z := fun j z ↦ tracefreeChartZerothOrder g p i j z • ContinuousLinearMap.id ℝ ℝ
  have hA : MemLp A ⊤ μ := compact_memLp_top U hK hUK
    ((tracefreeChart_coefficients_contDiffOn g p).1.continuousOn.mono hKt)
  have hB j : MemLp (B j) ⊤ μ := by
    apply compact_memLp_top U hK hUK
    apply continuousOn_finsetSum
    intro k _
    exact (((tracefreeChart_coefficients_contDiffOn g p).2.1 i j k).continuousOn.mono hKt).smul
      continuousOn_const
  have hZ j : MemLp (Z j) ⊤ μ := compact_memLp_top U hK hUK
    ((((tracefreeChart_coefficients_contDiffOn g p).2.2.1 i j).continuousOn.mono hKt).smul
      continuousOn_const)
  let P := (applyField A hA).comp (G i)
  let R₁ := fun j ↦ (applyField (B j) (hB j)).comp (G j)
  let R₂ := fun j ↦ (applyField (Z j) (hZ j)).comp (u j)
  let R := (∑ j, R₁ j) + ∑ j, R₂ j
  refine ⟨P, R, fun S ↦ applyField_coe A hA (G i S), ?_⟩
  intro S
  have hR : R S = (∑ j, R₁ j S) + ∑ j, R₂ j S := by simp only [R, add_apply, sum_apply]
  rw [hR]
  filter_upwards [Lp.coeFn_add (∑ j, R₁ j S) (∑ j, R₂ j S),
    coe_sum_L2 (fun j ↦ R₁ j S), coe_sum_L2 (fun j ↦ R₂ j S),
    ae_all_iff.mpr (fun j ↦ applyField_coe (B j) (hB j) (G j S)),
    ae_all_iff.mpr (fun j ↦ applyField_coe (Z j) (hZ j) (u j S))]
    with z hz h₁ h₂ hBz hZz
  rw [hz]
  simp only [Pi.add_apply, h₁, h₂, chartLower]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    change applyField (B j) (hB j) (G j S) z = _
    rw [hBz j]
    simp only [B, sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_comm (stdOrthonormalBasis ℝ Plane _)]
  · apply Finset.sum_congr rfl
    intro j _
    exact hZz j

set_option maxHeartbeats 800000 in
private theorem chart_energy_continuous (g : SmoothMetric M) (p : M)
    (U : TopologicalSpace.Opens Plane) (K : Set Plane)
    (hK : IsCompact K) (hUK : (U : Set Plane) ⊆ K)
    (hKt : K ⊆ (extChartAt model p).target)
    (u : Fin 2 → TracefreeH1 g →L[ℝ] Lp ℝ 2 (volume.restrict U))
    (G : Fin 2 → TracefreeH1 g →L[ℝ] Lp Plane 2 (volume.restrict U))
    (i : Fin 2) (ψ : TestFunction U ℝ ⊤) :
    let dψ := fun z ↦ (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) z)
    (∀ S, Integrable (fun z ↦ inner ℝ (tracefreeChartPrincipal g p z (G i S z)) (dψ z))
      (volume.restrict U)) ∧
    (∀ S, Integrable (fun z ↦ chartLower g p i (fun j ↦ u j S) (fun j ↦ G j S) z * ψ z)
      (volume.restrict U)) ∧
    Continuous (fun S ↦ ∫ z in U,
      inner ℝ (tracefreeChartPrincipal g p z (G i S z)) (dψ z) -
        chartLower g p i (fun j ↦ u j S) (fun j ↦ G j S) z * ψ z) := by
  dsimp only
  let dψ := fun z ↦ (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) z)
  have ht : MemLp (ψ : Plane → ℝ) 2 (volume.restrict U) :=
    (ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).restrict U
  have hdcont : Continuous dψ := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (ψ.contDiff.continuous_fderiv (by simp))
  have hdcompact : HasCompactSupport dψ := (ψ.hasCompactSupport.fderiv ℝ).comp_left
    (g := (InnerProductSpace.toDual ℝ Plane).symm) (by simp)
  have hd : MemLp dψ 2 (volume.restrict U) :=
    (hdcont.memLp_of_hasCompactSupport hdcompact).restrict U
  obtain ⟨P, R, hP, hR⟩ := chart_energy_maps g p U K hK hUK hKt u G i
  have hpi S : Integrable (fun z ↦ inner ℝ (tracefreeChartPrincipal g p z (G i S z)) (dψ z))
      (volume.restrict U) := by
    apply (pairL2_integrable dψ hd (P S)).congr
    filter_upwards [hP S] with z hz
    rw [hz]
  have hri S : Integrable (fun z ↦ chartLower g p i (fun j ↦ u j S) (fun j ↦ G j S) z * ψ z)
      (volume.restrict U) := by
    apply (pairL2_integrable (ψ : Plane → ℝ) ht (R S)).congr
    filter_upwards [hR S] with z hz
    rw [hz, Real.inner_apply, mul_comm]
  refine ⟨hpi, hri, ?_⟩
  have he S : (pairL2 dψ hd (P S) - pairL2 (ψ : Plane → ℝ) ht (R S)) =
      ∫ z in U, inner ℝ (tracefreeChartPrincipal g p z (G i S z)) (dψ z) -
        chartLower g p i (fun j ↦ u j S) (fun j ↦ G j S) z * ψ z := by
    rw [pairL2_apply, pairL2_apply, integral_sub (hpi S) (hri S)]
    congr 1
    · apply integral_congr_ae
      filter_upwards [hP S] with z hz
      rw [hz]
    · apply integral_congr_ae
      filter_upwards [hR S] with z hz
      rw [hz, Real.inner_apply, mul_comm]
  exact (((pairL2 dψ hd).continuous.comp P.continuous).sub
    ((pairL2 (ψ : Plane → ℝ) ht).continuous.comp R.continuous)).congr he

private theorem native_frame_equation (g : SmoothMetric M) (p : M)
    (U : TopologicalSpace.Opens Plane) (K : Set Plane)
    (hK : IsCompact K) (hUK : (U : Set Plane) ⊆ K)
    (hKt : K ⊆ (extChartAt model p).target)
    (u : Fin 2 → TracefreeH1 g →L[ℝ] Lp ℝ 2 (volume.restrict U))
    (G : Fin 2 → TracefreeH1 g →L[ℝ] Lp Plane 2 (volume.restrict U))
    (hu : ∀ W i, u i (tracefreeSmoothToCompletion g .h1 W) =ᵐ[volume.restrict U]
      TracefreeDualChartContract.smoothComponent g p W i)
    (hG : ∀ W i, G i (tracefreeSmoothToCompletion g .h1 W) =ᵐ[volume.restrict U]
      TracefreeDualChartContract.smoothGradient g p W i)
    (S : TracefreeH1 g) (φ : TracefreeSmooth g)
    (hdual : ∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g S (tracefreeSmoothToCompletion g .h1 V) =
        ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g)
    (i : Fin 2) (ψ : TestFunction U ℝ ⊤) :
    (∫ z in U, inner ℝ (tracefreeChartPrincipal g p z (G i S z))
      ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) z))) =
    ∫ z in U, (tracefreeChartForcing g p φ i z +
      ∑ j, ∑ k, tracefreeChartFirstOrder g p i j k z *
        inner ℝ (G j S z) (stdOrthonormalBasis ℝ Plane k) +
      ∑ j, tracefreeChartZerothOrder g p i j z * u j S z) * ψ z := by
  have hUt := hUK.trans hKt
  obtain ⟨V, _, hform, hforce⟩ := tracefreeSmooth_frame_local_form g p U hUt i ψ
  obtain ⟨hpi, hri, hcont⟩ := chart_energy_continuous g p U K hK hUK hKt u G i ψ
  have he : tracefreeH1DivergenceForm g S (tracefreeSmoothToCompletion g .h1 V) =
      ∫ z in U, inner ℝ (tracefreeChartPrincipal g p z (G i S z))
        ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) z)) -
          chartLower g p i (fun j ↦ u j S) (fun j ↦ G j S) z * ψ z := by
    refine (tracefreeSmoothToCompletion_denseRange g .h1).induction_on S
      (isClosed_eq ((tracefreeH1DivergenceForm g).flip
        (tracefreeSmoothToCompletion g .h1 V)).continuous hcont) ?_
    intro W
    rw [hform W]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (hu W), ae_all_iff.mpr (hG W)] with z huz hGz
    simp only [chartLower, huz, hGz]
  have hf : Integrable (fun z ↦ tracefreeChartForcing g p φ i z * ψ z) (volume.restrict U) := by
    have hs : tsupport (fun z ↦ tracefreeChartForcing g p φ i z * ψ z) ⊆
        tsupport (ψ : Plane → ℝ) := tsupport_mul_subset_right
    have hc : Continuous (fun z ↦ tracefreeChartForcing g p φ i z * ψ z) :=
      ((((tracefreeChart_coefficients_contDiffOn g p).2.2.2 φ i).continuousOn.mono hUt).mul
        ψ.contDiff.continuous.continuousOn).continuous_of_tsupport_subset U.isOpen
          (hs.trans ψ.tsupport_subset)
    exact (hc.integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left).restrict
  rw [hdual V, hforce φ, integral_sub (hpi S) (hri S)] at he
  calc
    _ = (∫ z in U, tracefreeChartForcing g p φ i z * ψ z) +
        ∫ z in U, chartLower g p i (fun j ↦ u j S) (fun j ↦ G j S) z * ψ z := by linarith
    _ = _ := by
      rw [← integral_add hf (hri S)]
      apply integral_congr_ae
      exact ae_of_all _ fun z ↦ by unfold chartLower; ring

private theorem native_local_system (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (K : Set Plane)
    (hK : IsCompact K) (hUK : (U : Set Plane) ⊆ K)
    (hKt : K ⊆ (extChartAt model p).target)
    (hχ : ∀ z ∈ U, (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm z)] fun _ ↦ (1 : ℝ))
    (S : TracefreeH1 g) (φ : TracefreeSmooth g)
    (hdual : ∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g S (tracefreeSmoothToCompletion g .h1 V) =
        ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g) :
    TracefreeDualChartContract.LocalWeakSystem g p χ hs U S φ := by
  obtain ⟨u, G, hu, hG, hw, hC, hN, hsu, hsG⟩ :=
    tracefreeH1_frame_components g p χ hs U K hK hUK hKt hχ
  dsimp only [TracefreeDualChartContract.LocalWeakSystem]
  refine ⟨fun i ↦ (memLp_congr_ae (hu S i)).mp (Lp.memLp (u i S)),
    fun i ↦ (memLp_congr_ae (hG S i)).mp (Lp.memLp (G i S)), ?_, ?_, ?_, ?_⟩
  · intro i v ψ
    convert hw S i v ψ using 1
    · apply integral_congr_ae
      filter_upwards [hu S i] with z hz
      rw [hz]
    · congr 1
      apply integral_congr_ae
      filter_upwards [hG S i] with z hz
      rw [hz]
  · intro i ψ
    convert native_frame_equation g p U K hK hUK hKt u G hsu hsG S φ hdual i ψ using 1
    · apply integral_congr_ae
      filter_upwards [hG S i] with z hz
      rw [hz]
    · apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (hu S), ae_all_iff.mpr (hG S)] with z huz hGz
      simp only [huz, hGz]
  · filter_upwards [hC S, ae_all_iff.mpr (hu S)] with z hcz huz
    simpa only [huz] using hcz
  · filter_upwards [hN S, ae_all_iff.mpr (hu S), ae_all_iff.mpr (hG S)] with z hnz huz hGz
    simpa only [huz, hGz] using hnz

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem exists_chart_cutoff_ball (p : M) :
    ∃ (χ : C^∞⟮model, M; ℝ⟯) (r : ℝ), 0 < r ∧
      tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source ∧
      closedBall (extChartAt model p p) (2 * r) ⊆ (extChartAt model p).target ∧
      ∀ z ∈ ball (extChartAt model p p) (2 * r),
        (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm z)] fun _ ↦ (1 : ℝ) := by
  let e := extChartAt model p
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := model) p).mem_nhds (mem_extChartAt_target p))
  let η : ContDiffBump (e p) := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  have hηs : tsupport (η : Plane → ℝ) ⊆ e.target := by
    rw [η.tsupport_eq]
    exact (closedBall_subset_closedBall (by dsimp [η]; linarith)).trans hball
  obtain ⟨hχ, _, hχs⟩ := contMDiff_hasCompactSupport_chartScalarExtension p η
    η.contDiff η.hasCompactSupport hηs
  let χ : C^∞⟮model, M; ℝ⟯ := ⟨chartScalarExtension p η, hχ⟩
  refine ⟨χ, R / 4, by positivity, hχs, ?_, ?_⟩
  · exact (closedBall_subset_closedBall (by linarith)).trans hball
  · intro z hz
    have hzt : z ∈ e.target := hball
      ((closedBall_subset_closedBall (by linarith)) (ball_subset_closedBall hz))
    have hxs := e.map_target hzt
    have hcont : ContinuousAt e (e.symm z) :=
      (continuousOn_extChartAt (I := model) p).continuousAt
        ((isOpen_extChartAt_source (I := model) p).mem_nhds hxs)
    have hballz : ball (e p) (R / 2) ∈ 𝓝 z := by
      apply isOpen_ball.mem_nhds
      simpa only [show 2 * (R / 4) = R / 2 by ring] using hz
    have hpre : ∀ᶠ x in 𝓝 (e.symm z), e x ∈ ball (e p) (R / 2) := by
      apply hcont.tendsto.eventually
      change ball (e p) (R / 2) ∈ 𝓝 (e (e.symm z))
      rwa [e.right_inv hzt]
    have hnear : ∀ᶠ x in 𝓝 (e.symm z), x ∈ e.source ∧ e x ∈ ball (e p) (R / 2) := by
      filter_upwards [(isOpen_extChartAt_source (I := model) p).mem_nhds hxs, hpre] with x hx hy
      exact ⟨hx, hy⟩
    filter_upwards [hnear] with x hx
    change e.source.indicator (η ∘ e) x = 1
    rw [indicator_of_mem hx.1]
    exact η.one_of_mem_closedBall (ball_subset_closedBall hx.2)

/-- The original native mass-dual equation has the scalar-principal weak system
in the actual local tracefree frame. The cutoff, chart radius and uniform
ellipticity constants depend only on the fixed geometry; the literal components
and weak gradients reconstruct both native mass and Levi-Civita derivative. -/
theorem tracefree_massDual_local_weak_system (g : SmoothMetric M) (p : M) :
    TracefreeDualChartContract.MassDualLocalContract g p := by
  obtain ⟨χ, r, hr, hs, hball, hχ⟩ := exists_chart_cutoff_ball p
  refine ⟨χ, r, hr, hs, hball, hχ,
    tracefreeChartPrincipal_uniformElliptic g p (isCompact_closedBall _ _) hball, ?_⟩
  intro S φ hdual
  exact native_local_system g p χ hs
    ⟨Metric.ball (extChartAt model p p) (2 * r), Metric.isOpen_ball⟩
    (Metric.closedBall (extChartAt model p p) (2 * r))
    (isCompact_closedBall _ _) Metric.ball_subset_closedBall hball hχ S φ hdual

end CriticalPoint
