module

public import CriticalPoint.Spectral.TracefreeH1
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import CriticalPoint.Analysis.TracefreeFiniteAtlas
import CriticalPoint.Analysis.FiniteDimWeakH1Compactness
import Mathlib.Topology.Sequences

/-!
# Compactness of the native tracefree H1 mass map

For every smooth metric on a compact Hausdorff smooth Borel surface,
`isCompactOperator_tracefreeH1Mass` proves compactness of the original mass map
from the native tracefree tensor H1 completion into its native mass completion.
The bounded-sequence corollary gives an actual mass limit and a strictly
increasing subsequence. No measurable bundle realization or extra compactness
hypothesis is required; the manifold, metric, Levi-Civita derivative, Riemannian
volume, and completed geometric pairings remain those of `TracefreeH1`.

For each genuine chart cutoff, the completed mass localization has weak
derivative equal to the sum of the localized Levi-Civita derivative and the
cutoff/Christoffel correction. All three maps are continuous and retain the same
compact support. Their operator norms bound the local L2 norms on every bounded
native H1 sequence, so finite-dimensional weak H1 Rellich gives a local Cauchy
subsequence. Successive extraction over the finite smooth chart partition makes
every localized mass sequence Cauchy. The atlas lower bound controls the square
of the native mass distance by a finite sum of squared local distances.
Completeness gives a native mass limit. This sequential precompactness makes the
unit-ball image totally bounded, and its compact closure proves the result.

Source: Gu–Yau, `critical-points.pdf`, the strong L2 extraction in Proposition 4.3
for the H1-bounded tensors supplied by Theorem 3.6.
-/

public section

open MeasureTheory Set Metric Filter
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

attribute [local instance] finiteAtlasEndNormed finiteAtlasEndSpace
  finiteAtlasDerivativeEndNormed finiteAtlasDerivativeEndSpace

private theorem bounded_clm_eLpNorm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] Lp F 2 (volume : Measure Plane)) {z : E} {B : ℝ}
    (hz : ‖z‖ ≤ B) : eLpNorm (L z) 2 volume ≤ ENNReal.ofReal (‖L‖ * B) := by
  rw [← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    ((L.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg L)))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private theorem chart_mass_subseq (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (z : ℕ → TracefreeH1 g) {B : ℝ} (hz : ∀ n, ‖z n‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq
      (fun n ↦ tracefreeMassChart g p χ hs (tracefreeH1Mass g (z (φ n)))) := by
  let L := (tracefreeMassChart g p χ hs).comp (tracefreeH1Mass g)
  let N := (tracefreeDerivativeChart g p χ hs).comp (tracefreeH1Derivative g)
  let R := (tracefreeMassChartCorrection g p χ hs).comp (tracefreeH1Mass g)
  let D := N + R
  let K := (extChartAt model p) '' tsupport (χ : M → ℝ)
  have hK : IsCompact K :=
    (HasCompactSupport.of_compactSpace χ).image_of_continuousOn
      ((continuousOn_extChartAt (I := model) p).mono hs)
  have hDs (n : ℕ) : ∀ᵐ x ∂volume, x ∉ K → D (z n) x = 0 := by
    filter_upwards [Lp.coeFn_add (N (z n)) (R (z n)),
      tracefreeDerivativeChart_ae_eq_zero_off g p χ hs (tracefreeH1Derivative g (z n)),
      tracefreeMassChartCorrection_ae_eq_zero_off g p χ hs (tracefreeH1Mass g (z n))]
      with x hadd hN hR hx
    change (N (z n) + R (z n)) x = 0
    rw [hadd]
    change tracefreeDerivativeChart g p χ hs (tracefreeH1Derivative g (z n)) x +
      tracefreeMassChartCorrection g p χ hs (tracefreeH1Mass g (z n)) x = 0
    rw [hN hx, hR hx, add_zero]
  have hgrad (n : ℕ) (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (v : Plane)
      (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
      (∫ x, ell (L (z n) x) * fderiv ℝ (ψ : Plane → ℝ) x v) =
        -(∫ x, ell (D (z n) x v) * ψ x) := by
    dsimp only [L, ContinuousLinearMap.comp_apply]
    rw [tracefreeH1Chart_weakDerivative_functional g p χ hs (z n) ell v ψ]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (N (z n)) (R (z n))] with x hx
    change ell ((N (z n) x + R (z n) x) v) * ψ x =
      ell ((N (z n) + R (z n)) x v) * ψ x
    rw [hx]
    rfl
  obtain ⟨u, hu, φ, hφ, hlim⟩ := exists_subseq_tendsto_L2_of_finiteDim_weak_derivative hK
    (fun n ↦ (L (z n) : Plane → (Plane →L[ℝ] Plane)))
    (fun n ↦ (D (z n) : Plane → (Plane →L[ℝ] (Plane →L[ℝ] Plane))))
    (A := ENNReal.ofReal (‖L‖ * B)) (B := ENNReal.ofReal (‖D‖ * B))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (fun n ↦ Lp.memLp (L (z n))) (fun n ↦ Lp.memLp (D (z n)))
    (fun n ↦ tracefreeMassChart_ae_eq_zero_off g p χ hs (tracefreeH1Mass g (z n)))
    hDs hgrad (fun n ↦ bounded_clm_eLpNorm L (hz n))
    (fun n ↦ bounded_clm_eLpNorm D (hz n))
  exact ⟨φ, hφ, ((Lp.tendsto_Lp_iff_tendsto_eLpNorm
    (fun n ↦ L (z (φ n))) u hu).2 hlim).cauchySeq⟩

private theorem finite_chart_subseq {E : Type*} [UniformSpace E]
    {k : ℕ} (f : Fin k → ℕ → E)
    (h : ∀ i (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ CauchySeq (fun n ↦ f i (φ (ψ n)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, CauchySeq (fun n ↦ f i (φ n)) := by
  induction k with
  | zero => exact ⟨id, strictMono_id, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨φ, hφ, hc⟩ := ih (fun i ↦ f i.castSucc) (fun i ↦ h i.castSucc)
    obtain ⟨ψ, hψ, hlast⟩ := h (Fin.last k) φ hφ
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    intro i
    exact Fin.lastCases hlast (fun j ↦ (hc j).comp_tendsto hψ.tendsto_atTop) i

private theorem mass_cauchy_of_charts (g : SmoothMetric M) {k : ℕ}
    (L : Fin k → TracefreeCompletion g .mass →L[ℝ]
      Lp (Plane →L[ℝ] Plane) 2 (volume : Measure Plane)) (C : ℝ)
    (hlower : ∀ a, ‖a‖ ^ 2 ≤ C * ∑ i, ‖L i a‖ ^ 2)
    (u : ℕ → TracefreeCompletion g .mass)
    (hu : ∀ i, CauchySeq (fun n ↦ L i (u n))) : CauchySeq u := by
  have hmajor : Tendsto
      (fun mn : ℕ × ℕ ↦ C * ∑ i, dist (L i (u mn.1)) (L i (u mn.2)) ^ 2)
      atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ ↦
        (cauchySeq_iff_tendsto_dist_atTop_0.1 (hu i)).pow 2)).const_mul C
  have hsq : Tendsto (fun mn : ℕ × ℕ ↦ dist (u mn.1) (u mn.2) ^ 2)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
      (fun _ ↦ sq_nonneg _) (fun mn ↦ ?_)
    simpa only [dist_eq_norm, map_sub] using hlower (u mn.1 - u mn.2)
  apply cauchySeq_iff_tendsto_dist_atTop_0.2
  simpa only [Real.sqrt_sq (dist_nonneg), Real.sqrt_zero] using hsq.sqrt

private theorem mass_subseq (g : SmoothMetric M) (z : ℕ → TracefreeH1 g)
    {B : ℝ} (hz : ∀ n, ‖z n‖ ≤ B) :
    ∃ a : TracefreeCompletion g .mass, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun n ↦ tracefreeH1Mass g (z (φ n))) atTop (𝓝 a) := by
  obtain ⟨k, p, χ, hs, C, _, _, _, _, hlower, _⟩ :=
    exists_tracefree_finiteAtlas_lowerBounds g
  let L := fun i ↦ tracefreeMassChart g (p i) (χ i) (hs i)
  obtain ⟨φ, hφ, hc⟩ := finite_chart_subseq
    (fun i n ↦ L i (tracefreeH1Mass g (z n))) (fun i ψ _ ↦
      chart_mass_subseq g (p i) (χ i) (hs i) (fun n ↦ z (ψ n)) (fun n ↦ hz (ψ n)))
  have hcMass : CauchySeq (fun n ↦ tracefreeH1Mass g (z (φ n))) :=
    mass_cauchy_of_charts g L C hlower _ hc
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcMass
  exact ⟨a, φ, hφ, ha⟩

private theorem mass_image_totallyBounded (g : SmoothMetric M) :
    TotallyBounded (tracefreeH1Mass g '' closedBall 0 1) := by
  intro V hV
  by_contra! hn
  obtain ⟨u, hu, hsep⟩ : ∃ u : ℕ → TracefreeCompletion g .mass,
      (∀ n, u n ∈ tracefreeH1Mass g '' closedBall 0 1) ∧
      ∀ n m, m < n → u m ∉ UniformSpace.ball (u n) V := by
    simp only [not_subset, mem_iUnion₂, not_exists, exists_prop] at hn
    simpa only [forall_and, forall_mem_image, not_and] using!
      seq_of_forall_finite_exists hn
  choose z hz hzu using hu
  have hnorm (n : ℕ) : ‖z n‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using hz n
  obtain ⟨a, φ, hφ, hlim⟩ := mass_subseq g z hnorm
  have hlim' : Tendsto (u ∘ φ) atTop (𝓝 a) := by
    simpa only [hzu, Function.comp_def] using hlim
  obtain ⟨N, hN⟩ : ∃ N, ∀ p q, p ≥ N → q ≥ N → (u (φ p), u (φ q)) ∈ V :=
    hlim'.cauchySeq.mem_entourage hV
  exact hsep (φ (N + 1)) (φ N) (hφ (Nat.lt_add_one N))
    (hN (N + 1) N N.le_succ le_rfl)

/-- The canonical mass map from the genuine tracefree tensor H1 completion is compact. -/
theorem isCompactOperator_tracefreeH1Mass (g : SmoothMetric M) :
    IsCompactOperator (tracefreeH1Mass g) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (tracefreeH1Mass g).toLinearMap (show (0 : ℝ) < 1 by norm_num)).2
  exact (mass_image_totallyBounded g).closure.isCompact_of_isClosed isClosed_closure

/-- Every bounded native tracefree H1 sequence has a subsequence whose original
mass images converge in the native mass completion. -/
theorem exists_subseq_tendsto_tracefreeH1Mass_of_bounded (g : SmoothMetric M)
    (z : ℕ → TracefreeH1 g) {B : ℝ} (hz : ∀ n, ‖z n‖ ≤ B) :
    ∃ a : TracefreeCompletion g .mass, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun n ↦ tracefreeH1Mass g (z (φ n))) atTop (𝓝 a) :=
  mass_subseq g z hz

end CriticalPoint
