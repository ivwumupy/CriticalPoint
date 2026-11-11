module

public import CriticalPoint.Asymptotics.ProjectionLimitOfCorrection
import CriticalPoint.Asymptotics.OriginalTensorCorrection
import CriticalPoint.Analysis.TracefreeFiniteAtlas

/-!
# Actual projection limits of the original bounded-critical sequence

For the original smooth metric on a connected compact Hausdorff smooth Borel
surface, a bounded-critical-point sequence yields a normalized divergent
eigenfunction sequence, its measurable L12 logarithmic-energy limit, and one
native tensor mass limit. The scalar convergence holds in L1 and L3, and every
supported chart localization retains a genuine L3/2 weak gradient and the
integer-sublevel truncated-energy bound. On each relatively compact cutoff-one
patch the literal chart mass field A has an L2 weak derivative, the original
weighted tensors converge to A in L3/2, and the original gradient projections
converge in L3 to C = (1 + V²) A + id/2. This C belongs almost everywhere to the
projection fiber of the actual metric.

First construct the scalar limit from the original sequence. Choose the genuine
uniformly H1-bounded tensor corrections, whose cutoff mass errors are bounded by
C/sqrt(lam). Eigenvalue divergence makes all those errors vanish. The proved
correction-to-limit theorem then supplies one common tensor subsequence and
all local tensor conclusions. Reindex the normalized eigenfunctions and scalar
convergence by that subsequence, keeping the same scalar limit, its weak
gradients and truncated energy. No correction or limiting assertion is assumed.
All charts, metric instances, Levi-Civita operators and Riemannian volume remain
the production constructions.

Source: Gu–Yau, `critical-points.pdf`, Proposition 4.3, pp. 13–14, with the scalar
data of Propositions 4.1–4.2. These fixed exponents are the original-data input
for the two balance identities; the paper's all-exponent extension is separate.
-/

public section

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

attribute [local instance] finiteAtlasEndNormed finiteAtlasEndSpace
  finiteAtlasDerivativeEndNormed finiteAtlasDerivativeEndSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- The original bounded-critical sequence has compatible scalar and projection
limits on one normalized divergent sequence, with actual local weak derivatives. -/
theorem exists_original_projection_limit (g : SmoothMetric M)
    (hseq : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      HasBoundedCriticalSequence (M := M)) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
    ∃ (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ) (v : M → ℝ)
      (a : TracefreeCompletion g .mass),
      Tendsto lam atTop atTop ∧
      (∀ n, 1 ≤ lam n ∧ IsEigenfunction (u n) (lam n) ∧
        IsMorse (u n) ∧ ZeroIsRegular (u n) ∧
        (criticalSet (u n)).encard ≤ N ∧
        Integrable (fun x ↦ Real.log (energy (lam n) (u n x) (gradient (u n) x)))
          (riemannianVolume g) ∧
        (∫ x, Real.log (energy (lam n) (u n x) (gradient (u n) x))
          ∂riemannianVolume g) = 0) ∧
      Measurable v ∧ MemLp v 12 (riemannianVolume g) ∧
      Tendsto (fun n ↦ eLpNorm ((fun x ↦ Real.log
        (energy (lam n) (u n x) (gradient (u n) x))) - v) 1
        (riemannianVolume g)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm ((fun x ↦ Real.log
        (energy (lam n) (u n x) (gradient (u n) x))) - v) 3
        (riemannianVolume g)) atTop (𝓝 0) ∧
      (∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ χ →
        tsupport χ ⊆ (extChartAt model p).source →
        MemLp (chartScalarLocalization p (fun x ↦ χ x * v x)) (3 / 2) volume ∧
        ∃ G : Plane → Plane, MemLp G (3 / 2) volume ∧
          (∀ (d : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
            (∫ z, chartScalarLocalization p (fun x ↦ χ x * v x) z *
              fderiv ℝ (ψ : Plane → ℝ) z d) = -(∫ z, inner ℝ (G z) d * ψ z)) ∧
          ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ, 0 < m →
            IntegrableOn (fun z ↦ ‖G z‖ ^ 2)
              {z | |chartScalarLocalization p (fun x ↦ χ x * v x) z| < (m : ℝ)} volume ∧
            (∫ z in {z | |chartScalarLocalization p (fun x ↦ χ x * v x) z| < (m : ℝ)},
              ‖G z‖ ^ 2) ≤ D * (m : ℝ)) ∧
      ∀ (p : M) (χ : C^∞⟮model, M; ℝ⟯)
        (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
        (Ω : TopologicalSpace.Opens Plane),
        IsCompact (closure (Ω : Set Plane)) →
        closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
        (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
      let V := chartScalarLocalization p (fun x ↦ χ x * v x)
      let A : Plane → Plane →L[ℝ] Plane := tracefreeMassChart g p χ hs a
      let C : Plane → Plane →L[ℝ] Plane := fun z ↦
        (1 + V z ^ 2) • A z + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane
      ∃ K : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane,
        MemLp K 2 volume ∧
        (∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (d : Plane)
          (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
          (∫ z, ell (A z) * fderiv ℝ (ψ : Plane → ℝ) z d) =
            -(∫ z, ell (K z d) * ψ z)) ∧
        MemLp C 3 (volume.restrict (Ω : Set Plane)) ∧
        Tendsto (fun n ↦ eLpNorm
          (endomorphismCoordinate p (weightedAuxiliaryTensor (u n) (lam n)) - A)
          (3 / 2) (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm
          (endomorphismCoordinate p (gradientProjection (u n)) - C)
          3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) ∧
        (∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z) := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨N, u, lam, v, hlam, hdata, hvm, hv12, hv1, hv3, hscalar⟩ :=
    exists_original_logEnergy_limit g hseq
  have hnormalized (n : ℕ) : 1 ≤ lam n ∧ IsEigenfunction (u n) (lam n) ∧
      IsMorse (u n) ∧ ZeroIsRegular (u n) ∧ (criticalSet (u n)).encard ≤ N ∧
      (∫ x, Real.log (energy (lam n) (u n x) (gradient (u n) x))
        ∂riemannianVolume g) = 0 :=
    ⟨(hdata n).1, (hdata n).2.1, (hdata n).2.2.1, (hdata n).2.2.2.1,
      (hdata n).2.2.2.2.1, (hdata n).2.2.2.2.2.2⟩
  obtain ⟨H, _hH, D, _hD, hcorr⟩ := exists_original_weightedAuxiliary_correction g N
  choose B hB _hBV herr using fun n ↦ hcorr (u n) (lam n) (hnormalized n).2.1
    (hnormalized n).1 (hnormalized n).2.2.1 (hnormalized n).2.2.2.1
    (hnormalized n).2.2.2.2.1
  have hdecay (p : M) (χ : C^∞⟮model, M; ℝ⟯)
      (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
      Tendsto (fun n ↦ eLpNorm (tracefreeMassChart g p χ hs
        (tracefreeSmoothToCompletion g .mass
          (weightedAuxiliaryTracefree g (u n) (lam n) (hnormalized n).2.1
            (lt_of_lt_of_le zero_lt_one (hnormalized n).1) (hnormalized n).2.2.2.1) -
          tracefreeH1Mass g (B n))) (3 / 2) volume) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n ↦ D p χ hs / Real.sqrt (lam n)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, Pi.inv_apply, mul_zero] using
        (Real.tendsto_sqrt_atTop.comp hlam).inv_tendsto_atTop.const_mul (D p χ hs)
    have hENN : Tendsto (fun n ↦ ENNReal.ofReal (D p χ hs / Real.sqrt (lam n)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hENN
      (fun _ ↦ bot_le) (fun n ↦ herr n p χ hs)
  obtain ⟨σ, hσ, a, _ha, htensor⟩ := exists_projection_limit_of_correction g
    N u lam hlam hnormalized v hvm hv12 hv3 B H hB hdecay
  exact ⟨N, fun n ↦ u (σ n), fun n ↦ lam (σ n), v, a,
    hlam.comp hσ.tendsto_atTop, fun n ↦ hdata (σ n), hvm, hv12,
    hv1.comp hσ.tendsto_atTop, hv3.comp hσ.tendsto_atTop, hscalar, htensor⟩

end CriticalPoint
