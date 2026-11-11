module

public import CriticalPoint.Spectral.TracefreeH1
import CriticalPoint.Analysis.TracefreeDualChartEquation
import CriticalPoint.Analysis.LocalEllipticSystemGradientBound
import CriticalPoint.Analysis.LocalPointBound
import CriticalPoint.Geometry.TracefreeFrameDivergenceBound
import CriticalPoint.Analysis.TracefreeFrameForcingBound
import CriticalPoint.Analysis.TracefreePairingRegularity
import Mathlib.Tactic

/-!
# Uniform divergence control for smooth tracefree mass-dual solutions

Fix a smooth metric on the original compact Hausdorff smooth Borel surface.
One positive metric-dependent constant bounds the pointwise norm of the actual
Levi-Civita divergence of every smooth symmetric tracefree tensor S satisfying
the divergence-plus-mass dual equation against every smooth tracefree test.
The right-hand side is the genuine Hilbert–Schmidt L3 norm of its smooth forcing
for Riemannian volume. The constant is chosen before both S and the forcing.

Testing the dual equation at S, native H1 coercivity and Cauchy–Schwarz bound
its H1 norm by the forcing's native mass norm. The exact scalar L2 norm of the
Hilbert–Schmidt length and finite Riemannian volume bound that norm by L3.
On each true chart, the proved native frame maps control the actual smooth
components and their gradients in L2. Their almost-everywhere identifications
transfer the genuine scalar-principal dual system to those smooth components.
The uniform planar system estimate and elementary L2-to-value estimate give
their C1 bound. The proved frame divergence comparison then controls the original
tangent divergence. A finite neighborhood cover makes the constant uniform on M.

All metric instances, tangent endomorphisms, native completions, local frames,
Levi-Civita operators and volume measures are the production constructions.
This a priori theorem assumes a smooth solution; smooth dual existence is a
separate result. Source: Gu–Yau, `critical-points.pdf`, Theorem 3.6, p. 11,
the divergence estimate following (3.4), specialized here to p′ = 3. The full
all-exponent tensor correction is assembled separately.
-/

public section

open Bundle MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance dualGradientEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance dualGradientEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance dualGradientJetNormed : NormedAddCommGroup (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance dualGradientJetSpace : NormedSpace ℝ (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

private abbrev forcingNorm (g : SmoothMetric M) (φ : TracefreeSmooth g) : ℝ :=
  (eLpNorm (fun x ↦ Real.sqrt (tracefreeMassIntegrand g φ φ x))
    3 (riemannianVolume g)).toReal

private theorem forcing_memLp (g : SmoothMetric M) (φ : TracefreeSmooth g) :
    MemLp (fun x ↦ Real.sqrt (tracefreeMassIntegrand g φ φ x)) 3 (riemannianVolume g) :=
  (tracefreeIntegrand_continuous g .mass φ φ).sqrt.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem mass_norm_le (g : SmoothMetric M) (φ : TracefreeSmooth g) :
    ‖tracefreeSmoothToCompletion g .mass φ‖ ≤
      (((riemannianVolume g) univ) ^ (1 / 6 : ℝ)).toReal * forcingNorm g φ := by
  have hm := forcing_memLp g φ
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 2) (q := 3) (by norm_num) hm.aestronglyMeasurable
  have he : 1 / (2 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal = (1 / 6 : ℝ) := by norm_num
  rw [he] at h
  have hn : eLpNorm (fun x ↦ Real.sqrt (tracefreeMassIntegrand g φ φ x))
      3 (riemannianVolume g) * ((riemannianVolume g) univ) ^ (1 / 6 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top hm.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
  have hreal := ENNReal.toReal_mono hn h
  have hn2 := eLpNorm_sqrt_tracefreeIntegrand g .mass φ
  change eLpNorm (fun x ↦ Real.sqrt (tracefreeMassIntegrand g φ φ x))
    2 (riemannianVolume g) = _ at hn2
  rw [hn2, ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_mul] at hreal
  have heq : ‖tracefreeSmoothToCompletion g .mass φ‖ =
      ‖(tracefreeSmoothPartEquiv g .mass).symm φ‖ :=
    UniformSpace.Completion.norm_coe _
  rw [heq]
  simpa only [forcingNorm, mul_comm] using hreal

private theorem dual_h1_bound (g : SmoothMetric M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S φ : TracefreeSmooth g),
      (∀ V : TracefreeSmooth g,
        tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
          (tracefreeSmoothToCompletion g .h1 V) =
          ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g) →
      ‖tracefreeSmoothToCompletion g .h1 S‖ ≤ C * forcingNorm g φ := by
  obtain ⟨c, hc, hcoer⟩ := tracefreeH1DivergenceForm_isCoercive g
  let D := 1 + ‖tracefreeH1Mass g‖
  let Q := (((riemannianVolume g) univ) ^ (1 / 6 : ℝ)).toReal
  have hD : 0 < D := by dsimp [D]; positivity
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  refine ⟨D / c * (Q + 1), by positivity, ?_⟩
  intro S φ hdual
  let s := tracefreeSmoothToCompletion g .h1 S
  let f := tracefreeSmoothToCompletion g .mass φ
  have he : tracefreeH1DivergenceForm g s s = inner ℝ f (tracefreeH1Mass g s) := by
    rw [hdual S, tracefreeH1ToComponent_smooth, tracefreeSmoothToCompletion_inner]
    rfl
  have henergy : tracefreeH1DivergenceForm g s s ≤ ‖f‖ * D * ‖s‖ := by
    rw [he]
    calc
      _ ≤ ‖f‖ * ‖tracefreeH1Mass g s‖ := real_inner_le_norm _ _
      _ ≤ ‖f‖ * (‖tracefreeH1Mass g‖ * ‖s‖) :=
        mul_le_mul_of_nonneg_left ((tracefreeH1Mass g).le_opNorm s) (norm_nonneg _)
      _ ≤ ‖f‖ * (D * ‖s‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (norm_nonneg _)
      _ = _ := by ring
  have hbase : ‖s‖ ≤ D / c * ‖f‖ := by
    by_cases hz : s = 0
    · simp only [hz, norm_zero]
      positivity
    · have hs : 0 < ‖s‖ := norm_pos_iff.mpr hz
      have hcan : c * ‖s‖ ≤ ‖f‖ * D :=
        (mul_le_mul_iff_left₀ hs).mp ((hcoer s).trans henergy)
      calc
        ‖s‖ ≤ ‖f‖ * D / c := (le_div_iff₀ hc).mpr (by linarith)
        _ = D / c * ‖f‖ := by ring
  have hfn : ‖f‖ ≤ (Q + 1) * forcingNorm g φ := by
    exact (mass_norm_le g φ).trans
      (mul_le_mul_of_nonneg_right (by linarith : Q ≤ Q + 1) ENNReal.toReal_nonneg)
  exact hbase.trans ((mul_le_mul_of_nonneg_left hfn (div_nonneg hD.le hc.le)).trans_eq
    (by ring))

private theorem chart_divergence_bound (g : SmoothMetric M) (p : M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (r C : ℝ), 0 < r ∧ 0 < C ∧
      ∀ (S φ : TracefreeSmooth g),
        (∀ V : TracefreeSmooth g,
          tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
            (tracefreeSmoothToCompletion g .h1 V) =
            ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g) →
        ∀ z ∈ ball (extChartAt model p p) r,
          ‖endomorphismDivergence S.1 ((extChartAt model p).symm z)‖ ≤
            C * (forcingNorm g φ + ‖tracefreeSmoothToCompletion g .h1 S‖) := by
  classical
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨χ, r, hr, hs, hball, hχ, ⟨c, _, hc, _, hell⟩, hsystem⟩ :=
    tracefree_massDual_local_weak_system g p
  let U : TopologicalSpace.Opens Plane := ⟨ball (extChartAt model p p) (2 * r), isOpen_ball⟩
  let K := closedBall (extChartAt model p p) (2 * r)
  have hUt : (U : Set Plane) ⊆ (extChartAt model p).target :=
    ball_subset_closedBall.trans hball
  obtain ⟨u, G, hu, hG, _, _, _, hsu, hsG⟩ := tracefreeH1_frame_components g p χ hs U K
    (isCompact_closedBall _ _) ball_subset_closedBall hball hχ
  obtain ⟨A, hA, hforce⟩ := exists_tracefreeChartForcing_L3_bound g p K
    (isCompact_closedBall _ _) hball
  obtain ⟨D, hD, hdiv⟩ := exists_tracefree_frame_divergence_bound g p K
    (isCompact_closedBall _ _) hball
  obtain ⟨hAs, hBs, hZs, hFs⟩ := tracefreeChart_coefficients_contDiffOn g p
  obtain ⟨P, hP, hgrad⟩ := local_elliptic_system_gradient_bound
    (by simp [Plane] : Module.finrank ℝ Plane = 2) hr (by linarith : r < 2 * r) hc
    (hAs.mono hUt) (fun i j k ↦ (hBs i j k).mono hUt)
    (fun i j ↦ (hZs i j).mono hUt)
    (fun z hz v ↦ (hell z (ball_subset_closedBall hz) v).1)
  obtain ⟨V, hV, hvalue⟩ := norm_le_L2_add_gradient_bound (extChartAt model p p) hr
  let H := (∑ i, ‖u i‖) + ∑ i, ‖G i‖
  let T := 2 * A + H + 1
  let J := P * T
  let B := V * (H + J) + J
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hJ : 0 < J := mul_pos hP hT
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨r, D * (2 * B), hr, by positivity, ?_⟩
  intro S φ hdual z hz
  let s := tracefreeSmoothToCompletion g .h1 S
  let us := TracefreeDualChartContract.smoothComponent g p S
  let gs := TracefreeDualChartContract.smoothGradient g p S
  let N := forcingNorm g φ
  let W := N + ‖s‖
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hW : 0 ≤ W := add_nonneg hN (norm_nonneg _)
  have hus i : ContDiffOn ℝ ∞ (us i) U :=
    (tracefreeChartComponent_contDiffOn g p S i).mono hUt
  have hu2 i : MemLp (us i) 2 (volume.restrict U) :=
    (Lp.memLp (u i s)).ae_eq (hsu S i)
  have hg2 i : MemLp (gs i) 2 (volume.restrict U) :=
    (Lp.memLp (G i s)).ae_eq (hsG S i)
  have huNorm i : (eLpNorm (us i) 2 (volume.restrict U)).toReal ≤ ‖u i‖ * ‖s‖ := by
    rw [← eLpNorm_congr_ae (hsu S i), ← Lp.norm_def]
    exact (u i).le_opNorm s
  have hgNorm i : (eLpNorm (gs i) 2 (volume.restrict U)).toReal ≤ ‖G i‖ * ‖s‖ := by
    rw [← eLpNorm_congr_ae (hsG S i), ← Lp.norm_def]
    exact (G i).le_opNorm s
  have hm : volume.restrict (U : Set Plane) ≤ volume.restrict K :=
    Measure.restrict_mono ball_subset_closedBall le_rfl
  have hf3 i : MemLp (tracefreeChartForcing g p φ i) 3 (volume.restrict U) :=
    ((hforce φ i).1).mono_measure hm
  have hfNorm i : (eLpNorm (tracefreeChartForcing g p φ i) 3
      (volume.restrict U)).toReal ≤ A * N := by
    have hb := (eLpNorm_mono_measure (tracefreeChartForcing g p φ i) hm).trans (hforce φ i).2
    have ht := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (forcing_memLp g φ).eLpNorm_ne_top) hb
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.le] using ht
  have hpde := (hsystem s φ hdual).2.2.2.1
  have hpdes (i : Fin 2) (ψ : TestFunction U ℝ ⊤) :
      (∫ x in U, inner ℝ (tracefreeChartPrincipal g p x (gs i x))
        (_root_.gradient (ψ : Plane → ℝ) x)) =
      ∫ x in U, (tracefreeChartForcing g p φ i x +
        ∑ j, ∑ k, tracefreeChartFirstOrder g p i j k x *
          inner ℝ (gs j x) (stdOrthonormalBasis ℝ Plane k) +
        ∑ j, tracefreeChartZerothOrder g p i j x * us j x) * ψ x := by
    have hue i := (hu s i).symm.trans (hsu S i)
    have hge i := (hG s i).symm.trans (hsG S i)
    convert hpde i ψ using 1
    · apply integral_congr_ae
      filter_upwards [hge i] with x hx
      rw [hx]
      rfl
    · apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hue, ae_all_iff.mpr hge] with x hux hgx
      simp only [hux, hgx]
      rfl
  have htot :
      (∑ j, (eLpNorm (tracefreeChartForcing g p φ j) 3 (volume.restrict U)).toReal) +
        (∑ j, (eLpNorm (us j) 2 (volume.restrict U)).toReal) +
        ∑ j, (eLpNorm (gs j) 2 (volume.restrict U)).toReal ≤ T * W := by
    have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hfNorm i)
    have hu' := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ huNorm i)
    have hg' := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hgNorm i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hf
    rw [← Finset.sum_mul] at hu' hg'
    calc
      _ ≤ (2 : ℝ) * (A * N) + (∑ i, ‖u i‖) * ‖s‖ + (∑ i, ‖G i‖) * ‖s‖ :=
        add_le_add (add_le_add hf hu') hg'
      _ = 2 * A * N + H * ‖s‖ := by dsimp [H]; ring
      _ ≤ T * W := by
        dsimp [T, W]
        nlinarith [mul_nonneg hA.le (norm_nonneg s), mul_nonneg hH hN]
  have hgradW (i : Fin 2) (x : Plane) (hx : x ∈ ball (extChartAt model p p) r) :
      ‖gs i x‖ ≤ J * W := by
    exact (hgrad hus (fun i ↦ (hFs φ i).mono hUt) hu2 hg2 hf3 hpdes i x hx).trans
      ((mul_le_mul_of_nonneg_left htot hP.le).trans_eq (by dsimp [J]; ring))
  have hsub : ball (extChartAt model p p) r ⊆ (U : Set Plane) :=
    ball_subset_ball (by linarith)
  have huSmall i : (eLpNorm (us i) 2
      (volume.restrict (ball (extChartAt model p p) r))).toReal ≤ H * W := by
    have hi : ‖u i‖ ≤ H := by
      have h := Finset.single_le_sum (f := fun i ↦ ‖u i‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have hng := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ norm_nonneg (G i))
      dsimp [H]
      linarith
    exact (ENNReal.toReal_mono (hu2 i).eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))).trans
      ((huNorm i).trans (mul_le_mul hi (by dsimp [W]; linarith) (norm_nonneg _) hH))
  have hvW (i : Fin 2) : ‖us i z‖ ≤ V * (H + J) * W := by
    have hv := hvalue (us i) (J * W) ((hus i).mono hsub |>.of_le (by simp))
      ((hu2 i).mono_measure (Measure.restrict_mono hsub le_rfl))
      (mul_nonneg hJ.le hW) (hgradW i) z hz
    calc
      _ ≤ V * ((eLpNorm (us i) 2
          (volume.restrict (ball (extChartAt model p p) r))).toReal + J * W) := hv
      _ ≤ V * (H * W + J * W) :=
        mul_le_mul_of_nonneg_left (add_le_add (huSmall i) le_rfl) hV.le
      _ = _ := by ring
  have hsum : (∑ i : Fin 2, (‖us i z‖ + ‖gs i z‖)) ≤ 2 * B * W := by
    calc
      _ ≤ ∑ _i : Fin 2, B * W := Finset.sum_le_sum fun i _ ↦ by
        have h := add_le_add (hvW i) (hgradW i z hz)
        exact h.trans_eq (by dsimp [B]; ring)
      _ = _ := by simp [mul_assoc]
  exact (hdiv S z (ball_subset_closedBall (hsub hz))).trans
    ((mul_le_mul_of_nonneg_left hsum hD.le).trans_eq (by ring))

/-- A metric-only constant bounds the original divergence of every smooth
mass-dual solution by the actual Hilbert–Schmidt L3 norm of its forcing. -/
theorem exists_tracefree_dual_divergence_bound (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (S φ : TracefreeSmooth g),
      (∀ V : TracefreeSmooth g,
        tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
          (tracefreeSmoothToCompletion g .h1 V) =
          ∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g) →
      ∀ x, ‖endomorphismDivergence S.1 x‖ ≤
        C * (eLpNorm (fun y ↦ Real.sqrt (tracefreeMassIntegrand g φ φ y))
          3 (riemannianVolume g)).toReal := by
  classical
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨H, hH, henergy⟩ := dual_h1_bound g
  choose r C hr hC hlocal using chart_divergence_bound g
  let U : M → Set M := fun p ↦ {x | ∀ (S φ : TracefreeSmooth g),
    (∀ V : TracefreeSmooth g,
      tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 S)
        (tracefreeSmoothToCompletion g .h1 V) =
        ∫ y, tracefreeMassIntegrand g φ V y ∂riemannianVolume g) →
    ‖endomorphismDivergence S.1 x‖ ≤
      C p * (forcingNorm g φ + ‖tracefreeSmoothToCompletion g .h1 S‖)}
  have hU (p : M) : U p ∈ 𝓝 p := by
    have hn := (continuousAt_extChartAt (I := model) p).tendsto.eventually
      (ball_mem_nhds (extChartAt model p p) (hr p))
    filter_upwards [(isOpen_extChartAt_source (I := model) p).mem_nhds
      (mem_extChartAt_source p), hn] with x hxs hx
    intro S φ hdual
    have h := hlocal p S φ hdual (extChartAt model p x) hx
    rwa [(extChartAt model p).left_inv hxs] at h
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  have hsum : 0 ≤ ∑ p ∈ t, C p := Finset.sum_nonneg (fun p _ ↦ (hC p).le)
  refine ⟨(1 + ∑ p ∈ t, C p) * (1 + H), by positivity, ?_⟩
  intro S φ hdual x
  have hx : x ∈ ⋃ p ∈ t, U p := by rw [ht]; trivial
  obtain ⟨p, hp⟩ := mem_iUnion.mp hx
  obtain ⟨hpt, hxU⟩ := mem_iUnion.mp hp
  have hCp : C p ≤ 1 + ∑ q ∈ t, C q :=
    (Finset.single_le_sum (fun q _ ↦ (hC q).le) hpt).trans (by linarith)
  have hW : forcingNorm g φ + ‖tracefreeSmoothToCompletion g .h1 S‖ ≤
      (1 + H) * forcingNorm g φ := by
    have h := henergy S φ hdual
    nlinarith
  calc
    _ ≤ C p * (forcingNorm g φ + ‖tracefreeSmoothToCompletion g .h1 S‖) := hxU S φ hdual
    _ ≤ (1 + ∑ q ∈ t, C q) * ((1 + H) * forcingNorm g φ) :=
      mul_le_mul hCp hW (by positivity) (by positivity)
    _ = _ := by ring

end CriticalPoint
