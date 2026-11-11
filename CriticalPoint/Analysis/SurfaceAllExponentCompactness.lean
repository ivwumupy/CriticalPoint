module

public import CriticalPoint.Analysis.SurfaceWeakCompactness
public import CriticalPoint.Analysis.SurfaceGlobalWeakGradient
public import CriticalPoint.Analysis.SurfaceTangentLpWeakLimit
public import CriticalPoint.Geometry.RiemannianDivergence
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.Holder
public import CriticalPoint.Geometry.EndomorphismTraceSmoothness
public import CriticalPoint.Geometry.HessianSmoothness
import CriticalPoint.Geometry.ConnectionCoordinates
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic

/-!
# One surface limit for every finite source exponent

For smooth real functions on a compact Hausdorff smooth Borel surface, uniform
scalar Lq bounds for every finite real q ≥ 1 and metric-gradient Lp bounds for
every 1 < p < 2 yield one strict subsequence, one measurable scalar limit and one
Borel tangent weak gradient. The same subsequence converges strongly in every
finite Lq and weakly against all conjugate-Lp scalar and tangent tests. The weak
gradient identity includes both integrability guards and uses the actual
Levi-Civita divergence. All metric constructions use the literal bundle instance
⟨g.toRiemannianMetric⟩ and all surface integrals use riemannianVolume g.

Extract a strong L1 limit and its local cutoff weak gradients once, using
SurfaceWeakCompactness at p = 3/2. Fatou in measure preserves each scalar bound;
the bound at q + 1 gives uniform Lq integrability, so Vitali gives strong Lq
convergence without another extraction. Hölder gives the scalar dual limits.
SurfaceGlobalWeakGradient glues the local derivatives into one global section.
The Levi-Civita product rule and zero total divergence give integration by parts,
which passes strong scalar convergence to smooth tangent tests.
SurfaceTangentLpWeakLimit then upgrades the same gradient and sequence to every
1 < p < 2 and every Borel conjugate-Lp tangent test.

Source: Gu–Yau, critical-points.pdf, Proposition 4.1, p. 12. The original
normalized logarithmic-energy sequence supplies the bounds in the separate
source assembly. This compactness theorem requires no eigenfunction hypotheses.
-/

public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace CriticalPoint.SurfaceAllExponentCompactness

private theorem scalar_all_exponents
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : ℕ → α → ℝ) (v : α → ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hbound : ∀ q : ℝ, 1 ≤ q → ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ n,
      eLpNorm (f n) (ENNReal.ofReal q) μ ≤ C)
    (hlim : Tendsto (fun n ↦ eLpNorm (f n - v) 1 μ) atTop (𝓝 0)) :
    ∀ q : ℝ, 1 ≤ q → MemLp v (ENNReal.ofReal q) μ ∧
      Tendsto (fun n ↦ eLpNorm (f n - v) (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm (by simp : (1 : ℝ≥0∞) ≠ 0) hlim
  intro q hq
  obtain ⟨C, hC, hCbound⟩ := hbound q hq
  have hvq : MemLp v (ENNReal.ofReal q) μ :=
    (eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hCbound) hmeasure hf).trans_lt hC
  refine ⟨hvq, ?_⟩
  apply tendsto_Lp_finite_of_tendstoInMeasure
    (by simpa using ENNReal.ofReal_le_ofReal hq) ENNReal.ofReal_ne_top hf hvq _ hmeasure
  obtain ⟨D, hD, hDbound⟩ := hbound (q + 1) (by linarith)
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hq1pos : 0 < q + 1 := by linarith
  let r : ℝ := 1 / q - 1 / (q + 1)
  have hr : 0 < r := sub_pos.mpr (one_div_lt_one_div_of_lt hqpos (by linarith))
  have hmajor : Tendsto (fun ε : ℝ≥0∞ ↦ D * ε ^ r) (𝓝 0) (𝓝 0) := by
    have hp : Tendsto (fun ε : ℝ≥0∞ ↦ ε ^ r) (𝓝 0) (𝓝 0) := by
      simpa only [ENNReal.zero_rpow_of_pos hr] using
        (ENNReal.continuous_rpow_const (y := r)).tendsto 0
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := D) hp (Or.inr hD.ne)
  unfold UnifIntegrable
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
    (fun _ ↦ bot_le)
  intro ε
  simp only [iSup_le_iff]
  intro n s hs
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s)
    (ENNReal.ofReal_le_ofReal (show q ≤ q + 1 by linarith)) (hf n).restrict
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    ENNReal.toReal_ofReal hqpos.le, ENNReal.toReal_ofReal hq1pos.le] at hcmp
  apply hcmp.trans
  exact mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans (hDbound n))
    (ENNReal.rpow_le_rpow hs hr.le)

private theorem scalar_pairing_limit
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ) (v a : α → ℝ) {p : ℝ} (hp : 1 < p)
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ)
    (ha : MemLp a (ENNReal.ofReal (p / (p - 1))) μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (f n - v) (ENNReal.ofReal p) μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f n x * a x ∂μ) atTop (𝓝 (∫ x, v x * a x ∂μ)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hppos : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  let : ENNReal.HolderTriple (ENNReal.ofReal p)
      (ENNReal.ofReal (p / (p - 1))) 1 := by
    apply ENNReal.HolderTriple.of_toReal
    simp only [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hppos.le,
      ENNReal.toReal_one]
    constructor
    · field_simp
      ring
    · exact hp0
    · exact hppos
  have hmajor : Tendsto (fun n ↦ eLpNorm (f n - v) (ENNReal.ofReal p) μ *
      eLpNorm a (ENNReal.ofReal (p / (p - 1))) μ) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hlim (Or.inr ha.eLpNorm_ne_top)
  apply tendsto_integral_of_L1' (fun x ↦ v x * a x)
    (Eventually.of_forall fun n ↦ (hf n).integrable_mul ha)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
    (fun _ ↦ bot_le)
  intro n
  have hv : MemLp v (ENNReal.ofReal p) μ := by
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 1 zero_lt_one).exists
    have hsub : MemLp (f n - v) (ENNReal.ofReal p) μ :=
      hn.trans (by norm_num : (1 : ℝ≥0∞) < ∞)
    have heq : v = f n - (f n - v) := by abel
    rw [heq]
    exact (hf n).sub hsub
  have h := eLpNorm_smul_le_mul_eLpNorm
    ((hf n).aestronglyMeasurable.sub hv.aestronglyMeasurable) ha.aestronglyMeasurable
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal (p / (p - 1))) (r := 1)
  change eLpNorm ((fun x ↦ f n x * a x) - (fun x ↦ v x * a x)) 1 μ ≤ _
  convert h using 1
  congr 1
  funext x
  simp only [smul_eq_mul, Pi.mul_apply, Pi.sub_apply]
  ring

end CriticalPoint.SurfaceAllExponentCompactness

open Bundle
open scoped Manifold ContDiff
noncomputable section
namespace CriticalPoint.SurfaceAllExponentCompactness

attribute [local instance] connectionCoordinatesMetricC1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private theorem smooth_gradient_pairing_eq (g : SmoothMetric M) (f : M → ℝ)
    (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    (∫ x, inner ℝ (gradient f x) (X x) ∂riemannianVolume g) =
      -(∫ x, f x * LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
        ∂riemannianVolume g) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hd : ContMDiff model 𝓘(ℝ, ℝ) ∞
      (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap) := by
    intro x
    exact contMDiffAt_trace_endomorphism _ (leviCivita_hom_contMDiffAt X (hX x))
  have hi := ((gradient_contMDiff f hf).inner_bundle hX).continuous.integrable_of_hasCompactSupport
    (μ := riemannianVolume g) (HasCompactSupport.of_compactSpace _)
  have hfi : Integrable (fun x ↦ f x * LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap)
      (riemannianVolume g) := (hf.mul hd).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have heq (x : M) : LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ f y • X y) x).toLinearMap =
        f x * LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap +
          inner ℝ (gradient f x) (X x) := by
    change LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M (f • X) x).toLinearMap = _
    rw [(CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.leibniz
      (hX.mdifferentiableAt (x := x) (by simp)) (hf.mdifferentiableAt (x := x) (by simp))]
    change LinearMap.trace ℝ (TangentSpace model x)
      (f x • (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap +
        (mvfderiv model f x).toLinearMap.smulRight (X x)) = _
    simp only [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
    congr 1
    exact InnerProductSpace.toDual_symm_apply.symm
  have hzero := (integral_trace_leviCivita_eq_zero g (fun x ↦ f x • X x)
    (hf.smul_section hX)).2
  simp_rw [heq] at hzero
  rw [integral_add hfi hi] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

private theorem smooth_gradient_pairing_limit (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    ∀ (f : ℕ → M → ℝ) (v : M → ℝ) (G : ∀ x : M, TangentSpace model x),
      (∀ n, ContMDiff model 𝓘(ℝ, ℝ) ∞ (f n)) →
      Tendsto (fun n ↦ eLpNorm (f n - v) 2 (riemannianVolume g)) atTop (𝓝 0) →
      (∀ X : ∀ x : M, TangentSpace model x,
        ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
        (∫ x, v x * LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
          ∂riemannianVolume g) = -(∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g)) →
      ∀ X : ∀ x : M, TangentSpace model x,
        ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
        Tendsto (fun n ↦ ∫ x, inner ℝ (gradient (f n) x) (X x) ∂riemannianVolume g)
          atTop (𝓝 (∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro f v G hf hlim hweak X hX
  let d : M → ℝ := fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
    (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
  have hd : ContMDiff model 𝓘(ℝ, ℝ) ∞ d := by
    intro x
    exact contMDiffAt_trace_endomorphism _ (leviCivita_hom_contMDiffAt X (hX x))
  have hfd (n : ℕ) : MemLp (f n) (ENNReal.ofReal (2 : ℝ)) (riemannianVolume g) :=
    (hf n).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdd : MemLp d (ENNReal.ofReal ((2 : ℝ) / (2 - 1))) (riemannianVolume g) :=
    hd.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht := (scalar_pairing_limit f v d (by norm_num : (1 : ℝ) < 2) hfd hdd
    (by simpa using hlim)).neg
  have hw : -(∫ x, v x * d x ∂riemannianVolume g) =
      ∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g := by
    rw [show (∫ x, v x * d x ∂riemannianVolume g) = _ from hweak X hX, neg_neg]
  rw [hw] at ht
  simpa only [smooth_gradient_pairing_eq g _ (hf _) X hX] using ht

end CriticalPoint.SurfaceAllExponentCompactness

namespace CriticalPoint
open SurfaceAllExponentCompactness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- One strict subsequence and one global weak gradient work for every finite
scalar exponent and every gradient exponent in (1, 2), including all Borel
conjugate-Lp tangent tests and the guarded Levi-Civita weak identity. -/
theorem exists_subseq_surface_all_exponents (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
    ∀ (f : ℕ → M → ℝ), (∀ j, ContMDiff model 𝓘(ℝ, ℝ) ∞ (f j)) →
      (∀ q : ℝ, 1 ≤ q → ∃ A : ℝ, 0 < A ∧ ∀ j,
        eLpNorm (f j) (ENNReal.ofReal q) (riemannianVolume g) ≤ ENNReal.ofReal A) →
      (∀ p : ℝ, 1 < p → p < 2 → ∃ B : ℝ, 0 < B ∧ ∀ j,
        eLpNorm (fun x ↦ ‖gradient (f j) x‖) (ENNReal.ofReal p)
          (riemannianVolume g) ≤ ENNReal.ofReal B) →
      ∃ (φ : ℕ → ℕ) (v : M → ℝ) (G : ∀ x : M, TangentSpace model x),
        StrictMono φ ∧ Measurable v ∧
        @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
          (fun x ↦ (G x : TangentBundle model M)) ∧
        (∀ q : ℝ, 1 ≤ q → MemLp v (ENNReal.ofReal q) (riemannianVolume g) ∧
          Tendsto (fun j ↦ eLpNorm (f (φ j) - v) (ENNReal.ofReal q)
            (riemannianVolume g)) atTop (𝓝 0)) ∧
        (∀ X : ∀ x : M, TangentSpace model x,
          ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
          Integrable (fun x ↦ v x * LinearMap.trace ℝ (TangentSpace model x)
            (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap)
            (riemannianVolume g) ∧
          Integrable (fun x ↦ inner ℝ (G x) (X x)) (riemannianVolume g) ∧
          (∫ x, v x * LinearMap.trace ℝ (TangentSpace model x)
            (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
            ∂riemannianVolume g) = -(∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g)) ∧
        (∀ p : ℝ, 1 < p → p < 2 →
          MemLp (fun x ↦ ‖G x‖) (ENNReal.ofReal p) (riemannianVolume g) ∧
          (∀ a : M → ℝ, MemLp a (ENNReal.ofReal (p / (p - 1))) (riemannianVolume g) →
            Tendsto (fun j ↦ ∫ x, f (φ j) x * a x ∂riemannianVolume g) atTop
              (𝓝 (∫ x, v x * a x ∂riemannianVolume g))) ∧
          (∀ X : ∀ x : M, TangentSpace model x,
            @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
              (fun x ↦ (X x : TangentBundle model M)) →
            MemLp (fun x ↦ ‖X x‖) (ENNReal.ofReal (p / (p - 1))) (riemannianVolume g) →
            Tendsto (fun j ↦ ∫ x, inner ℝ (gradient (f (φ j)) x) (X x)
              ∂riemannianVolume g) atTop
              (𝓝 (∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g)))) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro f hf hscalar hgrad
  obtain ⟨A, _hA, hAbound⟩ := hscalar 12 (by norm_num)
  obtain ⟨B, _hB, hBbound⟩ := hgrad (3 / 2) (by norm_num) (by norm_num)
  have hB32 (n : ℕ) : eLpNorm (fun x ↦ ‖gradient (f n) x‖) (3 / 2)
      (riemannianVolume g) ≤ ENNReal.ofReal B := by
    convert hBbound n using 1
    norm_num [ENNReal.ofReal_div_of_pos]
  have hA12 (n : ℕ) : eLpNorm (f n) 12 (riemannianVolume g) ≤ ENNReal.ofReal A := by
    simpa using hAbound n
  obtain ⟨v, hv, hv12, _hvbound, φ, hφ, hlim1, _hlim3, hlocal⟩ :=
    exists_subseq_surface_L3_with_local_weak_gradient g f hf
      (A := ENNReal.ofReal A) (B := ENNReal.ofReal B)
      ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hA12 hB32
  have hallbound (q : ℝ) (hq : 1 ≤ q) : ∃ C : ℝ≥0∞, C < (∞ : ℝ≥0∞) ∧ ∀ n,
      eLpNorm (f (φ n)) (ENNReal.ofReal q) (riemannianVolume g) ≤ C := by
    obtain ⟨C, _hC, hb⟩ := hscalar q hq
    exact ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun n ↦ hb (φ n)⟩
  have hstrong := scalar_all_exponents (fun n ↦ f (φ n)) v
    (fun n ↦ (hf (φ n)).continuous.aestronglyMeasurable) hallbound hlim1
  have hv32 : MemLp v (3 / 2) (riemannianVolume g) := hv12.mono_exponent (by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num)
  obtain ⟨G, hG, hG32, hweak⟩ := exists_global_weak_gradient_of_local_cutoffs g v hv hv32
    (fun p χ hχ hs ↦ (hlocal p χ hχ hs).2)
  have hsmooth := smooth_gradient_pairing_limit g (fun n ↦ f (φ n)) v G
    (fun n ↦ hf (φ n)) (by simpa using (hstrong 2 (by norm_num)).2)
    (fun X hX ↦ (hweak X hX).2.2)
  refine ⟨φ, v, G, hφ, hv, hG, hstrong, hweak, ?_⟩
  intro p hp hp2
  have hbound : ∃ B : ℝ, 0 < B ∧ ∀ n,
      eLpNorm (fun x ↦ ‖gradient (f (φ n)) x‖) (ENNReal.ofReal p)
        (riemannianVolume g) ≤ ENNReal.ofReal B := by
    obtain ⟨B, hB, hb⟩ := hgrad p hp hp2
    exact ⟨B, hB, fun n ↦ hb (φ n)⟩
  obtain ⟨hGp, hdual⟩ := memLp_and_tendsto_tangent_pairings_of_smooth_tests g p hp hp2
    (fun n ↦ gradient (f (φ n))) G
    (fun n ↦ gradient_contMDiff _ (hf (φ n))) hG hG32 hbound hsmooth
  refine ⟨hGp, ?_, hdual⟩
  intro a ha
  exact scalar_pairing_limit (fun n ↦ f (φ n)) v a hp
    (fun n ↦ (hf (φ n)).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ha (hstrong p hp.le).2

end CriticalPoint
