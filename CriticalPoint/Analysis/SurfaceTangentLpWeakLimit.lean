module

public import CriticalPoint.Analysis.SurfaceTangentLpDualBound
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Tactic

/-!
# Weak tangent limits against every conjugate-Lp test

On a compact Hausdorff smooth Borel surface with its given smooth metric, fix
any real 1 < p < 2. Suppose smooth tangent sections have a common finite Lp
bound and their pairings against every smooth tangent test converge to those
of a Borel tangent section G whose metric norm belongs to L3/2. Then the same G
belongs to Lp, and the same sequence converges against every Borel tangent test
whose metric norm belongs to L^(p/(p-1)). The bundle metric is the literal
instance `⟨g.toRiemannianMetric⟩`, and all norms and pairings use
`riemannianVolume g`.

Hölder bounds each smooth pairing uniformly. Passing to its limit and applying
`eLpNorm_tangent_le_of_smooth_test_bound` gives G the same Lp bound. Approximate
an arbitrary conjugate-Lp tangent test by `exists_smooth_tangent_Lp_approx`.
Two Hölder estimates control the pairing errors uniformly for the sequence and
for G; convergence against the smooth approximant then gives the result.
The private measurability helpers use finite tangent trivializations and the
continuous metric pairing on the fiberwise product bundle.

Source: the weak Sobolev convergence in Gu–Yau, `critical-points.pdf`,
Proposition 4.1, p. 12. This supplies the tangent-test extension in the
all-exponent compactness assembly for its already chosen section and sequence;
there is no further subsequence extraction.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private theorem tangent_secondCountable : SecondCountableTopology (TangentBundle model M) := by
  classical
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact Plane M
  let e (p : M) := trivializationAt Plane (TangentSpace model : M → Type _) p
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p ↦ (e p).baseSet)
    (fun p ↦ (e p).open_baseSet) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt Plane (TangentSpace model) x⟩)
  let U (p : t) : Set (TangentBundle model M) := (e p.1).source
  let (p : t) : SecondCountableTopology (U p) :=
    (e p.1).toOpenPartialHomeomorph.toHomeomorphSourceTarget.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun p ↦ (e p.1).open_source)
  apply eq_univ_of_forall
  intro v
  obtain ⟨p, hp, hv⟩ := mem_iUnion₂.mp (ht (mem_univ v.1))
  exact mem_iUnion.mpr ⟨⟨p, hp⟩, (e p).mem_source.mpr hv⟩

omit [BorelSpace M] [T2Space M] in
private theorem measurable_pairing (g : SmoothMetric M)
    (X Y : ∀ x : M, TangentSpace model x)
    (hX : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (X x : TangentBundle model M)))
    (hY : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (Y x : TangentBundle model M))) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    Measurable (fun x ↦ inner ℝ (X x) (Y x)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have _continuous : IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _) :=
    inferInstanceAs (let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _))
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact Plane M
  let : SecondCountableTopology (TangentBundle model M) := tangent_secondCountable
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  let P := TotalSpace (Plane × Plane)
    ((TangentSpace model : M → Type _) ×ᵇ (TangentSpace model : M → Type _))
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  have hd := FiberBundle.Prod.isInducing_diag Plane
    (TangentSpace model : M → Type _) Plane (TangentSpace model : M → Type _)
  have hm : Measurable (fun x ↦ (⟨x, X x, Y x⟩ : P)) := by
    change @Measurable M P _ (borel P) _
    rw [show borel P = (borel (TangentBundle model M × TangentBundle model M)).comap
      (fun w : P ↦ ((⟨w.1, w.2.1⟩ : TangentBundle model M),
        (⟨w.1, w.2.2⟩ : TangentBundle model M))) from borel_comap]
    rw [← BorelSpace.measurable_eq (α := TangentBundle model M × TangentBundle model M)]
    exact measurable_comap_iff.mpr (hX.prodMk hY)
  have hc : Continuous (fun w : P ↦ inner ℝ w.2.1 w.2.2) :=
    hd.continuous.fst.inner_bundle hd.continuous.snd
  exact hc.measurable.comp hm

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem smooth_norm_continuous (g : SmoothMetric M)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    Continuous (fun x ↦ ‖X x‖) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have _continuous : IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _) :=
    inferInstanceAs (let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _))
  simpa only [Function.comp_def, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)] using
    Real.continuous_sqrt.comp (hX.continuous.inner_bundle hX.continuous)

private theorem holder_conjugate {p : ℝ} (hp : 1 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) 1 := by
  apply ENNReal.HolderTriple.of_toReal
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  simp only [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hq0.le,
    ENNReal.toReal_one]
  constructor
  · field_simp
    ring
  · exact hp0
  · exact hq0

private theorem scalar_holder_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1] {f a b : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (ha : MemLp a p μ) (hb : MemLp b q μ)
    (hab : ∀ x, ‖f x‖ ≤ ‖a x‖ * ‖b x‖) :
    Integrable f μ ∧ |∫ x, f x ∂μ| ≤
      (eLpNorm a p μ).toReal * (eLpNorm b q μ).toReal := by
  have hi : Integrable (fun x ↦ ‖a x‖ * ‖b x‖) μ := ha.norm.integrable_mul hb.norm
  have hfi : Integrable f μ := hi.mono' hf (Eventually.of_forall hab)
  refine ⟨hfi, ?_⟩
  have hnorm : eLpNorm f 1 μ ≤ eLpNorm a p μ * eLpNorm b q μ := by
    apply (eLpNorm_mono_ae hf (g := fun x ↦ ‖a x‖ * ‖b x‖)
      (Eventually.of_forall ?_)).trans
    · have h := eLpNorm_smul_le_mul_eLpNorm ha.aestronglyMeasurable.norm
        hb.aestronglyMeasurable.norm (p := p) (q := q) (r := 1)
      rw [eLpNorm_norm a ha.aestronglyMeasurable,
        eLpNorm_norm b hb.aestronglyMeasurable] at h
      convert h using 1
    · intro x
      simpa only [norm_mul, norm_norm] using hab x
  calc
    |∫ x, f x ∂μ| ≤ ∫ x, ‖f x‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ = (eLpNorm f 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm hf, integral_norm_eq_lintegral_enorm hf]
    _ ≤ _ := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ha.eLpNorm_ne_top hb.eLpNorm_ne_top) hnorm

private theorem tangent_holder_bound (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    ∀ {p q : ℝ≥0∞}, ENNReal.HolderTriple p q 1 →
      ∀ (X Y : ∀ x : M, TangentSpace model x),
      @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (X x : TangentBundle model M)) →
      @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (Y x : TangentBundle model M)) →
      MemLp (fun x ↦ ‖X x‖) p (riemannianVolume g) →
      MemLp (fun x ↦ ‖Y x‖) q (riemannianVolume g) →
      Integrable (fun x ↦ inner ℝ (X x) (Y x)) (riemannianVolume g) ∧
        |∫ x, inner ℝ (X x) (Y x) ∂riemannianVolume g| ≤
          (eLpNorm (fun x ↦ ‖X x‖) p (riemannianVolume g)).toReal *
          (eLpNorm (fun x ↦ ‖Y x‖) q (riemannianVolume g)).toReal := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro p q hpq X Y hX hY hXp hYq
  let : ENNReal.HolderTriple p q 1 := hpq
  apply scalar_holder_bound (measurable_pairing g X Y hX hY).aestronglyMeasurable hXp hYq
  intro x
  simpa only [norm_norm] using norm_inner_le_norm (𝕜 := ℝ) (X x) (Y x)

private theorem tangent_pairing_difference_bound (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    ∀ {p q : ℝ≥0∞}, ENNReal.HolderTriple p q 1 →
      ∀ (W X Y : ∀ x : M, TangentSpace model x),
      @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (W x : TangentBundle model M)) →
      @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (X x : TangentBundle model M)) →
      @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (Y x : TangentBundle model M)) →
      MemLp (fun x ↦ ‖W x‖) p (riemannianVolume g) →
      MemLp (fun x ↦ ‖X x‖) q (riemannianVolume g) →
      MemLp (fun x ↦ ‖Y x‖) q (riemannianVolume g) →
      MemLp (fun x ↦ ‖X x - Y x‖) q (riemannianVolume g) →
      |(∫ x, inner ℝ (W x) (X x) ∂riemannianVolume g) -
        (∫ x, inner ℝ (W x) (Y x) ∂riemannianVolume g)| ≤
        (eLpNorm (fun x ↦ ‖W x‖) p (riemannianVolume g)).toReal *
        (eLpNorm (fun x ↦ ‖X x - Y x‖) q (riemannianVolume g)).toReal := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro p q hpq W X Y hW hX hY hWp hXq hYq herror
  let : ENNReal.HolderTriple p q 1 := hpq
  have hWX := tangent_holder_bound g hpq W X hW hX hWp hXq
  have hWY := tangent_holder_bound g hpq W Y hW hY hWp hYq
  rw [← integral_sub hWX.1 hWY.1]
  apply (scalar_holder_bound
    ((measurable_pairing g W X hW hX).sub
      (measurable_pairing g W Y hW hY)).aestronglyMeasurable hWp herror ?_).2
  intro x
  simpa only [Pi.sub_apply, norm_norm, ← inner_sub_right] using
    norm_inner_le_norm (𝕜 := ℝ) (W x) (X x - Y x)

/-- A uniformly Lp-bounded smooth tangent sequence converging against smooth
tests has the same Lp limit against every Borel conjugate-Lp tangent test. -/
theorem memLp_and_tendsto_tangent_pairings_of_smooth_tests (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    ∀ (p : ℝ), 1 < p → p < 2 →
      ∀ (Z : ℕ → ∀ x : M, TangentSpace model x) (G : ∀ x : M, TangentSpace model x),
        (∀ n, ContMDiff model model.tangent ∞ (fun x ↦ (Z n x : TangentBundle model M))) →
        @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
          (fun x ↦ (G x : TangentBundle model M)) →
        MemLp (fun x ↦ ‖G x‖) (3 / 2) (riemannianVolume g) →
        (∃ B : ℝ, 0 < B ∧ ∀ n, eLpNorm (fun x ↦ ‖Z n x‖)
          (ENNReal.ofReal p) (riemannianVolume g) ≤ ENNReal.ofReal B) →
        (∀ X : ∀ x : M, TangentSpace model x,
          ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
          Tendsto (fun n ↦ ∫ x, inner ℝ (Z n x) (X x) ∂riemannianVolume g) atTop
            (𝓝 (∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g))) →
        MemLp (fun x ↦ ‖G x‖) (ENNReal.ofReal p) (riemannianVolume g) ∧
        ∀ X : ∀ x : M, TangentSpace model x,
          @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
            (fun x ↦ (X x : TangentBundle model M)) →
          MemLp (fun x ↦ ‖X x‖) (ENNReal.ofReal (p / (p - 1))) (riemannianVolume g) →
          Tendsto (fun n ↦ ∫ x, inner ℝ (Z n x) (X x) ∂riemannianVolume g) atTop
            (𝓝 (∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  intro p hp hp2 Z G hZ hG hG32 hbound hsmooth
  obtain ⟨B, hB, hbound⟩ := hbound
  have hpq := holder_conjugate hp
  have hq : 1 ≤ p / (p - 1) := by
    apply (le_div_iff₀ (sub_pos.mpr hp)).mpr
    linarith
  have hZp (n : ℕ) : MemLp (fun x ↦ ‖Z n x‖) (ENNReal.ofReal p)
      (riemannianVolume g) := (hbound n).trans_lt ENNReal.ofReal_lt_top
  have hZm (n : ℕ) : @Measurable M (TangentBundle model M) _
      (borel (TangentBundle model M)) (fun x ↦ (Z n x : TangentBundle model M)) :=
    (hZ n).continuous.measurable
  have hGn : eLpNorm (fun x ↦ ‖G x‖) (ENNReal.ofReal p) (riemannianVolume g) ≤
      ENNReal.ofReal B := by
    apply eLpNorm_tangent_le_of_smooth_test_bound g p hp hp2 G hG hG32 B hB.le
    intro X hX
    have hXq : MemLp (fun x ↦ ‖X x‖) (ENNReal.ofReal (p / (p - 1)))
        (riemannianVolume g) :=
      (smooth_norm_continuous g X hX).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    apply le_of_tendsto (hsmooth X hX).abs
    apply Eventually.of_forall
    intro n
    apply (tangent_holder_bound g hpq (Z n) X (hZm n)
      hX.continuous.measurable (hZp n) hXq).2.trans
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    simpa only [ENNReal.toReal_ofReal hB.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound n)
  have hGp : MemLp (fun x ↦ ‖G x‖) (ENNReal.ofReal p) (riemannianVolume g) :=
    hGn.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hGp, ?_⟩
  intro X hX hXq
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ : ℝ := ε / (4 * B)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hB)
  have hδB : B * δ = ε / 4 := by
    dsimp [δ]
    field_simp
  obtain ⟨Y, hY, herror⟩ :=
    exists_smooth_tangent_Lp_approx g (p / (p - 1)) hq X hX hXq δ hδ
  have hYq : MemLp (fun x ↦ ‖Y x‖) (ENNReal.ofReal (p / (p - 1)))
      (riemannianVolume g) :=
    (smooth_norm_continuous g Y hY).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have herrorLp : MemLp (fun x ↦ ‖X x - Y x‖) (ENNReal.ofReal (p / (p - 1)))
      (riemannianVolume g) := herror.trans ENNReal.ofReal_lt_top
  have herrorReal : (eLpNorm (fun x ↦ ‖X x - Y x‖)
      (ENNReal.ofReal (p / (p - 1))) (riemannianVolume g)).toReal ≤ δ := by
    simpa only [ENNReal.toReal_ofReal hδ.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top herror.le
  have herrorW (W : ∀ x : M, TangentSpace model x)
      (hW : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (W x : TangentBundle model M)))
      (hWp : MemLp (fun x ↦ ‖W x‖) (ENNReal.ofReal p) (riemannianVolume g))
      (hWbound : eLpNorm (fun x ↦ ‖W x‖) (ENNReal.ofReal p) (riemannianVolume g) ≤
        ENNReal.ofReal B) :
      |(∫ x, inner ℝ (W x) (X x) ∂riemannianVolume g) -
        (∫ x, inner ℝ (W x) (Y x) ∂riemannianVolume g)| ≤ ε / 4 := by
    apply (tangent_pairing_difference_bound g hpq W X Y hW hX
      hY.continuous.measurable hWp hXq hYq herrorLp).trans
    rw [← hδB]
    apply mul_le_mul _ herrorReal ENNReal.toReal_nonneg hB.le
    simpa only [ENNReal.toReal_ofReal hB.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hWbound
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsmooth Y hY) (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro n hn
  have h1 := herrorW (Z n) (hZm n) (hZp n) (hbound n)
  have h2 := herrorW G hG hGp hGn
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  have htriangle := dist_triangle4
    (∫ x, inner ℝ (Z n x) (X x) ∂riemannianVolume g)
    (∫ x, inner ℝ (Z n x) (Y x) ∂riemannianVolume g)
    (∫ x, inner ℝ (G x) (Y x) ∂riemannianVolume g)
    (∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g)
  simp only [Real.dist_eq] at htriangle
  rw [abs_sub_comm (∫ x, inner ℝ (G x) (Y x) ∂riemannianVolume g)] at htriangle
  linarith

end CriticalPoint
