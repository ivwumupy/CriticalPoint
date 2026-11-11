module

public import CriticalPoint.Analysis.SurfaceTangentLpDensity
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Tactic

/-!
# Tangent Lp norm bounds from smooth dual tests

On a compact Hausdorff smooth Borel surface with its given smooth metric, let G
be a Borel tangent section whose metric norm belongs to L3/2. For every real
1 < p < 2, a bound on its pairings against all globally smooth tangent sections
by C times their conjugate Lp norm implies that G has Lp norm at most exactly C.
Prior Lp membership of G is not assumed. The bundle metric is the literal
instance `⟨g.toRiemannianMetric⟩`, and every integral uses `riemannianVolume g`.

First extend the smooth-test inequality to tangent tests in Lr, where
r = max 3 (p/(p-1)). Smooth tangent density in Lr and finite-volume exponent
comparison control the approximation in both L3 and the conjugate exponent.
Hölder with the given L3/2 norm of G controls the pairing error. The comparison
constants disappear as the approximation error tends to zero.

For each N ≥ 0, use the bounded Borel tangent test equal to
`‖G‖^(p-2) • G` on `{‖G‖ ≤ N}` and zero elsewhere. Its norm is the truncated
`‖G‖^(p-1)` and its pairing with G is the truncated `‖G‖^p`; the zero case is
handled separately. Real-power norm identities and cancellation bound the Lp
norm of each scalar truncation by C. Fatou's lemma for Lp seminorms then bounds
the full metric norm of G. This also covers zero volume and the empty surface.

Source: Gu–Yau, `critical-points.pdf`, Proposition 4.1, p. 12, and the
smooth-test duality and density argument concluding Theorem 3.6 on that page.
This is the dual-norm ingredient for upgrading smooth tangent weak limits to
all conjugate-Lp tests; the weak-limit assembly is a separate result.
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

private theorem compare_exponents {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : α → ℝ, MemLp f (ENNReal.ofReal b) μ →
      (eLpNorm f (ENNReal.ofReal a) μ).toReal ≤
        K * (eLpNorm f (ENNReal.ofReal b) μ).toReal := by
  let D : ℝ≥0∞ := μ univ ^ (1 / a - 1 / b)
  have hb : 0 < b := ha.trans_le hab
  have hD : D ≠ (⊤ : ℝ≥0∞) := by
    apply (ENNReal.rpow_lt_top_of_nonneg _ (measure_ne_top μ univ)).ne
    exact sub_nonneg.mpr (one_div_le_one_div_of_le ha hab)
  refine ⟨D.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro f hf
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (ENNReal.ofReal_le_ofReal hab) hf.aestronglyMeasurable
  simp only [ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hD) h
  simpa only [ENNReal.toReal_mul, mul_comm] using h'

private theorem extend_test_bound (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    ∀ (q : ℝ), 1 ≤ q → ∀ G : ∀ x : M, TangentSpace model x,
      @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (G x : TangentBundle model M)) →
      MemLp (fun x ↦ ‖G x‖) (3 / 2) (riemannianVolume g) →
      ∀ C : ℝ, 0 ≤ C →
      (∀ Y : ∀ x : M, TangentSpace model x,
        ContMDiff model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M)) →
        |∫ x, inner ℝ (G x) (Y x) ∂riemannianVolume g| ≤ C *
          (eLpNorm (fun x ↦ ‖Y x‖) (ENNReal.ofReal q) (riemannianVolume g)).toReal) →
      ∀ X : ∀ x : M, TangentSpace model x,
        @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
          (fun x ↦ (X x : TangentBundle model M)) →
        MemLp (fun x ↦ ‖X x‖) (ENNReal.ofReal (max 3 q)) (riemannianVolume g) →
        |∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g| ≤ C *
          (eLpNorm (fun x ↦ ‖X x‖) (ENNReal.ofReal q) (riemannianVolume g)).toReal := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  intro q hq G hG hG32 C hC htest X hX hXr
  let μ := riemannianVolume g
  let r : ℝ := max 3 q
  have h3r : (3 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    exact_mod_cast ENNReal.ofReal_le_ofReal (le_max_left 3 q)
  have hqr : ENNReal.ofReal q ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hX3 := hXr.mono_exponent h3r
  have hXq := hXr.mono_exponent hqr
  obtain ⟨K3, hK3, hcomp3⟩ := compare_exponents μ (by norm_num : (0:ℝ) < 3) (le_max_left 3 q)
  obtain ⟨Kq, hKq, hcompq⟩ := compare_exponents μ (lt_of_lt_of_le zero_lt_one hq) (le_max_right 3 q)
  let A := (eLpNorm (fun x ↦ ‖G x‖) (3/2) μ).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hpq : ENNReal.HolderTriple (3/2) 3 1 := by
    convert holder_conjugate (by norm_num : (1:ℝ) < 3/2) using 1 <;> norm_num [ENNReal.ofReal_div_of_pos]
  apply le_of_forall_pos_le_add
  intro ε hε
  let D := A * K3 + C * Kq
  have hD : 0 ≤ D := add_nonneg (mul_nonneg hA hK3) (mul_nonneg hC hKq)
  let δ := ε / (D + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨Y, hY, herr⟩ := exists_smooth_tangent_Lp_approx g r (by dsimp [r]; linarith [le_max_left 3 q])
    X hX hXr δ hδ
  have hYm := hY.continuous.measurable
  have hYq : MemLp (fun x ↦ ‖Y x‖) (ENNReal.ofReal q) μ :=
    (smooth_norm_continuous g Y hY).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hY3 : MemLp (fun x ↦ ‖Y x‖) 3 μ :=
    (smooth_norm_continuous g Y hY).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let E := fun x ↦ ‖X x - Y x‖
  have hEr : MemLp E (ENNReal.ofReal r) μ := herr.trans ENNReal.ofReal_lt_top
  have hE3 := hEr.mono_exponent h3r
  have hEq := hEr.mono_exponent hqr
  have hEδ : (eLpNorm E (ENNReal.ofReal r) μ).toReal ≤ δ := by
    simpa only [ENNReal.toReal_ofReal hδ.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top herr.le
  have hE3δ : (eLpNorm E 3 μ).toReal ≤ K3 * δ := by
    have h := (hcomp3 E hEr).trans (mul_le_mul_of_nonneg_left hEδ hK3)
    simpa only [ENNReal.ofReal_ofNat] using h
  have hEqδ := (hcompq E hEr).trans (mul_le_mul_of_nonneg_left hEδ hKq)
  have hnorm : (eLpNorm (fun x ↦ ‖Y x‖) (ENNReal.ofReal q) μ).toReal ≤
      (eLpNorm (fun x ↦ ‖X x‖) (ENNReal.ofReal q) μ).toReal + Kq * δ := by
    have htri : eLpNorm (fun x ↦ ‖Y x‖) (ENNReal.ofReal q) μ ≤
        eLpNorm (fun x ↦ ‖X x‖) (ENNReal.ofReal q) μ + eLpNorm E (ENNReal.ofReal q) μ := by
      apply (eLpNorm_mono_real hYq.aestronglyMeasurable (g := (fun x ↦ ‖X x‖) + E) ?_).trans
        (eLpNorm_add_le (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq))
      intro x
      simp only [norm_norm, Pi.add_apply]
      have hh := norm_add_le (X x) (Y x - X x)
      rw [add_sub_cancel, norm_sub_rev] at hh
      exact hh
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXq.eLpNorm_ne_top, hEq.eLpNorm_ne_top⟩) htri
    rw [ENNReal.toReal_add hXq.eLpNorm_ne_top hEq.eLpNorm_ne_top] at hreal
    exact hreal.trans (add_le_add_right hEqδ _)
  have hpair := tangent_pairing_difference_bound g hpq G X Y hG hX hYm hG32 hX3 hY3 hE3
  have hpairδ : |(∫ x, inner ℝ (G x) (X x) ∂μ) -
      (∫ x, inner ℝ (G x) (Y x) ∂μ)| ≤ A * (K3 * δ) :=
    hpair.trans (mul_le_mul_of_nonneg_left hE3δ hA)
  have htestY := (htest Y hY).trans (mul_le_mul_of_nonneg_left hnorm hC)
  have hsum := abs_add_le
    ((∫ x, inner ℝ (G x) (X x) ∂μ) - (∫ x, inner ℝ (G x) (Y x) ∂μ))
    (∫ x, inner ℝ (G x) (Y x) ∂μ)
  rw [sub_add_cancel] at hsum
  have hδeq : (D + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
  dsimp only [D] at hδeq
  nlinarith

omit [BorelSpace M] [T2Space M] in
private theorem measurable_norm (g : SmoothMetric M)
    (G : ∀ x : M, TangentSpace model x)
    (hG : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (G x : TangentBundle model M))) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    Measurable (fun x ↦ ‖G x‖) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    (measurable_pairing g G G hG hG).sqrt

omit [BorelSpace M] [T2Space M] in
private theorem measurable_smul (g : SmoothMetric M)
    (a : M → ℝ) (ha : Measurable a) (G : ∀ x : M, TangentSpace model x)
    (hG : @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (G x : TangentBundle model M))) :
    @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (⟨x, a x • G x⟩ : TangentBundle model M)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : SecondCountableTopology (TangentBundle model M) := tangent_secondCountable
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  have hc : Continuous (fun z : ℝ × TangentBundle model M ↦
      (⟨z.2.1, z.1 • z.2.2⟩ : TangentBundle model M)) := by
    rw [continuous_iff_continuousAt]
    intro z
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨?_, ?_⟩
    · exact ((FiberBundle.continuous_proj Plane (TangentSpace model : M → Type _)).comp continuous_snd).continuousAt
    · let e := trivializationAt Plane (TangentSpace model : M → Type _) z.2.1
      have he : ContinuousAt (fun w : ℝ × TangentBundle model M ↦ (e w.2).2) z := by
        exact (e.continuousAt (mem_baseSet_trivializationAt Plane (TangentSpace model) z.2.1)).snd.comp
          continuous_snd.continuousAt
      apply (continuous_fst.continuousAt.smul he).congr_of_eventuallyEq
      filter_upwards [((FiberBundle.continuous_proj Plane (TangentSpace model : M → Type _)).comp continuous_snd).continuousAt.eventually
        (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt Plane (TangentSpace model) z.2.1))] with w hw
      exact (e.linear ℝ hw).map_smul w.1 w.2.2
  exact hc.measurable.comp (ha.prodMk hG)

private theorem norming_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) {p : ℝ} (hp : 1 < p) : ‖(‖v‖ ^ (p - 2)) • v‖ = ‖v‖ ^ (p - 1) := by
  by_cases hv : v = 0
  · simp [hv, Real.zero_rpow (ne_of_gt (sub_pos.mpr hp))]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    ‖v‖ ^ (p - 2) * ‖v‖ = ‖v‖ ^ (p - 2) * ‖v‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = ‖v‖ ^ (p - 2 + 1) := (Real.rpow_add hn _ _).symm
    _ = ‖v‖ ^ (p - 1) := by congr 1; ring

private theorem norming_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) {p : ℝ} (hp : 1 < p) : inner ℝ v ((‖v‖ ^ (p - 2)) • v) = ‖v‖ ^ p := by
  by_cases hv : v = 0
  · simp [hv, Real.zero_rpow (ne_of_gt (zero_lt_one.trans hp))]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [inner_smul_right, real_inner_self_eq_norm_sq]
  calc
    ‖v‖ ^ (p - 2) * ‖v‖ ^ 2 = ‖v‖ ^ (p - 2) * ‖v‖ ^ (2 : ℝ) := by rw [Real.rpow_two]
    _ = ‖v‖ ^ (p - 2 + 2) := (Real.rpow_add hn _ _).symm
    _ = ‖v‖ ^ p := by congr 1; ring

private theorem norm_power_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∫ x, ‖f x‖ ^ p ∂μ) = (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ := integral_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hN : (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ x, ‖f x‖ ^ p ∂μ) ^ p⁻¹ := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top hf]
    simp only [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)]
  rw [hN, ← Real.rpow_mul hI, inv_mul_cancel₀ hp.ne', Real.rpow_one]

private theorem truncated_bound (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    ∀ (p : ℝ), 1 < p → ∀ G : ∀ x : M, TangentSpace model x,
      @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (G x : TangentBundle model M)) →
      MemLp (fun x ↦ ‖G x‖) (3 / 2) (riemannianVolume g) →
      ∀ C : ℝ, 0 ≤ C →
      (∀ Y : ∀ x : M, TangentSpace model x,
        ContMDiff model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M)) →
        |∫ x, inner ℝ (G x) (Y x) ∂riemannianVolume g| ≤ C *
          (eLpNorm (fun x ↦ ‖Y x‖) (ENNReal.ofReal (p/(p-1))) (riemannianVolume g)).toReal) →
      ∀ N : ℝ, 0 ≤ N →
        eLpNorm (fun x ↦ if ‖G x‖ ≤ N then ‖G x‖ else 0) (ENNReal.ofReal p)
          (riemannianVolume g) ≤ ENNReal.ofReal C := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro p hp G hG hG32 C hC htest N hN
  let μ := riemannianVolume g
  let q := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := div_pos hp0 hp1
  have hq1 : 1 ≤ q := by
    apply (le_div_iff₀ hp1).mpr
    linarith
  let f : M → ℝ := fun x ↦ if ‖G x‖ ≤ N then ‖G x‖ else 0
  have hGn := measurable_norm g G hG
  have hfm : Measurable f := Measurable.ite (measurableSet_le hGn measurable_const) hGn measurable_const
  have hf0 (x : M) : 0 ≤ f x := by dsimp [f]; split_ifs <;> positivity
  have hfb (x : M) : ‖f x‖ ≤ N := by
    rw [Real.norm_of_nonneg (hf0 x)]
    dsimp [f]
    split_ifs with hx
    · exact hx
    · exact hN
  have hfp : MemLp f (ENNReal.ofReal p) μ :=
    MemLp.of_bound hfm.aestronglyMeasurable N (ae_of_all _ hfb)
  let a : M → ℝ := fun x ↦ if ‖G x‖ ≤ N then ‖G x‖ ^ (p - 2) else 0
  have ham : Measurable a := Measurable.ite (measurableSet_le hGn measurable_const)
    (hGn.pow_const (p - 2)) measurable_const
  let X : ∀ x : M, TangentSpace model x := fun x ↦ a x • G x
  have hXm := measurable_smul g a ham G hG
  have hnorm (x : M) : ‖X x‖ = ‖f x‖ ^ (p - 1) := by
    dsimp [X, a, f]
    split_ifs
    · simpa only [norm_norm, abs_norm] using norming_norm (G x) hp
    · simp [Real.zero_rpow hp1.ne']
  have hpair (x : M) : inner ℝ (G x) (X x) = ‖f x‖ ^ p := by
    dsimp [X, a, f]
    split_ifs
    · simpa only [norm_norm, abs_norm] using norming_pair (G x) hp
    · simp [Real.zero_rpow hp0.ne']
  have hXr : MemLp (fun x ↦ ‖X x‖) (ENNReal.ofReal (max 3 q)) μ := by
    apply MemLp.of_bound (measurable_norm g X hXm).aestronglyMeasurable (N ^ (p - 1))
    filter_upwards [] with x
    rw [norm_norm, hnorm]
    exact Real.rpow_le_rpow (norm_nonneg _) (hfb x) hp1.le
  have hbound := extend_test_bound g q hq1 G hG hG32 C hC htest X hXm hXr
  have hpow : ENNReal.ofReal q * ENNReal.ofReal (p - 1) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul hq0.le, div_mul_cancel₀ _ hp1.ne']
  have hnormLp : eLpNorm (fun x ↦ ‖X x‖) (ENNReal.ofReal q) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ (p - 1) := by
    simp_rw [hnorm]
    rw [eLpNorm_norm_rpow f hfm.aestronglyMeasurable hp1, hpow]
  have hpairInt : (∫ x, inner ℝ (G x) (X x) ∂μ) =
      (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
    simp_rw [hpair]
    exact norm_power_integral hp0 hfp
  change |∫ x, inner ℝ (G x) (X x) ∂μ| ≤ C *
    (eLpNorm (fun x ↦ ‖X x‖) (ENNReal.ofReal q) μ).toReal at hbound
  rw [hpairInt, abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    hnormLp] at hbound
  simp only [← ENNReal.toReal_rpow] at hbound
  let R := (eLpNorm f (ENNReal.ofReal p) μ).toReal
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hRC : R ≤ C := by
    by_cases hz : R = 0
    · simpa only [hz] using hC
    have hR : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hz)
    have hRpow : R ^ p = R * R ^ (p - 1) := by
      calc
        R ^ p = R ^ (1 + (p - 1)) := by congr 1; ring
        _ = R * R ^ (p - 1) := by rw [Real.rpow_add hR, Real.rpow_one]
    change R ^ p ≤ C * R ^ (p - 1) at hbound
    rw [hRpow] at hbound
    exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hR _)).mp hbound
  apply (ENNReal.toReal_le_toReal hfp.eLpNorm_ne_top ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hC] using hRC

/-- Smooth tangent dual tests bound the genuine Lp norm with the same constant,
without prior Lp membership of the Borel field. -/
theorem eLpNorm_tangent_le_of_smooth_test_bound (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    ∀ (p : ℝ), 1 < p → p < 2 → ∀ G : ∀ x : M, TangentSpace model x,
      @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (G x : TangentBundle model M)) →
      MemLp (fun x ↦ ‖G x‖) (3 / 2) (riemannianVolume g) →
      ∀ C : ℝ, 0 ≤ C →
        (∀ X : ∀ x : M, TangentSpace model x,
          ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
          |∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g| ≤ C *
            (eLpNorm (fun x ↦ ‖X x‖) (ENNReal.ofReal (p / (p - 1)))
              (riemannianVolume g)).toReal) →
        eLpNorm (fun x ↦ ‖G x‖) (ENNReal.ofReal p) (riemannianVolume g) ≤
          ENNReal.ofReal C := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro p hp _hp2 G hG hG32 C hC htest
  let f : ℕ → M → ℝ := fun n x ↦ if ‖G x‖ ≤ (n : ℝ) then ‖G x‖ else 0
  have hGn := measurable_norm g G hG
  have hfm (n : ℕ) : Measurable (f n) :=
    Measurable.ite (measurableSet_le hGn measurable_const) hGn measurable_const
  apply Lp.eLpNorm_le_of_ae_tendsto (f := f) (u := atTop)
    (Eventually.of_forall (fun n ↦ truncated_bound g p hp G hG hG32 C hC htest n (Nat.cast_nonneg n)))
    (fun n ↦ (hfm n).aestronglyMeasurable) hG32.aestronglyMeasurable
  filter_upwards [] with x
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := exists_nat_ge ‖G x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [f, ite_eq_left (hN.trans (Nat.cast_le.mpr hn))]

end CriticalPoint
