module

public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Tactic

/-!
# Sharp closed-sublevel energy bounds under strong and weak limits

On a compact Hausdorff smooth Borel surface with its given smooth metric, suppose
measurable scalars `V j` converge strongly to `v` in L3 and Borel tangent fields
`H j` converge weakly to `G` against every Borel L3 tangent test. A uniform L3/2
bound on `H j`, together with the estimates
`∫⁻_{|V j| ≤ R} ofReal (‖H j‖²) ≤ ofReal (C R)` for every positive `R`, implies
integrability of `‖G‖²` on each closed sublevel `{|v| ≤ L}` and the sharp bound
`∫_{|v| ≤ L} ‖G‖² ≤ C L`. All norms use the literal metric instance
`⟨g.toRiemannianMetric⟩`, and all measures are `riemannianVolume g`.

For `R > L`, test weak convergence with the bounded Borel section equal to `G`
on `{|v| ≤ L, ‖G‖ ≤ N}` and zero elsewhere. Its pairing with `G` is exactly its
squared norm. On `{|V j| ≤ R}`, Young's inequality bounds twice the pairing by
`‖H j‖² + ‖X‖²`. On the remaining part of the test's support,
`R - L ≤ |V j - v|`, so the pairing is bounded by
`N / (R - L) * ‖H j‖ * |V j - v|`. Hölder's inequality and strong L3 convergence
make the integral of this error tend to zero. Weak convergence then gives the
truncated limit energy bound `C R`. Fatou's lemma removes `N`, proving
integrability as well as the bound, and letting `R` decrease to `L` gives the
exact constant. The closed level sets are retained throughout.

Source: Gu–Yau, `critical-points.pdf`, Proposition 4.2, pp. 12–13. This is its
energy lower-semicontinuity step, formulated for arbitrary tangent fields so
that the original logarithmic-energy gradients can be substituted by the
separate assembly. Borel bundle pairing and scalar Hölder proofs follow the
patterns in `SurfaceTangentLpDualBound` and `WeakLpProduct`; no Sobolev chain
rule, prior L2 membership, or vanishing boundary energy is assumed.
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

/-- Closed-sublevel energy bounds pass to a strong scalar L3 / weak tangent
L3/2 limit, with the same sharp constant and the actual Riemannian volume. -/
theorem surface_truncated_energy_of_strong_weak_limit (g : SmoothMetric M) :
  letI : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  ∀ (V : ℕ → M → ℝ) (v : M → ℝ)
    (H : ℕ → ∀ x : M, TangentSpace model x) (G : ∀ x : M, TangentSpace model x),
    (∀ j, Measurable (V j)) → Measurable v →
    (∀ j, @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (H j x : TangentBundle model M))) →
    @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (G x : TangentBundle model M)) →
    MemLp (fun x ↦ ‖G x‖) (3 / 2) (riemannianVolume g) →
    Tendsto (fun j ↦ eLpNorm (V j - v) 3 (riemannianVolume g)) atTop (𝓝 0) →
    (∃ A : ℝ, ∀ j, eLpNorm (fun x ↦ ‖H j x‖) (3 / 2) (riemannianVolume g)
      ≤ ENNReal.ofReal A) →
    (∀ X : ∀ x : M, TangentSpace model x,
      @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
        (fun x ↦ (X x : TangentBundle model M)) →
      MemLp (fun x ↦ ‖X x‖) 3 (riemannianVolume g) →
      Tendsto (fun j ↦ ∫ x, inner ℝ (H j x) (X x) ∂riemannianVolume g) atTop
        (𝓝 (∫ x, inner ℝ (G x) (X x) ∂riemannianVolume g))) →
    ∀ C : ℝ, 0 ≤ C →
      (∀ j (R : ℝ), 0 < R →
        (∫⁻ x in {x | |V j x| ≤ R}, ENNReal.ofReal (‖H j x‖ ^ 2)
          ∂riemannianVolume g) ≤ ENNReal.ofReal (C * R)) →
      ∀ L : ℝ, 0 < L →
        IntegrableOn (fun x ↦ ‖G x‖ ^ 2) {x | |v x| ≤ L} (riemannianVolume g) ∧
        (∫ x in {x | |v x| ≤ L}, ‖G x‖ ^ 2 ∂riemannianVolume g) ≤ C * L := by
  classical
  let _surfaceTruncatedMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  intro V v H G hV hv hH hG _hG32 hstrong hbound hweak C hC henergy L hL
  let μ := riemannianVolume g
  have hGn : Measurable (fun x ↦ ‖G x‖) := measurable_norm g G hG
  have hHn (j : ℕ) : Measurable (fun x ↦ ‖H j x‖) := measurable_norm g (H j) (hH j)
  obtain ⟨A, hA⟩ := hbound
  let B := (ENNReal.ofReal A).toReal
  have hHlp (j : ℕ) : MemLp (fun x ↦ ‖H j x‖) (3 / 2) μ :=
    (hA j).trans_lt ENNReal.ofReal_lt_top
  have hHB (j : ℕ) : (eLpNorm (fun x ↦ ‖H j x‖) (3 / 2) μ).toReal ≤ B :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA j)
  let _surfaceTruncatedHolder : ENNReal.HolderTriple (3 / 2) 3 1 := by
    apply ENNReal.HolderTriple.of_toReal
    norm_num
    constructor <;> norm_num
  have herror : Tendsto (fun j ↦ (eLpNorm (V j - v) 3 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hstrong
  have hfinite : ∀ᶠ j in atTop, MemLp (V j - v) 3 μ := by
    filter_upwards [(tendsto_order.1 hstrong).2 1 zero_lt_one] with j hj
    exact hj.trans (by norm_num)
  have habsm {w : M → ℝ} (hw : Measurable w) : Measurable (fun x ↦ |w x|) := by
    simpa only [Real.norm_eq_abs] using hw.norm
  -- Bounded Borel norming tests retain the boundary of the scalar sublevel.
  let s (N : ℝ) : Set M := {x | |v x| ≤ L ∧ ‖G x‖ ≤ N}
  have hs (N : ℝ) : MeasurableSet (s N) :=
    (measurableSet_le (habsm hv) measurable_const).inter (measurableSet_le hGn measurable_const)
  let f (N : ℝ) : M → ℝ := (s N).indicator (fun x ↦ ‖G x‖ ^ 2)
  have hfm (N : ℝ) : Measurable (f N) := (hGn.pow_const 2).indicator (hs N)
  have hf0 (N : ℝ) (x : M) : 0 ≤ f N x := by
    exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
  have hfint (N : ℝ) (_hN : 0 ≤ N) : Integrable (f N) μ := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (hfm N).aestronglyMeasurable (N ^ 2)
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (hf0 N x)]
    by_cases hx : x ∈ s N
    · change (s N).indicator (fun x ↦ ‖G x‖ ^ 2) x ≤ N ^ 2
      rw [indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) hx.2 2
    · simp only [f, indicator_of_notMem hx]
      positivity
  -- First allow an enlarged scalar sublevel, then pass to the weak limit.
  have htruncated (N : ℝ) (hN : 0 ≤ N) (R : ℝ) (hLR : L < R) :
      (∫ x, f N x ∂μ) ≤ C * R := by
    let X : ∀ x : M, TangentSpace model x := fun x ↦ if x ∈ s N then G x else 0
    have hXm : Measurable (fun x ↦ (X x : TangentBundle model M)) := by
      have hz : Measurable (fun x : M ↦ (⟨x, 0⟩ : TangentBundle model M)) :=
        (Trivialization.continuous_zeroSection ℝ (F := Plane) (E := TangentSpace model)).measurable
      have hm : Measurable (fun x ↦ if x ∈ s N then (G x : TangentBundle model M)
          else (⟨x, 0⟩ : TangentBundle model M)) := Measurable.ite (hs N) hG hz
      convert hm using 1
      funext x
      by_cases hx : x ∈ s N <;> simp only [X, hx, ite_true, ite_false]
    have hXn (x : M) : ‖X x‖ ≤ N := by
      dsimp [X]
      split_ifs with hx
      · exact hx.2
      · simpa using hN
    have hXlp : MemLp (fun x ↦ ‖X x‖) 3 μ := by
      apply MemLp.of_bound (measurable_norm g X hXm).aestronglyMeasurable N
      exact ae_of_all _ (fun x ↦ by simpa only [norm_norm] using hXn x)
    have hpair (x : M) : inner ℝ (G x) (X x) = f N x := by
      by_cases hx : x ∈ s N
      · simp only [X, ite_eq_left hx, f, indicator_of_mem hx, real_inner_self_eq_norm_sq]
      · simp only [X, ite_eq_right hx, f, indicator_of_notMem hx, inner_zero_right]
    have hXsq (x : M) : ‖X x‖ ^ 2 = f N x := by
      by_cases hx : x ∈ s N <;> simp [X, f, hx]
    have hweakX : Tendsto (fun j ↦ ∫ x, inner ℝ (H j x) (X x) ∂μ) atTop
        (𝓝 (∫ x, f N x ∂μ)) := by
      simpa only [hpair] using hweak X hXm hXlp
    let K := N / (R - L)
    have hgap : 0 < R - L := sub_pos.mpr hLR
    have hK : 0 ≤ K := div_nonneg hN hgap.le
    have hlim : Tendsto (fun j ↦ C * R + (∫ x, f N x ∂μ) +
        (2 * K * B) * (eLpNorm (V j - v) 3 μ).toReal) atTop
        (𝓝 (C * R + ∫ x, f N x ∂μ)) := by
      simpa using (herror.const_mul (2 * K * B)).const_add (C * R + ∫ x, f N x ∂μ)
    have hineq : ∀ᶠ j in atTop,
        2 * (∫ x, inner ℝ (H j x) (X x) ∂μ) ≤ C * R + (∫ x, f N x ∂μ) +
          (2 * K * B) * (eLpNorm (V j - v) 3 μ).toReal := by
      filter_upwards [hfinite] with j hj
      let E : M → ℝ := {x | |V j x| ≤ R}.indicator (fun x ↦ ‖H j x‖ ^ 2)
      have hEm : Measurable E := (hHn j |>.pow_const 2).indicator
        (measurableSet_le (habsm (hV j)) measurable_const)
      have hE0 (x : M) : 0 ≤ E x := indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
      have hEbound : (∫⁻ x, ENNReal.ofReal (E x) ∂μ) ≤ ENNReal.ofReal (C * R) := by
        have heq : (fun x ↦ ENNReal.ofReal (E x)) =
            {x | |V j x| ≤ R}.indicator (fun x ↦ ENNReal.ofReal (‖H j x‖ ^ 2)) := by
          funext x
          by_cases hx : |V j x| ≤ R <;> simp [E, hx]
        rw [heq, lintegral_indicator (measurableSet_le (habsm (hV j)) measurable_const)]
        exact henergy j R (hL.trans hLR)
      have hEi : Integrable E μ := ⟨hEm.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ hE0)).mpr
          (hEbound.trans_lt ENNReal.ofReal_lt_top)⟩
      have hEI : (∫ x, E x ∂μ) ≤ C * R := by
        apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (hL.trans hLR).le)).mp
        rw [ofReal_integral_eq_lintegral_ofReal hEi (ae_of_all _ hE0)]
        exact hEbound
      let d : M → ℝ := fun x ↦ ‖H j x‖ * |V j x - v x|
      have hd := scalar_holder_bound
        ((hHn j).mul (habsm ((hV j).sub hv))).aestronglyMeasurable (hHlp j) hj
        (f := d) (fun x ↦ by simp [d, norm_mul, Real.norm_eq_abs])
      have hdB : (∫ x, d x ∂μ) ≤ B * (eLpNorm (V j - v) 3 μ).toReal :=
        (le_abs_self _).trans (hd.2.trans
          (mul_le_mul_of_nonneg_right (hHB j) ENNReal.toReal_nonneg))
      have hPi := (scalar_holder_bound (measurable_pairing g (H j) X (hH j) hXm).aestronglyMeasurable
        (hHlp j) hXlp (fun x ↦ by
          simpa only [norm_norm] using norm_inner_le_norm (𝕜 := ℝ) (H j x) (X x))).1
      have hpoint (x : M) :
          2 * inner ℝ (H j x) (X x) ≤ E x + f N x + (2 * K) * d x := by
        have hd0 : 0 ≤ d x := mul_nonneg (norm_nonneg _) (abs_nonneg _)
        by_cases hx : x ∈ s N
        · have hnorm := real_inner_le_norm (H j x) (X x)
          by_cases hVx : |V j x| ≤ R
          · have hEx : E x = ‖H j x‖ ^ 2 := by simp [E, hVx]
            rw [hEx, ← hXsq]
            nlinarith [sq_nonneg (‖H j x‖ - ‖X x‖), mul_nonneg hK hd0]
          · have hdist : R - L ≤ |V j x - v x| := by
              have ht := abs_sub_abs_le_abs_sub (V j x) (v x)
              have hvx : |v x| ≤ L := hx.1
              linarith [lt_of_not_ge hVx]
            have hNK : N ≤ K * |V j x - v x| := by
              calc
                N = K * (R - L) := (div_mul_cancel₀ N hgap.ne').symm
                _ ≤ _ := mul_le_mul_of_nonneg_left hdist hK
            have hinner : inner ℝ (H j x) (X x) ≤ K * d x := by
              calc
                _ ≤ ‖H j x‖ * ‖X x‖ := hnorm
                _ ≤ ‖H j x‖ * N := mul_le_mul_of_nonneg_left (hXn x) (norm_nonneg _)
                _ ≤ ‖H j x‖ * (K * |V j x - v x|) :=
                  mul_le_mul_of_nonneg_left hNK (norm_nonneg _)
                _ = _ := by dsimp [d]; ring
            nlinarith [hE0 x, hf0 N x]
        · have hXx : X x = 0 := ite_eq_right hx
          rw [hXx, inner_zero_right, mul_zero]
          exact add_nonneg (add_nonneg (hE0 x) (hf0 N x))
            (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK) hd0)
      have hi := integral_mono (hPi.const_mul 2)
        ((hEi.add (hfint N hN)).add (hd.1.const_mul (2 * K))) hpoint
      simp only [Pi.add_apply] at hi
      rw [integral_const_mul, integral_add (f := fun x ↦ E x + f N x)
          (hEi.add (hfint N hN)) (hd.1.const_mul (2 * K)),
        integral_add hEi (hfint N hN), integral_const_mul] at hi
      have he := mul_le_mul_of_nonneg_left hdB (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK)
      nlinarith
    have hfinal := le_of_tendsto_of_tendsto (hweakX.const_mul 2) hlim hineq
    linarith
  -- Fatou removes the norm truncation without assuming finite limit energy.
  let E : M → ℝ := {x | |v x| ≤ L}.indicator (fun x ↦ ‖G x‖ ^ 2)
  have hEs : MeasurableSet {x | |v x| ≤ L} := measurableSet_le (habsm hv) measurable_const
  have hEm : Measurable E := (hGn.pow_const 2).indicator hEs
  have hE0 (x : M) : 0 ≤ E x := indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
  have hboundR (R : ℝ) (hLR : L < R) :
      (∫⁻ x, ENNReal.ofReal (E x) ∂μ) ≤ ENNReal.ofReal (C * R) := by
    have hconv (x : M) : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (f n x)) atTop
        (𝓝 (ENNReal.ofReal (E x))) := by
      apply tendsto_const_nhds.congr'
      obtain ⟨N, hN⟩ := exists_nat_ge ‖G x‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hGnN := hN.trans (Nat.cast_le.mpr hn)
      by_cases hx : |v x| ≤ L <;> simp [f, s, E, hx, hGnN]
    calc
      _ = ∫⁻ x, liminf (fun n : ℕ ↦ ENNReal.ofReal (f n x)) atTop ∂μ := by
        apply lintegral_congr
        intro x
        exact (hconv x).liminf_eq.symm
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop :=
        lintegral_liminf_le (fun n ↦ (hfm n).ennreal_ofReal)
      _ ≤ ENNReal.ofReal (C * R) := by
        refine liminf_le_of_frequently_le ?_ (isBoundedUnder_of ⟨0, fun _ ↦ bot_le⟩)
        apply Eventually.frequently
        exact Eventually.of_forall (fun n ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hfint n (Nat.cast_nonneg n))
            (ae_of_all _ (hf0 n))]
          exact ENNReal.ofReal_le_ofReal (htruncated n (Nat.cast_nonneg n) R hLR))
  have hEi : Integrable E μ := ⟨hEm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hE0)).mpr
      ((hboundR (L + 1) (by linarith)).trans_lt ENNReal.ofReal_lt_top)⟩
  -- Shrinking the enlarged sublevel gives the exact endpoint constant.
  have hEI : (∫ x, E x ∂μ) ≤ C * L := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε / (C + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hδeq : (C + 1) * δ = ε := mul_div_cancel₀ _ (by linarith)
    have hb : (∫ x, E x ∂μ) ≤ C * (L + δ) := by
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (by linarith))).mp
      rw [ofReal_integral_eq_lintegral_ofReal hEi (ae_of_all _ hE0)]
      exact hboundR (L + δ) (by linarith)
    nlinarith
  exact ⟨(integrable_indicator_iff hEs).mp hEi, by
    simpa only [E, integral_indicator hEs] using hEI⟩

end CriticalPoint
