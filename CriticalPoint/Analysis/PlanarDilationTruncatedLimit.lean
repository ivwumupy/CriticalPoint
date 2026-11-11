module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Lower semicontinuity of the planar truncated energies under dilation limits. -/

public section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace CriticalPoint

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


set_option maxHeartbeats 1500000 in
private theorem planar_sublevel_measure_bound
    {μ : Measure ℂ} [IsFiniteMeasure μ]
    (V : ℕ → ℂ → ℝ) (v : ℂ → ℝ)
    (H : ℕ → ℂ → ℂ) (G : ℂ → ℂ)
    (hV : ∀ j, Measurable (V j)) (hv : Measurable v)
    (hH : ∀ j, MemLp (H j) (3/2) μ) (hG : Measurable G)
    (hstrong : Tendsto (fun j ↦ eLpNorm (V j - v) 1 μ) atTop (𝓝 0))
    {A : ℝ} (hA : ∀ j, eLpNorm (H j) (3/2) μ ≤ ENNReal.ofReal A)
    (hweak : ∀ X : ℂ → ℂ, MemLp X 3 μ →
      Tendsto (fun j ↦ ∫ x, inner ℝ (H j x) (X x) ∂μ) atTop
        (𝓝 (∫ x, inner ℝ (G x) (X x) ∂μ)))
    {C : ℝ} (hC : 0 ≤ C)
    (henergy : ∀ j (R : ℝ), 0 < R →
      IntegrableOn (fun x ↦ ‖H j x‖ ^ 2) {x | |V j x| ≤ R} μ ∧
        (∫ x in {x | |V j x| ≤ R}, ‖H j x‖ ^ 2 ∂μ) ≤ C * R) :
    ∀ L : ℝ, 0 < L →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) {x | |v x| ≤ L} μ ∧
      (∫ x in {x | |v x| ≤ L}, ‖G x‖ ^ 2 ∂μ) ≤ C * L := by
  classical
  intro L hL
  have hGn : Measurable (fun x ↦ ‖G x‖) := hG.norm
  let B := (ENNReal.ofReal A).toReal
  have hHlp (j : ℕ) := (hH j).norm
  have hHB (j : ℕ) : (eLpNorm (fun x ↦ ‖H j x‖) (3/2) μ).toReal ≤ B := by
    rw [eLpNorm_norm _ (hH j).aestronglyMeasurable]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA j)
  let : ENNReal.HolderTriple (3 / 2) 3 1 := by
    apply ENNReal.HolderTriple.of_toReal
    norm_num
    constructor <;> norm_num
  have habsm {w : ℂ → ℝ} (hw : Measurable w) : Measurable (fun x ↦ |w x|) := by
    simpa only [Real.norm_eq_abs] using hw.norm
  -- Bounded Borel norming tests retain the boundary of the scalar sublevel.
  let s (N : ℝ) : Set ℂ := {x | |v x| ≤ L ∧ ‖G x‖ ≤ N}
  have hs (N : ℝ) : MeasurableSet (s N) :=
    (measurableSet_le (habsm hv) measurable_const).inter (measurableSet_le hGn measurable_const)
  let f (N : ℝ) : ℂ → ℝ := (s N).indicator (fun x ↦ ‖G x‖ ^ 2)
  have hfm (N : ℝ) : Measurable (f N) := (hGn.pow_const 2).indicator (hs N)
  have hf0 (N : ℝ) (x : ℂ) : 0 ≤ f N x := by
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
    let X : ℂ → ℂ := fun x ↦ if x ∈ s N then G x else 0
    have hXm : Measurable X := Measurable.ite (hs N) hG measurable_const
    have hXn (x : ℂ) : ‖X x‖ ≤ N := by
      dsimp [X]
      split_ifs with hx
      · exact hx.2
      · simpa using hN
    have hXlp : MemLp (fun x ↦ ‖X x‖) 3 μ := by
      apply MemLp.of_bound hXm.norm.aestronglyMeasurable N
      exact ae_of_all _ (fun x ↦ by simpa only [norm_norm] using hXn x)
    have hpair (x : ℂ) : inner ℝ (G x) (X x) = f N x := by
      by_cases hx : x ∈ s N
      · simp only [X, ite_eq_left hx, f, indicator_of_mem hx, real_inner_self_eq_norm_sq]
      · simp only [X, ite_eq_right hx, f, indicator_of_notMem hx, inner_zero_right]
    have hXsq (x : ℂ) : ‖X x‖ ^ 2 = f N x := by
      by_cases hx : x ∈ s N <;> simp [X, f, hx]
    have hweakX : Tendsto (fun j ↦ ∫ x, inner ℝ (H j x) (X x) ∂μ) atTop
        (𝓝 (∫ x, f N x ∂μ)) := by
      simpa only [hpair] using hweak X ((memLp_norm_iff hXm.aestronglyMeasurable).mp hXlp)

    let bad (j : ℕ) := {x | R - L ≤ ‖V j x - v x‖}
    let b (j : ℕ) := (bad j).indicator (fun _ : ℂ ↦ (1:ℝ))
    have hm (j : ℕ) : MeasurableSet (bad j) :=
      measurableSet_le measurable_const (((hV j).sub hv).norm)
    have hgap := sub_pos.mpr hLR
    have hmeas : Tendsto (fun j ↦ μ (bad j)) atTop (𝓝 0) :=
      (tendstoInMeasure_iff_norm.mp
        (tendstoInMeasure_of_tendsto_eLpNorm (μ := μ) (f := V) (g := v) one_ne_zero hstrong)) _ hgap
    have hb (j : ℕ) : MemLp (b j) 3 μ := (memLp_const (1:ℝ)).indicator (hm j).nullMeasurableSet
    have herror : Tendsto (fun j ↦ (eLpNorm (b j) 3 μ).toReal) atTop (𝓝 0) := by
      have hh := (ENNReal.continuous_rpow_const (y := 1/(3:ℝ))).continuousAt.tendsto.comp hmeas
      have he : Tendsto (fun j ↦ eLpNorm (b j) 3 μ) atTop (𝓝 0) := by
        simpa [b, eLpNorm_indicator_const (hm _).nullMeasurableSet (by norm_num : (3:ℝ≥0∞) ≠ 0)
          (by norm_num : (3:ℝ≥0∞) ≠ ⊤), Function.comp_def] using hh
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
    have hlim : Tendsto (fun j ↦ C * R + (∫ x, f N x ∂μ) +
        (2 * N * B) * (eLpNorm (b j) 3 μ).toReal) atTop
        (𝓝 (C * R + ∫ x, f N x ∂μ)) := by
      simpa using (herror.const_mul (2 * N * B)).const_add (C * R + ∫ x, f N x ∂μ)
    have hineq : ∀ᶠ j in atTop,
        2 * (∫ x, inner ℝ (H j x) (X x) ∂μ) ≤ C * R + (∫ x, f N x ∂μ) +
          (2 * N * B) * (eLpNorm (b j) 3 μ).toReal := by
      filter_upwards with j
      let E := {x | |V j x| ≤ R}.indicator (fun x ↦ ‖H j x‖ ^ 2)
      have hE0 (x : ℂ) : 0 ≤ E x := indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
      have hEs := measurableSet_le (habsm (hV j)) (measurable_const (a := R))
      have hEi := (henergy j R (hL.trans hLR)).1.integrable_indicator hEs
      have hEI : (∫ x, E x ∂μ) ≤ C * R := by
        rw [show (∫ x, E x ∂μ) = _ from integral_indicator hEs]
        exact (henergy j R (hL.trans hLR)).2
      let d := fun x ↦ ‖H j x‖ * b j x
      have hd := scalar_holder_bound
        ((hH j).aestronglyMeasurable.norm.mul (hb j).aestronglyMeasurable) (hHlp j) (hb j)
        (f := d) (fun x ↦ by simp [d, norm_mul])
      have hdB : (∫ x, d x ∂μ) ≤ B * (eLpNorm (b j) 3 μ).toReal :=
        (le_abs_self _).trans (hd.2.trans
          (mul_le_mul_of_nonneg_right (hHB j) ENNReal.toReal_nonneg))
      have hPi := (scalar_holder_bound (continuous_inner.comp_aestronglyMeasurable ((hH j).aestronglyMeasurable.prodMk hXm.aestronglyMeasurable))
        (hHlp j) hXlp (fun x ↦ by
          simpa only [norm_norm] using norm_inner_le_norm (𝕜 := ℝ) (H j x) (X x))).1
      have hpoint (x : ℂ) :
          2 * inner ℝ (H j x) (X x) ≤ E x + f N x + (2 * N) * d x := by
        have hd0 : 0 ≤ d x := mul_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
        by_cases hx : x ∈ s N
        · have hnorm := real_inner_le_norm (H j x) (X x)
          by_cases hVx : |V j x| ≤ R
          · have hEx : E x = ‖H j x‖ ^ 2 := by simp [E, hVx]
            rw [hEx, ← hXsq]
            nlinarith [sq_nonneg (‖H j x‖ - ‖X x‖), mul_nonneg hN hd0]
          · have hx' : x ∈ bad j := by
              change R - L ≤ |V j x - v x|
              linarith [abs_sub_abs_le_abs_sub (V j x) (v x), hx.1, lt_of_not_ge hVx]
            have hx'' : d x = ‖H j x‖ := by simp [d,b,hx']
            rw [hx'']
            nlinarith [hE0 x, hf0 N x, mul_le_mul_of_nonneg_left (hXn x) (norm_nonneg (H j x))]
        · have hXx : X x = 0 := ite_eq_right hx
          rw [hXx, inner_zero_right, mul_zero]
          positivity [hE0 x, hf0 N x]
      have hi := integral_mono (hPi.const_mul 2)
        ((hEi.add (hfint N hN)).add (hd.1.const_mul (2 * N))) hpoint
      simp only [Pi.add_apply] at hi
      rw [integral_const_mul, integral_add (f := fun x ↦ E x + f N x)
          (hEi.add (hfint N hN)) (hd.1.const_mul (2 * N)),
        integral_add hEi (hfint N hN), integral_const_mul] at hi
      have he := mul_le_mul_of_nonneg_left hdB (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN)
      nlinarith
    have hfinal := le_of_tendsto_of_tendsto (hweakX.const_mul 2) hlim hineq
    linarith
  -- Fatou removes the norm truncation without assuming finite limit energy.
  let E : ℂ → ℝ := {x | |v x| ≤ L}.indicator (fun x ↦ ‖G x‖ ^ 2)
  have hEs : MeasurableSet {x | |v x| ≤ L} := measurableSet_le (habsm hv) measurable_const
  have hEm : Measurable E := (hGn.pow_const 2).indicator hEs
  have hE0 (x : ℂ) : 0 ≤ E x := indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
  have hboundR (R : ℝ) (hLR : L < R) :
      (∫⁻ x, ENNReal.ofReal (E x) ∂μ) ≤ ENNReal.ofReal (C * R) := by
    have hconv (x : ℂ) : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (f n x)) atTop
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

private theorem planar_weak_vector_tests {μ : Measure ℂ} {H : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hH : ∀ j, MemLp (H j) (3 / 2) μ) (hG : MemLp G (3 / 2) μ)
    (hw : ∀ v : ℂ, ∀ ψ : ℂ → ℝ, MemLp ψ 3 μ →
      Tendsto (fun j ↦ ∫ x, inner ℝ (H j x) v * ψ x ∂μ) atTop
        (𝓝 (∫ x, inner ℝ (G x) v * ψ x ∂μ))) :
    ∀ X : ℂ → ℂ, MemLp X 3 μ → Tendsto (fun j ↦ ∫ x, inner ℝ (H j x) (X x) ∂μ) atTop
      (𝓝 (∫ x, inner ℝ (G x) (X x) ∂μ)) := by
  let : ENNReal.HolderTriple (3 / 2) 3 1 := by
    apply ENNReal.HolderTriple.of_toReal
    norm_num
    constructor <;> norm_num
  intro X hX
  have hre : MemLp (fun x ↦ (X x).re) 3 μ := hX.continuousLinearMap_comp Complex.reCLM
  have him : MemLp (fun x ↦ (X x).im) 3 μ := hX.continuousLinearMap_comp Complex.imCLM
  have he {F : ℂ → ℂ} (hF : MemLp F (3 / 2) μ) :
      (∫ x, inner ℝ (F x) (X x) ∂μ) =
      (∫ x, inner ℝ (F x) 1 * (X x).re ∂μ) +
        ∫ x, inner ℝ (F x) Complex.I * (X x).im ∂μ := by
    rw [← integral_add (f := fun x ↦ inner ℝ (F x) 1 * (X x).re)
      (g := fun x ↦ inner ℝ (F x) Complex.I * (X x).im) ((hF.inner_const (1 : ℂ)).integrable_mul hre)
      ((hF.inner_const Complex.I).integrable_mul him)]
    apply integral_congr_ae
    filter_upwards with x
    simp [Complex.inner, Complex.mul_re]
    ring
  simpa only [he (hH _), he hG] using (hw 1 _ hre).add (hw Complex.I _ him)

/-- The truncated Dirichlet bound survives local strong L¹ convergence of the
centered dilations and weak L³⁄² convergence of the two gradient components.
The original finite measure may, in particular, be restriction to a disk. -/
theorem planar_truncated_energy_of_L1_weak_gradient {μ : Measure ℂ} [IsFiniteMeasure μ]
    (V : ℕ → ℂ → ℝ) (v : ℂ → ℝ) (H : ℕ → ℂ → ℂ) (G : ℂ → ℂ)
    (hV : ∀ j, Measurable (V j)) (hv : AEStronglyMeasurable v μ)
    (hH : ∀ j, MemLp (H j) (3/2) μ) (hG : MemLp G (3/2) μ)
    (hstrong : Tendsto (fun j ↦ eLpNorm (V j - v) 1 μ) atTop (𝓝 0))
    {A : ℝ} (hA : ∀ j, eLpNorm (H j) (3/2) μ ≤ ENNReal.ofReal A)
    (hweak : ∀ u : ℂ, ∀ ψ : ℂ → ℝ, MemLp ψ 3 μ →
      Tendsto (fun j ↦ ∫ x, inner ℝ (H j x) u * ψ x ∂μ) atTop
        (𝓝 (∫ x, inner ℝ (G x) u * ψ x ∂μ)))
    {C : ℝ} (hC : 0 ≤ C)
    (henergy : ∀ j (R : ℝ), 0 < R →
      IntegrableOn (fun x ↦ ‖H j x‖ ^ 2) {x | |V j x| ≤ R} μ ∧
        (∫ x in {x | |V j x| ≤ R}, ‖H j x‖ ^ 2 ∂μ) ≤ C * R) :
    ∀ L : ℝ, 0 < L →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) {x | |v x| < L} μ ∧
      (∫ x in {x | |v x| < L}, ‖G x‖ ^ 2 ∂μ) ≤ C * L := by
  intro L hL
  let F := hG.aestronglyMeasurable.mk G
  let w := hv.mk v
  have hF : G =ᵐ[μ] F := hG.aestronglyMeasurable.ae_eq_mk
  have hw : v =ᵐ[μ] w := hv.ae_eq_mk
  obtain ⟨hi,hb⟩ := planar_sublevel_measure_bound V w H F hV hv.measurable_mk hH
    hG.aestronglyMeasurable.measurable_mk (hstrong.congr (fun _ ↦
      eLpNorm_congr_ae (EventuallyEq.rfl.sub hw))) hA (fun X hX ↦ by
      have hh := planar_weak_vector_tests hH hG hweak X hX
      have he : (∫ x, inner ℝ (G x) (X x) ∂μ) = ∫ x, inner ℝ (F x) (X x) ∂μ :=
        integral_congr_ae (hF.mono fun x hx ↦ by simp [hx])
      rwa [he] at hh) hC henergy L hL
  have heS : {x | |v x| ≤ L} =ᵐ[μ] {x | |w x| ≤ L} :=
    hw.mono fun x hx ↦ by simp only [mem_ofPred_eq, hx]
  have hev : (fun x ↦ ‖G x‖ ^ 2) =ᵐ[μ] (fun x ↦ ‖F x‖ ^ 2) :=
    hF.mono fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx
  have hif : IntegrableOn (fun x ↦ ‖G x‖ ^ 2) {x | |v x| ≤ L} μ :=
    ((integrableOn_congr_set_ae heS).mpr hi).congr (ae_restrict_of_ae hev.symm)
  have heq : (∫ x in {x | |v x| ≤ L}, ‖G x‖ ^ 2 ∂μ) =
      ∫ x in {x | |w x| ≤ L}, ‖F x‖ ^ 2 ∂μ :=
    (integral_congr_ae (ae_restrict_of_ae hev)).trans (setIntegral_congr_set heS)
  have hsub : {x | |v x| < L} ⊆ {x | |v x| ≤ L} := fun x hx ↦ le_of_lt (show |v x| < L from hx)
  exact ⟨hif.mono_set hsub,
    (setIntegral_mono_set hif (.of_forall fun _ ↦ sq_nonneg _) (.of_forall hsub)).trans
      (heq.le.trans hb)⟩
end CriticalPoint
