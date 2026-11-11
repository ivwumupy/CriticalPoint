module

public import CriticalPoint.Analysis.HelmholtzEnergyDilation
public import CriticalPoint.Analysis.PlanarHelmholtzMoments
import CriticalPoint.Geometry.EnergyRatioProfileLimit
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! Local weak compactness for the weighted complementary gradient tensors in §6.2. -/

@[expose] public noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff ENNReal
namespace CriticalPoint

/-- The two coordinate vectors of the complex plane as a real Euclidean space. -/
def planarCoordinateAxis (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

theorem planarCoordinateAxis_norm (i : Fin 2) : ‖planarCoordinateAxis i‖ = 1 := by
  unfold planarCoordinateAxis
  split <;> simp

/-- Matrix coefficient of the gradient projection, extended by zero at a critical point. -/
def planarGradientProjectionEntry (u : ℂ → ℝ) (i j : Fin 2) (z : ℂ) : ℝ :=
  let d := fderiv ℝ u z
  (d (planarCoordinateAxis i) / ‖d‖) * (d (planarCoordinateAxis j) / ‖d‖)

/-- An entry of the weighted complementary projection, extended by zero
where the gradient vanishes. -/
def planarWeightedComplementEntry (u : ℂ → ℝ) (R : ℝ) (i j : Fin 2) (z : ℂ) : ℝ :=
  let d := fderiv ℝ u z
  let ρ := ‖d‖
  ρ / Real.sqrt (R ^ 2 * u z ^ 2 + ρ ^ 2) *
    ((if i = j then 1 else 0) - (d (planarCoordinateAxis i) / ρ) * (d (planarCoordinateAxis j) / ρ))

theorem planarWeightedComplementEntry_measurable {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (R : ℝ) (i j : Fin 2) : Measurable (planarWeightedComplementEntry u R i j) := by
  have hd := hu.continuous_fderiv (by simp)
  have hi := (hd.clm_apply (continuous_const (y := planarCoordinateAxis i))).measurable
  have hj := (hd.clm_apply (continuous_const (y := planarCoordinateAxis j))).measurable
  unfold planarWeightedComplementEntry
  exact (hd.norm.measurable.div (Real.continuous_sqrt.measurable.comp
    ((measurable_const.mul (hu.continuous.measurable.pow_const 2)).add
      (hd.norm.measurable.pow_const 2)))).mul
    (measurable_const.sub ((hi.div hd.norm.measurable).mul (hj.div hd.norm.measurable)))

theorem planarWeightedComplementEntry_abs_le (u : ℂ → ℝ) (R : ℝ)
    (i j : Fin 2) (z : ℂ) : |planarWeightedComplementEntry u R i j z| ≤ 2 := by
  let d := fderiv ℝ u z
  let E := R ^ 2 * u z ^ 2 + ‖d‖ ^ 2
  have hρ : ‖d‖ ≤ Real.sqrt E := by
    rw [← Real.sqrt_sq (norm_nonneg d)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hweight : |‖d‖ / Real.sqrt E| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
    by_cases h : Real.sqrt E = 0
    · simp [h]
    · exact (div_le_one (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h))).mpr hρ
  have hcoord (k : Fin 2) : |d (planarCoordinateAxis k) / ‖d‖| ≤ 1 := by
    by_cases h : ‖d‖ = 0
    · simp [h]
    · rw [abs_div, abs_of_nonneg (norm_nonneg _), div_le_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))]
      simpa [planarCoordinateAxis_norm] using d.le_opNorm (planarCoordinateAxis k)
  have hprod : |d (planarCoordinateAxis i) / ‖d‖ * (d (planarCoordinateAxis j) / ‖d‖)| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) zero_le_one
  have hdelta : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split <;> norm_num
  unfold planarWeightedComplementEntry
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right hweight (abs_nonneg _)).trans
  rw [one_mul]
  exact (abs_sub _ _).trans (by linarith)

abbrev dilationDiskMeasure (n : ℕ) := (volume : Measure ℂ).restrict (ball 0 (n + 1 : ℝ))

theorem planarWeightedComplementEntry_swap (u : ℂ → ℝ) (R : ℝ)
    (i j : Fin 2) (z : ℂ) :
    planarWeightedComplementEntry u R i j z = planarWeightedComplementEntry u R j i z := by
  simp only [planarWeightedComplementEntry, mul_comm, eq_comm]

theorem planar_differential_components_sq (d : ℂ →L[ℝ] ℝ) :
    d 1 ^ 2 + d Complex.I ^ 2 = ‖d‖ ^ 2 := by
  let g := (InnerProductSpace.toDual ℝ ℂ).symm d
  have he (v : ℂ) : inner ℝ g v = d v := InnerProductSpace.toDual_symm_apply
  rw [← he, ← he, ← (InnerProductSpace.toDual ℝ ℂ).symm.norm_map d]
  change _ = ‖g‖ ^ 2
  simpa [Complex.normSq_apply,pow_two] using (Complex.normSq_eq_norm_sq g)

theorem planarGradientProjectionEntry_abs_le (u : ℂ → ℝ) (i j : Fin 2) (z : ℂ) :
    |planarGradientProjectionEntry u i j z| ≤ 1 := by
  let d := fderiv ℝ u z
  have hc (k : Fin 2) : |d (planarCoordinateAxis k) / ‖d‖| ≤ 1 := by
    by_cases hz : d = 0
    · simp [hz]
    rw [abs_div, abs_of_nonneg (norm_nonneg _), div_le_one (norm_pos_iff.mpr hz)]
    simpa [planarCoordinateAxis_norm] using d.le_opNorm (planarCoordinateAxis k)
  change |(d (planarCoordinateAxis i) / ‖d‖) * (d (planarCoordinateAxis j) / ‖d‖)| ≤ _
  rw [abs_mul]
  simpa using mul_le_mul (hc i) (hc j) (abs_nonneg _) zero_le_one


/-- The weighted tensor has determinant zero and its trace equals the speed
ratio, including at zero gradients and zero energy. -/
theorem planarWeightedComplementEntry_trace_det (u : ℂ → ℝ) (R : ℝ) (z : ℂ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ planarWeightedComplementEntry u R i j z
    A.trace = ‖fderiv ℝ u z‖ / Real.sqrt (R ^ 2 * u z ^ 2 + ‖fderiv ℝ u z‖ ^ 2) ∧
      A.det = 0 := by
  intro A
  let d := fderiv ℝ u z
  let w := ‖d‖ / Real.sqrt (R ^ 2 * u z ^ 2 + ‖d‖ ^ 2)
  let x := d 1 / ‖d‖
  let y := d Complex.I / ‖d‖
  have ha : A 0 0 = w * (1 - x*x) := by simp [A,planarWeightedComplementEntry,planarCoordinateAxis,d,w,x]
  have hb : A 0 1 = w * (0 - x*y) := by simp [A,planarWeightedComplementEntry,planarCoordinateAxis,d,w,x,y]
  have hc : A 1 0 = w * (0 - y*x) := by simp [A,planarWeightedComplementEntry,planarCoordinateAxis,d,w,x,y]
  have he : A 1 1 = w * (1 - y*y) := by simp [A,planarWeightedComplementEntry,planarCoordinateAxis,d,w,y]
  change A.trace = w ∧ A.det = 0
  rw [Matrix.det_fin_two, show A.trace = A 0 0 + A 1 1 from Fin.sum_univ_two _, ha,hb,hc,he]
  by_cases h : ‖d‖ = 0
  · simp [w,h]
  · have hxy : x^2 + y^2 = 1 := by
      simp only [x,y,div_pow,← add_div,planar_differential_components_sq]
      exact div_self (pow_ne_zero _ h)
    constructor
    · linear_combination -w * hxy
    · linear_combination -w^2 * hxy

/-- The trace of the weighted complementary tensor converges in distributions
to the mean speed ratio of the sine-square profile. -/
theorem tendsto_planarWeightedComplement_trace (u : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hR : ∀ n, 0 < R n) (hTop : Tendsto R atTop atTop)
    (hEq : ∀ n x, -Laplacian.laplacian (u n) x = (R n)^2 * u n x)
    (hpos : ∀ n, ∀ᵐ x ∂volume, 0 < (R n)^2 * (u n x)^2 + ‖fderiv ℝ (u n) x‖^2)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (C : ℝ)
    (hlog : ∀ n, let E (x : ℂ) := (R n)^2 * (u n x)^2 + ‖fderiv ℝ (u n) x‖^2
      let L (x : ℂ) := |φ x| * ‖fderiv ℝ (fun y ↦ Real.log (E y)) x‖
      Integrable L ∧ (∫ x, L x) ≤ C) :
    Tendsto (fun n ↦ ∫ x, φ x * (planarWeightedComplementEntry (u n) (R n) 0 0 x +
      planarWeightedComplementEntry (u n) (R n) 1 1 x)) atTop (𝓝 ((2/Real.pi) * ∫ x, φ x)) := by
  let P (n : ℕ) (x : ℂ) := (R n)^2 * u n x ^ 2
  let K (n : ℕ) (x : ℂ) := ‖fderiv ℝ (u n) x‖^2
  let E (n : ℕ) (x : ℂ) := P n x + K n x
  let t (n : ℕ) (x : ℂ) := P n x / E n x
  have hm (n : ℕ) : Measurable (t n) := by
    have hPc : Continuous (P n) := continuous_const.mul ((hu n).continuous.pow 2)
    have hKc : Continuous (K n) := ((hu n).continuous_fderiv (by simp)).norm.pow 2
    exact hPc.measurable.div (hPc.add hKc).measurable
  have hr (n : ℕ) (x : ℂ) : 0 ≤ t n x ∧ t n x ≤ 1 := by
    have hP : 0 ≤ P n x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hK : 0 ≤ K n x := sq_nonneg _
    have hE : 0 ≤ E n x := add_nonneg hP hK
    refine ⟨div_nonneg hP hE, ?_⟩
    by_cases hz : E n x = 0
    · simp [t, hz]
    · exact (div_le_one (lt_of_le_of_ne hE (Ne.symm hz))).mpr (le_add_of_nonneg_right hK)
  have h := tendsto_sqrt_one_sub_of_sine_square_moments volume t hm hr φ
    (hφ.continuous.integrable_of_hasCompactSupport hc)
    (tendsto_planar_helmholtz_moments u R hu hR hTop hEq hpos φ hφ hc C hlog)
  apply h.congr
  intro n
  apply integral_congr_ae
  filter_upwards [hpos n] with x hx
  have htr := (planarWeightedComplementEntry_trace_det (u n) (R n) x).1
  change (∑ i : Fin 2, planarWeightedComplementEntry (u n) (R n) i i x) = _ at htr
  rw [Fin.sum_univ_two] at htr
  change _ + _ = ‖fderiv ℝ (u n) x‖ / Real.sqrt (E n x) at htr
  rw [htr]
  congr 1
  have he : 1 - t n x = K n x / E n x := by
    change 0 < E n x at hx
    dsimp only [t]
    field_simp
    dsimp only [E]
    ring
  rw [he,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

/-- Extract every entry and every disk simultaneously. The measures in each
pairing are the original restrictions of planar Lebesgue measure. -/
theorem planarWeightedComplementEntry_weak_subsequence (u : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hu : ∀ k, ContDiff ℝ ∞ (u k)) :
    ∃ (k : ℕ → ℕ) (A : ∀ n : ℕ, Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n)),
      StrictMono k ∧ ∀ (n : ℕ) (i j : Fin 2) (ψ : Lp ℝ 2 (dilationDiskMeasure n)),
        Tendsto (fun l ↦ ∫ z, planarWeightedComplementEntry (u (k l)) (R (k l)) i j z * ψ z
          ∂dilationDiskMeasure n) atTop (𝓝 (∫ z, A n i j z * ψ z ∂dilationDiskMeasure n)) := by
  let T := ℕ × Fin 2 × Fin 2
  let μ (t : T) := dilationDiskMeasure t.1
  let (t : T) : IsFiniteMeasure (μ t) := ⟨by
    simpa only [μ, dilationDiskMeasure, Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ := (volume : Measure ℂ)) (x := 0) (r := (t.1 : ℝ) + 1))⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let V (t : T) : Type := Lp ℝ 2 (μ t)
  let F (t : T) (l : ℕ) := planarWeightedComplementEntry (u l) (R l) t.2.1 t.2.2
  have hF (t : T) (l : ℕ) : MemLp (F t l) 2 (μ t) := by
    apply MemLp.of_bound (planarWeightedComplementEntry_measurable (hu l) ..).aestronglyMeasurable 2
    exact .of_forall (fun z ↦ planarWeightedComplementEntry_abs_le _ _ _ _ z)
  let B (t : T) := (eLpNorm (fun _ : ℂ ↦ (2 : ℝ)) 2 (μ t)).toReal
  let D (t : T) := InnerProductSpace.toDual ℝ (V t)
  let S (t : T) : Set (WeakDual ℝ (V t)) :=
    WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ (V t)) (B t)
  have hc (t : T) : IsCompact (S t) := WeakDual.isCompact_closedBall .. 
  let (t : T) : CompactSpace (S t) := isCompact_iff_compactSpace.mp (hc t)
  let (t : T) : TopologicalSpace.MetrizableSpace (S t) :=
    WeakDual.metrizable_of_isCompact ℝ (V t) (S t) (hc t)
  let a (l : ℕ) (t : T) : S t := ⟨StrongDual.toWeakDual (D t ((hF t l).toLp (F t l))), by
    change dist (D t ((hF t l).toLp (F t l))) 0 ≤ B t
    rw [dist_zero_right, LinearIsometryEquiv.norm_map, Lp.norm_toLp]
    apply ENNReal.toReal_mono (memLp_const (μ := μ t) (2 : ℝ)).eLpNorm_ne_top
    apply eLpNorm_mono (hF t l).aestronglyMeasurable
    intro z
    simpa only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      planarWeightedComplementEntry_abs_le (u l) (R l) t.2.1 t.2.2 z⟩
  obtain ⟨v, k, hk, hlim⟩ := CompactSpace.tendsto_subseq a
  let W (t : T) := (D t).symm (WeakDual.toStrongDual (v t).val)
  refine ⟨k, fun n i j ↦ W (n,i,j), hk, ?_⟩
  intro n i j ψ
  let t : T := (n,i,j)
  have hlim' : Tendsto (fun l ↦ (a (k l) t).val) atTop (𝓝 (v t).val) :=
    (continuous_subtype_val.tendsto _).comp (((continuous_apply t).tendsto _).comp hlim)
  have hweak := ((WeakDual.eval_continuous (ψ : V t)).tendsto _).comp hlim'
  have hpair (f g : Lp ℝ 2 (μ t)) : inner ℝ f g = ∫ z, f z * g z ∂μ t := by
    simp only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm]
  have hout : (v t).val ψ = inner ℝ (W t) ψ := InnerProductSpace.toDual_symm_apply.symm
  rw [hout, hpair] at hweak
  apply hweak.congr
  intro l
  change inner ℝ ((hF t (k l)).toLp (F t (k l))) ψ = _
  rw [hpair]
  exact integral_congr_ae ((hF t (k l)).coeFn_toLp.mul EventuallyEq.rfl)

/-- Symmetry and distributional row divergence pass through the weak
extraction on the same disk. -/
theorem planarWeightedComplement_weak_limit_equations (n : ℕ) (u : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n))
    (hA : ∀ i j (ψ : Lp ℝ 2 (dilationDiskMeasure n)),
      Tendsto (fun l ↦ ∫ z, planarWeightedComplementEntry (u l) (R l) i j z * ψ z
        ∂dilationDiskMeasure n) atTop (𝓝 (∫ z, A i j z * ψ z ∂dilationDiskMeasure n))) :
    (∀ i j, A i j = A j i) ∧
    ∀ (i : Fin 2) (ψ : TestFunction (⟨ball 0 (n + 1 : ℝ), isOpen_ball⟩ :
        TopologicalSpace.Opens ℂ) ℝ ⊤),
      let D := fun (j : Fin 2) (z : ℂ) ↦ fderiv ℝ (ψ : ℂ → ℝ) z (planarCoordinateAxis j)
      Tendsto (fun l ↦ -(∑ j, ∫ z, planarWeightedComplementEntry (u l) (R l) i j z * D j z
        ∂dilationDiskMeasure n)) atTop (𝓝 (-(∑ j, ∫ z, A i j z * D j z ∂dilationDiskMeasure n))) := by
  constructor
  · intro i j
    apply ext_inner_right ℝ
    intro ψ
    have eq := tendsto_nhds_unique (hA i j ψ)
      ((hA j i ψ).congr (fun _ ↦ by simp only [planarWeightedComplementEntry_swap _ _ j i]))
    simpa only [L2.inner_def,RCLike.inner_apply,conj_trivial,mul_comm] using eq
  · intro i ψ D
    have hm (j : Fin 2) : MemLp (D j) 2 (dilationDiskMeasure n) :=
      ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := planarCoordinateAxis j))).memLp_of_hasCompactSupport
        ((ψ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ ↦ L (planarCoordinateAxis j))
          (by simp))
    have ht (j : Fin 2) : Tendsto (fun l ↦ ∫ z, planarWeightedComplementEntry (u l) (R l) i j z *
        D j z ∂dilationDiskMeasure n) atTop (𝓝 (∫ z, A i j z * D j z ∂dilationDiskMeasure n)) := by
      have h := hA i j ((hm j).toLp (D j))
      have he (F : ℂ → ℝ) : (∫ z, F z * ((hm j).toLp (D j)) z ∂dilationDiskMeasure n) =
          ∫ z, F z * D j z ∂dilationDiskMeasure n :=
        integral_congr_ae (EventuallyEq.rfl.mul (hm j).coeFn_toLp)
      simpa only [he] using h
    simpa only [Fin.sum_univ_two] using ((ht 0).add (ht 1)).neg

/-- The same scalar limit and one further strict subsequence carry the weak
weighted tensor limits of the normalized Helmholtz dilations on all disks. -/
theorem helmholtzDilation_scalar_tensor_subsequence (U : ℂ → ℝ) (hU : ContDiff ℝ ∞ U)
    (R : ℕ → ℝ) (p : ℕ → ℕ) (hp : StrictMono p) (w : ℂ → ℝ)
    (hw : ∀ r > 0, Tendsto (fun l ↦ eLpNorm ((fun z : ℂ ↦
      Real.log (helmholtzEnergy U (R (p l) • z)) -
        diskMean (fun y ↦ Real.log (helmholtzEnergy U y)) (R (p l))) - w) 1
          (volume.restrict (ball 0 r))) atTop (𝓝 0)) :
    ∃ (q : ℕ → ℕ) (A : ∀ n : ℕ, Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n)),
      StrictMono q ∧ StrictMono (p ∘ q) ∧
      (∀ r > 0, Tendsto (fun l ↦ eLpNorm ((fun z : ℂ ↦
        Real.log (helmholtzEnergy U (R (p (q l)) • z)) -
          diskMean (fun y ↦ Real.log (helmholtzEnergy U y)) (R (p (q l)))) - w) 1
            (volume.restrict (ball 0 r))) atTop (𝓝 0)) ∧
      ∀ (n : ℕ) (i j : Fin 2) (ψ : Lp ℝ 2 (dilationDiskMeasure n)),
        Tendsto (fun l ↦ ∫ z, planarWeightedComplementEntry
          (helmholtzDilation U (R (p (q l)))) (R (p (q l))) i j z * ψ z ∂dilationDiskMeasure n)
          atTop (𝓝 (∫ z, A n i j z * ψ z ∂dilationDiskMeasure n)) := by
  have hs (a : ℝ) : ContDiff ℝ ∞ (helmholtzDilation U a) :=
    contDiff_const.mul (hU.comp (contDiff_id.const_smul a))
  obtain ⟨q,A,hq,hA⟩ := planarWeightedComplementEntry_weak_subsequence
    (fun j ↦ helmholtzDilation U (R (p j))) (R ∘ p) (fun j ↦ hs _)
  exact ⟨q,A,hq,hp.comp hq,fun r hr ↦ (hw r hr).comp hq.tendsto_atTop,hA⟩

end CriticalPoint
