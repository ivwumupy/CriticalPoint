module

public import CriticalPoint.Analysis.LocalEllipticScalarGradientBound
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic

/-!
Uniform interior gradient control for a smooth finite system on nested balls in
a real Hilbert plane. The principal coefficient is smooth and coercive, and the
first- and zeroth-order coupling coefficients are smooth. For fixed coefficients
and balls, a positive constant is chosen before the solution and forcing. Each
inner component gradient is bounded by that constant times the sum of the outer
L3 forcing norms and L2 solution and gradient norms. The supplied Hilbert and
measurable structures, native volume, actual Riesz gradient, and compact-test
weak equation are retained; the principal coefficient need not be symmetric.

Choose two intermediate radii r < t < s < R and bound the coupling coefficients
on the closed s-ball. Finite outer volume bounds the L2 forcing by its L3 norm.
The literal coupled source is then bounded in L2 on s, so
`local_elliptic_scalar_W13_bound` controls every component and its gradient in L3
on t. Summing those estimates bounds the coupled source in L3 on t. Applying
`local_elliptic_scalar_gradient_bound` from t to r and combining constants removes
all intermediate norms. Private helpers justify source membership and norm
bounds, restriction of the genuine weak equation, and the coefficient bounds.

This is the local p′ = 3 system estimate used for the quantitative elliptic and
Sobolev steps in Gu–Yau, `critical-points.pdf`, Theorem 3.6, p. 11. The system has
the same scalar principal part and literal lower-order terms as
`local_elliptic_system_all_weak_jets`. The tensor divergence estimate and the
paper's broader all-exponent conclusion are assembled separately.
-/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

@[expose] public noncomputable section
namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private abbrev normp {V : Type*} [NormedAddCommGroup V]
    (f : E → V) (p : ℝ≥0∞) (μ : Measure E) : ℝ := (eLpNorm f p μ).toReal

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem normp_add {μ : Measure E} {p : ℝ≥0∞} {f g : E → ℝ}
    (hp : 1 ≤ p) (hf : MemLp f p μ) (hg : MemLp g p μ) :
    normp (fun x ↦ f x + g x) p μ ≤ normp f p μ + normp g p μ := by
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp)).trans_eq (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem normp_sum {I : Type*} [Fintype I] {μ : Measure E} {p : ℝ≥0∞}
    {f : I → E → ℝ} (hp : 1 ≤ p) (hf : ∀ i, MemLp (f i) p μ) :
    normp (fun x ↦ ∑ i, f i x) p μ ≤ ∑ i, normp (f i) p μ := by
  classical
  have hn : (∑ i, eLpNorm (f i) p μ) ≠ (∞ : ℝ≥0∞) := by
    exact ENNReal.sum_ne_top.mpr (fun i _ ↦ (hf i).eLpNorm_ne_top)
  have h := ENNReal.toReal_mono hn (eLpNorm_sum_le (s := Finset.univ) (f := f) hp)
  have heq : (fun x ↦ ∑ i, f i x) = ∑ i, f i := by funext x; simp only [Finset.sum_apply]
  rw [heq]
  exact h.trans_eq (ENNReal.toReal_sum (fun i _ ↦ (hf i).eLpNorm_ne_top))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem normp_le_mul {V : Type*} [NormedAddCommGroup V]
    {μ : Measure E} {p : ℝ≥0∞} {f : E → ℝ} {g : E → V} {C : ℝ}
    (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) :
    normp f p μ ≤ C * normp g p μ := by
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf hb p
  have hn : ENNReal.ofReal C * eLpNorm g p μ ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top
  exact (ENNReal.toReal_mono hn h).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem normp_mono_measure {V : Type*} [NormedAddCommGroup V]
    {μ ν : Measure E} {p : ℝ≥0∞} {f : E → V}
    (hf : MemLp f p μ) (hm : ν ≤ μ) : normp f p ν ≤ normp f p μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hm)

private theorem normp_two_le_three {a : E} {R : ℝ} {f : E → ℝ}
    (hf : MemLp f 3 (volume.restrict (Metric.ball a R))) :
    normp f 2 (volume.restrict (Metric.ball a R)) ≤
      ((volume (Metric.ball a R)) ^ (1 / 6 : ℝ)).toReal *
        normp f 3 (volume.restrict (Metric.ball a R)) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 3)
    (by norm_num) hf.aestronglyMeasurable
  have he : 1 / (2 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal = (1 / 6 : ℝ) := by norm_num
  rw [Measure.restrict_apply_univ, he] at h
  have hn : eLpNorm f 3 (volume.restrict (Metric.ball a R)) *
      (volume (Metric.ball a R)) ^ (1 / 6 : ℝ) ≠ (∞ : ℝ≥0∞) := by
    apply ENNReal.mul_ne_top hf.eLpNorm_ne_top
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_ball_lt_top.ne).ne
  exact (ENNReal.toReal_mono hn h).trans_eq (by rw [ENNReal.toReal_mul, mul_comm])

private theorem source_bound {I : Type*} [Fintype I]
    {U : TopologicalSpace.Opens E} {p : ℝ≥0∞} (hp : 1 ≤ p) (hdim : Module.finrank ℝ E = 2)
    {u F : I → E → ℝ} {G : I → E → E}
    {B : I → I → Fin (Module.finrank ℝ E) → E → ℝ} {Z : I → I → E → ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ i, MemLp (u i) p (volume.restrict U))
    (hG : ∀ i, MemLp (G i) p (volume.restrict U))
    (hF : ∀ i, MemLp (F i) p (volume.restrict U))
    (hB : ∀ i j k, ContinuousOn (B i j k) U)
    (hZ : ∀ i j, ContinuousOn (Z i j) U)
    (hBM : ∀ i j k x, x ∈ U → ‖B i j k x‖ ≤ M)
    (hZM : ∀ i j x, x ∈ U → ‖Z i j x‖ ≤ M) (i : I) :
    let f := fun x ↦ F i x +
      ∑ j, ∑ k, B i j k x * inner ℝ (G j x) (stdOrthonormalBasis ℝ E k) +
      ∑ j, Z i j x * u j x
    MemLp f p (volume.restrict U) ∧
      normp f p (volume.restrict U) ≤ normp (F i) p (volume.restrict U) +
        (2 * M) * ((∑ j, normp (u j) p (volume.restrict U)) +
          ∑ j, normp (G j) p (volume.restrict U)) := by
  classical
  dsimp only
  let μ := volume.restrict (U : Set E)
  let b := stdOrthonormalBasis ℝ E
  have hb (j : I) (k : Fin (Module.finrank ℝ E)) :
      MemLp (fun x ↦ B i j k x * inner ℝ (G j x) (b k)) p μ ∧
      normp (fun x ↦ B i j k x * inner ℝ (G j x) (b k)) p μ ≤
        M * normp (G j) p μ := by
    have hmeas := ((hB i j k).aestronglyMeasurable U.isOpen.measurableSet).mul
      ((hG j).aestronglyMeasurable.inner_const (c := b k) (𝕜 := ℝ))
    have hbnd : ∀ᵐ x ∂μ, ‖B i j k x * inner ℝ (G j x) (b k)‖ ≤ M * ‖G j x‖ := by
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
      rw [norm_mul]
      have hi : ‖inner ℝ (G j x) (b k)‖ ≤ ‖G j x‖ := by
        simpa only [b.norm_eq_one, mul_one] using norm_inner_le_norm (G j x) (b k)
      exact mul_le_mul (hBM i j k x hx) hi (norm_nonneg _) hM
    exact ⟨(hG j).of_le_mul hmeas hbnd, normp_le_mul hM hmeas (hG j) hbnd⟩
  have hz (j : I) : MemLp (fun x ↦ Z i j x * u j x) p μ ∧
      normp (fun x ↦ Z i j x * u j x) p μ ≤ M * normp (u j) p μ := by
    have hmeas := ((hZ i j).aestronglyMeasurable U.isOpen.measurableSet).mul
      (hu j).aestronglyMeasurable
    have hbnd : ∀ᵐ x ∂μ, ‖Z i j x * u j x‖ ≤ M * ‖u j x‖ := by
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hZM i j x hx) (norm_nonneg _)
    exact ⟨(hu j).of_le_mul hmeas hbnd, normp_le_mul hM hmeas (hu j) hbnd⟩
  have hbj (j : I) : MemLp (fun x ↦ ∑ k, B i j k x * inner ℝ (G j x) (b k)) p μ :=
    memLp_finsetSum Finset.univ (fun k _ ↦ (hb j k).1)
  have hbs : MemLp (fun x ↦ ∑ j, ∑ k, B i j k x * inner ℝ (G j x) (b k)) p μ :=
    memLp_finsetSum Finset.univ (fun j _ ↦ hbj j)
  have hzs : MemLp (fun x ↦ ∑ j, Z i j x * u j x) p μ :=
    memLp_finsetSum Finset.univ (fun j _ ↦ (hz j).1)
  refine ⟨((hF i).add hbs).add hzs, ?_⟩
  have hbN : normp (fun x ↦ ∑ j, ∑ k, B i j k x * inner ℝ (G j x) (b k)) p μ ≤
      (2 * M) * ∑ j, normp (G j) p μ := by
    calc
      _ ≤ ∑ j, normp (fun x ↦ ∑ k, B i j k x * inner ℝ (G j x) (b k)) p μ :=
        normp_sum hp hbj
      _ ≤ ∑ j, ∑ k : Fin (Module.finrank ℝ E), M * normp (G j) p μ := by
        apply Finset.sum_le_sum
        intro j _
        exact (normp_sum hp (fun k ↦ (hb j k).1)).trans
          (Finset.sum_le_sum (fun k _ ↦ (hb j k).2))
      _ = _ := by simp [hdim, Finset.mul_sum, mul_assoc]
  have hzN : normp (fun x ↦ ∑ j, Z i j x * u j x) p μ ≤ M * ∑ j, normp (u j) p μ := by
    calc
      _ ≤ ∑ j, normp (fun x ↦ Z i j x * u j x) p μ := normp_sum hp (fun j ↦ (hz j).1)
      _ ≤ ∑ j, M * normp (u j) p μ := Finset.sum_le_sum (fun j _ ↦ (hz j).2)
      _ = _ := (Finset.mul_sum ..).symm
  have hadd := (normp_add hp ((hF i).add hbs) hzs).trans
    (add_le_add (normp_add hp (hF i) hbs) le_rfl)
  have hn : 0 ≤ ∑ j, normp (u j) p μ := Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)
  dsimp only [μ, b, Pi.add_apply] at *
  nlinarith [mul_nonneg hM hn]

private theorem restrict_equation {U V : TopologicalSpace.Opens E}
    {X : E → E} {f : E → ℝ} (hVU : (V : Set E) ⊆ U)
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, inner ℝ (X x) (_root_.gradient (ψ : E → ℝ) x)) = ∫ x in U, f x * ψ x) :
    ∀ ψ : TestFunction V ℝ ⊤,
      (∫ x in V, inner ℝ (X x) (_root_.gradient (ψ : E → ℝ) x)) = ∫ x in V, f x * ψ x := by
  intro ψ
  let ψ₀ : TestFunction U ℝ ⊤ :=
    ⟨(ψ : E → ℝ), ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hVU⟩
  have ht := hweak ψ₀
  have hz (x : E) (hx : x ∉ (V : Set E)) : ψ x = 0 ∧ _root_.gradient (ψ : E → ℝ) x = 0 := by
    have hs : x ∉ tsupport (ψ : E → ℝ) := fun hm ↦ hx (ψ.tsupport_subset hm)
    refine ⟨image_eq_zero_of_notMem_tsupport hs, ?_⟩
    simp only [_root_.gradient, fderiv_of_notMem_tsupport ℝ hs, map_zero]
  have hp (W : Set E) (hVW : (V : Set E) ⊆ W) :
      (∫ x in W, inner ℝ (X x) (_root_.gradient (ψ : E → ℝ) x)) =
        ∫ x, inner ℝ (X x) (_root_.gradient (ψ : E → ℝ) x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hz x (fun hm ↦ hx (hVW hm))).2, inner_zero_right]
  have hq (W : Set E) (hVW : (V : Set E) ⊆ W) :
      (∫ x in W, f x * ψ x) = ∫ x, f x * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hz x (fun hm ↦ hx (hVW hm))).1, mul_zero]
  change (∫ x in U, inner ℝ (X x) (_root_.gradient (ψ : E → ℝ) x)) = ∫ x in U, f x * ψ x at ht
  rw [hp U hVU, hq U hVU] at ht
  rw [hp V Subset.rfl, hq V Subset.rfl]
  exact ht

omit [MeasurableSpace E] [BorelSpace E] in
private theorem smooth_gradient {U : TopologicalSpace.Opens E} {u : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (_root_.gradient u) U :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen U.isOpen (by simp))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem coefficients_bounded {I : Type*} [Fintype I]
    {a : E} {s R : ℝ} (hsR : s < R)
    {B : I → I → Fin (Module.finrank ℝ E) → E → ℝ} {Z : I → I → E → ℝ}
    (hB : ∀ i j k, ContinuousOn (B i j k) (Metric.ball a R))
    (hZ : ∀ i j, ContinuousOn (Z i j) (Metric.ball a R)) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ i j k x, x ∈ Metric.ball a s → ‖B i j k x‖ ≤ M) ∧
      (∀ i j x, x ∈ Metric.ball a s → ‖Z i j x‖ ≤ M) := by
  classical
  have hclosed := Metric.closedBall_subset_ball (x := a) hsR
  have hbb (i j : I) (k : Fin (Module.finrank ℝ E)) :
      ∃ M : ℝ, ∀ x ∈ Metric.closedBall a s, ‖B i j k x‖ ≤ M :=
    (isCompact_closedBall a s).exists_bound_of_continuousOn ((hB i j k).mono hclosed)
  have hzz (i j : I) : ∃ M : ℝ, ∀ x ∈ Metric.closedBall a s, ‖Z i j x‖ ≤ M :=
    (isCompact_closedBall a s).exists_bound_of_continuousOn ((hZ i j).mono hclosed)
  choose MB hMB using hbb
  choose MZ hMZ using hzz
  let P := ∑ i, ∑ j, ∑ k, |MB i j k|
  let Q := ∑ i, ∑ j, |MZ i j|
  have hP : 0 ≤ P := Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg
    (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)))
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))
  refine ⟨P + Q, add_nonneg hP hQ, ?_, ?_⟩
  · intro i j k x hx
    have hk := Finset.single_le_sum (fun l _ ↦ abs_nonneg (MB i j l)) (Finset.mem_univ k)
    have hj := Finset.single_le_sum (f := fun l ↦ ∑ m, |MB i l m|)
      (fun l _ ↦ Finset.sum_nonneg (fun m _ ↦ abs_nonneg (MB i l m))) (Finset.mem_univ j)
    have hi := Finset.single_le_sum (f := fun l ↦ ∑ m, ∑ n, |MB l m n|)
      (fun l _ ↦ Finset.sum_nonneg (fun m _ ↦ Finset.sum_nonneg (fun n _ ↦ abs_nonneg (MB l m n))))
      (Finset.mem_univ i)
    exact ((hMB i j k x (Metric.ball_subset_closedBall hx)).trans (le_abs_self _)).trans
      ((hk.trans (hj.trans hi)).trans (le_add_of_nonneg_right hQ))
  · intro i j x hx
    have hj := Finset.single_le_sum (fun l _ ↦ abs_nonneg (MZ i l)) (Finset.mem_univ j)
    have hi := Finset.single_le_sum (f := fun l ↦ ∑ m, |MZ l m|)
      (fun l _ ↦ Finset.sum_nonneg (fun m _ ↦ abs_nonneg (MZ l m))) (Finset.mem_univ i)
    exact ((hMZ i j x (Metric.ball_subset_closedBall hx)).trans (le_abs_self _)).trans
      ((hj.trans hi).trans (le_add_of_nonneg_left hP))

/-- A fixed smooth coercive scalar principal part and smooth lower-order
coefficients give a uniform interior bound for every component gradient. The
positive constant precedes the solution and forcing, and uses only outer L3
forcing and L2 solution and actual gradient norms. -/
theorem local_elliptic_system_gradient_bound
    (hdim : Module.finrank ℝ E = 2)
    {I : Type*} [Fintype I] {a : E} {r R c : ℝ}
    (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    {A : E → E →L[ℝ] E}
    {B : I → I → Fin (Module.finrank ℝ E) → E → ℝ} {Z : I → I → E → ℝ}
    (hA : ContDiffOn ℝ ∞ A (Metric.ball a R))
    (hB : ∀ i j k, ContDiffOn ℝ ∞ (B i j k) (Metric.ball a R))
    (hZ : ∀ i j, ContDiffOn ℝ ∞ (Z i j) (Metric.ball a R))
    (hAc : ∀ x ∈ Metric.ball a R, ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u F : I → E → ℝ},
        (∀ i, ContDiffOn ℝ ∞ (u i) (Metric.ball a R)) →
        (∀ i, ContDiffOn ℝ ∞ (F i) (Metric.ball a R)) →
        (∀ i, MemLp (u i) 2 (volume.restrict (Metric.ball a R))) →
        (∀ i, MemLp (_root_.gradient (u i)) 2 (volume.restrict (Metric.ball a R))) →
        (∀ i, MemLp (F i) 3 (volume.restrict (Metric.ball a R))) →
        (∀ i (ψ : TestFunction ⟨Metric.ball a R, Metric.isOpen_ball⟩ ℝ ⊤),
          (∫ x in Metric.ball a R, inner ℝ (A x (_root_.gradient (u i) x))
            (_root_.gradient (ψ : E → ℝ) x)) =
            ∫ x in Metric.ball a R, (F i x +
              ∑ j, ∑ k, B i j k x * inner ℝ (_root_.gradient (u j) x) (stdOrthonormalBasis ℝ E k) +
              ∑ j, Z i j x * u j x) * ψ x) →
        ∀ i x, x ∈ Metric.ball a r → ‖_root_.gradient (u i) x‖ ≤ C *
          ((∑ j, (eLpNorm (F j) 3 (volume.restrict (Metric.ball a R))).toReal) +
            (∑ j, (eLpNorm (u j) 2 (volume.restrict (Metric.ball a R))).toReal) +
            ∑ j, (eLpNorm (_root_.gradient (u j)) 2
              (volume.restrict (Metric.ball a R))).toReal) := by
  classical
  let s := (r + R) / 2
  let t := (r + s) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hrt : r < t := by dsimp [t]; linarith
  have hts : t < s := by dsimp [t]; linarith
  let U : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
  let W : TopologicalSpace.Opens E := ⟨Metric.ball a s, Metric.isOpen_ball⟩
  let V : TopologicalSpace.Opens E := ⟨Metric.ball a t, Metric.isOpen_ball⟩
  have hWU : (W : Set E) ⊆ U := Metric.ball_subset_ball hsR.le
  have hVW : (V : Set E) ⊆ W := Metric.ball_subset_ball hts.le
  have hVU : (V : Set E) ⊆ U := hVW.trans hWU
  have hmW : volume.restrict (W : Set E) ≤ volume.restrict (U : Set E) :=
    Measure.restrict_mono hWU le_rfl
  have hmV : volume.restrict (V : Set E) ≤ volume.restrict (U : Set E) :=
    Measure.restrict_mono hVU le_rfl
  obtain ⟨M, hM, hBM, hZM⟩ := coefficients_bounded hsR
    (fun i j k ↦ (hB i j k).continuousOn) (fun i j ↦ (hZ i j).continuousOn)
  obtain ⟨C₁, hC₁, h₁⟩ := local_elliptic_scalar_W13_bound hdim (hr.trans hrt) hts hc
    (hA.mono hWU) (fun x hx ↦ hAc x (hWU hx))
  obtain ⟨C₂, hC₂, h₂⟩ := local_elliptic_scalar_gradient_bound hdim hr hrt hc
    (hA.mono hVU) (fun x hx ↦ hAc x (hVU hx))
  let Q := ((volume (Metric.ball a R)) ^ (1 / 6 : ℝ)).toReal
  let K := C₁ * (Q + 2 * M + 1)
  let T := 1 + 2 * M * (Fintype.card I : ℝ) * K
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨C₂ * (T + 1), mul_pos hC₂ (by positivity), ?_⟩
  intro u F hus hFs hu hG hF hpde
  let G : I → E → E := fun i ↦ _root_.gradient (u i)
  let f : I → E → ℝ := fun i x ↦ F i x +
    ∑ j, ∑ k, B i j k x * inner ℝ (G j x) (stdOrthonormalBasis ℝ E k) +
    ∑ j, Z i j x * u j x
  let μ := volume.restrict (U : Set E)
  let ν := volume.restrict (W : Set E)
  let ξ := volume.restrict (V : Set E)
  let N := (∑ j, normp (F j) 3 μ) + (∑ j, normp (u j) 2 μ) + ∑ j, normp (G j) 2 μ
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hFsmooth (i : I) : ContDiffOn ℝ ∞ (f i) U :=
    ((hFs i).add (ContDiffOn.sum (fun j _ ↦ ContDiffOn.sum (fun k _ ↦
      (hB i j k).mul ((smooth_gradient (U := U) (hus j)).inner ℝ contDiffOn_const))))).add
      (ContDiffOn.sum (fun j _ ↦ (hZ i j).mul (hus j)))
  have hFle (i : I) : normp (F i) 3 μ ≤ N := by
    have hi := Finset.single_le_sum (f := fun j ↦ normp (F j) 3 μ)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i)
    dsimp [N]
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun j ↦ normp (u j) 2 μ)
      (fun _ _ ↦ ENNReal.toReal_nonneg),
      Finset.sum_nonneg (s := Finset.univ) (f := fun j ↦ normp (G j) 2 μ)
        (fun _ _ ↦ ENNReal.toReal_nonneg)]
  have hbase : (∑ j, normp (u j) 2 μ) + ∑ j, normp (G j) 2 μ ≤ N := by
    have h := Finset.sum_nonneg (s := Finset.univ) (f := fun j ↦ normp (F j) 3 μ)
      (fun _ _ ↦ ENNReal.toReal_nonneg)
    dsimp [N]
    linarith
  have hbasei (i : I) : normp (u i) 2 μ + normp (G i) 2 μ ≤ N := by
    apply le_trans _ hbase
    exact add_le_add
      (Finset.single_le_sum (f := fun j ↦ normp (u j) 2 μ)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun j ↦ normp (G j) 2 μ)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i))
  have huW (i : I) : MemLp (u i) 2 ν := (hu i).mono_measure hmW
  have hGW (i : I) : MemLp (G i) 2 ν := (hG i).mono_measure hmW
  have huV (i : I) : MemLp (u i) 2 ξ := (hu i).mono_measure hmV
  have hGV (i : I) : MemLp (G i) 2 ξ := (hG i).mono_measure hmV
  let systemGradientFiniteMeasure : IsFiniteMeasure μ := ⟨by
    change volume.restrict (Metric.ball a R) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hF2 (i : I) : MemLp (F i) 2 μ := (hF i).mono_exponent (by norm_num)
  have hsourceW (i : I) : MemLp (f i) 2 ν ∧ normp (f i) 2 ν ≤ (Q + 2 * M) * N := by
    obtain ⟨hm, hb⟩ := source_bound (U := W) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hdim hM
      huW hGW (fun j ↦ (hF2 j).mono_measure hmW)
      (fun i j k ↦ (hB i j k).continuousOn.mono hWU)
      (fun i j ↦ (hZ i j).continuousOn.mono hWU) hBM hZM i
    refine ⟨hm, hb.trans ?_⟩
    have hfN : normp (F i) 2 ν ≤ Q * N :=
      (normp_mono_measure (hF2 i) hmW).trans
        ((normp_two_le_three (hF i)).trans (mul_le_mul_of_nonneg_left (hFle i) hQ))
    have hsum : (∑ j, normp (u j) 2 ν) + ∑ j, normp (G j) 2 ν ≤ N :=
      (add_le_add (Finset.sum_le_sum (fun j _ ↦ normp_mono_measure (hu j) hmW))
        (Finset.sum_le_sum (fun j _ ↦ normp_mono_measure (hG j) hmW))).trans hbase
    exact (add_le_add hfN (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq (by ring)
  have hW13i (i : I) : MemLp (u i) 3 ξ ∧ MemLp (G i) 3 ξ ∧
      normp (u i) 3 ξ + normp (G i) 3 ξ ≤ K * N := by
    obtain ⟨hup, hgp, hb⟩ := h₁ ((hus i).mono hWU) ((hFsmooth i).mono hWU)
      (huW i) (hGW i) (hsourceW i).1 (restrict_equation hWU (hpde i))
    refine ⟨hup, hgp, hb.trans ?_⟩
    have hbN : normp (u i) 2 ν + normp (G i) 2 ν ≤ N :=
      (add_le_add (normp_mono_measure (hu i) hmW) (normp_mono_measure (hG i) hmW)).trans (hbasei i)
    change C₁ * (normp (f i) 2 ν + normp (u i) 2 ν + normp (G i) 2 ν) ≤ K * N
    calc
      _ ≤ C₁ * ((Q + 2 * M) * N + N) := by
        apply mul_le_mul_of_nonneg_left _ hC₁.le
        linarith [(hsourceW i).2]
      _ = _ := by dsimp [K]; ring
  have hsumV : (∑ j, normp (u j) 3 ξ) + ∑ j, normp (G j) 3 ξ ≤
      (Fintype.card I : ℝ) * K * N := by
    rw [← Finset.sum_add_distrib]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ (hW13i j).2.2)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hs
  have hsourceV (i : I) : MemLp (f i) 3 ξ ∧ normp (f i) 3 ξ ≤ T * N := by
    obtain ⟨hm, hb⟩ := source_bound (U := V) (by norm_num : (1 : ℝ≥0∞) ≤ 3) hdim hM
      (fun j ↦ (hW13i j).1) (fun j ↦ (hW13i j).2.1) (fun j ↦ (hF j).mono_measure hmV)
      (fun i j k ↦ (hB i j k).continuousOn.mono hVU)
      (fun i j ↦ (hZ i j).continuousOn.mono hVU)
      (fun i j k x hx ↦ hBM i j k x (hVW hx))
      (fun i j x hx ↦ hZM i j x (hVW hx)) i
    refine ⟨hm, hb.trans ?_⟩
    have hfN : normp (F i) 3 ξ ≤ N := (normp_mono_measure (hF i) hmV).trans (hFle i)
    exact (add_le_add hfN (mul_le_mul_of_nonneg_left hsumV (by positivity))).trans_eq
      (by dsimp [T]; ring)
  intro i x hx
  have hb := h₂ ((hus i).mono hVU) ((hFsmooth i).mono hVU) (huV i) (hGV i)
    (hsourceV i).1 (restrict_equation hVU (hpde i)) x hx
  change ‖G i x‖ ≤ (C₂ * (T + 1)) * N
  have hbN : normp (u i) 2 ξ + normp (G i) 2 ξ ≤ N :=
    (add_le_add (normp_mono_measure (hu i) hmV) (normp_mono_measure (hG i) hmV)).trans (hbasei i)
  calc
    _ ≤ C₂ * (normp (f i) 3 ξ + normp (u i) 2 ξ + normp (G i) 2 ξ) := hb
    _ ≤ C₂ * (T * N + N) := by
      apply mul_le_mul_of_nonneg_left _ hC₂.le
      linarith [(hsourceV i).2]
    _ = _ := by ring

end CriticalPoint
