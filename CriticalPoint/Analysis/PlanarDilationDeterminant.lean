module

public import CriticalPoint.Analysis.PlanarDilationTensorLimit
public import CriticalPoint.Analysis.WeakDeterminantContinuity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic

/-! Trace and determinant of the diskwise weak limit in Proposition 6.8. -/

public noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff ENNReal
namespace CriticalPoint

abbrev dilationDiskOpen (n : ℕ) : TopologicalSpace.Opens ℂ :=
  ⟨ball 0 (n + 1 : ℝ), isOpen_ball⟩

private theorem disk_test_ae_zero (n : ℕ) {f : ℂ → ℝ}
    (hf : Integrable f (dilationDiskMeasure n))
    (ht : ∀ ψ : TestFunction (dilationDiskOpen n) ℝ ⊤,
      (∫ z, ψ z * f z ∂dilationDiskMeasure n) = 0) :
    ∀ᵐ z ∂dilationDiskMeasure n, f z = 0 := by
  apply (ae_restrict_iff' measurableSet_ball).mpr
  change IntegrableOn f (dilationDiskOpen n : Set ℂ) volume at hf
  apply (dilationDiskOpen n).isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrableOn
  intro ψ hψ hc hs
  let t : TestFunction (dilationDiskOpen n) ℝ ⊤ := ⟨ψ, hψ, hc, hs⟩
  change (∫ z, ψ z * f z) = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (dilationDiskOpen n : Set ℂ))
      (fun x hx ↦ show ψ x * f x = 0 by rw [show ψ x = 0 from t.zero_on_compl hx, zero_mul])]
  exact ht t

/-- The distributional limit of the speed ratio fixes the trace of the
diskwise weak tensor limit pointwise almost everywhere. -/
theorem planarWeightedComplement_trace_ae (n : ℕ) (u : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n))
    (hA : ∀ i j (ψ : Lp ℝ 2 (dilationDiskMeasure n)),
      Tendsto (fun l ↦ ∫ z, planarWeightedComplementEntry (u l) (R l) i j z * ψ z
        ∂dilationDiskMeasure n) atTop (𝓝 (∫ z, A i j z * ψ z ∂dilationDiskMeasure n)))
    (ht : ∀ ψ : TestFunction (dilationDiskOpen n) ℝ ⊤, Tendsto (fun l ↦ ∫ z, ψ z *
      (planarWeightedComplementEntry (u l) (R l) 0 0 z +
        planarWeightedComplementEntry (u l) (R l) 1 1 z) ∂dilationDiskMeasure n)
      atTop (𝓝 ((2/Real.pi) * ∫ z, ψ z ∂dilationDiskMeasure n)))
    (hu : ∀ l, ContDiff ℝ ∞ (u l)) :
    ∀ᵐ z ∂dilationDiskMeasure n, Matrix.trace (fun i j ↦ A i j z) =
      2/Real.pi := by
  let μ := dilationDiskMeasure n
  let : IsFiniteMeasure μ := ⟨by
    simpa only [μ, dilationDiskMeasure, Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ := (volume : Measure ℂ)) (x := 0) (r := (n:ℝ)+1))⟩
  let T := fun l i j ↦ planarWeightedComplementEntry (u l) (R l) i j
  have hT (l) (i j : Fin 2) : MemLp (T l i j) 2 μ :=
    MemLp.of_bound (planarWeightedComplementEntry_measurable (hu l) ..).aestronglyMeasurable 2
      (.of_forall (fun z ↦ planarWeightedComplementEntry_abs_le _ _ _ _ z))
  have ha (i j : Fin 2) : Integrable (A i j) μ := (Lp.memLp _).integrable (by norm_num)
  have hzero := disk_test_ae_zero n (f := fun z ↦ A 0 0 z + A 1 1 z - 2/Real.pi)
    (((ha 0 0).add (ha 1 1)).sub (integrable_const _)) (fun ψ ↦ by
      have hψ : MemLp (ψ : ℂ → ℝ) 2 μ :=
        ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
      have hpair (i j : Fin 2) : Tendsto (fun l ↦ ∫ z, ψ z * T l i j z ∂μ) atTop
          (𝓝 (∫ z, ψ z * A i j z ∂μ)) := by
        have eq (g : ℂ → ℝ) : (∫ z, g z * hψ.toLp ψ z ∂μ) = ∫ z, ψ z * g z ∂μ := by
          apply integral_congr_ae
          filter_upwards [hψ.coeFn_toLp] with z hz
          rw [hz, mul_comm]
        rw [← eq (A i j)]
        exact (hA i j (hψ.toLp ψ)).congr (fun l ↦ eq (T l i j))
      have hc : Integrable (fun z ↦ ψ z * (2/Real.pi)) μ :=
        (hψ.integrable (by norm_num)).mul_const _
      have hsum : Integrable (fun z ↦ ψ z * (A 0 0 z + A 1 1 z)) μ :=
        hψ.integrable_mul ((Lp.memLp (A 0 0)).add (Lp.memLp (A 1 1)))
      have hsumlim := (hpair 0 0).add (hpair 1 1)
      have hsumT (l : ℕ) : (∫ z, ψ z * (T l 0 0 z + T l 1 1 z) ∂μ) =
          (∫ z, ψ z * T l 0 0 z ∂μ) + ∫ z, ψ z * T l 1 1 z ∂μ := by
        simp_rw [mul_add]
        exact integral_add (hψ.integrable_mul (hT ..)) (hψ.integrable_mul (hT ..))
      have hsumA : (∫ z, ψ z * (A 0 0 z + A 1 1 z) ∂μ) =
          (∫ z, ψ z * A 0 0 z ∂μ) + ∫ z, ψ z * A 1 1 z ∂μ := by
        simp_rw [mul_add]
        exact integral_add (hψ.integrable_mul (Lp.memLp _)) (hψ.integrable_mul (Lp.memLp _))
      have he := tendsto_nhds_unique (hsumlim.congr (fun l ↦ (hsumT l).symm)) (ht ψ)
      change (∫ z, ψ z * (A 0 0 z + A 1 1 z - 2/Real.pi) ∂μ) = 0
      simp_rw [mul_sub]
      rw [integral_sub hsum hc, hsumA, he, integral_mul_const, mul_comm, sub_self])
  filter_upwards [hzero] with z hz
  change (∑ i : Fin 2, A i i z) = _
  rw [Fin.sum_univ_two]
  exact sub_eq_zero.mp hz

/-- The sine-square moment estimate gives the trace on every extracted disk. -/
theorem planarHelmholtzTensor_trace_ae (n : ℕ) (u : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hu : ∀ l, ContDiff ℝ ∞ (u l)) (hR : ∀ l, 0 < R l) (hTop : Tendsto R atTop atTop)
    (hEq : ∀ l x, -Laplacian.laplacian (u l) x = (R l)^2 * u l x)
    (hpos : ∀ l, ∀ᵐ x ∂volume, 0 < (R l)^2 * (u l x)^2 + ‖fderiv ℝ (u l) x‖^2)
    (hlog : ∀ ψ : TestFunction (dilationDiskOpen n) ℝ ⊤, ∃ C : ℝ, ∀ l,
      let E (x : ℂ) := (R l)^2 * (u l x)^2 + ‖fderiv ℝ (u l) x‖^2
      let L (x : ℂ) := |ψ x| * ‖fderiv ℝ (fun y ↦ Real.log (E y)) x‖
      Integrable L ∧ (∫ x, L x) ≤ C)
    (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n))
    (hA : ∀ i j (ψ : Lp ℝ 2 (dilationDiskMeasure n)),
      Tendsto (fun l ↦ ∫ z, planarWeightedComplementEntry (u l) (R l) i j z * ψ z
        ∂dilationDiskMeasure n) atTop (𝓝 (∫ z, A i j z * ψ z ∂dilationDiskMeasure n))) :
    ∀ᵐ z ∂dilationDiskMeasure n, Matrix.trace (fun i j ↦ A i j z) = 2/Real.pi := by
  apply planarWeightedComplement_trace_ae n u R A hA _ hu
  intro ψ
  obtain ⟨C,hC⟩ := hlog ψ
  have he (g : ℂ → ℝ) : (∫ z, ψ z * g z ∂dilationDiskMeasure n) = ∫ z, ψ z * g z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [show ψ x = 0 from ψ.zero_on_compl hx, zero_mul]
  have hψ : (∫ z, ψ z ∂dilationDiskMeasure n) = ∫ z, ψ z := by simpa using he (fun _ ↦ 1)
  simp_rw [he, hψ]
  exact tendsto_planarWeightedComplement_trace u R hu hR hTop hEq hpos ψ ψ.contDiff
    ψ.hasCompactSupport C hC

/-- Vanishing of the determinant on a disk from the strongly compact
trace-free remainder and weak Poisson Hessians of Appendix A.13. -/
theorem planarDilation_det_ae_of_poisson_decomposition (n : ℕ) (u : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n))
    {a b h k l : ℕ → Lp ℝ 2 (dilationDiskMeasure n)}
    {a₀ b₀ h₀ k₀ l₀ : Lp ℝ 2 (dilationDiskMeasure n)}
    (hs : ∀ t, ∀ᵐ z ∂dilationDiskMeasure n,
      (fun i j ↦ planarWeightedComplementEntry (u t) (R t) i j z) =
        !![a t z + l t z, b t z - k t z; b t z - k t z, h t z - a t z])
    (hs₀ : ∀ᵐ z ∂dilationDiskMeasure n, (fun i j ↦ A i j z) =
      !![a₀ z + l₀ z, b₀ z - k₀ z; b₀ z - k₀ z, h₀ z - a₀ z])
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hh : ∀ v : Lp ℝ 2 (dilationDiskMeasure n), Tendsto (fun t ↦
      ∫ z, v z * h t z ∂dilationDiskMeasure n) atTop (𝓝 (∫ z, v z * h₀ z ∂dilationDiskMeasure n)))
    (hk : ∀ v : Lp ℝ 2 (dilationDiskMeasure n), Tendsto (fun t ↦
      ∫ z, v z * k t z ∂dilationDiskMeasure n) atTop (𝓝 (∫ z, v z * k₀ z ∂dilationDiskMeasure n)))
    (hl : ∀ v : Lp ℝ 2 (dilationDiskMeasure n), Tendsto (fun t ↦
      ∫ z, v z * l t z ∂dilationDiskMeasure n) atTop (𝓝 (∫ z, v z * l₀ z ∂dilationDiskMeasure n)))
    {C : ℝ} (hC : ∀ t, ‖h t‖ ≤ C ∧ ‖k t‖ ≤ C ∧ ‖l t‖ ≤ C)
    (hjac : ∀ ψ : TestFunction (dilationDiskOpen n) ℝ ⊤, Tendsto
      (fun t ↦ ∫ z, ψ z * (h t z * l t z - k t z * k t z) ∂dilationDiskMeasure n)
      atTop (𝓝 (∫ z, ψ z * (h₀ z * l₀ z - k₀ z * k₀ z) ∂dilationDiskMeasure n))) :
    ∀ᵐ z ∂dilationDiskMeasure n, Matrix.det (fun i j ↦ A i j z) = 0 := by
  let d := fun z ↦ Matrix.det (fun i j ↦ A i j z)
  have hd : Integrable d (dilationDiskMeasure n) := by
    have eq : d = fun z ↦ A 0 0 z * A 1 1 z - A 0 1 z * A 1 0 z := by
      funext z
      exact Matrix.det_fin_two (fun i j ↦ A i j z)
    rw [eq]
    exact (((Lp.memLp (A 0 0)).integrable_mul (Lp.memLp (A 1 1))).sub
      ((Lp.memLp (A 0 1)).integrable_mul (Lp.memLp (A 1 0))))
  apply disk_test_ae_zero n hd
  intro ψ
  have hconv := tendsto_tested_determinant_of_poisson_decomposition ha hb hh hk hl hC
    (φ := (ψ : ℂ → ℝ)) ψ.memLp_top (hjac ψ)
  have hn (t : ℕ) : (∫ z, ψ z * Matrix.det
      !![a t z + l t z, b t z - k t z; b t z - k t z, h t z - a t z]
        ∂dilationDiskMeasure n) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hs t] with z hz
    rw [← hz, (planarWeightedComplementEntry_trace_det (u t) (R t) z).2, mul_zero]
    rfl
  simp_rw [hn] at hconv
  apply Eq.trans _ (tendsto_nhds_unique hconv tendsto_const_nhds)
  apply integral_congr_ae
  filter_upwards [hs₀] with z hz
  dsimp only [d]
  rw [hz]

/-- Converting the trace and determinant to the projection used in (4.2). -/
theorem planarDilation_projection_ae (n : ℕ)
    (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n))
    (hs : ∀ i j, A i j = A j i)
    (ht : ∀ᵐ z ∂dilationDiskMeasure n, Matrix.trace (fun i j ↦ A i j z) = 2/Real.pi)
    (hd : ∀ᵐ z ∂dilationDiskMeasure n, Matrix.det (fun i j ↦ A i j z) = 0) :
    ∀ᵐ z ∂dilationDiskMeasure n, let Q : Matrix (Fin 2) (Fin 2) ℝ :=
        1 - (Real.pi/2) • (show Matrix (Fin 2) (Fin 2) ℝ from fun i j ↦ A i j z)
      Q.IsSymm ∧ Q.trace = 1 ∧ Q * Q = Q := by
  filter_upwards [ht, hd] with z hz hdz
  let T : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ A i j z
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1 - (Real.pi/2) • T
  change Q.IsSymm ∧ Q.trace = 1 ∧ Q * Q = Q
  have hsym : T.IsSymm := by
    ext i j
    exact congrArg (fun v : Lp ℝ 2 (dilationDiskMeasure n) ↦ v z) (hs j i)
  have hqt : Q.trace = 1 := by
    rw [show Q = 1 - (Real.pi/2) • T from rfl, Matrix.trace_sub, Matrix.trace_smul,
      show T.trace = 2/Real.pi from hz]
    simp [Matrix.trace, Matrix.diag]
    field_simp [Real.pi_ne_zero]
    ring
  have hid : (2/Real.pi) • (1 - Q) = T := by
    rw [show 1-Q = (Real.pi/2) • T by dsimp only [Q]; abel, smul_smul]
    field_simp [Real.pi_ne_zero]
    exact one_smul _ _
  exact ⟨Matrix.isSymm_one.sub (hsym.smul _), hqt,
    projection_of_weighted_complement_det (by positivity : (2:ℝ)/Real.pi ≠ 0)
      hqt (hid ▸ hdz)⟩

end CriticalPoint
