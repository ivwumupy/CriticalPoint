module

public import CriticalPoint.Analysis.WeakDivCurlTranslation
public import CriticalPoint.Analysis.PlanarDivergenceCutoff

/-! Uniform determinant translation bounds on a pair of rows localized to one disk. -/

public section
open MeasureTheory Set
open scoped ENNReal

namespace CriticalPoint

/-- Uniform local divergence masses and entry bounds give a translation
estimate for the determinants of the cutoff rows on the whole plane. -/
theorem exists_uniform_cutoff_translation_bound {Ω : TopologicalSpace.Opens ℂ}
    (hΩ : volume (Ω : Set ℂ) ≠ ⊤) (χ : Fin 2 → TestFunction Ω ℝ ⊤)
    (T : Fin 2 → Fin 2 → ℕ → ℂ → ℝ) (d : Fin 2 → ℕ → ℂ → ℝ)
    (hTm : ∀ i k j, Measurable (T i k j)) (hTB : ∀ i k j x, |T i k j x| ≤ 2)
    (hd : ∀ i j, IntegrableOn (d i j) (Ω : Set ℂ))
    {B : ℝ} (hdB : ∀ i j, (∫ x in (Ω : Set ℂ), |d i j x|) ≤ B)
    (hrow : ∀ i j (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), T i 0 j x * fderiv ℝ (ψ : ℂ → ℝ) x 1 +
        T i 1 j x * fderiv ℝ (ψ : ℂ → ℝ) x Complex.I) =
      -(∫ x in (Ω : Set ℂ), d i j x * ψ x)) :
    let F := fun i k j x ↦ χ i x * T i k j x
    ∃ C ≥ (0 : ℝ), ∀ j h,
      |(∫ x, F 0 0 j x * F 1 1 j (x+h) - F 0 1 j x * F 1 0 j (x+h)) -
        (∫ x, F 0 0 j x * F 1 1 j x - F 0 1 j x * F 1 0 j x)| ≤ C * ‖h‖ := by
  intro F
  let μ := volume.restrict (Ω : Set ℂ)
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using hΩ.lt_top⟩
  have hTi (i k j) : Integrable (T i k j) μ :=
    ((integrable_const (μ := μ) (2 : ℝ))).mono' (hTm ..).aestronglyMeasurable
      (.of_forall (hTB i k j))
  let V := 2 * μ.real univ
  have hTv (i k j) : (∫ x, |T i k j x| ∂μ) ≤ V := by
    refine (integral_mono (hTi ..).abs (integrable_const (μ := μ) (2 : ℝ)) (hTB i k j)).trans_eq ?_
    simp [V, mul_comm]
  choose K hK hl using fun i : Fin 2 ↦ planar_cutoff_weak_divergence (χ i)
  choose L hL using fun i : Fin 2 ↦
    (χ i).hasCompactSupport.exists_bound_of_continuous (χ i).continuous
  let A := 2 * max (L 0) (L 1)
  have hA (i k j x) : |F i k j x| ≤ A := by
    change |χ i x * T i k j x| ≤ _
    rw [abs_mul]
    have hi : L i ≤ max (L 0) (L 1) := by fin_cases i <;> simp
    rw [show A = max (L 0) (L 1) * 2 from mul_comm ..]
    exact mul_le_mul ((hL i x).trans hi) (hTB ..) (abs_nonneg _) ((abs_nonneg _).trans ((hL i x).trans hi))
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 0 0 0)
  let D := fun i j x ↦ χ i x * d i j x + fderiv ℝ (χ i : ℂ → ℝ) x 1 * T i 0 j x +
      fderiv ℝ (χ i : ℂ → ℝ) x Complex.I * T i 1 j x
  have H (i j) := hl i (hTi i 0 j) (hTi i 1 j) (hd i j) (hrow i j)
  let N := B + V + V
  have hN (i j) : (∫ x, |D i j x|) ≤ K i * N :=
    (H i j).2.2.2.1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (hdB i j) (hTv i 0 j)) (hTv i 1 j)) (hK i))
  have HC (i k j) : HasCompactSupport (F i k j) := (χ i).hasCompactSupport.mul_right
  let C := 2*A*(K 0*N+K 1*N)
  have hN' (i) : 0 ≤ K i * N := (integral_nonneg (fun _ ↦ abs_nonneg _)).trans (hN i 0)
  refine ⟨C, mul_nonneg (mul_nonneg (by norm_num) hA0) (add_nonneg (hN' 0) (hN' 1)), fun j h ↦ ?_⟩
  have Ht := abs_integral_det_translate_sub_le_of_weak_divergence (H 0 j).1 (H 0 j).2.1
    (H 1 j).1 (H 1 j).2.1 (H 0 j).2.2.1 (H 1 j).2.2.1 (HC ..) (HC ..) (HC ..) (HC ..)
    (.of_forall (fun x ↦ ⟨hA 0 0 j x, hA 0 1 j x, hA 1 0 j x, hA 1 1 j x⟩))
    (H 0 j).2.2.2.2 (H 1 j).2.2.2.2 h
  exact Ht.trans ((mul_le_mul_of_nonneg_left (add_le_add (hN 0 j) (hN 1 j)) (by positivity)).trans_eq
    (by dsimp only [C]; ring))

end CriticalPoint
