module

public import CriticalPoint.Analysis.PlanarDilationCutoffTests
public import CriticalPoint.Analysis.PlanarDilationWirtingerIdentity
public import CriticalPoint.Analysis.PlanarGradientProjection
import CriticalPoint.Analysis.PlanarAuxiliaryLimit
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-! The auxiliary divergence of the extracted projections, Proposition 4.4 on
the dilation disks of Proposition 6.8. -/

public section
open MeasureTheory Laplacian Set Filter
open scoped ENNReal ContDiff Topology
namespace CriticalPoint

/-- Both the compactly weighted and the unweighted row identities hold for the
same limit of the actual dilated gradient projections. -/
theorem planarDilation_auxiliary_balances (k : ℕ) (u : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (w : ℂ → ℝ) (Q : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (G : ℂ → ℂ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) :
    let V := fun n x ↦ Real.log ((R n)^2*u n x^2 + ‖fderiv ℝ (u n) x‖^2)
    let μ := dilationDiskMeasure k
    AEStronglyMeasurable w μ → TendstoInMeasure μ V atTop w →
    (∀ i j, AEStronglyMeasurable (fun z ↦ Q z i j) μ) →
    (∀ᵐ z ∂μ, (Q z).IsSymm ∧ (Q z).trace = 1 ∧ Q z * Q z = Q z) →
    (∀ i j, TendstoInMeasure μ (fun n ↦ planarGradientProjectionEntry (u n) i j) atTop
      (fun z ↦ Q z i j)) →
    MemLp G (3/2) μ → (∃ C : ℝ, ∀ n, eLpNorm (fderiv ℝ (V n)) (3/2) μ ≤ ENNReal.ofReal C) →
    (∀ (v : ℂ) (ψ : ℂ → ℝ), MemLp ψ 3 μ →
      Tendsto (fun n ↦ ∫ z, fderiv ℝ (V n) z v * ψ z ∂μ) atTop
        (𝓝 (∫ z, inner ℝ (G z) v * ψ z ∂μ))) →
    (∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ i (ψ : TestFunction (dilationDiskOpen k) ℝ ⊤),
        Tendsto (fun n ↦ (∫ x, ∑ j : Fin 2, f (V n x) * planarGradientProjectionEntry (u n) i j x *
          fderiv ℝ (ψ : ℂ → ℝ) x (planarCoordinateAxis j) ∂μ) -
          (∫ x, ψ x * (f (V n x) - deriv f (V n x)) * ∑ j : Fin 2,
            planarGradientProjectionEntry (u n) i j x * fderiv ℝ (V n) x (planarCoordinateAxis j)
            ∂μ)) atTop (𝓝 0)) →
    HasPlanarWeightedProjectionBalance (dilationDiskOpen k) Q w G ∧
      ∀ i (ψ : TestFunction (dilationDiskOpen k) ℝ ⊤),
        (∑ j, ∫ z, Q z i j * fderiv ℝ (ψ : ℂ → ℝ) z (planarCoordinateAxis j) ∂μ) =
          ∫ z, ψ z * ∑ j, Q z i j * inner ℝ (G z) (planarCoordinateAxis j) ∂μ := by
  intro V μ hw hvlim hQm hproj hQlim hG hbound hweak htest
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let e := planarCoordinateAxis
  let q := fun n (i j : Fin 2) ↦ planarGradientProjectionEntry (u n) i j
  let g := fun n j z ↦ fderiv ℝ (V n) z (e j)
  let Y := fun j z ↦ inner ℝ (G z) (e j)
  obtain ⟨C,hC⟩ := hbound
  have hvm (n) : AEStronglyMeasurable (V n) μ :=
    ((measurable_const.mul ((hu n).continuous.measurable.pow_const 2)).add
      (((hu n).continuous_fderiv (by simp)).norm.measurable.pow_const 2)).log.aestronglyMeasurable
  have hQg (i j) : ∀ᵐ z ∂μ, ‖Q z i j‖ ≤ 1 :=
    hproj.mono fun z hz ↦ projection_frobenius_entry_bounds (Q z) hz.1 hz.2.1 hz.2.2 i j
  have hgb (n j) : eLpNorm (g n j) (3/2) μ ≤ ENNReal.ofReal |C| := by
    refine (eLpNorm_mono (f := g n j) ?_ (fun z ↦ ?_)).trans ((hC n).trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
    · exact (((ContinuousLinearMap.apply ℝ ℝ (e j)).continuous.measurable).comp (measurable_fderiv ℝ _)).aestronglyMeasurable
    · simpa only [e, planarCoordinateAxis_norm, mul_one] using (fderiv ℝ (V n) z).le_opNorm (e j)
  have hg (n j) : MemLp (g n j) (3/2) μ := (hgb n j).trans_lt ENNReal.ofReal_lt_top
  have hY (j) : MemLp (Y j) (3/2) μ := hG.inner_const (e j)
  have hQi (i j) : MemLp (fun z ↦ Q z i j) ⊤ μ :=
    memLp_top_of_bound (hQm i j) 1 (hQg i j)
  have hweak' (j) (a : Lp ℝ 3 μ) : Tendsto (fun n ↦ ∫ z, a z * g n j z ∂μ) atTop
        (𝓝 (∫ z, a z * Y j z ∂μ)) := by
    simpa only [g,Y,mul_comm] using hweak (e j) a (Lp.memLp _)
  have tests (i : Fin 2) (ψ : TestFunction (dilationDiskOpen k) ℝ ⊤) :
      let d := fun j z ↦ fderiv ℝ (ψ : ℂ → ℝ) z (e j)
      ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        (∫ x, ∑ j, f (w x) * Q x i j * d j x ∂μ) =
        ∫ x, ψ x * (f (w x) - deriv f (w x)) * ∑ j, Q x i j * Y j x ∂μ := by
    intro d f hf hfc
    have hd (j) : Continuous (d j) :=
      (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdc (j) : HasCompactSupport (d j) := ψ.hasCompactSupport.fderiv_apply ℝ _
    obtain ⟨P,hP⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    choose D hD using fun j ↦ (hdc j).exists_bound_of_continuous (hd j)
    have hdb (j) : ∀ᵐ x ∂μ, ‖d j x‖ ≤ max (D 0) (D 1) :=
      .of_forall fun x ↦ (hD j x).trans (by fin_cases j <;> simp)
    exact planarAuxiliary_weighted_divergence_limit hvm hw hvlim
      (fun n j ↦ (planarGradientProjectionEntry_measurable (hu n) i j).aestronglyMeasurable)
      (hQm i) (hQlim i) (fun n j ↦ .of_forall (planarGradientProjectionEntry_abs_le _ i j))
      (hQg i) hg hY (abs_nonneg C) hgb hweak' ψ.continuous.aestronglyMeasurable
      (fun j ↦ (hd j).aestronglyMeasurable) (.of_forall hP) hdb hf hfc
      (htest f hf hfc i ψ)
  have hdTop (ψ : TestFunction (dilationDiskOpen k) ℝ ⊤) (j) :
      MemLp (fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z (e j)) ⊤ μ :=
    ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (ψ.hasCompactSupport.fderiv_apply ℝ _)
  constructor
  · intro f hf hc i ψ
    obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf.continuous
    have hfT : MemLp (fun z ↦ f (w z)) ⊤ μ :=
      memLp_top_of_bound (hf.continuous.comp_aestronglyMeasurable hw) B (.of_forall (fun _ ↦ hB _))
    have hi (j) : Integrable (fun z ↦ f (w z) * Q z i j * fderiv ℝ (ψ : ℂ → ℝ) z (e j)) μ :=
      ((hfT.integrable (by simp)).mul_of_top_left (hQi i j)).mul_of_top_left (hdTop ψ j)
    change (∑ j, ∫ z, f (w z) * Q z i j * fderiv ℝ (ψ : ℂ → ℝ) z (e j) ∂μ) =
      -(∫ z, (deriv f (w z) - f (w z)) * (∑ j, Q z i j * Y j z) * ψ z ∂μ)
    rw [← integral_finsetSum _ (fun j _ ↦ hi j), tests i ψ f hf hc, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [Y]
    ring
  · intro i ψ
    let a := fun z ↦ ∑ j, Q z i j * fderiv ℝ (ψ : ℂ → ℝ) z (e j)
    let b := fun z ↦ ψ z * ∑ j, Q z i j * Y j z
    have ha (j : Fin 2) : Integrable (fun z ↦ Q z i j * fderiv ℝ (ψ : ℂ → ℝ) z (e j)) μ :=
      ((hQi i j).integrable (by simp)).mul_of_top_left (hdTop ψ j)
    have hb (j : Fin 2) : Integrable (fun z ↦ Q z i j * Y j z) μ :=
      ((hY j).integrable (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num)).mul_of_top_right (hQi i j)
    rw [← integral_finsetSum _ (fun j _ ↦ ha j)]
    change (∫ z, a z ∂μ) = ∫ z, b z ∂μ
    apply integral_eq_of_compact_log_cutoffs hw (integrable_finsetSum _ (fun j _ ↦ ha j))
      ((integrable_finsetSum _ (fun j _ ↦ hb j)).mul_of_top_right ψ.memLp_top)
    intro f hf hc
    have h := tests i ψ f hf hc
    simpa only [a,b, Pi.mul_apply, Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm] using h

end CriticalPoint
