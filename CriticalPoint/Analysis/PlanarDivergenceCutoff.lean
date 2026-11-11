module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Compact localization of a row with distributional divergence, for Proposition A.13. -/

public section
open MeasureTheory Set

namespace CriticalPoint

/-- Multiplication by a compactly supported smooth test extends the row
and its divergence to the whole plane. The same constant works for every
row and only depends on the cutoff and its first derivatives. -/
theorem planar_cutoff_weak_divergence {Ω : TopologicalSpace.Opens ℂ} (χ : TestFunction Ω ℝ ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f g d : ℂ → ℝ},
      IntegrableOn f (Ω : Set ℂ) → IntegrableOn g (Ω : Set ℂ) → IntegrableOn d (Ω : Set ℂ) →
      (∀ η : TestFunction Ω ℝ ⊤,
        (∫ x in (Ω : Set ℂ), f x * fderiv ℝ (η : ℂ → ℝ) x 1 +
          g x * fderiv ℝ (η : ℂ → ℝ) x Complex.I) = -(∫ x in (Ω : Set ℂ), d x * η x)) →
      let F := fun x ↦ χ x * f x
      let H := fun x ↦ χ x * g x
      let D := fun x ↦ χ x * d x + fderiv ℝ (χ : ℂ → ℝ) x 1 * f x +
        fderiv ℝ (χ : ℂ → ℝ) x Complex.I * g x
      Integrable F ∧ Integrable H ∧ Integrable D ∧
        (∫ x, |D x|) ≤ K * ((∫ x in (Ω : Set ℂ), |d x|) + (∫ x in (Ω : Set ℂ), |f x|) +
          ∫ x in (Ω : Set ℂ), |g x|) ∧
        ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤,
          (∫ x, F x * fderiv ℝ (ψ : ℂ → ℝ) x 1 + H x * fderiv ℝ (ψ : ℂ → ℝ) x Complex.I) =
            -(∫ x, D x * ψ x) := by
  let c (v : ℂ) (x : ℂ) := fderiv ℝ (χ : ℂ → ℝ) x v
  have hc (v : ℂ) : Continuous (c v) := (χ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs (v : ℂ) : HasCompactSupport (c v) := χ.hasCompactSupport.fderiv_apply ℝ v
  obtain ⟨K₀,h₀⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.continuous
  obtain ⟨K₁,h₁⟩ := (hcs 1).exists_bound_of_continuous (hc 1)
  obtain ⟨K₂,h₂⟩ := (hcs Complex.I).exists_bound_of_continuous (hc Complex.I)
  let K := max K₀ (max K₁ K₂)
  have hk₀ (x : ℂ) : ‖χ x‖ ≤ K := (h₀ x).trans (le_max_left ..)
  have hk₁ (x : ℂ) : ‖c 1 x‖ ≤ K := (h₁ x).trans ((le_max_left ..).trans (le_max_right ..))
  have hk₂ (x : ℂ) : ‖c Complex.I x‖ ≤ K := (h₂ x).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨K, (norm_nonneg _).trans (hk₀ 0), ?_⟩
  intro f g d hf hg hd hrow F H D
  let μ := volume.restrict (Ω : Set ℂ)
  have hχmul {q : ℂ → ℝ} (hq : Integrable q μ) : Integrable (fun x ↦ χ x * q x) := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := (Ω : Set ℂ))
    · exact hq.bdd_mul χ.continuous.aestronglyMeasurable (.of_forall hk₀)
    · intro x hx
      simp [χ.zero_on_compl hx]
  have hcx {x : ℂ} (hx : x ∉ (Ω : Set ℂ)) (v : ℂ) : c v x = 0 := by
    have hnt : x ∉ tsupport (χ : ℂ → ℝ) := fun htx ↦ hx (χ.tsupport_subset htx)
    simp [c, fderiv_of_notMem_tsupport ℝ hnt]
  have hcmul {q : ℂ → ℝ} (hq : Integrable q μ) (v : ℂ) : Integrable (fun x ↦ c v x * q x) := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := (Ω : Set ℂ))
    · obtain ⟨B,hB⟩ := (hcs v).exists_bound_of_continuous (hc v)
      exact hq.bdd_mul (hc v).aestronglyMeasurable (.of_forall hB)
    · intro x hx
      simp [hcx hx]
  have hF := hχmul hf
  have hH := hχmul hg
  have hD₀ := hχmul hd
  have hD₁ := hcmul hf 1
  have hD₂ := hcmul hg Complex.I
  have hD : Integrable D := (hD₀.add hD₁).add hD₂
  have hDx (x : ℂ) (hx : x ∉ (Ω : Set ℂ)) : D x = 0 := by
    change χ x * d x + c 1 x * f x + c Complex.I x * g x = 0
    simp [χ.zero_on_compl hx, hcx hx]
  refine ⟨hF,hH,hD,?_,?_⟩
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set ℂ))
        (f := fun x ↦ |D x|) (fun x hx ↦ by simp [hDx x hx])]
    have hmajor (x : ℂ) : |D x| ≤ K * ((|d x| + |f x|) + |g x|) := by
      change |(χ x * d x + c 1 x * f x) + c Complex.I x * g x| ≤ _
      calc
        _ ≤ |χ x * d x| + |c 1 x * f x| + |c Complex.I x * g x| :=
          abs_add_three ..
        _ ≤ K * |d x| + K * |f x| + K * |g x| := by
          simp only [abs_mul]
          gcongr
          · exact hk₀ x
          · exact hk₁ x
          · exact hk₂ x
        _ = _ := by ring
    calc
      _ ≤ ∫ x, K * ((|d x| + |f x|) + |g x|) ∂μ :=
        integral_mono hD.integrableOn.abs (((hd.abs.add hf.abs).add hg.abs).const_mul K) hmajor
      _ = _ := by
        rw [integral_const_mul, integral_add (f := fun x ↦ |d x| + |f x|) (hd.abs.add hf.abs) hg.abs,
          integral_add hd.abs hf.abs]
  intro ψ
  let η : TestFunction Ω ℝ ⊤ := ⟨(χ : ℂ → ℝ) * (ψ : ℂ → ℝ), χ.contDiff.mul ψ.contDiff,
    χ.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans χ.tsupport_subset⟩
  let e (v : ℂ) (x : ℂ) := fderiv ℝ (ψ : ℂ → ℝ) x v
  have hη (v x : ℂ) : fderiv ℝ (η : ℂ → ℝ) x v = χ x * e v x + ψ x * c v x := by
    change fderiv ℝ ((χ : ℂ → ℝ) * (ψ : ℂ → ℝ)) x v = _
    rw [fderiv_mul (χ.contDiff.differentiable (by simp) x) (ψ.contDiff.differentiable (by simp) x)]
    rfl
  have htest {q : ℂ → ℝ} (hq : Integrable q) (t : ℂ → ℝ) (ht : Continuous t)
      (hs : HasCompactSupport t) : Integrable (fun x ↦ q x * t x) μ := by
    obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous ht
    exact hq.integrableOn.mul_bdd ht.aestronglyMeasurable (.of_forall hB)
  have he (v : ℂ) : Continuous (e v) := (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hes (v : ℂ) : HasCompactSupport (e v) := ψ.hasCompactSupport.fderiv_apply ℝ v
  let L := fun x ↦ F x * e 1 x + H x * e Complex.I x
  let B := fun x ↦ (c 1 x * f x + c Complex.I x * g x) * ψ x
  have hL : Integrable L μ :=
    (htest hF _ (he 1) (hes 1)).add (htest hH _ (he Complex.I) (hes Complex.I))
  have hB : Integrable B μ := htest (hD₁.add hD₂) _ ψ.continuous ψ.hasCompactSupport
  let C := fun x ↦ (χ x * d x) * ψ x
  have hC : Integrable C μ := htest hD₀ _ ψ.continuous ψ.hasCompactSupport
  have hl := hrow η
  have hLη : (∫ x, L x + B x ∂μ) = ∫ x, f x * fderiv ℝ (η : ℂ → ℝ) x 1 +
      g x * fderiv ℝ (η : ℂ → ℝ) x Complex.I ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    rw [hη, hη]
    dsimp only [L,B,F,H]
    ring
  have hCη : (∫ x, d x * η x ∂μ) = ∫ x, C x ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    change d x * (χ x * ψ x) = (χ x * d x) * ψ x
    ring
  have hDη : (∫ x, D x * ψ x ∂μ) = (∫ x, C x ∂μ) + ∫ x, B x ∂μ := by
    rw [← integral_add hC hB]
    apply integral_congr_ae
    filter_upwards with x
    change (χ x * d x + c 1 x * f x + c Complex.I x * g x) * ψ x = _
    dsimp only [C,B]
    ring
  have hLoff (x : ℂ) (hx : x ∉ (Ω : Set ℂ)) : L x = 0 := by simp [L,F,H,χ.zero_on_compl hx]
  change (∫ x, L x) = -(∫ x, D x * ψ x)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hLoff,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set ℂ)) (f := fun x ↦ D x * ψ x)
      (fun x hx ↦ by simp [hDx x hx])]
  change (∫ x, L x ∂μ) = -(∫ x, D x * ψ x ∂μ)
  change _ = -(∫ x, d x * η x ∂μ) at hl
  rw [hCη, ← hLη, integral_add hL hB] at hl
  rw [hDη]
  linarith

end CriticalPoint
