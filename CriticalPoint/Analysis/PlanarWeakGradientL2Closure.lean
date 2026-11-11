module

public import CriticalPoint.Analysis.WeakLogEndSystem
import CriticalPoint.Analysis.WeakJetLimit
import CriticalPoint.Analysis.SmoothL2WeakJet
import Mathlib.Tactic

/-! Closure of the planar weak gradient under strong L² convergence. -/

public section
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff
namespace CriticalPoint

private theorem gradient_of_first_weakJet {f : ℂ → ℝ} {C : ℝ}
    (h : HasL2WeakJet ⊤ 1 f C) :
    ∃ G : ℂ → ℂ, MemLp G 2 volume ∧ HasLogEndWeakGradient ⊤ f G := by
  let b := stdOrthonormalBasis ℝ ℂ
  obtain ⟨_, hf, _, d, hd, ht⟩ := h
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hf ht
  have hd' i : MemLp (d i) 2 volume := by simpa using (hd i).memLp
  let G (x : ℂ) := ∑ i, d i x • b i
  have hG : MemLp G 2 volume := memLp_finsetSum Finset.univ fun i _ ↦
    (ContinuousLinearMap.toSpanSingleton ℝ (b i)).comp_memLp' (hd' i)
  refine ⟨G, hG, ?_⟩
  intro v φ
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  let η (i : Fin (Module.finrank ℝ ℂ)) (x : ℂ) := fderiv ℝ (φ : ℂ → ℝ) x (b i)
  let c (i : Fin (Module.finrank ℝ ℂ)) := inner ℝ (b i) v
  have hleft (x : ℂ) : f x * fderiv ℝ (φ : ℂ → ℝ) x v =
      ∑ i, c i * (f x * η i x) := by
    conv_lhs => rw [← b.sum_repr' v]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, c, η]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hright (x : ℂ) : inner ℝ (G x) v * φ x = ∑ i, c i * (d i x * φ x) := by
    simp only [G, sum_inner, real_inner_smul_left, Finset.sum_mul, c]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hφ : MemLp (φ : ℂ → ℝ) 2 volume :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hη (i) : MemLp (η i) 2 volume :=
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv_apply ℝ (b i))
  simp_rw [hleft, hright]
  rw [integral_finsetSum (f := fun i x ↦ c i * (f x * η i x)) Finset.univ
        (fun i _ ↦ (hf.integrable_mul (hη i)).const_mul (c i)),
      integral_finsetSum (f := fun i x ↦ c i * (d i x * φ x)) Finset.univ
        (fun i _ ↦ ((hd' i).integrable_mul hφ).const_mul (c i))]
  simp only [integral_const_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (∫ x, f x * η i x) = -(∫ x, d i x * φ x) from ht i φ, mul_neg]

/-- Limits in L² of smooth planar functions with bounded directional Dirichlet
integrals have a vector-valued L² distributional gradient. -/
theorem exists_planar_weak_gradient_of_L2_limit
    {f : ℕ → ℂ → ℝ} {w : ℂ → ℝ} {B : ℝ}
    (hs : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n))
    (hw : MemLp w 2 volume) (hlim : Tendsto (fun n ↦ eLpNorm (f n - w) 2 volume) atTop (𝓝 0))
    (hb : ∀ v : ℂ, ∀ᶠ n in atTop, (∫ x, (fderiv ℝ (f n) x v)^2) ≤ B * ‖v‖^2) :
    ∃ G : ℂ → ℂ, MemLp G 2 volume ∧ HasLogEndWeakGradient ⊤ w G := by
  let b := stdOrthonormalBasis ℝ ℂ
  let C := (eLpNorm w 2 volume).toReal + 1 + Real.sqrt B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply gradient_of_first_weakJet (C := C)
  apply hasL2WeakJet_of_tendsto_eLpNorm ⊤ 1 (by simpa using hw)
    (hlim := by simpa using hlim)
  have hsmall : ∀ᶠ n in atTop, eLpNorm (f n - w) 2 volume < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  have hdir := Filter.eventually_all.mpr (fun i ↦ hb (b i))
  filter_upwards [hsmall, hdir] with n hn hdn
  let d (i : Fin (Module.finrank ℝ ℂ)) (x : ℂ) := fderiv ℝ (f n) x (b i)
  have hf : MemLp (f n) 2 volume := (hs n).continuous.memLp_of_hasCompactSupport (hc n)
  have hn' : eLpNorm (f n) 2 volume ≤ ENNReal.ofReal C := by
    calc
      _ = eLpNorm ((f n - w) + w) 2 volume := by rw [sub_add_cancel]
      _ ≤ eLpNorm (f n - w) 2 volume + eLpNorm w 2 volume := eLpNorm_add_le (by norm_num)
      _ ≤ 1 + eLpNorm w 2 volume := add_le_add hn.le le_rfl
      _ ≤ _ := by
        rw [← ENNReal.ofReal_toReal hw.eLpNorm_ne_top, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg]
        apply ENNReal.ofReal_le_ofReal
        dsimp [C]
        linarith [Real.sqrt_nonneg B]
  refine ⟨hC, by simpa using hf, by simpa using hn', d, ?_, ?_⟩
  · intro i
    have hm : MemLp (d i) 2 volume :=
      (((hs n).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        ((hc n).fderiv_apply ℝ (b i))
    have hi : eLpNorm (d i) 2 volume =
        ENNReal.ofReal (Real.sqrt (∫ x, (d i x)^2)) := by
      simpa only [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div, Real.rpow_two,
        Real.norm_eq_abs, sq_abs] using hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    have hbound : (∫ x, (d i x)^2) ≤ B := by simpa [d, b.norm_eq_one] using hdn i
    have hdC : eLpNorm (d i) 2 volume ≤ ENNReal.ofReal C := by
      rw [hi]
      apply ENNReal.ofReal_le_ofReal
      dsimp [C]
      linarith [Real.sqrt_le_sqrt hbound, ENNReal.toReal_nonneg (a := eLpNorm w 2 volume)]
    exact ⟨hC, by simpa using hm, by simpa using hdC⟩
  · intro i ψ
    exact integral_mul_fderiv_test_on_open (hs n).contDiffOn ψ (b i)

end CriticalPoint
