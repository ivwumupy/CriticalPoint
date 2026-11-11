module

public import CriticalPoint.Analysis.WeakLogEndSystem
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Gluing locally integrable vector representatives on the increasing dilation disks. -/

public section
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal
namespace CriticalPoint

/-- Two integrable representatives of the distributional gradient of the same
scalar agree almost everywhere on their common open set. -/
theorem HasLogEndWeakGradient.ae_eq {D : TopologicalSpace.Opens ℂ} {w : ℂ → ℝ}
    {G H : ℂ → ℂ} (hg : HasLogEndWeakGradient D w G) (hh : HasLogEndWeakGradient D w H)
    (hi : IntegrableOn G D volume) (hj : IntegrableOn H D volume) :
    G =ᵐ[volume.restrict D] H := by
  have hc (v : ℂ) : ∀ᵐ x ∂volume.restrict (D : Set ℂ),
      inner ℝ (G x) v - inner ℝ (H x) v = 0 := by
    apply (ae_restrict_iff' D.isOpen.measurableSet).mpr
    have hgi : IntegrableOn (fun x ↦ inner ℝ (G x) v) D volume := hi.inner_const v
    have hhj : IntegrableOn (fun x ↦ inner ℝ (H x) v) D volume := hj.inner_const v
    apply D.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hgi.sub hhj).locallyIntegrableOn
    intro ψ hψ hsup hsub
    let t : TestFunction D ℝ ⊤ := ⟨ψ, hψ, hsup, hsub⟩
    obtain ⟨B,hB⟩ := hsup.exists_bound_of_continuous hψ.continuous
    have hψB : ∀ᵐ z ∂volume.restrict (D : Set ℂ), ‖ψ z‖ ≤ B := .of_forall hB
    have he := neg_injective ((hg v t).symm.trans (hh v t))
    change (∫ x, ψ x * (inner ℝ (G x) v - inner ℝ (H x) v)) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (D : Set ℂ)) (fun x hx ↦ by
      rw [show ψ x = 0 from t.zero_on_compl hx, zero_mul])]
    simp_rw [mul_comm (ψ _), sub_mul]
    rw [integral_sub (hgi.mul_bdd hψ.continuous.aestronglyMeasurable hψB)
      (hhj.mul_bdd hψ.continuous.aestronglyMeasurable hψB)]
    exact sub_eq_zero.mpr he
  filter_upwards [hc 1,hc Complex.I] with x hx hy
  exact Complex.ext (by simpa [real_inner_eq_re_inner, RCLike.inner_apply] using sub_eq_zero.mp hx)
    (by simpa [real_inner_eq_re_inner, RCLike.inner_apply] using sub_eq_zero.mp hy)

/-- Almost-everywhere compatible representatives on a countable exhaustion by
concentric disks define a single representative on the plane. -/
theorem exists_glued_dilation_disk_function {F : Type*} (G : ℕ → ℂ → F)
    (hcompat : ∀ {n m : ℕ}, n ≤ m →
      G n =ᵐ[volume.restrict (ball (0 : ℂ) (n + 1 : ℝ))] G m) :
    ∃ g : ℂ → F, ∀ n : ℕ, g =ᵐ[volume.restrict (ball (0 : ℂ) (n + 1 : ℝ))] G n := by
  classical
  let D (n : ℕ) : Set ℂ := ball 0 (n + 1 : ℝ)
  have hcover (x : ℂ) : ∃ n : ℕ, x ∈ D n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine ⟨n, ?_⟩
    simpa only [D, mem_ball, dist_zero_right] using (hn.trans (lt_add_one (n : ℝ)))
  let g (x : ℂ) := G (hcover x).choose x
  have hg (n : ℕ) : g =ᵐ[volume.restrict (D n)] G n := by
    have hcompat'' (m : ℕ) :
        ∀ᵐ x ∂volume, x ∈ D n → x ∈ D m → G n x = G m x := by
      rcases le_total n m with h | h
      · exact ((ae_restrict_iff' measurableSet_ball).mp (hcompat h)).mono
          fun x hx hn _ ↦ hx hn
      · exact ((ae_restrict_iff' measurableSet_ball).mp (hcompat h)).mono
          fun x hx _ hm ↦ (hx hm).symm
    apply (ae_restrict_iff' measurableSet_ball).mpr
    filter_upwards [ae_all_iff.mpr hcompat''] with x hx hxn
    exact (hx _ hxn (hcover x).choose_spec).symm
  exact ⟨g,hg⟩

/-- Diskwise integrable representatives of one weak gradient admit a common
locally integrable representative on the plane. -/
theorem exists_glued_dilation_gradient
    (G : ℕ → ℂ → ℂ)
    (hG : ∀ n, IntegrableOn (G n) (ball (0 : ℂ) (n + 1 : ℝ)) volume)
    {w : ℂ → ℝ}
    (hgrad : ∀ n : ℕ, HasLogEndWeakGradient ⟨ball 0 (n + 1 : ℝ), isOpen_ball⟩ w (G n)) :
    ∃ (g : ℂ → ℂ),
      (∀ r : ℝ, 0 < r → IntegrableOn g (ball 0 r) volume) ∧
      ∀ n : ℕ, g =ᵐ[volume.restrict (ball (0 : ℂ) (n + 1 : ℝ))] G n := by
  classical
  let D (n : ℕ) : Set ℂ := ball 0 (n + 1 : ℝ)
  have hcompat' {n m : ℕ} (hnm : n ≤ m) :
      G n =ᵐ[volume.restrict (D n)] G m := by
    have hs : D n ⊆ D m := ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hnm)
    exact (hgrad n).ae_eq ((hgrad m).mono hs) (hG n) ((hG m).mono_set hs)
  obtain ⟨g,hg⟩ := exists_glued_dilation_disk_function G hcompat'
  refine ⟨g, ?_, ?_⟩
  · intro r hr
    obtain ⟨n, hn⟩ := exists_nat_ge r
    have hsub : ball (0 : ℂ) r ⊆ D n := by
      apply ball_subset_ball
      exact hn.trans (le_add_of_nonneg_right zero_le_one)
    have hgae : g =ᵐ[volume.restrict (ball 0 r)] G n :=
      ae_restrict_of_ae_restrict_of_subset hsub (hg n)
    exact ((hG n).mono_set hsub).congr hgae.symm
  · intro n
    exact hg n

/-- The representative obtained on the exhaustion satisfies the weak gradient
equation on every disk of real radius. -/
theorem hasLogEndWeakGradient_of_dilation_disks
    {w : ℂ → ℝ} {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hgrad : ∀ n : ℕ, HasLogEndWeakGradient ⟨ball 0 (n + 1 : ℝ), isOpen_ball⟩ w (G n))
    (hag : ∀ n : ℕ, g =ᵐ[volume.restrict (ball (0 : ℂ) (n + 1 : ℝ))] G n)
    (r : ℝ) : HasLogEndWeakGradient ⟨ball 0 r, isOpen_ball⟩ w g := by
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have hs : ball (0 : ℂ) r ⊆ ball 0 (n + 1 : ℝ) :=
    ball_subset_ball (hn.trans (le_add_of_nonneg_right zero_le_one))
  have hg := ae_restrict_of_ae_restrict_of_subset hs (hag n)
  intro v φ
  rw [((hgrad n).mono (U := ⟨ball 0 r, isOpen_ball⟩) hs) v φ]
  congr 1
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  rw [hx]

end CriticalPoint
