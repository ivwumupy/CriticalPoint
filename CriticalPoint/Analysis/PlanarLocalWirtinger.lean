module

public import CriticalPoint.Analysis.WeakLogEndSystem
import CriticalPoint.Analysis.PlanarWeakWirtingerL2
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic

/-! Localizing the two real rows of the weak Wirtinger equation. -/

public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff
namespace CriticalPoint

private abbrev Box (r : ℝ) : TopologicalSpace.Opens ℂ := ⟨ball 0 r, isOpen_ball⟩
private abbrev dir (v : ℂ) (u : ℂ → ℝ) (x : ℂ) := fderiv ℝ u x v

private theorem dir_test {D : TopologicalSpace.Opens ℂ} (φ : TestFunction D ℝ ⊤) (v : ℂ) :
    Continuous (dir v φ) ∧ HasCompactSupport (dir v φ) :=
  ⟨(φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const,
    φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v⟩

private theorem cutoff_memLp {D : TopologicalSpace.Opens ℂ} {f c : ℂ → ℝ}
    (hf : MemLp f 2 (volume.restrict D)) (hc : Continuous c)
    (hcc : HasCompactSupport c) (hs : tsupport c ⊆ D) :
    MemLp (fun x ↦ c x * f x) 2 volume := by
  let F := (D : Set ℂ).indicator f
  have hF : MemLp F 2 volume := (memLp_indicator_iff_restrict D.isOpen.measurableSet.nullMeasurableSet).mpr hf
  have hcm : MemLp c ⊤ volume := hc.memLp_of_hasCompactSupport hcc
  apply (memLp_congr_ae (f := c * F) ?_).mp (hcm.mul hF)
  filter_upwards with x
  by_cases hx : x ∈ D
  · simp [F, hx]
  · have hc₀ : c x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))
    simp [Pi.mul_apply,hc₀]

private theorem cutoff_row {D : TopologicalSpace.Opens ℂ} (χ : TestFunction D ℝ ⊤)
    (a b s : ℂ → ℝ) (ha : MemLp a 2 (volume.restrict D)) (hb : MemLp b 2 (volume.restrict D))
    (hsource : MemLp s 2 (volume.restrict D))
    (hrow : ∀ ψ : TestFunction D ℝ ⊤,
      (∫ x in (D : Set ℂ), a x * dir 1 ψ x + b x * dir Complex.I ψ x) =
        -(∫ x in (D : Set ℂ), s x * ψ x))
    (φ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤) :
    (∫ x, (χ x * a x) * dir 1 φ x + (χ x * b x) * dir Complex.I φ x) =
      -(∫ x, (χ x * s x + dir 1 χ x * a x + dir Complex.I χ x * b x) * φ x) := by
  let ψ : TestFunction D ℝ ⊤ := ⟨fun x ↦ χ x * φ x, χ.contDiff.mul φ.contDiff,
    χ.hasCompactSupport.mul_right, (tsupport_mul_subset_left ..).trans χ.tsupport_subset⟩
  have hd (x v : ℂ) : dir v ψ x = χ x * dir v φ x + φ x * dir v χ x := by
    change fderiv ℝ (fun y ↦ χ y * φ y) x v = _
    rw [fderiv_fun_mul (χ.contDiff.differentiable (by simp) x)
      (φ.contDiff.differentiable (by simp) x)]
    rfl
  have hrow' := hrow ψ
  let L := fun x ↦ (χ x * a x) * dir 1 φ x + (χ x * b x) * dir Complex.I φ x
  let H := fun x ↦ (dir 1 χ x * a x + dir Complex.I χ x * b x) * φ x
  let S := fun x ↦ χ x * s x * φ x
  have hχ0 (x : ℂ) (hx : x ∉ (D : Set ℂ)) : χ x = 0 := χ.zero_on_compl hx
  have hD0 (v x : ℂ) (hx : x ∉ (D : Set ℂ)) : dir v χ x = 0 := by
    simp [dir, fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (χ.tsupport_subset h))]
  have hLL (f : ℂ → ℝ) (hf : MemLp f 2 (volume.restrict D))
      (v : ℂ) : IntegrableOn (fun x ↦ χ x * f x * dir v φ x) D volume := by
    exact ((cutoff_memLp hf χ.continuous χ.hasCompactSupport χ.tsupport_subset).integrable_mul
      ((dir_test φ v).1.memLp_of_hasCompactSupport (p := 2) (dir_test φ v).2)).integrableOn
  have hL : IntegrableOn L D volume := (hLL a ha 1).add (hLL b hb Complex.I)
  have hHC (f : ℂ → ℝ) (hf : MemLp f 2 (volume.restrict D)) (v : ℂ) :
      MemLp (fun x ↦ dir v χ x * f x) 2 volume := by
    apply cutoff_memLp hf (dir_test χ v).1 (dir_test χ v).2
    exact (tsupport_fderiv_apply_subset ℝ v).trans χ.tsupport_subset
  have hH : IntegrableOn H D volume :=
    (((hHC a ha 1).add (hHC b hb Complex.I)).integrable_mul
      (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport)).integrableOn
  have hS : IntegrableOn S D volume := by
    exact ((cutoff_memLp hsource χ.continuous χ.hasCompactSupport χ.tsupport_subset).integrable_mul
      (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport)).integrableOn
  have hsplit : (∫ x in (D : Set ℂ), a x * dir 1 ψ x + b x * dir Complex.I ψ x) =
      (∫ x in (D : Set ℂ), L x) + ∫ x in (D : Set ℂ), H x := by
    rw [← integral_add hL hH]
    apply integral_congr_ae
    filter_upwards with x
    rw [hd, hd]
    dsimp only [L, H]
    ring
  have hsep : (∫ x in (D : Set ℂ), s x * ψ x) = ∫ x in (D : Set ℂ), S x := by
    apply integral_congr_ae
    filter_upwards with x
    change s x * (χ x * φ x) = χ x * s x * φ x
    ring
  have ho : (∫ x, L x) = ∫ x in (D : Set ℂ), L x := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by simp [L,hχ0 x hx])
  have hs : (∫ x, (χ x * s x + dir 1 χ x * a x + dir Complex.I χ x * b x) * φ x) =
      (∫ x in (D : Set ℂ), S x) + ∫ x in (D : Set ℂ), H x := by
    rw [← integral_add hS hH, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (D : Set ℂ)) (f := fun x ↦ (χ x * s x + dir 1 χ x * a x +
        dir Complex.I χ x * b x) * φ x) (fun x hx ↦ by simp [hχ0 x hx,hD0 _ _ hx])]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [S,H]
    ring
  rw [hsplit,hsep] at hrow'
  rw [hs]
  change (∫ x, L x) = _
  rw [ho]
  linarith


private theorem row_identification {a b s : ℂ → ℝ} {A B : ℂ → ℂ}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) (hs : MemLp s 2 volume)
    (hA : MemLp A 2 volume) (hB : MemLp B 2 volume)
    (hwa : HasLogEndWeakGradient ⊤ a A) (hwb : HasLogEndWeakGradient ⊤ b B)
    (hrow : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤,
      (∫ x, a x * dir 1 φ x + b x * dir Complex.I φ x) = -(∫ x, s x * φ x)) :
    ∀ᵐ x ∂volume, (A x).re + (B x).im = s x := by
  have hr := hA.continuousLinearMap_comp Complex.reCLM
  have hi := hB.continuousLinearMap_comp Complex.imCLM
  apply ae_eq_of_integral_contDiff_smul_eq ((hr.add hi).locallyIntegrable (by norm_num))
    (hs.locallyIntegrable (by norm_num))
  intro φ hφ hc
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤ := ⟨φ,hφ,hc,subset_univ _⟩
  have hψ : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hx := hwa 1 ψ
  have hy := hwb Complex.I ψ
  change (∫ x in univ, a x * dir 1 ψ x) = -(∫ x in univ, inner ℝ (A x) 1 * φ x) at hx
  change (∫ x in univ, b x * dir Complex.I ψ x) =
    -(∫ x in univ, inner ℝ (B x) Complex.I * φ x) at hy
  simp [Complex.inner] at hx hy
  have h := hrow ψ
  rw [integral_add (f := fun x ↦ a x * dir 1 ψ x) (g := fun x ↦ b x * dir Complex.I ψ x) (ha.integrable_mul ((dir_test ψ 1).1.memLp_of_hasCompactSupport
    (p := 2) (dir_test ψ 1).2)) (hb.integrable_mul ((dir_test ψ Complex.I).1.memLp_of_hasCompactSupport
    (p := 2) (dir_test ψ Complex.I).2)), hx, hy] at h
  change (∫ x, φ x * ((A x).re + (B x).im)) = ∫ x, φ x * s x
  simp_rw [mul_comm (φ _),add_mul]
  rw [integral_add (f := fun x ↦ (A x).re * φ x) (g := fun x ↦ (B x).im * φ x)
    (hr.integrable_mul hψ) (hi.integrable_mul hψ)]
  change -(∫ x, (A x).re * φ x) + -(∫ x, (B x).im * φ x) = -(∫ x, s x * φ x) at h
  linarith

private theorem grad_neg {f : ℂ → ℝ} {A : ℂ → ℂ}
    (h : HasLogEndWeakGradient ⊤ f A) : HasLogEndWeakGradient ⊤ (-f) (-A) := by
  intro v φ
  simp only [Pi.neg_apply, inner_neg_left, neg_mul, integral_neg, neg_neg]
  exact neg_eq_iff_eq_neg.mpr (h v φ)


/-- Each square-integrable component of a solution of the two distributional
Wirtinger rows on the disk of radius four has a square-integrable weak gradient
on the disk of radius three. The two rows hold almost everywhere there. -/
theorem exists_local_weak_gradients_of_wirtinger {f g s t : ℂ → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball 0 4)))
    (hg : MemLp g 2 (volume.restrict (ball 0 4)))
    (hs : MemLp s 2 (volume.restrict (ball 0 4)))
    (ht : MemLp t 2 (volume.restrict (ball 0 4)))
    (hreal : ∀ φ : TestFunction ⟨ball 0 4, isOpen_ball⟩ ℝ ⊤,
      (∫ x in ball 0 4, f x * fderiv ℝ (φ : ℂ → ℝ) x 1 +
        g x * fderiv ℝ (φ : ℂ → ℝ) x Complex.I) = -(∫ x in ball 0 4, s x * φ x))
    (himag : ∀ φ : TestFunction ⟨ball 0 4, isOpen_ball⟩ ℝ ⊤,
      (∫ x in ball 0 4, g x * fderiv ℝ (φ : ℂ → ℝ) x 1 -
        f x * fderiv ℝ (φ : ℂ → ℝ) x Complex.I) = -(∫ x in ball 0 4, t x * φ x)) :
    ∃ (A B : ℂ → ℂ),
      MemLp A 2 (volume.restrict (ball 0 3)) ∧ MemLp B 2 (volume.restrict (ball 0 3)) ∧
      HasLogEndWeakGradient ⟨ball 0 3,isOpen_ball⟩ f A ∧
      HasLogEndWeakGradient ⟨ball 0 3,isOpen_ball⟩ g B ∧
      ∀ᵐ x ∂volume.restrict (ball 0 3), (A x).re + (B x).im = s x ∧
        (B x).re - (A x).im = t x := by
  let β : ContDiffBump (0 : ℂ) := ⟨3, 7/2, by norm_num, by norm_num⟩
  let χ : TestFunction (Box 4) ℝ ⊤ := ⟨β,β.contDiff,β.hasCompactSupport,by
    rw [β.tsupport_eq]
    exact closedBall_subset_ball (by norm_num [β])⟩
  let C (u : ℂ → ℝ) := fun x ↦ χ x * u x
  let D (v : ℂ) (u : ℂ → ℝ) := fun x ↦ dir v χ x * u x
  let S := C s + D 1 f + D Complex.I g
  let T := C t + D 1 g - D Complex.I f
  have hc {u : ℂ → ℝ} (h : MemLp u 2 (volume.restrict (ball 0 4))) :
      MemLp (C u) 2 volume := cutoff_memLp (D := Box 4) h χ.continuous χ.hasCompactSupport χ.tsupport_subset
  have hd {u : ℂ → ℝ} (h : MemLp u 2 (volume.restrict (ball 0 4))) (v : ℂ) :
      MemLp (D v u) 2 volume := cutoff_memLp (D := Box 4) h (dir_test χ v).1 (dir_test χ v).2
        ((tsupport_fderiv_apply_subset ℝ v).trans χ.tsupport_subset)
  have hc' (u : ℂ → ℝ) : HasCompactSupport (C u) := χ.hasCompactSupport.mul_right
  have hd' (u : ℂ → ℝ) (v : ℂ) : HasCompactSupport (D v u) := (dir_test χ v).2.mul_right
  have hS : MemLp S 2 volume := ((hc hs).add (hd hf 1)).add (hd hg Complex.I)
  have hT : MemLp T 2 volume := ((hc ht).add (hd hg 1)).sub (hd hf Complex.I)
  have hS' : HasCompactSupport S := ((hc' s).add (hd' f 1)).add (hd' g Complex.I)
  have hT' : HasCompactSupport T := ((hc' t).add (hd' g 1)).sub (hd' f Complex.I)
  have hr (φ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤) :
      (∫ x, C f x * dir 1 φ x + C g x * dir Complex.I φ x) = -(∫ x, S x * φ x) :=
    cutoff_row χ f g s hf hg hs hreal φ
  have hi (φ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤) :
      (∫ x, C g x * dir 1 φ x - C f x * dir Complex.I φ x) = -(∫ x, T x * φ x) := by
    have H := cutoff_row χ g (-f) t hg hf.neg ht (fun ψ ↦ by
      change (∫ x in ball 0 4, g x * fderiv ℝ (ψ : ℂ → ℝ) x 1 + (-f x) *
        fderiv ℝ (ψ : ℂ → ℝ) x Complex.I) = -(∫ x in ball 0 4, t x * ψ x)
      simpa only [neg_mul, sub_eq_add_neg] using himag ψ) φ
    simpa only [C,D,T,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,mul_neg,neg_mul,sub_eq_add_neg] using H
  obtain ⟨A,B,hA,hB,ha,hb⟩ := exists_weak_gradients_of_planar_wirtinger (hc hf) (hc hg) hS hT (hc' f) (hc' g) hS' hT' hr hi
  have hright := row_identification (hc hf) (hc hg) hS hA hB ha hb hr
  have him := row_identification (hc hg) (hc hf).neg hT hB hA.neg hb (grad_neg ha)
    (fun φ ↦ by simpa only [Pi.neg_apply, neg_mul,sub_eq_add_neg] using hi φ)
  have hβ (x : ℂ) (hx : x ∈ ball (0:ℂ) 3) : (χ : ℂ → ℝ) =ᶠ[𝓝 x] fun _ ↦ 1 :=
    β.eventuallyEq_one_of_mem_ball hx
  have hgr {u : ℂ → ℝ} {K : ℂ → ℂ} (hk : HasLogEndWeakGradient ⊤ (C u) K) :
      HasLogEndWeakGradient (Box 3) u K := by
    intro v φ
    rw [← (hk.mono (show Box 3 ≤ ⊤ from le_top)) v φ]
    apply setIntegral_congr_fun (Box 3).isOpen.measurableSet
    intro x hx
    simp [C,(hβ x hx).eq_of_nhds]
  refine ⟨A,B,hA.restrict _,hB.restrict _,hgr ha,hgr hb,?_⟩
  filter_upwards [ae_restrict_of_ae hright, ae_restrict_of_ae him,
    ae_restrict_mem (μ := (volume : Measure ℂ)) (measurableSet_ball (x := 0) (ε := 3))]
    with x hx hy hz
  have hv (v : ℂ) : dir v χ x = 0 := by simp [dir, (hβ x hz).fderiv_eq]
  simpa only [S,T,C,D,Pi.add_apply,Pi.sub_apply,hv,(hβ x hz).eq_of_nhds,
    one_mul,zero_mul,add_zero,sub_zero,Pi.neg_apply, Complex.neg_im, ← sub_eq_add_neg] using And.intro hx hy

end CriticalPoint
