module

public import CriticalPoint.Spectral.H1Completion
public import CriticalPoint.Geometry.RiemannianVolumeConformal
import CriticalPoint.Geometry.ConformalLaplacian
import CriticalPoint.Geometry.GreenIdentity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual conformal H1 identity equivalence

For a positive smooth factor on the original compact Hausdorff smooth Borel
surface, the actual native H1 completions for `g` and `conformalMetric g ρ`
are continuously linearly equivalent by the identity on smooth functions.
Both spaces retain their original mass-plus-Dirichlet norms and completion
instances. No connectedness, nonempty surface, orientation, supplied analytic
comparison, or regularity hypothesis is required.

The exact conformal form law is proved first. Native Green's identity expresses
the energy pairing as minus the actual `u Δ_g v` integral, with genuine
integrability. The actual conformal Laplacian law and original surface volume
law cancel `ρ⁻¹` with `ρ`, proving energy invariance. Thus the complete form
changes by precisely the original-volume integral `(ρ - 1) u v`.

Compactness bounds the positive smooth factor above, so the new square norm
is bounded by a fixed multiple of the old one. The positive smooth reciprocal
and the actual reciprocal conformal metric identity give the reverse bound.
These bounds remain valid on an empty surface: only compact images in the
real line need upper bounds. The original linear identity maps between the two
native smooth Dirichlet spaces are therefore bounded. Native completion
extends each of them, and density of actual smooth functions makes the two
extensions inverse to one another. The principal theorem records their exact
smooth-function action, which fixes this continuous equivalence uniquely.

Source role: the standard conformal invariance of Dirichlet energy on a
surface and Sobolev completion comparison needed for fixed-Hilbert analysis of
the actual conformal spectral problem in Uhlenbeck, *Generic properties of
eigenfunctions* (1976), cited by Gu–Yau, `critical-points.pdf`, p. 2,
Theorem 1.2. Operator norm differentiability, eigenbranches and cluster
splitting are later results; this module supplies the actual native H1 input.
-/

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private def lapFor (g : SmoothMetric M) (u : C^∞⟮model, M; ℝ⟯) (x : M) : ℝ :=
  letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  laplacian u x

private lemma form_eq_mass_sub_laplacian (g : SmoothMetric M) (u v : C^∞⟮model, M; ℝ⟯) :
    dirichletForm g u v = (∫ x, u x * v x ∂riemannianVolume g) -
      ∫ x, u x * lapFor g v x ∂riemannianVolume g := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hg, _, hgreen⟩ := integral_gradient_pairing_eq_neg_laplacian g u v u.contMDiff v.contMDiff
  have hm : Integrable (fun x ↦ u x * v x) (riemannianVolume g) :=
    (u.contMDiff.mul v.contMDiff).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ x, u x * v x + inner ℝ (gradient u x) (gradient v x) ∂riemannianVolume g) = _
  rw [integral_add hm hg, hgreen]
  rfl

set_option maxHeartbeats 1000000 in
/-- The actual conformal surface Dirichlet form changes only in its mass term. -/
theorem dirichletForm_conformalMetric (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x)
    (u v : C^∞⟮model, M; ℝ⟯) :
    dirichletForm (conformalMetric g ρ hρ hρpos) u v =
      dirichletForm g u v + ∫ x, (ρ x - 1) * u x * v x ∂riemannianVolume g := by
  let h := conformalMetric g ρ hρ hρpos
  have hm : (∫ x, u x * v x ∂riemannianVolume h) =
      ∫ x, ρ x * u x * v x ∂riemannianVolume g := by
    rw [riemannianVolume_conformalMetric,
      integral_withDensity_eq_integral_toReal_smul hρ.continuous.measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hρpos _).le, smul_eq_mul, mul_assoc]
  have hΔ : (∫ x, u x * lapFor h v x ∂riemannianVolume h) =
      ∫ x, u x * lapFor g v x ∂riemannianVolume g := by
    rw [riemannianVolume_conformalMetric,
      integral_withDensity_eq_integral_toReal_smul hρ.continuous.measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hc : lapFor h v x = (ρ x)⁻¹ * lapFor g v x :=
      laplacian_conformal g h ρ hρ hρpos (conformalMetric_inner g ρ hρ hρpos) v v.contMDiff x
    change (ENNReal.ofReal (ρ x)).toReal • (u x * lapFor h v x) = _
    rw [ENNReal.toReal_ofReal (hρpos x).le, smul_eq_mul, hc]
    field_simp [(hρpos x).ne']
  have hI : Integrable (fun x ↦ u x * v x) (riemannianVolume g) :=
    (u.contMDiff.mul v.contMDiff).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hJcont : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun x ↦ (ρ x - 1) * u x * v x) :=
    ((hρ.sub contMDiff_const).mul u.contMDiff).mul v.contMDiff
  have hJ : Integrable (fun x ↦ (ρ x - 1) * u x * v x) (riemannianVolume g) :=
    hJcont.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [form_eq_mass_sub_laplacian, form_eq_mass_sub_laplacian, hm, hΔ]
  rw [sub_add_eq_add_sub, ← integral_add hI hJ]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by ring

private lemma exists_form_bound (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : C^∞⟮model, M; ℝ⟯,
      dirichletForm (conformalMetric g ρ hρ hρpos) u u ≤ C * dirichletForm g u u := by
  obtain ⟨A, hA⟩ := (isCompact_univ.image hρ.continuous).bddAbove
  let B : ℝ := max 0 A
  have hB : 0 ≤ B := le_max_left _ _
  have hρB (x : M) : ρ x ≤ B := (hA (mem_image_of_mem _ (mem_univ x))).trans (le_max_right _ _)
  refine ⟨1 + B, by positivity, fun u ↦ ?_⟩
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hm : Integrable (fun x ↦ u x * u x) (riemannianVolume g) :=
    (u.contMDiff.mul u.contMDiff).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hecont : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun x ↦ (ρ x - 1) * u x * u x) :=
    ((hρ.sub contMDiff_const).mul u.contMDiff).mul u.contMDiff
  have he : Integrable (fun x ↦ (ρ x - 1) * u x * u x) (riemannianVolume g) :=
    hecont.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmass : (∫ x, u x * u x ∂riemannianVolume g) ≤ dirichletForm g u u := by
    apply integral_mono hm (dirichletForm_integrable g u u)
    intro x
    exact le_add_of_nonneg_right real_inner_self_nonneg
  have hextra : (∫ x, (ρ x - 1) * u x * u x ∂riemannianVolume g) ≤
      B * ∫ x, u x * u x ∂riemannianVolume g := by
    rw [← integral_const_mul]
    apply integral_mono he (hm.const_mul B)
    intro x
    change (ρ x - 1) * u x * u x ≤ B * (u x * u x)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hρB x)) (mul_self_nonneg (u x)),
      mul_self_nonneg (u x)]
  rw [dirichletForm_conformalMetric]
  nlinarith [mul_le_mul_of_nonneg_left hmass hB]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma conformal_inverse (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x) :
    conformalMetric (conformalMetric g ρ hρ hρpos) (fun x ↦ (ρ x)⁻¹)
      (hρ.inv₀ (fun x ↦ (hρpos x).ne')) (fun x ↦ inv_pos.mpr (hρpos x)) = g := by
  cases g
  dsimp only [conformalMetric]
  congr 1
  funext x
  rw [smul_smul, inv_mul_cancel₀ (hρpos x).ne', one_smul]

private lemma exists_bounded_smooth_identity (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x) :
    ∃ A : DirichletSmooth g →L[ℝ] DirichletSmooth (conformalMetric g ρ hρ hρpos),
      ∀ u, dirichletSmoothEquiv _ (A u) = dirichletSmoothEquiv g u := by
  let h := conformalMetric g ρ hρ hρpos
  obtain ⟨C, hC, hbound⟩ := exists_form_bound g ρ hρ hρpos
  let f : DirichletSmooth g →ₗ[ℝ] DirichletSmooth h :=
    ((dirichletSmoothEquiv h).symm.toLinearMap).comp (dirichletSmoothEquiv g).toLinearMap
  have hnorm (u : DirichletSmooth g) : ‖f u‖ ≤ Real.sqrt C * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg u))).mp
    rw [mul_pow, Real.sq_sqrt hC.le, dirichletSmooth_norm_sq, dirichletSmooth_norm_sq]
    exact hbound (dirichletSmoothEquiv g u)
  exact ⟨f.mkContinuous (Real.sqrt C) hnorm, fun _ ↦ rfl⟩

set_option maxHeartbeats 1000000 in
/-- The identity on smooth functions extends to a bounded real linear equivalence
between the original native H1 completions for conformally related metrics. -/
theorem exists_conformalH1ContinuousLinearEquiv (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x) :
    ∃ e : H1 (conformalMetric g ρ hρ hρpos) ≃L[ℝ] H1 g,
      ∀ u : C^∞⟮model, M; ℝ⟯,
        e (smoothToH1 (conformalMetric g ρ hρ hρpos) u) = smoothToH1 g u := by
  let h := conformalMetric g ρ hρ hρpos
  obtain ⟨A, hA⟩ := exists_bounded_smooth_identity g ρ hρ hρpos
  have hback : ∃ B : DirichletSmooth h →L[ℝ] DirichletSmooth g,
      ∀ u, dirichletSmoothEquiv g (B u) = dirichletSmoothEquiv h u := by
    have hb := exists_bounded_smooth_identity h (fun x ↦ (ρ x)⁻¹)
      (hρ.inv₀ (fun x ↦ (hρpos x).ne')) (fun x ↦ inv_pos.mpr (hρpos x))
    rw [conformal_inverse] at hb
    exact hb
  obtain ⟨B, hB₀⟩ := hback
  let F : H1 h →L[ℝ] H1 g := B.completion
  let G : H1 g →L[ℝ] H1 h := A.completion
  have hF (u : C^∞⟮model, M; ℝ⟯) : F (smoothToH1 h u) = smoothToH1 g u := by
    change B.completion ((dirichletSmoothEquiv h).symm u : H1 h) = _
    rw [ContinuousLinearMap.completion_apply_coe]
    have hv : B ((dirichletSmoothEquiv h).symm u) = (dirichletSmoothEquiv g).symm u := by
      apply (dirichletSmoothEquiv g).injective
      exact hB₀ _
    rw [hv]
    rfl
  have hG (u : C^∞⟮model, M; ℝ⟯) : G (smoothToH1 g u) = smoothToH1 h u := by
    change A.completion ((dirichletSmoothEquiv g).symm u : H1 g) = _
    rw [ContinuousLinearMap.completion_apply_coe]
    have hv : A ((dirichletSmoothEquiv g).symm u) = (dirichletSmoothEquiv h).symm u := by
      apply (dirichletSmoothEquiv h).injective
      exact hA _
    rw [hv]
    rfl
  have hGF (z : H1 h) : G (F z) = z := by
    refine (smoothToH1_denseRange h).induction_on z ?_ ?_
    · exact isClosed_eq (G.continuous.comp F.continuous) continuous_id
    · intro u
      rw [hF, hG]
  have hFG (z : H1 g) : F (G z) = z := by
    refine (smoothToH1_denseRange g).induction_on z ?_ ?_
    · exact isClosed_eq (F.continuous.comp G.continuous) continuous_id
    · intro u
      rw [hG, hF]
  exact ⟨{ F.toLinearMap with
    invFun := G
    left_inv := hGF
    right_inv := hFG
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous }, hF⟩

end CriticalPoint
