module

public import CriticalPoint.Spectral.H1Completion
import CriticalPoint.Geometry.MetricComparison
import CriticalPoint.Geometry.MetricVolumeRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identity equivalence between the actual metric H1 completions

For arbitrary smooth metrics `g` and `h` on the original compact Hausdorff
smooth Borel surface, the identity on native smooth real functions extends to
a continuous linear equivalence `H1 h ≃L[ℝ] H1 g`. Each completion uses its
original mass-plus-Dirichlet form, actual Riemannian volume, and metric instance.
No conformal relation, supplied norm comparison, connectedness, or nonemptiness
assumption is needed.

The uniform tangent-metric bound from `Geometry.MetricComparison` gives the
reverse comparison of gradient energies by Riesz duality and Cauchy–Schwarz.
The smooth positive ratio from `Geometry.MetricVolumeRatio` rewrites the actual
volume integral, and compactness bounds that ratio. Combining the mass and
gradient estimates bounds the full Dirichlet norm. Applying these arguments in
both directions gives bounded identity maps on the native smooth Dirichlet
spaces. Their completion extensions are inverse by density of smooth functions.

Source: the compact smooth Riemannian setting of Gu–Yau,
`critical-points.pdf`, pp. 1–2. This is the Sobolev comparison supporting the
Uhlenbeck genericity input to Theorem 1.2. It supplies a common H1 space for the
general metric resolvent-continuity argument in the original C-infinity metric
topology; that continuity remains a separate theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private def metricGradient (g : SmoothMetric M) (u : M → ℝ) (x : M) :
    TangentSpace model x :=
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  gradient u x

private lemma metricGradient_pairing (g : SmoothMetric M) (u : M → ℝ)
    (x : M) (v : TangentSpace model x) :
    g.inner x (metricGradient g u x) v = mvfderiv model u x v := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change inner ℝ (gradient u x) v = (mfderiv model 𝓘(ℝ, ℝ) u x) v
  exact InnerProductSpace.toDual_symm_apply

private lemma metric_quadratic_nonneg (g : SmoothMetric M) (x : M)
    (v : TangentSpace model x) : 0 ≤ g.inner x v v := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change 0 ≤ inner ℝ v v
  exact real_inner_self_nonneg

private lemma metricGradient_energy_le (g h : SmoothMetric M) {C : ℝ}
    (hC : 0 ≤ C)
    (hgh : ∀ (x : M) (v : TangentSpace model x), g.inner x v v ≤ C * h.inner x v v)
    (u : M → ℝ) (x : M) :
    h.inner x (metricGradient h u x) (metricGradient h u x) ≤
      C * g.inner x (metricGradient g u x) (metricGradient g u x) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let v := metricGradient h u x
  let w := metricGradient g u x
  have hp : g.inner x w v = h.inner x v v := by
    rw [metricGradient_pairing g u x v]
    exact (metricGradient_pairing h u x v).symm
  have hCS : g.inner x w v * g.inner x w v ≤ g.inner x w w * g.inner x v v :=
    real_inner_mul_inner_self_le w v
  rw [hp] at hCS
  have hprod := mul_le_mul_of_nonneg_left (hgh x v) (metric_quadratic_nonneg g x w)
  have hv := metric_quadratic_nonneg h x v
  by_cases hv0 : h.inner x v v = 0
  · change h.inner x v v ≤ C * g.inner x w w
    rw [hv0]
    exact mul_nonneg hC (metric_quadratic_nonneg g x w)
  · have hvpos : 0 < h.inner x v v := lt_of_le_of_ne hv (Ne.symm hv0)
    apply (mul_le_mul_iff_left₀ hvpos).mp
    change h.inner x v v * h.inner x v v ≤ (C * g.inner x w w) * h.inner x v v
    calc
      _ ≤ g.inner x w w * g.inner x v v := hCS
      _ ≤ g.inner x w w * (C * h.inner x v v) := hprod
      _ = _ := by ring

private lemma metricGradient_energy_continuous (g : SmoothMetric M)
    (u : C^∞⟮model, M; ℝ⟯) :
    Continuous (fun x ↦ g.inner x (metricGradient g u x) (metricGradient g u x)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact ((gradient_contMDiff u u.contMDiff).inner_bundle
    (gradient_contMDiff u u.contMDiff)).continuous

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private lemma exists_form_bound_of_comparison (g h : SmoothMetric M)
    (hcompare : ∃ C : ℝ, 0 < C ∧ ∀ (x : M) (v : TangentSpace model x),
      g.inner x v v ≤ C * h.inner x v v) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : C^∞⟮model, M; ℝ⟯,
      dirichletForm h u u ≤ C * dirichletForm g u u := by
  obtain ⟨C, hC, hgh⟩ := hcompare
  obtain ⟨A, hA⟩ := (isCompact_univ.image (contMDiff_metricVolumeRatio g h).continuous).bddAbove
  let B : ℝ := max 1 A
  let D : ℝ := max 1 C
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hρB (x : M) : metricVolumeRatio g h x ≤ B :=
    (hA (mem_image_of_mem _ (mem_univ x))).trans (le_max_right _ _)
  refine ⟨B * D, mul_pos hB hD, fun u ↦ ?_⟩
  let qg : M → ℝ := fun x ↦ g.inner x (metricGradient g u x) (metricGradient g u x)
  let qh : M → ℝ := fun x ↦ h.inner x (metricGradient h u x) (metricGradient h u x)
  have hqg (x : M) : 0 ≤ qg x := metric_quadratic_nonneg g x _
  have hqh (x : M) : 0 ≤ qh x := metric_quadratic_nonneg h x _
  have hq (x : M) : qh x ≤ C * qg x := metricGradient_energy_le g h hC.le hgh u x
  have hIc : Continuous (fun x ↦ metricVolumeRatio g h x * (u x * u x + qh x)) :=
    (contMDiff_metricVolumeRatio g h).continuous.mul
      ((u.contMDiff.continuous.mul u.contMDiff.continuous).add
        (metricGradient_energy_continuous h u))
  have hI : Integrable (fun x ↦ metricVolumeRatio g h x * (u x * u x + qh x))
      (riemannianVolume g) :=
    hIc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ : Integrable (fun x ↦ (B * D) * (u x * u x + qg x)) (riemannianVolume g) :=
    (dirichletForm_integrable g u u).const_mul (B * D)
  change (∫ x, u x * u x + qh x ∂riemannianVolume h) ≤
    (B * D) * ∫ x, u x * u x + qg x ∂riemannianVolume g
  rw [riemannianVolume_eq_withDensity_metricVolumeRatio g h,
    integral_withDensity_eq_integral_toReal_smul
      (contMDiff_metricVolumeRatio g h).continuous.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (metricVolumeRatio_pos g h _).le, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_mono hI hJ
  intro x
  have hm : 0 ≤ u x * u x := mul_self_nonneg _
  have henergy : u x * u x + qh x ≤ D * (u x * u x + qg x) := by
    have hmass := mul_le_mul_of_nonneg_right (le_max_left 1 C) hm
    have hgrad := mul_le_mul_of_nonneg_right (le_max_right 1 C) (hqg x)
    dsimp only [D]
    nlinarith [hq x]
  calc
    metricVolumeRatio g h x * (u x * u x + qh x) ≤
        B * (u x * u x + qh x) :=
      mul_le_mul_of_nonneg_right (hρB x) (add_nonneg hm (hqh x))
    _ ≤ B * (D * (u x * u x + qg x)) := mul_le_mul_of_nonneg_left henergy hB.le
    _ = (B * D) * (u x * u x + qg x) := by ring

private lemma exists_bounded_smooth_identity_of_comparison (g h : SmoothMetric M)
    (hcompare : ∃ C : ℝ, 0 < C ∧ ∀ (x : M) (v : TangentSpace model x),
      g.inner x v v ≤ C * h.inner x v v) :
    ∃ A : DirichletSmooth g →L[ℝ] DirichletSmooth h,
      ∀ u, dirichletSmoothEquiv h (A u) = dirichletSmoothEquiv g u := by
  obtain ⟨C, hC, hbound⟩ := exists_form_bound_of_comparison g h hcompare
  let f : DirichletSmooth g →ₗ[ℝ] DirichletSmooth h :=
    (dirichletSmoothEquiv h).symm.toLinearMap.comp (dirichletSmoothEquiv g).toLinearMap
  have hnorm (u : DirichletSmooth g) : ‖f u‖ ≤ Real.sqrt C * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg u))).mp
    rw [mul_pow, Real.sq_sqrt hC.le, dirichletSmooth_norm_sq, dirichletSmooth_norm_sq]
    exact hbound (dirichletSmoothEquiv g u)
  exact ⟨f.mkContinuous (Real.sqrt C) hnorm, fun _ ↦ rfl⟩

/-- The identity on native smooth functions extends to a continuous linear
equivalence between the original H1 completions for any two smooth metrics. -/
theorem exists_metricH1_identity_equiv (g h : SmoothMetric M) :
    ∃ e : H1 h ≃L[ℝ] H1 g,
      ∀ u : C^∞⟮model, M; ℝ⟯, e (smoothToH1 h u) = smoothToH1 g u := by
  obtain ⟨A, hA⟩ := exists_bounded_smooth_identity_of_comparison g h
    (exists_smoothMetric_quadratic_le g h)
  obtain ⟨B, hB⟩ := exists_bounded_smooth_identity_of_comparison h g
    (exists_smoothMetric_quadratic_le h g)
  let F : H1 h →L[ℝ] H1 g := B.completion
  let G : H1 g →L[ℝ] H1 h := A.completion
  have hF (u : C^∞⟮model, M; ℝ⟯) : F (smoothToH1 h u) = smoothToH1 g u := by
    change B.completion ((dirichletSmoothEquiv h).symm u : H1 h) = _
    rw [ContinuousLinearMap.completion_apply_coe]
    have hv : B ((dirichletSmoothEquiv h).symm u) = (dirichletSmoothEquiv g).symm u := by
      apply (dirichletSmoothEquiv g).injective
      exact hB _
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
