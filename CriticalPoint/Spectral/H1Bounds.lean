module

public import CriticalPoint.Spectral.H1Completion

/-!
# The actual smooth mass and gradient bounds from the H1 norm

On a compact Hausdorff smooth Borel surface with the given smooth metric `g`,
the original scalar L2 seminorm and the L2 seminorm of the actual gradient norm
are both bounded by the norm of the scalar's canonical image in the native H1
completion. The metric, tangent norms, Riemannian volume, and smooth function
space are exactly those used to define the mass-plus-Dirichlet form.

The norm of a smooth gradient is continuous because the gradient is a smooth
tangent section and the metric is smooth. Compactness gives square integrability.
Each squared L2 integral is bounded by the actual Dirichlet form, since its
other summand is nonnegative. Taking square roots and using the completed
smooth H1 norm identity proves the two bounds.

Source role: the smooth energy estimate used in the H1 compact inclusion and
in the local chart H1-gradient realization for elliptic regularity, underlying
the geometric spectral input for Gu–Yau, `critical-points.pdf`, Theorem 1.2.
This proof is extracted from the already-proved private estimate in
`CriticalPoint.Spectral.H1Compactness` at the lower completion layer.
-/

@[expose] public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem gradient_norm_continuous (g : SmoothMetric M)
    (u : C^∞⟮model, M; ℝ⟯) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    Continuous (fun x ↦ ‖gradient u x‖) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have h := gradient_contMDiff u u.contMDiff
  have hs := (h.inner_bundle h).continuous.sqrt
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using hs

/-- Both the original scalar L2 mass and the actual gradient L2 norm are
bounded by the canonical completed mass-plus-Dirichlet norm. -/
theorem smooth_dirichlet_eLpNorm_two (g : SmoothMetric M)
    (u : C^∞⟮model, M; ℝ⟯) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    eLpNorm u 2 (riemannianVolume g) ≤ ENNReal.ofReal ‖smoothToH1 g u‖ ∧
      eLpNorm (fun x ↦ ‖gradient u x‖) 2 (riemannianVolume g) ≤
        ENNReal.ofReal ‖smoothToH1 g u‖ := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hu : MemLp u 2 (riemannianVolume g) := smooth_memLp_two g u
  have hG : MemLp (fun x ↦ ‖gradient u x‖) 2 (riemannianVolume g) :=
    (gradient_norm_continuous g u).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbase (f : M → ℝ) (hf : MemLp f 2 (riemannianVolume g))
      (hb : (∫ x, ‖f x‖ ^ 2 ∂riemannianVolume g) ≤ dirichletForm g u u) :
      eLpNorm f 2 (riemannianVolume g) ≤ ENNReal.ofReal ‖smoothToH1 g u‖ := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    apply ENNReal.ofReal_le_ofReal
    calc
      (∫ x, ‖f x‖ ^ 2 ∂riemannianVolume g) ^ (2 : ℝ)⁻¹ ≤
          (dirichletForm g u u) ^ (2 : ℝ)⁻¹ :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hb (by positivity)
      _ = ‖smoothToH1 g u‖ := by
        rw [← smoothToH1_norm_sq]
        simpa only [Real.sqrt_eq_rpow, one_div] using
          Real.sqrt_sq (norm_nonneg (smoothToH1 g u))
  constructor
  · apply hbase u hu
    simp only [Real.norm_eq_abs, sq_abs]
    apply integral_mono hu.integrable_sq (dirichletForm_integrable g u u)
    intro x
    simpa only [pow_two] using
      (le_add_of_nonneg_right (a := u x * u x) real_inner_self_nonneg)
  · apply hbase _ hG
    simp only [norm_norm]
    apply integral_mono hG.integrable_sq (dirichletForm_integrable g u u)
    intro x
    simpa only [real_inner_self_eq_norm_sq] using
      (le_add_of_nonneg_left (a := inner ℝ (gradient u x) (gradient u x))
        (mul_self_nonneg (u x)))

end CriticalPoint
