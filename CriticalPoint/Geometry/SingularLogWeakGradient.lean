module

public import CriticalPoint.Geometry.L2FiniteSingularityDivergence
public import CriticalPoint.Geometry.GradientLocal
public import CriticalPoint.Geometry.SingularLogEnergyBounds
import CriticalPoint.Geometry.EndomorphismTraceSmoothness
import CriticalPoint.Geometry.HessianSmoothness
import CriticalPoint.Geometry.ConnectionCoordinates
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# The actual weak gradient through finite logarithmic singularities

A scalar smooth away from a finite set has its actual Riemannian gradient as
a global weak gradient if the scalar lies in L² and its gradient length lies
in L¹. For a smooth tangent test X, the field fX is L² and smooth off that same
finite set. Its integrable divergence extends without a point-supported defect
by the finite-singularity L² divergence theorem. The local product rule gives
the claimed identity, including both integrability guards. The gradient section
is Borel measurable because it is continuous off finitely many points.

The logarithmic-energy specialization discharges those two integrability inputs
from the regularized Lorentzian estimates. It uses the actual gradient of the
totalized logarithm; its values at the finite critical set do not enter the weak
identity. Neither Morse regularity nor regularity of the zero level is assumed.
Source: the finite-singularity extension of Gu–Yau, Sections 2 and 4.
-/

public section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

attribute [local instance] connectionCoordinatesMetricC1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- Square-integrable scalars with integrable classical gradient have the actual
global weak-gradient identity across a finite singular set. -/
theorem weakGradient_of_finite_singularities_l2
    (g : SmoothMetric M) (S : Set M) (hS : S.Finite) (f : M → ℝ)
    (hf : ∀ x ∉ S, ContMDiffAt model 𝓘(ℝ, ℝ) ∞ f x)
    (hfLp : MemLp f 2 (riemannianVolume g))
    (hG : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      Integrable (fun x ↦ ‖gradient f x‖) (riemannianVolume g)) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
    @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (gradient f x : TangentBundle model M)) ∧
    ∀ X : ∀ x : M, TangentSpace model x,
      ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
      Integrable (fun x ↦ f x * LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap)
        (riemannianVolume g) ∧
      Integrable (fun x ↦ inner ℝ (gradient f x) (X x)) (riemannianVolume g) ∧
      (∫ x, f x * LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
        ∂riemannianVolume g) =
          -(∫ x, inner ℝ (gradient f x) (X x) ∂riemannianVolume g) := by
  classical
  let _singularLogWeakMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hgrad (x : M) (hx : x ∉ S) := gradient_contMDiffAt f (hf x hx)
  have hmgrad : @Measurable M (TangentBundle model M) _
      (borel (TangentBundle model M))
      (fun x ↦ (gradient f x : TangentBundle model M)) := by
    let : MeasurableSpace (TangentBundle model M) := borel _
    let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
    apply ContinuousOn.measurable_of_countable_compl (s := Sᶜ)
    · exact fun x hx ↦ (hgrad x hx).continuousAt.continuousWithinAt
    · simpa only [compl_compl] using hS.countable
  refine ⟨hmgrad, ?_⟩
  intro X hX
  let μ := riemannianVolume g
  let d : M → ℝ := fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
    (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
  have hd : ContMDiff model 𝓘(ℝ, ℝ) ∞ d := by
    intro x
    exact contMDiffAt_trace_endomorphism _ (leviCivita_hom_contMDiffAt X (hX x))
  have hXnorm : Continuous (fun x ↦ ‖X x‖) := by
    have h := (hX.inner_bundle hX).continuous.sqrt
    simpa only [← norm_eq_sqrt_real_inner] using h
  have hdLp : MemLp d ∞ μ :=
    hd.continuous.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) μ
  have hXLp : MemLp (fun x ↦ ‖X x‖) ∞ μ :=
    hXnorm.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) μ
  have hfi : Integrable (fun x ↦ f x * d x) μ :=
    ((hfLp.mono_exponent (show (1 : ENNReal) ≤ 2 by norm_num)).mul hdLp).integrable le_rfl
  have hpairMeas : Measurable (fun x ↦ inner ℝ (gradient f x) (X x)) := by
    apply ContinuousOn.measurable_of_countable_compl (s := Sᶜ)
    · exact fun x hx ↦ ((hgrad x hx).inner_bundle (hX x)).continuousAt.continuousWithinAt
    · simpa only [compl_compl] using hS.countable
  have hpair : Integrable (fun x ↦ inner ℝ (gradient f x) (X x)) μ := by
    apply (((memLp_one_iff_integrable.mpr hG).mul hXLp).integrable le_rfl).mono'
      hpairMeas.aestronglyMeasurable
    exact Eventually.of_forall fun x ↦ by
      exact norm_inner_le_norm _ _
  have hZLp : MemLp (fun x ↦ ‖f x • X x‖) 2 μ := by
    convert hfLp.norm.mul hXLp using 1
    · ext x
      exact norm_smul (f x) (X x)
    · infer_instance
  have hZ (x : M) (hx : x ∉ hS.toFinset) :
      ContMDiffAt model model.tangent ∞
        (fun y ↦ ((f y • X y : TangentSpace model y) : TangentBundle model M)) x :=
    (hf x (by simpa using hx)).smul_section (hX x)
  have hdiv (x : M) (_hx : x ∉ hS.toFinset) :
      LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M (fun y ↦ f y • X y) x).toLinearMap =
      f x * d x + inner ℝ (gradient f x) (X x) := by
    change LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M (f • X) x).toLinearMap = _
    rw [(CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.leibniz
      (hX.mdifferentiableAt (x := x) (by simp))
      ((hf x (by simpa using _hx)).mdifferentiableAt (by simp))]
    change LinearMap.trace ℝ (TangentSpace model x)
      (f x • (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap +
        (mvfderiv model f x).toLinearMap.smulRight (X x)) = _
    simp only [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
    congr 1
    exact InnerProductSpace.toDual_symm_apply.symm
  have hzero := integral_trace_leviCivita_eq_zero_of_finite_singularities_l2
    g hS.toFinset (fun x ↦ f x • X x) hZ hZLp
    (fun x ↦ f x * d x + inner ℝ (gradient f x) (X x)) (hfi.add hpair) hdiv
  rw [integral_add hfi hpair] at hzero
  exact ⟨hfi, hpair, eq_neg_of_add_eq_zero_left hzero⟩

/-- The totalized actual logarithmic gradient has its global weak identity even
when logarithmic energy is singular at finitely many critical points. -/
theorem weakGradient_logEnergy_of_regularized_lorentzian_bounds
    [ConnectedSpace M] (g : SmoothMetric M) (C₀ : ℝ) (hC₀ : 0 < C₀)
    (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hlam : 0 < lam) (hcrit : (criticalSet u).Finite)
    (hweight : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ eps : ℝ, 0 < eps → ∀ R : ℝ, 0 < R →
        (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
          (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g) u lam eps x ^ 2)
          ∂riemannianVolume g) ≤ C₀ * Real.pi / R) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
    let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
    @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (gradient v x : TangentBundle model M)) ∧
    ∀ X : ∀ x : M, TangentSpace model x,
      ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
      Integrable (fun x ↦ v x * LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap)
        (riemannianVolume g) ∧
      Integrable (fun x ↦ inner ℝ (gradient v x) (X x)) (riemannianVolume g) ∧
      (∫ x, v x * LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M X x).toLinearMap
        ∂riemannianVolume g) =
          -(∫ x, inner ℝ (gradient v x) (X x) ∂riemannianVolume g) := by
  let _singularLogWeakMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  have hv (x : M) (hx : x ∉ criticalSet u) :
      ContMDiffAt model 𝓘(ℝ, ℝ) ∞ v x := by
    have hg : gradient u x ≠ 0 := fun hz ↦ hx ((gradient_eq_zero_iff u x).mp hz)
    have hE : 0 < energy lam (u x) (gradient u x) :=
      (energy_pos_iff hlam).mpr (Or.inl hg)
    exact ((Real.contDiffAt_log).mpr hE.ne').contMDiffAt.comp x (energy_contMDiff u hu.1 lam x)
  obtain ⟨A, _hA, hAbound⟩ := exists_uniform_centered_singular_logEnergy_bounds
    g C₀ hC₀ 2 (by norm_num)
  obtain ⟨_hvi, hv2, _hvb⟩ := hAbound u lam hu hlam hcrit hweight
  norm_num only [ENNReal.ofReal_ofNat] at hv2
  have hvLp : MemLp v 2 (riemannianVolume g) := by
    have hsum := hv2.add (memLp_const (⨍ x, v x ∂riemannianVolume g))
    convert hsum using 1
    funext x
    simp only [Pi.add_apply, v, sub_add_cancel]
  obtain ⟨B, _hB, hBbound⟩ := exists_uniform_singular_logEnergyGradient_bounds
    g C₀ hC₀ 1 le_rfl (by norm_num)
  obtain ⟨_, _, hG, _⟩ := hBbound u lam hu.1 hlam hcrit hweight
  norm_num only [ENNReal.ofReal_one] at hG
  exact weakGradient_of_finite_singularities_l2 g (criticalSet u) hcrit v hv hvLp
    (hG.integrable le_rfl)

end CriticalPoint
