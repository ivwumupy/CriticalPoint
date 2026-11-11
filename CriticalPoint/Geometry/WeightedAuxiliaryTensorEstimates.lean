module

public import CriticalPoint.Geometry.AuxiliaryTensorDivergence
import CriticalPoint.Geometry.EndomorphismScalarDivergence
public import CriticalPoint.Geometry.WeightedLorentzianBound
import CriticalPoint.Geometry.EndomorphismTraceSmoothness
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform weighted auxiliary-tensor divergence estimates

For the original smooth metric on a compact Hausdorff smooth Borel surface,
let `E = ‖grad u‖² + lam*u²`, `v = log E`, `P = auxiliaryTensor u lam`,
`Q = gradientProjection u`, and `f(s) = 1/(1+s²)`. The literal fields are
`A = f(v)(P-I/2)`, `G = (f′-f)(v) Q grad v -(f′(v)/2) grad v`, and
`r = (f′-f)(v)(P-Q) grad v -(K*f(v)*u/E) grad u`.

The principal theorem proves the actual global identity `div A = G+r`, common
fixed-metric, fixed-critical-count squared L² bounds for A and G, and an L¹
bound `∫ ‖r‖ ≤ C/sqrt(lam)`. The eigenfunction is Morse with regular zero and
has at most N critical points. We assume `lam ≥ 1` to make the A estimate
uniform; no eigenfunction normalization, connectedness, or nonemptiness is
needed. All fiber norms, Hessians, derivatives, curvature, and volume use the
same actual metric. The norm of A is its literal Hilbert–Schmidt contraction
over any pointwise actual-metric orthonormal basis, never its operator norm.
Explicit MemLp/integrability guards accompany the integral bounds.

The proved normalized-P divergence and scalar connection product rule give
the exact decomposition. Away from critical points, the actual P-Q identities,
Q contraction, `|f′| ≤ f ≤ 1`, and `2*sqrt(lam)*|u|*‖grad u‖ ≤ E` give
`HS²(A) ≤ 1+L`, `‖G‖² ≤ 9L`, and `‖r‖ ≤ (L+|K|)/(2*sqrt(lam))`, where
`L = weightedLogEnergyGradient²/(1+v²)`. The actual Lorentzian estimate at
radius one bounds ∫L uniformly. The critical set is finite and volume-null.
Off that set G and r are smooth. Symmetry identifies HS²(A) with trace(A²),
so its continuity is intrinsic even for a discontinuous choice of ONBs.
Finite volume, compact curvature integrability, and the pointwise bounds
complete the estimates without assuming any estimate or decomposition.

Source: Gu–Yau, `critical-points.pdf`, Eq. (3.1) and Proposition 3.5, pp. 9–10.
-/

open Bundle Set Filter MeasureTheory ContinuousLinearMap
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

/-- The source profile f(s) = 1/(1+s²). -/
@[expose] public def auxiliaryTensorWeight (s : ℝ) : ℝ := (1 + s ^ 2)⁻¹

private lemma auxiliaryTensorWeight_smooth : ContDiff ℝ ∞ auxiliaryTensorWeight := by
  exact (contDiff_const.add (contDiff_id.pow 2)).inv (fun s ↦ by positivity)

private lemma auxiliaryTensorWeight_deriv (s : ℝ) : deriv auxiliaryTensorWeight s = -(2 * s) / (1 + s ^ 2) ^ 2 := by
  have h := ((hasDerivAt_id s).pow 2).const_add 1
  change deriv (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) s = _
  simpa [one_div, Pi.inv_def] using
    (h.inv (by positivity : (1 : ℝ) + s ^ 2 ≠ 0)).deriv

private lemma auxiliaryTensorWeight_bounds (s : ℝ) :
    0 < auxiliaryTensorWeight s ∧ auxiliaryTensorWeight s ≤ 1 ∧ |deriv auxiliaryTensorWeight s| ≤ auxiliaryTensorWeight s ∧
      |deriv auxiliaryTensorWeight s - auxiliaryTensorWeight s| ≤ 2 * auxiliaryTensorWeight s := by
  have hp : 0 < 1 + s ^ 2 := by positivity
  have h1 : auxiliaryTensorWeight s ≤ 1 := by
    exact (inv_le_one₀ hp).mpr (by nlinarith [sq_nonneg s])
  have hd : |deriv auxiliaryTensorWeight s| ≤ auxiliaryTensorWeight s := by
    rw [auxiliaryTensorWeight_deriv, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ)),
      abs_pow, abs_of_pos hp]
    change 2 * |s| / (1 + s ^ 2) ^ 2 ≤ (1 + s ^ 2)⁻¹
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    have heq : (1 + s ^ 2)⁻¹ * (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := by field_simp
    rw [heq]
    nlinarith [sq_nonneg (|s| - 1), sq_abs s]
  have hpos : 0 < auxiliaryTensorWeight s := inv_pos.mpr hp
  refine ⟨hpos, h1, hd, ?_⟩
  calc
    |deriv auxiliaryTensorWeight s - auxiliaryTensorWeight s| ≤ |deriv auxiliaryTensorWeight s| + |auxiliaryTensorWeight s| := abs_sub _ _
    _ ≤ 2 * auxiliaryTensorWeight s := by rw [abs_of_pos hpos]; linarith

private lemma vector_main_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Q : V →L[ℝ] V) (w : V) (s : ℝ) (hQ : ‖Q w‖ ≤ ‖w‖) :
    ‖(deriv auxiliaryTensorWeight s - auxiliaryTensorWeight s) • Q w - (deriv auxiliaryTensorWeight s / 2) • w‖ ^ 2 ≤
      9 * (auxiliaryTensorWeight s * ‖w‖ ^ 2) := by
  obtain ⟨hp, hp1, hdp, hdiff⟩ := auxiliaryTensorWeight_bounds s
  have hnorm : ‖(deriv auxiliaryTensorWeight s - auxiliaryTensorWeight s) • Q w - (deriv auxiliaryTensorWeight s / 2) • w‖ ≤
      (5 / 2 : ℝ) * auxiliaryTensorWeight s * ‖w‖ := by
    calc
      _ ≤ ‖(deriv auxiliaryTensorWeight s - auxiliaryTensorWeight s) • Q w‖ + ‖(deriv auxiliaryTensorWeight s / 2) • w‖ := norm_sub_le _ _
      _ = |deriv auxiliaryTensorWeight s - auxiliaryTensorWeight s| * ‖Q w‖ + |deriv auxiliaryTensorWeight s| / 2 * ‖w‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
      _ ≤ (2 * auxiliaryTensorWeight s) * ‖w‖ + (auxiliaryTensorWeight s / 2) * ‖w‖ :=
        add_le_add (mul_le_mul hdiff hQ (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdp (by norm_num)) (norm_nonneg _))
      _ = _ := by ring
  have hsquare : ‖(deriv auxiliaryTensorWeight s - auxiliaryTensorWeight s) • Q w - (deriv auxiliaryTensorWeight s / 2) • w‖ ^ 2 ≤
      ((5 / 2 : ℝ) * auxiliaryTensorWeight s * ‖w‖) ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  have hprof : auxiliaryTensorWeight s ^ 2 ≤ auxiliaryTensorWeight s := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hprof (sq_nonneg ‖w‖)]

private lemma scalar_weighted_source_square (a e w q : ℝ) (he : 0 < e)
    (hq : q = Real.sqrt e / a * w) : q ^ 2 = e / a ^ 2 * w ^ 2 := by
  rw [hq, mul_pow, div_pow, Real.sq_sqrt he.le]

private lemma scalar_tensor_estimate (a e z w q f lam H : ℝ)
    (hlam : 1 ≤ lam)
    (hebound : lam * z ^ 2 ≤ e)
    (hq : q ^ 2 = e / a ^ 2 * w ^ 2)
    (hf : 0 ≤ f) (hf1 : f ≤ 1)
    (hH : H ≤ f ^ 2 * (1 + z ^ 2 / a ^ 2 * w ^ 2)) :
    H ≤ 1 + f * q ^ 2 := by
  have hz : z ^ 2 ≤ e := le_trans (by nlinarith [sq_nonneg z]) hebound
  have hf2 : f ^ 2 ≤ f := by nlinarith
  have hh : z ^ 2 / a ^ 2 * w ^ 2 ≤ q ^ 2 := by
    rw [hq]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hz (sq_nonneg a)) (sq_nonneg w)
  calc
    H ≤ f ^ 2 * (1 + z ^ 2 / a ^ 2 * w ^ 2) := hH
    _ ≤ f ^ 2 * (1 + q ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg f)
    _ ≤ 1 + f * q ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hf2 (sq_nonneg q)]

private lemma scalar_error_estimate (a e z w q f lam k : ℝ)
    (he : 0 < e) (ha : 0 < a) (hlam : 0 < lam)
    (hedef : e = a ^ 2 + lam * z ^ 2)
    (hq : q ^ 2 = e / a ^ 2 * w ^ 2)
    (hf : 0 ≤ f) (hf1 : f ≤ 1) (hk : 0 ≤ k) :
    2 * f * (|z| * w ^ 2 / (2 * a)) + k * f * |z| / e * a ≤
      (f * q ^ 2 + k) / (2 * Real.sqrt lam) := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hs2 := Real.sq_sqrt hlam.le
  have he2 : 2 * Real.sqrt lam * |z| * a ≤ e := by
    rw [hedef]
    nlinarith [sq_nonneg (a - Real.sqrt lam * |z|), sq_abs z]
  have hratio : |z| / a * w ^ 2 ≤ q ^ 2 / (2 * Real.sqrt lam) := by
    rw [hq]
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt lam)).mpr
    apply (div_le_div_iff_of_pos_right (sq_pos_of_pos ha)).mp
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right he2 (sq_nonneg w)]
  have hcross : |z| / e * a ≤ 1 / (2 * Real.sqrt lam) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt lam)).mpr
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ he).mpr
    simpa only [one_mul] using (by nlinarith [he2] : |z| * a * (2 * Real.sqrt lam) ≤ e)
  calc
    _ = f * (|z| / a * w ^ 2) + k * f * (|z| / e * a) := by ring
    _ ≤ f * (q ^ 2 / (2 * Real.sqrt lam)) + k * f * (1 / (2 * Real.sqrt lam)) :=
      add_le_add (mul_le_mul_of_nonneg_left hratio hf)
        (mul_le_mul_of_nonneg_left hcross (mul_nonneg hk hf))
    _ ≤ f * (q ^ 2 / (2 * Real.sqrt lam)) + k * (1 / (2 * Real.sqrt lam)) := by
      apply add_le_add_right _ _
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    _ = _ := by ring

private lemma projection_half_square {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    (b : OrthonormalBasis (Fin 2) ℝ V)
    (Q : V →L[ℝ] V) (hsym : Q.adjoint = Q) (hidem : Q.comp Q = Q) :
    (∑ i, ‖(Q - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ V) (b i)‖ ^ 2) = 1 / 2 := by
  have hnorm (v : V) : inner ℝ (Q v) v = ‖Q v‖ ^ 2 := by
    have hi := congrArg (fun T : V →L[ℝ] V ↦ T v) hidem
    change Q (Q v) = Q v at hi
    calc
      inner ℝ (Q v) v = inner ℝ (Q (Q v)) v := by rw [hi]
      _ = inner ℝ (Q v) (Q.adjoint v) := (Q.adjoint_inner_right _ _).symm
      _ = _ := by rw [hsym, real_inner_self_eq_norm_sq]
  have hpoint (i : Fin 2) :
      ‖(Q - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ V) (b i)‖ ^ 2 = 1 / 4 := by
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, norm_sub_sq_real,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ)),
      real_inner_smul_right, hnorm, b.norm_eq_one]
    ring
  simp only [hpoint, Fin.sum_univ_two]
  norm_num

private lemma tensor_hs_estimate {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    (b : OrthonormalBasis (Fin 2) ℝ V)
    (P Q : V →L[ℝ] V) (f z a w : ℝ)
    (hQ : (∑ i, ‖(Q - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ V) (b i)‖ ^ 2) = 1 / 2)
    (hPQ : (∑ i, ‖(P - Q) (b i)‖ ^ 2) = z ^ 2 / (2 * a ^ 2) * w ^ 2) :
    (∑ i, ‖(f • (P - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ V)) (b i)‖ ^ 2) ≤
      f ^ 2 * (1 + z ^ 2 / a ^ 2 * w ^ 2) := by
  have hnorm (v w : V) : ‖v + w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have h := norm_add_le v w
    nlinarith [norm_nonneg v, norm_nonneg w, norm_nonneg (v+w), sq_nonneg (‖v‖-‖w‖)]
  calc
    _ = f ^ 2 * (∑ i, ‖(P - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ V) (b i)‖ ^ 2) := by
      simp only [smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    _ ≤ f ^ 2 * (∑ i, (2 * ‖(P - Q) (b i)‖ ^ 2 +
        2 * ‖(Q - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ V) (b i)‖ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg f)
      apply Finset.sum_le_sum
      intro i _
      have heq : (P - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ V) (b i) =
          (P - Q) (b i) + (Q - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ V) (b i) := by
        simp only [sub_apply]
        module
      rw [heq]
      exact hnorm _ _
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hPQ, hQ]; ring

private lemma square_trace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    (b : OrthonormalBasis (Fin 2) ℝ V)
    (A : V →L[ℝ] V) (hsym : A.adjoint = A) :
    LinearMap.trace ℝ V (A.comp A).toLinearMap = ∑ i, ‖A (b i)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (A (A (b i))) = _
  rw [← A.adjoint_inner_left, hsym, real_inner_self_eq_norm_sq]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- The actual source weighted symmetric trace-free tensor A. -/
@[expose] public def weightedAuxiliaryTensor (u : M → ℝ) (lam : ℝ) (x : M) :
    TangentSpace model x →L[ℝ] TangentSpace model x :=
  auxiliaryTensorWeight (Real.log (energy lam (u x) (gradient u x))) •
    (auxiliaryTensor u lam x - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace model x))

/-- The literal source L² main term G in the divergence decomposition. -/
@[expose] public def auxiliaryDivergenceMain (u : M → ℝ) (lam : ℝ) (x : M) : TangentSpace model x :=
  let v := Real.log (energy lam (u x) (gradient u x))
  let W := gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x
  (deriv auxiliaryTensorWeight v - auxiliaryTensorWeight v) • gradientProjection u x W -
    (deriv auxiliaryTensorWeight v / 2) • W

/-- The literal source L¹ error r, whose integral norm decays as lam grows. -/
@[expose] public def auxiliaryDivergenceError (u : M → ℝ) (lam : ℝ) (x : M) : TangentSpace model x :=
  let v := Real.log (energy lam (u x) (gradient u x))
  let W := gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x
  (deriv auxiliaryTensorWeight v - auxiliaryTensorWeight v) •
    ((auxiliaryTensor u lam x - gradientProjection u x) W) -
    (gaussianCurvature x * auxiliaryTensorWeight v * u x /
      energy lam (u x) (gradient u x)) • gradient u x

private lemma pointwise_weighted_bounds (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam) (hlam : 1 ≤ lam) (hreg : ZeroIsRegular u)
    {x : M} (hx : x ∉ criticalSet u)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    let L : ℝ := weightedLogEnergyGradient u lam x ^ 2 /
      (1 + Real.log (energy lam (u x) (gradient u x)) ^ 2)
    (∑ i, ‖weightedAuxiliaryTensor u lam x (b i)‖ ^ 2) ≤ 1 + L ∧
    ‖auxiliaryDivergenceMain u lam x‖ ^ 2 ≤ 9 * L ∧
    ‖auxiliaryDivergenceError u lam x‖ ≤ (L + |gaussianCurvature x|) / (2 * Real.sqrt lam) := by
  let E : ℝ := energy lam (u x) (gradient u x)
  let v : ℝ := Real.log E
  let W := gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x
  let q : ℝ := weightedLogEnergyGradient u lam x
  let a : ℝ := ‖gradient u x‖
  have hlpos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hEpos : 0 < E := energy_pos_on_surface hlpos hreg x
  have ha : 0 < a := norm_pos_iff.mpr (fun h ↦ hx ((gradient_eq_zero_iff u x).mp h))
  have hq : q ^ 2 = E / a ^ 2 * ‖W‖ ^ 2 :=
    scalar_weighted_source_square a E ‖W‖ q hEpos
      (weightedLogEnergyGradient_eq_source u hu.1 lam hlpos hreg x)
  obtain ⟨hPQs, hPQw⟩ := auxiliaryTensor_sub_gradientProjection_identities u lam hu hx hEpos b
  obtain ⟨hfpos, hf1, hdf, hdiff⟩ := auxiliaryTensorWeight_bounds v
  have hQ (w : TangentSpace model x) : ‖gradientProjection u x w‖ ≤ ‖w‖ := by
    have hg : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
    have hn := @norm_inner_le_norm ℝ (TangentSpace model x) _ _ _ (gradient u x) w
    simp only [gradientProjection, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_pow, abs_norm]
    have hane : ‖gradient u x‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    calc
      (‖gradient u x‖ ^ 2)⁻¹ * (|inner ℝ (gradient u x) w| * ‖gradient u x‖) ≤
          (‖gradient u x‖ ^ 2)⁻¹ * ((‖gradient u x‖ * ‖w‖) * ‖gradient u x‖) := by
        gcongr
        exact hn
      _ = ‖w‖ := by field_simp
  have hhs := tensor_hs_estimate b (auxiliaryTensor u lam x) (gradientProjection u x)
    (auxiliaryTensorWeight v) (u x) a ‖W‖
    (projection_half_square b _ (gradientProjection_adjoint u x) (gradientProjection_idempotent u x)) hPQs
  have hscalar := scalar_tensor_estimate a E (u x) ‖W‖ q (auxiliaryTensorWeight v) lam
    (∑ i, ‖weightedAuxiliaryTensor u lam x (b i)‖ ^ 2) hlam
    (by dsimp only [E, energy]; nlinarith [sq_nonneg ‖gradient u x‖]) hq hfpos.le hf1 hhs
  have hmain := vector_main_bound (gradientProjection u x) W v (hQ W)
  have hWq : ‖W‖ ^ 2 ≤ q ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (weightedLogEnergyGradient_nonneg u lam x)).mpr
      (norm_gradient_logEnergy_le_weightedLogEnergyGradient u hu.1 lam hlpos hreg x)
  have herr0 : ‖auxiliaryDivergenceError u lam x‖ ≤
      2 * auxiliaryTensorWeight v * (|u x| * ‖W‖ ^ 2 / (2 * a)) +
        |gaussianCurvature x| * auxiliaryTensorWeight v * |u x| / E * a := by
    change ‖(deriv auxiliaryTensorWeight v - auxiliaryTensorWeight v) •
      ((auxiliaryTensor u lam x - gradientProjection u x) W) -
      (gaussianCurvature x * auxiliaryTensorWeight v * u x / E) • gradient u x‖ ≤ _
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hPQw, norm_smul,
      Real.norm_eq_abs]
    simp only [abs_div, abs_mul, abs_neg, abs_pow, abs_norm,
      abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hfpos, abs_of_pos hEpos]
    change |deriv auxiliaryTensorWeight v - auxiliaryTensorWeight v| *
      (|u x| * ‖W‖ ^ 2 / (2 * a ^ 2) * a) + _ ≤ _
    have heq : |u x| * ‖W‖ ^ 2 / (2 * a ^ 2) * a = |u x| * ‖W‖ ^ 2 / (2 * a) := by
      field_simp [ha.ne']
    rw [heq]
    gcongr
  have herr := scalar_error_estimate a E (u x) ‖W‖ q (auxiliaryTensorWeight v) lam
    |gaussianCurvature x| hEpos ha hlpos rfl hq hfpos.le hf1 (abs_nonneg _)
  have hL : auxiliaryTensorWeight v * q ^ 2 = q ^ 2 / (1 + v ^ 2) := by
    simp only [auxiliaryTensorWeight, div_eq_mul_inv, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hL] using hscalar
  · exact hmain.trans (by rw [← hL]; gcongr)
  · exact herr0.trans (by simpa only [hL] using herr)

local instance : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private abbrev homSection (A : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) :=
  fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
    (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (A y)

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma identity_hom_smooth (x : M) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (homSection (fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace model y))) x := by
  let t := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (contMDiffAt_const (c := ContinuousLinearMap.id ℝ Plane)).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  rw [ContinuousLinearMap.inCoordinates_eq hy hy]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

private lemma logEnergy_smooth (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hlam : 0 < lam) (hreg : ZeroIsRegular u) :
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ Real.log (energy lam (u y) (gradient u y))) := by
  intro x
  exact ((Real.contDiffAt_log).mpr (energy_pos_on_surface hlam hreg x).ne').contMDiffAt.comp x
    (energy_contMDiff u hu lam x)

private lemma weightedAuxiliary_smooth (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hlam : 0 < lam) (hreg : ZeroIsRegular u) (x : M) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (homSection (weightedAuxiliaryTensor u lam)) x := by
  exact (auxiliaryTensorWeight_smooth.contDiffAt.contMDiffAt.comp x (logEnergy_smooth u lam hu hlam hreg x)).smul_section
    ((auxiliaryTensor_contMDiffAt u lam hu (energy_pos_on_surface hlam hreg x).ne').sub_section
      (contMDiffAt_const.smul_section (identity_hom_smooth x)))

private lemma weightedAuxiliary_adjoint (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    (weightedAuxiliaryTensor u lam x).adjoint = weightedAuxiliaryTensor u lam x := by
  simp only [weightedAuxiliaryTensor, map_smul, map_sub, ContinuousLinearMap.adjoint_id,
    auxiliaryTensor_adjoint u lam hu]

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma hom_comp_smooth
    (A B : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hA : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection A) x)
    (hB : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection B) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (homSection (fun y ↦ (A y).comp (B y))) x := by
  let t := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hAC := ((contMDiffAt_hom_bundle _).mp hA).2
  have hBC := ((contMDiffAt_hom_bundle _).mp hB).2
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (hAC.clm_comp hBC).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  rw [ContinuousLinearMap.inCoordinates_eq hy hy,
    ContinuousLinearMap.inCoordinates_eq hy hy, ContinuousLinearMap.inCoordinates_eq hy hy]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

private lemma tensor_hs_continuous (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hlam : 0 < lam) (hreg : ZeroIsRegular u)
    (b : ∀ x, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    Continuous (fun x ↦ ∑ i, ‖weightedAuxiliaryTensor u lam x (b x i)‖ ^ 2) := by
  have heq : (fun x ↦ ∑ i, ‖weightedAuxiliaryTensor u lam x (b x i)‖ ^ 2) =
      (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((weightedAuxiliaryTensor u lam x).comp (weightedAuxiliaryTensor u lam x)).toLinearMap) := by
    funext x
    exact (square_trace (b x) _ (weightedAuxiliary_adjoint u lam hu x)).symm
  rw [heq]
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (contMDiffAt_trace_endomorphism _ (hom_comp_smooth _ _
    (weightedAuxiliary_smooth u lam hu hlam hreg x)
    (weightedAuxiliary_smooth u lam hu hlam hreg x))).continuousAt

private lemma norm_vector_continuousAt
    (V : ∀ y : M, TangentSpace model y) {x : M}
    (hV : ContMDiffAt model model.tangent ∞ (fun y ↦ (V y : TangentBundle model M)) x) :
    ContinuousAt (fun y ↦ ‖V y‖) x := by
  have h := (hV.inner_bundle hV).continuousAt.sqrt
  simpa only [← norm_eq_sqrt_real_inner] using h

private lemma divergence_fields_smooth (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hlam : 0 < lam) (hreg : ZeroIsRegular u)
    {x : M} (hx : x ∉ criticalSet u) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ (auxiliaryDivergenceMain u lam y : TangentBundle model M)) x ∧
    ContMDiffAt model model.tangent ∞
      (fun y ↦ (auxiliaryDivergenceError u lam y : TangentBundle model M)) x := by
  let v : M → ℝ := fun y ↦ Real.log (energy lam (u y) (gradient u y))
  have hv := logEnergy_smooth u lam hu hlam hreg
  have hV := gradient_contMDiff v hv x
  have hf := auxiliaryTensorWeight_smooth.contDiffAt.contMDiffAt.comp x (hv x)
  have hdf := (contDiff_infty_iff_deriv.mp auxiliaryTensorWeight_smooth).2.contDiffAt.contMDiffAt.comp x (hv x)
  have hQ := gradientProjection_contMDiffAt u hu hx
  have hP := auxiliaryTensor_contMDiffAt u lam hu (energy_pos_on_surface hlam hreg x).ne'
  refine ⟨(hdf.sub hf).smul_section (hQ.clm_bundle_apply hV) |>.sub_section
    ((hdf.div_const 2).smul_section hV), ?_⟩
  exact ((hdf.sub hf).smul_section ((hP.sub_section hQ).clm_bundle_apply hV)).sub_section
    (((((gaussianCurvature_contMDiff x).mul hf).mul (hu x)).div₀
      (energy_contMDiff u hu lam x) (energy_pos_on_surface hlam hreg x).ne').smul_section
        (gradient_contMDiff u hu x))

private lemma divergence_sub_half_identity
    (P : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hP : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection P) x) :
    endomorphismDivergence (fun y ↦ P y - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace model y)) x =
      endomorphismDivergence P x := by
  let T : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ P y - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace model y)
  have hT := (hP.sub_section ((contMDiffAt_const (c := (1 / 2 : ℝ))).smul_section (identity_hom_smooth x))).mdifferentiableAt (by simp)
  have hPm := hP.mdifferentiableAt (by simp)
  have hd (v w : TangentSpace model x) : endomorphismDerivative T x v w = endomorphismDerivative P x v w := by
    let Y : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane w
    have hY := FiberBundle.mdifferentiableAt_extend model Plane w
    have hYx : Y x = w := FiberBundle.extend_apply_self Plane w
    rw [← hYx, endomorphismDerivative_apply T hT Y hY,
      endomorphismDerivative_apply P hPm Y hY]
    have heq : (fun y ↦ T y (Y y)) + (1 / 2 : ℝ) • Y = (fun y ↦ P y (Y y)) := by
      funext y
      simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply]
      module
    have hsum := (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.add
      (hT.clm_bundle_apply hY) ((mdifferentiableAt_const (c := (1 / 2 : ℝ))).smul_section hY)
    change (CovariantDerivative.leviCivitaConnection model M)
      ((fun y ↦ T y (Y y)) + (1 / 2 : ℝ) • Y) x =
        (CovariantDerivative.leviCivitaConnection model M) (fun y ↦ T y (Y y)) x +
          (CovariantDerivative.leviCivitaConnection model M) ((1 / 2 : ℝ) • Y) x at hsum
    rw [heq, (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.smul_const
      (1 / 2 : ℝ) hY] at hsum
    have hc := congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A v) hsum
    simp only [add_apply, smul_apply] at hc
    simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [hc]
    dsimp only [T, Y]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    module
  apply ext_inner_right ℝ
  intro w
  have heq : (endomorphismDerivative T x).flip w = (endomorphismDerivative P x).flip w := by
    ext v
    exact hd v w
  rw [inner_endomorphismDivergence, heq, inner_endomorphismDivergence]

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma gradient_scalar_comp (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (v : M → ℝ) (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v) (x : M) :
    gradient (fun y ↦ F (v y)) x = deriv F (v x) • gradient v x := by
  apply ext_inner_right ℝ
  intro w
  have hleft : inner ℝ (gradient (fun y ↦ F (v y)) x) w =
      mvfderiv model (F ∘ v) x w := InnerProductSpace.toDual_symm_apply
  have hright : inner ℝ (gradient v x) w = mvfderiv model v x w :=
    InnerProductSpace.toDual_symm_apply
  rw [hleft, real_inner_smul_left, hright, mvfderiv_comp x
    ((hF.differentiable (by simp)).differentiableAt.mdifferentiableAt)
    ((hv x).mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  rw [(hF.differentiable (by simp) (v x)).hasDerivAt.hasFDerivAt.fderiv]
  change mvfderiv model v x w * deriv F (v x) = deriv F (v x) * mvfderiv model v x w
  exact mul_comm _ _

private lemma weightedAuxiliary_divergence (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam) (hlam : 0 < lam) (hreg : ZeroIsRegular u) (x : M) :
    endomorphismDivergence (weightedAuxiliaryTensor u lam) x =
      auxiliaryDivergenceMain u lam x + auxiliaryDivergenceError u lam x := by
  let v : M → ℝ := fun y ↦ Real.log (energy lam (u y) (gradient u y))
  let T : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ auxiliaryTensor u lam y - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace model y)
  have hv := logEnergy_smooth u lam hu.1 hlam hreg
  have hf := (auxiliaryTensorWeight_smooth.contDiffAt.contMDiffAt.comp x (hv x)).mdifferentiableAt (by simp)
  have hP := auxiliaryTensor_contMDiffAt u lam hu.1 (energy_pos_on_surface hlam hreg x).ne'
  have hT := (hP.sub_section ((contMDiffAt_const (c := (1 / 2 : ℝ))).smul_section (identity_hom_smooth x))).mdifferentiableAt (by simp)
  change endomorphismDivergence (fun y ↦ auxiliaryTensorWeight (v y) • T y) x = _
  rw [endomorphismDivergence_smul (fun y ↦ auxiliaryTensorWeight (v y)) T hf hT,
    divergence_sub_half_identity _ hP,
    endomorphismDivergence_auxiliaryTensor u lam hu hlam hreg x,
    gradient_scalar_comp auxiliaryTensorWeight auxiliaryTensorWeight_smooth v hv x]
  have hTsym : (T x).adjoint = T x := by
    simp only [T, map_sub, map_smul, ContinuousLinearMap.adjoint_id, auxiliaryTensor_adjoint u lam hu.1]
  rw [hTsym]
  simp only [auxiliaryDivergenceMain, auxiliaryDivergenceError, T, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul]
  dsimp only [v]
  module

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
omit [ChartedSpace Plane M] [IsManifold model ∞ M] in
private lemma measurable_off_finite [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (S : Set M) (hS : S.Finite) (f : M → ℝ)
    (hf : ∀ x ∉ S, ContinuousAt f x) : Measurable f := by
  apply ContinuousOn.measurable_of_countable_compl (s := Sᶜ)
    (fun x hx ↦ (hf x hx).continuousWithinAt)
  simpa only [compl_compl] using hS.countable

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
/-- Uniform actual L² bounds for A and G, the exact global divergence decomposition,
and the actual L¹ error bound C/sqrt(lam), with one constant for fixed g and N.
The tensor contraction uses any pointwise actual-metric ONB; no regularity of
that choice, normalization, or given estimate is required. -/
public theorem exists_uniform_weightedAuxiliaryTensor_bounds
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric M) (N : ℕ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 1 ≤ lam →
      IsMorse u → ZeroIsRegular u → (criticalSet u).encard ≤ N →
      ∀ b : ∀ x, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x),
        (∀ x, endomorphismDivergence (weightedAuxiliaryTensor u lam) x =
          auxiliaryDivergenceMain u lam x + auxiliaryDivergenceError u lam x) ∧
        MemLp (fun x ↦ Real.sqrt (∑ i, ‖weightedAuxiliaryTensor u lam x (b x i)‖ ^ 2)) 2 (riemannianVolume g) ∧
        MemLp (fun x ↦ ‖auxiliaryDivergenceMain u lam x‖) 2 (riemannianVolume g) ∧
        Integrable (fun x ↦ ‖auxiliaryDivergenceError u lam x‖) (riemannianVolume g) ∧
        (∫ x, ∑ i, ‖weightedAuxiliaryTensor u lam x (b x i)‖ ^ 2 ∂riemannianVolume g) ≤ C ^ 2 ∧
        (∫ x, ‖auxiliaryDivergenceMain u lam x‖ ^ 2 ∂riemannianVolume g) ≤ C ^ 2 ∧
        (∫ x, ‖auxiliaryDivergenceError u lam x‖ ∂riemannianVolume g) ≤ C / Real.sqrt lam := by
  let _weightedAuxiliaryMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  let μ := riemannianVolume g
  let K : ℝ := ∫ x, |gaussianCurvature (M := M) x| ∂μ
  let D : ℝ := (4 * Real.pi * N + 2 * K) * Real.pi
  let V : ℝ := μ.real Set.univ
  let C : ℝ := 1 + V + 9 * D + K
  have hK0 : 0 ≤ K := integral_nonneg (fun x ↦ abs_nonneg _)
  have hD0 : 0 ≤ D := by dsimp only [D]; positivity
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith
  have hC2 : C ≤ C ^ 2 := by nlinarith
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC1, ?_⟩
  intro u lam hu hlam hm hreg hN b
  have hlpos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let v : M → ℝ := fun x ↦ Real.log (E x)
  let L : M → ℝ := fun x ↦ weightedLogEnergyGradient u lam x ^ 2 / (1 + v x ^ 2)
  let H : M → ℝ := fun x ↦ ∑ i, ‖weightedAuxiliaryTensor u lam x (b x i)‖ ^ 2
  let G : M → ℝ := fun x ↦ ‖auxiliaryDivergenceMain u lam x‖
  let R : M → ℝ := fun x ↦ ‖auxiliaryDivergenceError u lam x‖
  have hL0 (x : M) : 0 ≤ L x := by dsimp only [L]; positivity
  obtain ⟨hB, hbound⟩ := integral_weightedLogEnergyGradient_lorentzian_le
    g u lam hu hlpos hm hreg N hN 1 (by norm_num)
  have hL : Integrable L μ := by
    convert hB.integrable_sq using 1
    funext x
    rw [div_pow, Real.sq_sqrt (by positivity)]
    simp only [one_pow]
    rfl
  have hLD : (∫ x, L x ∂μ) ≤ D := by simpa only [one_pow, div_one] using hbound
  have hHc : Continuous H := tensor_hs_continuous u lam hu.1 hlpos hreg b
  have hH0 (x : M) : 0 ≤ H x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hH : Integrable H μ := hHc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS : (criticalSet u).Finite := finite_of_encard_le_coe hN
  have hGm : Measurable G := measurable_off_finite _ hS _ (fun x hx ↦
    norm_vector_continuousAt _ (divergence_fields_smooth u lam hu.1 hlpos hreg hx).1)
  have hRm : Measurable R := measurable_off_finite _ hS _ (fun x hx ↦
    norm_vector_continuousAt _ (divergence_fields_smooth u lam hu.1 hlpos hreg hx).2)
  have hae : ∀ᵐ x ∂μ, x ∉ criticalSet u := by
    apply ae_iff.mpr
    convert hS.countable.measure_zero μ using 2
    ext x
    simp only [Set.mem_ofPred_eq, not_not]
  have hpoint : ∀ᵐ x ∂μ, H x ≤ 1 + L x ∧ G x ^ 2 ≤ 9 * L x ∧
      R x ≤ (L x + |gaussianCurvature x|) / (2 * Real.sqrt lam) := by
    filter_upwards [hae] with x hx
    exact pointwise_weighted_bounds u lam hu hlam hreg hx (b x)
  have hG2 : Integrable (fun x ↦ G x ^ 2) μ := by
    apply (hL.const_mul 9).mono' (hGm.pow_const 2).aestronglyMeasurable
    filter_upwards [hpoint] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (G x))]
    exact hx.2.1
  have hKi : Integrable (fun x : M ↦ |gaussianCurvature x|) μ :=
    gaussianCurvature_contMDiff.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hR : Integrable R μ := by
    apply ((hL.add hKi).div_const (2 * Real.sqrt lam)).mono' hRm.aestronglyMeasurable
    filter_upwards [hpoint] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ R x from norm_nonneg _)]
    exact hx.2.2
  have hA2 : MemLp (fun x ↦ Real.sqrt (H x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hHc.sqrt.measurable.aestronglyMeasurable)).mpr
    simpa only [Real.sq_sqrt (hH0 _)] using hH
  have hGL2 : MemLp G 2 μ := (memLp_two_iff_integrable_sq hGm.aestronglyMeasurable).mpr hG2
  have hHint : (∫ x, H x ∂μ) ≤ V + D := by
    calc
      _ ≤ ∫ x, 1 + L x ∂μ := integral_mono_ae hH ((integrable_const 1).add hL) (hpoint.mono (fun _ h ↦ h.1))
      _ = V + ∫ x, L x ∂μ := by rw [integral_add (integrable_const 1) hL]; simp only [integral_const, smul_eq_mul, mul_one, V]
      _ ≤ _ := by linarith
  have hGint : (∫ x, G x ^ 2 ∂μ) ≤ 9 * D := by
    calc
      _ ≤ ∫ x, 9 * L x ∂μ := integral_mono_ae hG2 (hL.const_mul 9) (hpoint.mono (fun _ h ↦ h.2.1))
      _ = 9 * ∫ x, L x ∂μ := integral_const_mul _ _
      _ ≤ _ := by linarith
  have hRint : (∫ x, R x ∂μ) ≤ (D + K) / (2 * Real.sqrt lam) := by
    calc
      _ ≤ ∫ x, (L x + |gaussianCurvature x|) / (2 * Real.sqrt lam) ∂μ :=
        integral_mono_ae hR ((hL.add hKi).div_const _) (hpoint.mono (fun _ h ↦ h.2.2))
      _ = ((∫ x, L x ∂μ) + K) / (2 * Real.sqrt lam) := by
        rw [integral_div, integral_add hL hKi]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨weightedAuxiliary_divergence u lam hu hlpos hreg, hA2, hGL2, hR, ?_, ?_, ?_⟩
  · exact hHint.trans (by dsimp only [C] at hC2; linarith)
  · exact hGint.trans (by dsimp only [C] at hC2; linarith)
  · apply hRint.trans
    have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlpos
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt lam) hs).mpr
    have hdc : D + K ≤ 2 * C := by dsimp only [C]; linarith
    nlinarith

end CriticalPoint
