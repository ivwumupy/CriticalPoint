module

public import CriticalPoint.Geometry.WeightedAuxiliaryTensorEstimates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Pointwise weighted auxiliary bounds off the critical set

At a noncritical point of a smooth eigenfunction with eigenvalue at least one,
the actual weighted auxiliary tensor A, main divergence field G, and remainder r
satisfy the original Hilbert--Schmidt, squared norm, and norm inequalities.
Only the energy at this point needs to be positive. Neither the Morse property
nor regularity of the zero level is required.

The local logarithm chain rule identifies the weighted logarithmic gradient.
The already proved auxiliary/projection identities, contraction of the gradient
projection, and scalar weight inequalities then give the three bounds. No
regularity at energy-zero points is asserted. Source: Gu--Yau, Proposition 3.5;
this localizes the pointwise calculation in WeightedAuxiliaryTensorEstimates.
-/

open Bundle Set Filter MeasureTheory ContinuousLinearMap
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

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

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem weightedLogEnergy_gradient_log (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ)
    {x : M} (hpos : 0 < energy lam (u x) (gradient u x)) :
    gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x =
      (energy lam (u x) (gradient u x))⁻¹ •
        gradient (fun y ↦ energy lam (u y) (gradient u y)) x := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu lam
  change gradient (fun y ↦ Real.log (E y)) x = (E x)⁻¹ • gradient E x
  apply ext_inner_right ℝ
  intro v
  have hleft : inner ℝ (gradient (fun y ↦ Real.log (E y)) x) v =
      mvfderiv model (fun y ↦ Real.log (E y)) x v := InnerProductSpace.toDual_symm_apply
  have hright : inner ℝ (gradient E x) v = mvfderiv model E x v :=
    InnerProductSpace.toDual_symm_apply
  rw [hleft, real_inner_smul_left, hright]
  change mvfderiv model (Real.log ∘ E) x v = _
  rw [mvfderiv_comp x (Real.hasDerivAt_log hpos.ne').differentiableAt.mdifferentiableAt
    (hE.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ Real.log (E x) (mvfderiv model E x v) = _
  rw [(Real.hasDerivAt_log hpos.ne').hasFDerivAt.fderiv]
  change mvfderiv model E x v * (E x)⁻¹ = (E x)⁻¹ * mvfderiv model E x v
  exact mul_comm _ _

private theorem weightedLogEnergyGradient_eq_source_of_energy_pos (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ)
    {x : M} (hpos : 0 < energy lam (u x) (gradient u x)) :
    weightedLogEnergyGradient u lam x =
      Real.sqrt (energy lam (u x) (gradient u x)) / ‖gradient u x‖ *
        ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖ := by
  rw [weightedLogEnergyGradient, weightedLogEnergy_gradient_log u hu lam hpos,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    Real.sqrt_div (sq_nonneg _) _, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul hpos.le _, Real.sqrt_sq (norm_nonneg _)]
  have hs : Real.sqrt (energy lam (u x) (gradient u x)) *
      (energy lam (u x) (gradient u x))⁻¹ =
      (Real.sqrt (energy lam (u x) (gradient u x)))⁻¹ := by
    simpa only [div_eq_mul_inv] using
      (Real.sqrt_div_self (x := energy lam (u x) (gradient u x)))
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [← hs]
  ring

/-- The three source pointwise estimates hold at every noncritical point. -/
public theorem pointwise_weightedAuxiliary_bounds_of_not_critical (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam) (hlam : 1 ≤ lam)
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
  have hEpos : 0 < E := (energy_pos_iff hlpos).mpr
    (Or.inl (fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)))
  have ha : 0 < a := norm_pos_iff.mpr (fun h ↦ hx ((gradient_eq_zero_iff u x).mp h))
  have hq : q ^ 2 = E / a ^ 2 * ‖W‖ ^ 2 :=
    scalar_weighted_source_square a E ‖W‖ q hEpos
      (weightedLogEnergyGradient_eq_source_of_energy_pos u hu.1 lam hEpos)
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
  have hWq : ‖W‖ ^ 2 ≤ q ^ 2 := by
    rw [hq]
    have hratio : 1 ≤ E / a ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
      dsimp only [E, a, energy]
      nlinarith [mul_nonneg hlpos.le (sq_nonneg (u x))]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hratio (sq_nonneg ‖W‖)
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


end CriticalPoint
