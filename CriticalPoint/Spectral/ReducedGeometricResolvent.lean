module

public import CriticalPoint.Spectral.GeometricSpectralBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reduced resolvent of the actual metric Laplacian

For a normalized smooth eigenfunction of the original metric Laplacian at a
positive eigenvalue `lam`, suppose the actual resolvent eigenspace at
`(lam + 1)⁻¹` has dimension at most one. There exists a bounded self-adjoint
operator `S` on the original metric L2 space, zero on the eigenfunction's L2
class `U`, satisfying
`(I - (lam + 1) R) S = R (I - P)` and `P S = 0`, where
`R = geometricResolvent g` and `P = InnerProductSpace.rankOne ℝ U U`.
These are the native L2 identities for the inverse of `-Δ_g - lam` on
sources orthogonal to `U`. They provide the input for smooth forced regularity
and conformal eigenfunction response.

The genuine complete Hilbert eigenbasis comes from `GeometricSpectralBasis`.
Compactness makes the resolvent eigenvalues away from zero a finite set, so
the selected positive eigenvalue has a positive gap from all the others.
The coefficients `a / (1 - (lam + 1) * a)`, set to zero at the selected
eigenvalue, are therefore uniformly bounded. Bounded coordinate multiplication
on the native square-summable sequence space, conjugated by the actual Hilbert
basis, constructs `S`. Real coefficients prove self-adjointness. Simplicity
and normalization identify the removed eigenspace with the actual rank-one
projection, and coefficientwise calculation proves the two operator identities.
The smooth eigen-equation is transferred using the original shifted-Laplacian
resolvent identity with exactly the metric instance supplied by `g`.

Source role: the standard reduced-resolvent prerequisite for the Uhlenbeck
Theorem 8 genericity input cited by Gu–Yau, `critical-points.pdf`, p. 2,
underlying Theorem 1.2. All manifold, metric, Levi-Civita Laplacian, volume,
and Hilbert-space constructions are the production geometric ones.
-/

public section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

private def coordinateMultiplier {ι : Type*} (c : ι → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C) :
    lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 2 := by
  let A : lp (fun _ : ι ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
    { toFun := fun x ↦ ⟨fun i ↦ c i * x i,
        ((lp.memℓp x).norm.const_mul C).mono (fun i ↦ by
          simpa only [Real.norm_eq_abs, abs_mul] using
            mul_le_mul_of_nonneg_right (hc i) (abs_nonneg (x i)))⟩
      map_add' := fun x y ↦ lp.ext (funext fun i ↦ mul_add _ _ _)
      map_smul' := fun r x ↦ lp.ext (funext fun i ↦ by
        change c i * (r * x i) = r * (c i * x i)
        ring) }
  refine A.mkContinuous C fun x ↦ ?_
  calc
    ‖A x‖ ≤ ‖C • x‖ := by
      apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
      intro i
      change ‖c i * x i‖ ≤ ‖C * x i‖
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)
    _ = C * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private lemma reduced_coefficients_bounded (g : SmoothMetric M) (lam : ℝ)
    (hlam : 0 < lam) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume g))) (a : ι → ℝ)
    (hb : ∀ i, 0 < a i ∧ a i ≤ 1 ∧ geometricResolvent g (b i) = a i • b i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      |if a i = (lam + 1)⁻¹ then 0 else a i / (1 - (lam + 1) * a i)| ≤ C := by
  classical
  let μ := (lam + 1)⁻¹
  have hlam1 : 0 < lam + 1 := by linarith
  have hμ : 0 < μ := inv_pos.mpr hlam1
  let A := {ν : ℝ | Module.End.HasEigenvalue (geometricResolvent g).toLinearMap ν ∧
    μ / 2 ≤ |ν| ∧ ν ≠ μ}
  have hA : A.Finite :=
    (finite_geometricResolvent_eigenvalues_away_from_zero g
      (by positivity : 0 < μ / 2)).subset (fun _ hν ↦ ⟨hν.1, hν.2.1⟩)
  have hnot : μ ∉ A := fun h ↦ h.2.2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hA.isClosed.isOpen_compl.mem_nhds hnot)
  let δ := min (μ / 2) ε
  have hδ : 0 < δ := lt_min (by positivity) hε
  have hgap (i : ι) (hi : a i ≠ μ) : δ ≤ |a i - μ| := by
    by_cases hbig : μ / 2 ≤ |a i|
    · have hν : Module.End.HasEigenvalue (geometricResolvent g).toLinearMap (a i) :=
        Module.End.hasEigenvalue_of_hasEigenvector (show
          Module.End.HasEigenvector (geometricResolvent g).toLinearMap (a i) (b i) from
          ⟨Module.End.mem_eigenspace_iff.mpr (hb i).2.2,
            b.orthonormal.ne_zero i⟩)
      have hdist : ε ≤ |a i - μ| := by
        by_contra hn
        have hin : a i ∈ Metric.ball μ ε := by
          simpa only [Metric.mem_ball, Real.dist_eq] using lt_of_not_ge hn
        exact hball hin ⟨hν, hbig, hi⟩
      exact (min_le_right _ _).trans hdist
    · have htri : μ ≤ |a i| + |a i - μ| := by
        have h := abs_sub_le μ (a i) 0
        simpa only [sub_zero, abs_of_pos hμ, abs_sub_comm μ (a i), add_comm] using h
      exact (min_le_left _ _).trans (by linarith)
  refine ⟨1 / ((lam + 1) * δ), by positivity, fun i ↦ ?_⟩
  by_cases hi : a i = μ
  · simp only [show a i = (lam + 1)⁻¹ from hi, ↓reduceIte, abs_zero]
    positivity
  · rw [ite_eq_right hi, abs_div, abs_of_pos (hb i).1]
    have hden : (lam + 1) * δ ≤ |1 - (lam + 1) * a i| := by
      calc
        (lam + 1) * δ ≤ (lam + 1) * |a i - μ| :=
          mul_le_mul_of_nonneg_left (hgap i hi) hlam1.le
        _ = |1 - (lam + 1) * a i| := by
          calc
            (lam + 1) * |a i - μ| = |(lam + 1) * (a i - μ)| := by
              rw [abs_mul, abs_of_pos hlam1]
            _ = |(lam + 1) * a i - 1| := by
              congr 1
              dsimp [μ]
              rw [mul_sub, mul_inv_cancel₀ (ne_of_gt hlam1)]
            _ = _ := abs_sub_comm _ _
    exact div_le_div₀ (by positivity) (hb i).2.1 (by positivity) hden

/-- A normalized simple positive eigenfunction of the original metric Laplacian
admits a bounded self-adjoint reduced inverse on its native L2 space. -/
theorem exists_reduced_geometricResolvent (g : SmoothMetric M) (lam : ℝ)
    (hlam : 0 < lam) (u : C^∞⟮model, M; ℝ⟯)
    (heigen : letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      IsEigenfunction (u : M → ℝ) lam)
    (hnorm : ‖h1ToL2 g (smoothToH1 g u)‖ = 1)
    (hsimple : Module.finrank ℝ
      (Module.End.eigenspace (geometricResolvent g).toLinearMap (lam + 1)⁻¹) ≤ 1) :
    let U := h1ToL2 g (smoothToH1 g u)
    let P := InnerProductSpace.rankOne ℝ U U
    ∃ S : Lp ℝ 2 (riemannianVolume g) →L[ℝ] Lp ℝ 2 (riemannianVolume g),
      IsSelfAdjoint S ∧ S U = 0 ∧
      ((ContinuousLinearMap.id ℝ _ - (lam + 1) • geometricResolvent g).comp S =
        (geometricResolvent g).comp (ContinuousLinearMap.id ℝ _ - P)) ∧
      P.comp S = 0 := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := Lp ℝ 2 (riemannianVolume g)
  let R : E →L[ℝ] E := geometricResolvent g
  let U : E := h1ToL2 g (smoothToH1 g u)
  let P : E →L[ℝ] E := InnerProductSpace.rankOne ℝ U U
  let μ := (lam + 1)⁻¹
  change ∃ S : E →L[ℝ] E, IsSelfAdjoint S ∧ S U = 0 ∧
    (ContinuousLinearMap.id ℝ E - (lam + 1) • R).comp S =
      R.comp (ContinuousLinearMap.id ℝ E - P) ∧ P.comp S = 0
  have hlam1 : 0 < lam + 1 := by linarith
  have hμ : 0 < μ := inv_pos.mpr hlam1
  have hU0 : U ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  have hUU : inner ℝ U U = 1 := by rw [real_inner_self_eq_norm_sq, hnorm]; norm_num
  have hshift : smoothOneSubLaplacian g u = (lam + 1) • u := by
    apply Subtype.ext
    funext x
    change u x - laplacian u x = (lam + 1) * u x
    have hx := heigen.2.2 x
    linarith
  have hRU : R U = μ • U := by
    have h := geometricResolvent_apply_smoothOneSubLaplacian g u
    rw [hshift, map_smul, map_smul, map_smul] at h
    change (lam + 1) • R U = U at h
    calc
      R U = μ • ((lam + 1) • R U) := by
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hlam1), one_smul]
      _ = μ • U := congrArg (μ • ·) h
  let F := Module.End.eigenspace R.toLinearMap μ
  have hFU : U ∈ F := Module.End.mem_eigenspace_iff.mpr hRU
  let : FiniteDimensional ℝ F := ContinuousLinearMap.finite_dimensional_eigenspace
    (isCompactOperator_geometricResolvent g) μ (ne_of_gt hμ)
  have hspan : Submodule.span ℝ {U} = F := by
    apply Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hFU))
    rw [finrank_span_singleton hU0]
    exact hsimple
  obtain ⟨ι, _, b, a, hb⟩ := exists_geometricResolvent_hilbertBasis g
  obtain ⟨C, hC, hc⟩ := reduced_coefficients_bounded g lam hlam b a hb
  let c : ι → ℝ := fun i ↦ if a i = μ then 0 else a i / (1 - (lam + 1) * a i)
  let D := coordinateMultiplier c C hC hc
  let S : E →L[ℝ] E := b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (D.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)
  have hS (i : ι) (x : E) : inner ℝ (b i) (S x) = c i * inner ℝ (b i) x := by
    rw [← b.repr_apply_apply, ← b.repr_apply_apply]
    change b.repr (b.repr.symm (D (b.repr x))) i = c i * b.repr x i
    rw [b.repr.apply_symm_apply]
    rfl
  have hR (i : ι) (x : E) : inner ℝ (b i) (R x) = a i * inner ℝ (b i) x := by
    have h := geometricResolvent_isSymmetric g (b i) x
    change inner ℝ (R (b i)) x = inner ℝ (b i) (R x) at h
    rw [← h, (hb i).2.2, real_inner_smul_left]
  have horth (i : ι) (hi : a i ≠ μ) : inner ℝ (b i) U = 0 := by
    have h := hR i U
    rw [hRU, real_inner_smul_right] at h
    exact (mul_eq_mul_right_iff.mp h).resolve_left hi.symm
  have hP (i : ι) (x : E) : inner ℝ (b i) (P x) =
      if a i = μ then inner ℝ (b i) x else 0 := by
    by_cases hi : a i = μ
    · rw [ite_eq_left hi]
      have hbi : b i ∈ Submodule.span ℝ {U} := by
        rw [hspan]
        exact Module.End.mem_eigenspace_iff.mpr (hi ▸ (hb i).2.2)
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hbi
      rw [← ht]
      change inner ℝ (t • U) (inner ℝ U x • U) = inner ℝ (t • U) x
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hUU, mul_one]
    · rw [ite_eq_right hi]
      change inner ℝ (b i) (inner ℝ U x • U) = 0
      rw [real_inner_smul_right, horth i hi, mul_zero]
  have hsym : S.IsSymmetric := by
    intro x y
    change inner ℝ (S x) y = inner ℝ x (S y)
    rw [← b.tsum_inner_mul_inner, ← b.tsum_inner_mul_inner]
    apply tsum_congr
    intro i
    rw [real_inner_comm (b i) (S x), hS i x, hS i y, real_inner_comm (b i) x]
    ring
  have hSU : S U = 0 := by
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, b.repr_apply_apply, hS]
    by_cases hi : a i = μ
    · simp only [c, hi, ↓reduceIte, zero_mul]
    · rw [horth i hi, mul_zero]
  refine ⟨S, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsym, hSU, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply b.repr.injective
    apply lp.ext
    funext i
    simp only [b.repr_apply_apply]
    change inner ℝ (b i) (S x - (lam + 1) • R (S x)) =
      inner ℝ (b i) (R (x - P x))
    rw [inner_sub_right, real_inner_smul_right, hR, hR,
      inner_sub_right, hP, hS]
    by_cases hi : a i = μ
    · simp only [c, hi, ↓reduceIte, zero_mul, mul_zero, sub_self]
    · rw [ite_eq_right hi, sub_zero]
      dsimp only [c]
      rw [ite_eq_right hi]
      have hden : 1 - (lam + 1) * a i ≠ 0 := by
        intro hz
        apply hi
        dsimp [μ]
        have hz' : (lam + 1) * a i = 1 := (sub_eq_zero.mp hz).symm
        calc
          a i = (lam + 1)⁻¹ * ((lam + 1) * a i) := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hlam1), one_mul]
          _ = (lam + 1)⁻¹ := by rw [hz', mul_one]
      calc
        _ = (1 - (lam + 1) * a i) *
            (a i / (1 - (lam + 1) * a i)) * inner ℝ (b i) x := by ring
        _ = _ := by rw [mul_div_cancel₀ _ hden]
  · apply ContinuousLinearMap.ext
    intro x
    change inner ℝ U (S x) • U = 0
    have hzero : inner ℝ U (S x) = 0 := by
      have h := hsym U x
      change inner ℝ (S U) x = inner ℝ U (S x) at h
      rw [← h, hSU, inner_zero_left]
    rw [hzero, zero_smul]

end CriticalPoint
