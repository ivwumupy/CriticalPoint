module

public import CriticalPoint.Spectral.ConformalResolventDerivative
public import CriticalPoint.Spectral.L2MultiplicationCompression
public import CriticalPoint.Spectral.GeometricSpectralBasis
public import CriticalPoint.Spectral.DerivativeClusterSplitting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Actual conformal splitting of a repeated positive eigenvalue

Let `g` be the original smooth metric on a compact Hausdorff smooth Borel
surface. If `0 < μ < 1` and the literal `μ` eigenspace of the actual
`geometricResolvent g` has dimension at least two, there is a native smooth
conformal direction `φ` and a positive actual isolation radius `r`, with
`2*r < μ`, such that arbitrarily small nonzero parameters give two distinct
actual eigenvalues of the literal varying-metric operator
`geometricResolvent (expConformalMetric g φ φ.contMDiff t)` in the `r` window.
The theorem also proves the original `2*r` spectral gap. No spectral gap,
finite orthonormal family, operator representation, differentiability,
nonscalar compression, splitting, eigenbranch or regularity premise is supplied.

Proof sketch: compactness makes the original eigenvalues away from zero a
finite set; a neighborhood avoiding the other finitely many eigenvalues and
the positive distance from zero give the isolation radius. The native finite
orthonormal basis of the actual eigenspace supplies an original L2 orthonormal
family. The proved native-L2 multiplication theorem gives a genuinely smooth
weight with nonscalar pairing matrix. The actual fixed-conformal resolvent's
true operator-norm derivative has the pairing factor `2*μ*(1-μ)`, which is
strictly positive under the stated hypotheses, so its derivative compression
is nonscalar.

The actual conformal L2 isometry transports each actual varying-metric compact
symmetric resolvent and its native complete Hilbert eigenbasis into the
original fixed L2 space. The original metric equality at zero and the isometry's
proved actual AE action identify that conjugated operator at zero with the
literal original resolvent. The proved derivative-cluster theorem then gives
two distinct actual eigenvalues at arbitrarily small nonzero parameters.
The same genuine isometry transfers their nonzero eigenvectors back to the
literal varying-metric resolvent. All measures, metrics, norms and spaces are
the actual geometric ones; no surrogate operator or supplied spectral
identification is used. The argument does not require smooth representatives
of arbitrary L2 eigenvectors, connectedness, nonempty surface or orientation.

The restriction `μ < 1` is essential for this nonscalar derivative factor:
`μ = 1` corresponds to the zero Laplacian eigenvalue and the factor vanishes.
Source role: the actual positive-eigenvalue conformal cluster-splitting step
in Uhlenbeck, *Generic properties of eigenfunctions* (1976), cited by Gu–Yau,
`critical-points.pdf`, p. 2, Theorem 1.2. Simple-spectrum density, metric C-infinity
topology, generic Morse/regular-zero and transversality conclusions are not
asserted here.
-/

public section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private lemma conjugate_zero (g h : SmoothMetric M) (hh : h = g)
    (U : Lp ℝ 2 (riemannianVolume h) ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume g))
    (hU : ∀ f, (U f : M → ℝ) =ᵐ[riemannianVolume g] (f : M → ℝ)) :
    (U : _ →L[ℝ] _).comp ((geometricResolvent h).comp (U.symm : _ →L[ℝ] _)) =
      geometricResolvent g := by
  subst h
  have hId (f : Lp ℝ 2 (riemannianVolume g)) : U f = f := Lp.ext (hU f)
  apply ContinuousLinearMap.ext
  intro f
  change U (geometricResolvent g (U.symm f)) = geometricResolvent g f
  rw [hId]
  congr 1
  calc
    U.symm f = U (U.symm f) := (hId _).symm
    _ = f := U.apply_symm_apply f

private lemma fixed_zero (g : SmoothMetric M) (φ : C^∞⟮model, M; ℝ⟯) :
    fixedConformalGeometricResolvent g φ 0 = geometricResolvent g := by
  let h := conformalMetric g (fun x ↦ Real.exp (2 * 0 * φ x))
    (expConformalFactor_contMDiff φ φ.contMDiff 0) (fun x ↦ Real.exp_pos (2 * 0 * φ x))
  let U := (exists_conformalL2LinearIsometryEquiv g (fun x ↦ Real.exp (2 * 0 * φ x))
    (expConformalFactor_contMDiff φ φ.contMDiff 0) (fun x ↦ Real.exp_pos (2 * 0 * φ x))).choose
  have hU (f : Lp ℝ 2 (riemannianVolume h)) :
      (U f : M → ℝ) =ᵐ[riemannianVolume g] (f : M → ℝ) := by
    have hf := (exists_conformalL2LinearIsometryEquiv g (fun x ↦ Real.exp (2 * 0 * φ x))
      (expConformalFactor_contMDiff φ φ.contMDiff 0) (fun x ↦ Real.exp_pos (2 * 0 * φ x))).choose_spec.1 f
    filter_upwards [hf] with x hx
    have hc : Real.sqrt (Real.exp (2 * 0 * φ x)) = 1 := by norm_num
    exact hx.trans (by rw [hc, one_mul])
  exact conjugate_zero g h (expConformalMetric_zero g φ φ.contMDiff) U hU

set_option maxHeartbeats 1000000 in
private lemma fixed_data (g : SmoothMetric M) (φ : C^∞⟮model, M; ℝ⟯) (t : ℝ) :
    IsCompactOperator (fixedConformalGeometricResolvent g φ t) ∧
    (fixedConformalGeometricResolvent g φ t).IsSymmetric ∧
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume g))) (a : ι → ℝ),
      ∀ i, fixedConformalGeometricResolvent g φ t (b i) = a i • b i := by
  classical
  let h := conformalMetric g (fun x ↦ Real.exp (2 * t * φ x))
    (expConformalFactor_contMDiff φ φ.contMDiff t) (fun x ↦ Real.exp_pos (2 * t * φ x))
  let U := (exists_conformalL2LinearIsometryEquiv g (fun x ↦ Real.exp (2 * t * φ x))
    (expConformalFactor_contMDiff φ φ.contMDiff t) (fun x ↦ Real.exp_pos (2 * t * φ x))).choose
  let S : Lp ℝ 2 (riemannianVolume g) →L[ℝ] Lp ℝ 2 (riemannianVolume g) :=
    (U : _ →L[ℝ] _).comp ((geometricResolvent h).comp (U.symm : _ →L[ℝ] _))
  have hpre : IsCompactOperator (fun f : Lp ℝ 2 (riemannianVolume g) ↦
      geometricResolvent h (U.symm f)) :=
    (isCompactOperator_geometricResolvent h).comp_clm
      (U.symm : Lp ℝ 2 (riemannianVolume g) →L[ℝ] Lp ℝ 2 (riemannianVolume h))
  have hSc : IsCompactOperator S :=
    hpre.clm_comp (U : Lp ℝ 2 (riemannianVolume h) →L[ℝ] Lp ℝ 2 (riemannianVolume g))
  have hS : S.IsSymmetric :=
    (LinearMap.isSymmetric_linearIsometryEquiv_conj_iff
      (geometricResolvent h).toLinearMap U).mpr (geometricResolvent_isSymmetric h)
  refine ⟨hSc, hS, ?_⟩
  obtain ⟨ι, _, B, a, ha⟩ := exists_geometricResolvent_hilbertBasis h
  let b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume g)) :=
    HilbertBasis.ofRepr (U.symm.trans B.repr)
  refine ⟨ι, b, a, fun i ↦ ?_⟩
  change U (geometricResolvent h (U.symm (U (B i)))) = a i • U (B i)
  rw [U.symm_apply_apply, (ha i).2.2, map_smul]

private lemma exists_gap (g : SmoothMetric M) {μ : ℝ} (hμ : 0 < μ) :
    ∃ r : ℝ, 0 < r ∧ 2 * r < μ ∧
      ∀ ν, Module.End.HasEigenvalue (geometricResolvent g).toLinearMap ν →
        ν = μ ∨ 2 * r ≤ |ν - μ| := by
  let A := {ν : ℝ | Module.End.HasEigenvalue (geometricResolvent g).toLinearMap ν ∧
    μ / 2 ≤ |ν| ∧ ν ≠ μ}
  have hA : A.Finite :=
    (finite_geometricResolvent_eigenvalues_away_from_zero g (by positivity : 0 < μ / 2)).subset
      (fun _ hν ↦ ⟨hν.1, hν.2.1⟩)
  have hnot : μ ∉ A := fun h ↦ h.2.2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hA.isClosed.isOpen_compl.mem_nhds hnot)
  let r := min (μ / 8) (ε / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hr₁ : r ≤ μ / 8 := min_le_left _ _
  have hr₂ : r ≤ ε / 4 := min_le_right _ _
  refine ⟨r, hr, by linarith, fun ν hν ↦ ?_⟩
  by_cases hEq : ν = μ
  · exact Or.inl hEq
  · right
    by_cases hνabs : μ / 2 ≤ |ν|
    · have hνA : ν ∈ A := ⟨hν, hνabs, hEq⟩
      have hdist : ε ≤ |ν - μ| := by
        by_contra hn
        have hin : ν ∈ Metric.ball μ ε := by
          simpa only [Metric.mem_ball, Real.dist_eq] using lt_of_not_ge hn
        exact hball hin hνA
      linarith
    · have htri : μ ≤ |ν| + |ν - μ| := by
        have h := abs_sub_le μ ν 0
        simpa only [sub_zero, abs_of_pos hμ, abs_sub_comm μ ν, add_comm] using h
      linarith

private lemma fixed_eigenvalue_to_actual (g : SmoothMetric M) (φ : C^∞⟮model, M; ℝ⟯)
    (t : ℝ) {ν : ℝ}
    (hν : Module.End.HasEigenvalue (fixedConformalGeometricResolvent g φ t).toLinearMap ν) :
    Module.End.HasEigenvalue
      (geometricResolvent (expConformalMetric g φ φ.contMDiff t)).toLinearMap ν := by
  let h := conformalMetric g (fun x ↦ Real.exp (2 * t * φ x))
    (expConformalFactor_contMDiff φ φ.contMDiff t) (fun x ↦ Real.exp_pos (2 * t * φ x))
  let U := (exists_conformalL2LinearIsometryEquiv g (fun x ↦ Real.exp (2 * t * φ x))
    (expConformalFactor_contMDiff φ φ.contMDiff t) (fun x ↦ Real.exp_pos (2 * t * φ x))).choose
  obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
  have hvEq : U (geometricResolvent h (U.symm v)) = ν • v := hv.apply_eq_smul
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := U.symm v)
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    change geometricResolvent h (U.symm v) = ν • U.symm v
    apply U.injective
    rw [map_smul, U.apply_symm_apply]
    exact hvEq
  · intro hz
    apply hv.2
    calc
      v = U (U.symm v) := (U.apply_symm_apply v).symm
      _ = 0 := by rw [hz, map_zero]

set_option maxHeartbeats 1000000 in
/-- A repeated positive-Laplacian resolvent eigenvalue splits into two distinct
actual varying-metric eigenvalues along an arbitrarily small smooth conformal
variation. The positive isolation radius and original spectral gap are derived. -/
theorem exists_conformal_geometricResolvent_cluster_split (g : SmoothMetric M)
    {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ < 1)
    (hmult : 2 ≤ Module.finrank ℝ (Module.End.eigenspace (geometricResolvent g).toLinearMap μ)) :
    ∃ (φ : C^∞⟮model, M; ℝ⟯) (r : ℝ), 0 < r ∧ 2 * r < μ ∧
      (∀ ν, Module.End.HasEigenvalue (geometricResolvent g).toLinearMap ν →
        ν = μ ∨ 2 * r ≤ |ν - μ|) ∧
      ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < |t| ∧ |t| < δ ∧ ∃ ν₁ ν₂ : ℝ, ν₁ ≠ ν₂ ∧
        Module.End.HasEigenvalue
          (geometricResolvent (expConformalMetric g φ φ.contMDiff t)).toLinearMap ν₁ ∧
        Module.End.HasEigenvalue
          (geometricResolvent (expConformalMetric g φ φ.contMDiff t)).toLinearMap ν₂ ∧
        |ν₁ - μ| < r ∧ |ν₂ - μ| < r := by
  classical
  let V := Module.End.eigenspace (geometricResolvent g).toLinearMap μ
  let : FiniteDimensional ℝ V :=
    ContinuousLinearMap.finite_dimensional_eigenspace (isCompactOperator_geometricResolvent g)
      μ hμ.ne'
  let n := Module.finrank ℝ V
  let B : OrthonormalBasis (Fin n) ℝ V := stdOrthonormalBasis ℝ V
  let u : Fin n → Lp ℝ 2 (riemannianVolume g) := fun i ↦ (B i : _)
  have hu : Orthonormal ℝ u := B.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  have heigen (i : Fin n) : geometricResolvent g (u i) = μ • u i :=
    Module.End.mem_eigenspace_iff.mp (B i).property
  obtain ⟨φ, hφ⟩ := exists_nonscalar_L2_multiplication_compression g hmult u hu
  obtain ⟨r, hr, hrμ, hgap⟩ := exists_gap g hμ
  let R := geometricResolvent g
  let Mφ := continuousL2Multiplier (riemannianVolume g) ⟨φ, φ.contMDiff.continuous⟩
  let D := Mφ.comp R + R.comp Mφ - (2 : ℝ) • (R.comp (Mφ.comp R))
  have hd : HasDerivAt (fixedConformalGeometricResolvent g φ) D 0 :=
    hasDerivAt_fixedConformalGeometricResolvent_zero g φ
  have hnonscalar : ∀ c : ℝ, Matrix.of (fun i j : Fin n ↦ inner ℝ (D (u i)) (u j)) ≠
      Matrix.scalar (Fin n) c := by
    let k := 2 * μ * (1 - μ)
    have hk : k ≠ 0 := ne_of_gt (mul_pos (mul_pos (by norm_num) hμ) (sub_pos.mpr hμ₁))
    intro c hc
    apply hφ (c / k)
    ext i j
    have hentry := congrFun (congrFun hc i) j
    have hderiv := conformalResolventDerivative_eigenspace_pairing g φ (u i) (u j)
      (heigen i) (heigen j)
    change inner ℝ (D (u i)) (u j) = (Matrix.scalar (Fin n) c) i j at hentry
    change inner ℝ (D (u i)) (u j) = k * inner ℝ (Mφ (u i)) (u j) at hderiv
    rw [hderiv, Matrix.scalar_apply, Matrix.diagonal_apply] at hentry
    change inner ℝ (Mφ (u i)) (u j) = (Matrix.scalar (Fin n) (c / k)) i j
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs at hentry ⊢ with hij
    · exact (eq_div_iff hk).mpr (by simpa only [mul_comm] using hentry)
    · exact (mul_eq_zero.mp hentry).resolve_left hk
  choose κ b a hb using fun t ↦ (fixed_data g φ t).2.2
  have hzero := fixed_zero g φ
  have hgap' (i : κ 0) : a 0 i = μ ∨ 2 * r ≤ |a 0 i - μ| := by
    apply hgap (a 0 i)
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := b 0 i)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, (b 0).orthonormal.ne_zero i⟩
    rw [← hzero]
    exact hb 0 i
  have hs := exists_arbitrarily_close_spectralWindow_split
    (fixedConformalGeometricResolvent g φ) D (fun t ↦ (fixed_data g φ t).1)
    (fun t ↦ (fixed_data g φ t).2.1) κ b a hb hd hμ hr hrμ hgap' hmult u hu
    (fun i ↦ by rw [hzero]; exact heigen i) hnonscalar
  refine ⟨φ, r, hr, hrμ, hgap, fun δ hδ ↦ ?_⟩
  obtain ⟨t, ht₀, htδ, ν₁, ν₂, hne, h₁, h₂, h₁r, h₂r⟩ := hs δ hδ
  exact ⟨t, ht₀, htδ, ν₁, ν₂, hne, fixed_eigenvalue_to_actual g φ t h₁,
    fixed_eigenvalue_to_actual g φ t h₂, h₁r, h₂r⟩

end CriticalPoint
