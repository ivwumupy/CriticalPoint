module

public import CriticalPoint.Spectral.ConformalClusterSplitting
public import CriticalPoint.Geometry.ConformalMetricTopology
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Density of simple actual geometric spectrum on a finite band

On a compact Hausdorff smooth Borel surface, for every natural `N`, smooth
metrics whose actual geometric resolvent eigenspaces have dimension at most
one throughout `[1/(N+2), 1-1/(N+2)]` are dense in the original induced
coordinate-jet C-infinity metric topology. These closed bands exhaust the
resolvent range `(0,1)` corresponding to positive Laplacian eigenvalues.
The zero-Laplacian eigenvalue `μ = 1` is deliberately outside the bands;
no connectedness or zero-eigenspace classification is required here.

For an arbitrary open metric neighborhood containing `g`, take the finite
set of original actual eigenvalues in a slightly expanded band and choose
small isolated windows inside `(0,1)`. In a fixed small operator-norm ball
about the original `R_g`, the native complete eigenbasis and the diagonal
residual estimate exclude new target-band eigenvalues outside these windows.
The actual finite-window stability theorem controls each window dimension.
Distinct actual eigenvectors are linearly independent, so the sum of these
finite dimensions bounds the number of distinct eigenvalues in the union.
An actual linear isometric conjugation preserves the literal eigenspaces,
eigenvalues and ranks; no varying-metric spectral identification is assumed.

Consider metrics in the original open neighborhood equipped with a native
L2 isometry into the original metric's L2 space, whose conjugated resolvent
lies in that norm ball. The original metric and identity isometry give a
nonempty class. Its natural-number spectral counts form a finite bounded
set, so choose a metric/isometry pair with maximal count. This is finite
multiplicity-defect descent without assuming compactness of the metric
neighborhood or existence of a maximizer of a continuous real objective.

If a target-band eigenspace at this metric is multiple, the proved actual
smooth conformal splitting gives two distinct eigenvalues at arbitrarily
small nonzero parameters. The actual C-infinity conformal path continuity
and actual operator-norm derivative ensure the metric and the genuinely
composed L2 isometry remain in the open neighborhood and the original norm
ball. Around every distinct current eigenvalue, a smaller isolated window
retains positive dimension. These windows are pairwise disjoint; the two
splitting eigenvalues lie in the selected smaller window by the true
operator-norm spectral residual bound. Thus all current eigenvalues can be
injected into the new set with one extra value, contradicting maximality.
All covering, rank and perturbation inputs are derived from the actual
geometric resolvents, native Hilbert bases, and actual conformal isometries.

Source role: the finite-band simple-spectrum density step of the Uhlenbeck
route cited by Gu–Yau, `critical-points.pdf`, p. 2, Theorem 1.2. Only conformal
path continuity is used. This does not assert general metric openness,
residual simple spectrum, Morse eigenfunctions, regular zero values, or
transversality.
-/

public section

open Bundle MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint

section Hilbert
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private def conjugate (U : F ≃ₗᵢ[ℝ] E) (T : F →L[ℝ] F) : E →L[ℝ] E :=
  (U : F →L[ℝ] E).comp (T.comp (U.symm : E →L[ℝ] F))

omit [CompleteSpace E] [CompleteSpace F] in
private lemma conjugate_eigenspace (U : F ≃ₗᵢ[ℝ] E) (T : F →L[ℝ] F) (ν : ℝ) :
    (Module.End.eigenspace T.toLinearMap ν).map U.toLinearEquiv.toLinearMap =
      Module.End.eigenspace (conjugate U T).toLinearMap ν := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change U (T (U.symm (U y))) = ν • U y
    have hy' : T y = ν • y := Module.End.mem_eigenspace_iff.mp hy
    rw [U.symm_apply_apply, hy', map_smul]
  · intro hx
    refine ⟨U.symm x, ?_, U.apply_symm_apply x⟩
    apply Module.End.mem_eigenspace_iff.mpr
    apply U.injective
    change U (T (U.symm x)) = U (ν • U.symm x)
    rw [map_smul, U.apply_symm_apply]
    exact Module.End.mem_eigenspace_iff.mp hx

omit [CompleteSpace E] [CompleteSpace F] in
private lemma conjugate_finrank (U : F ≃ₗᵢ[ℝ] E) (T : F →L[ℝ] F) (ν : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (conjugate U T).toLinearMap ν) =
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap ν) := by
  exact (LinearEquiv.ofSubmodules U.toLinearEquiv _ _ (conjugate_eigenspace U T ν)).finrank_eq.symm

omit [CompleteSpace E] [CompleteSpace F] in
private lemma conjugate_hasEigenvalue (U : F ≃ₗᵢ[ℝ] E) (T : F →L[ℝ] F) (ν : ℝ) :
    Module.End.HasEigenvalue (conjugate U T).toLinearMap ν ↔
      Module.End.HasEigenvalue T.toLinearMap ν := by
  constructor
  · intro hν
    obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := U.symm x)
    constructor
    · apply Module.End.mem_eigenspace_iff.mpr
      apply U.injective
      change U (T (U.symm x)) = U (ν • U.symm x)
      rw [map_smul, U.apply_symm_apply]
      exact hx.apply_eq_smul
    · exact fun hz ↦ hx.2 (by simpa only [hz, map_zero] using (U.apply_symm_apply x).symm)
  · intro hν
    obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := U x)
    constructor
    · apply Module.End.mem_eigenspace_iff.mpr
      change U (T (U.symm (U x))) = ν • U x
      have hx' : T x = ν • x := hx.apply_eq_smul
      rw [U.symm_apply_apply, hx', map_smul]
    · exact fun hz ↦ hx.2 (U.injective (hz.trans (map_zero U).symm))

omit [CompleteSpace E] in
private lemma eigenspace_le_window (T : E →L[ℝ] E) {μ r ν : ℝ} (hν : |ν - μ| < r) :
    Module.End.eigenspace T.toLinearMap ν ≤ (spectralWindow T μ r).toSubmodule := by
  intro x hx
  apply Submodule.le_topologicalClosure
  exact Submodule.mem_iSup_of_mem ⟨ν, hν⟩ hx

omit [CompleteSpace E] in
private lemma finrank_iSup_le {J : Type*} [Fintype J] (W : J → Submodule ℝ E)
    [∀ j, FiniteDimensional ℝ (W j)] :
    Module.finrank ℝ (⨆ j, W j : Submodule ℝ E) ≤ ∑ j, Module.finrank ℝ (W j) := by
  classical
  have h (s : Finset J) : Module.finrank ℝ (s.sup W : Submodule ℝ E) ≤ ∑ j ∈ s, Module.finrank ℝ (W j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sup_insert, Finset.sum_insert hj]
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq (W j) (s.sup W)
      omega
  have h' := h Finset.univ
  rw [Finset.sup_univ_eq_iSup] at h'
  exact h'

private def windowEigenvalues {J : Type*} (T : E →L[ℝ] E) (μ r : J → ℝ) : Set ℝ :=
  {ν | Module.End.HasEigenvalue T.toLinearMap ν ∧ ∃ j, |ν - μ j| < r j}

omit [CompleteSpace E] in
private lemma finite_card_windows {J : Type*} [Fintype J] (T : E →L[ℝ] E) (μ r : J → ℝ)
    (hfin : ∀ j, FiniteDimensional ℝ (spectralWindow T (μ j) (r j))) :
    (windowEigenvalues T μ r).Finite ∧
      Nat.card (windowEigenvalues T μ r) ≤
        ∑ j, Module.finrank ℝ (spectralWindow T (μ j) (r j)) := by
  classical
  let A := windowEigenvalues T μ r
  let W : J → Submodule ℝ E := fun j ↦ (spectralWindow T (μ j) (r j)).toSubmodule
  let (j : J) : FiniteDimensional ℝ (W j) := hfin j
  let Z := ⨆ j, W j
  have hv (ν : A) : ∃ v : E, Module.End.HasEigenvector T.toLinearMap (ν : ℝ) v :=
    ν.property.1.exists_hasEigenvector
  choose v hv using hv
  have hmem (ν : A) : v ν ∈ Z := by
    obtain ⟨j, hj⟩ := ν.property.2
    exact Submodule.mem_iSup_of_mem j (eigenspace_le_window T hj (hv ν).1)
  let w : A → Z := fun ν ↦ ⟨v ν, hmem ν⟩
  have hli : LinearIndependent ℝ v := Module.End.eigenvectors_linearIndependent T.toLinearMap A v hv
  have hli' : LinearIndependent ℝ w := LinearIndependent.of_comp Z.subtype hli
  let : Finite A := hli'.finite
  have hcard : Nat.card A ≤ Module.finrank ℝ Z := by
    let : Fintype A := Fintype.ofFinite A
    simpa only [Nat.card_eq_fintype_card] using hli'.fintype_card_le_finrank
  exact ⟨Set.toFinite _, hcard.trans (finrank_iSup_le W)⟩

omit [CompleteSpace E] in
private lemma diagonal_lower (T : E →L[ℝ] E) (hT : T.IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hb : ∀ i, T (b i) = a i • b i) (ν q : ℝ) (hq : 0 ≤ q)
    (hbound : ∀ i, q ≤ |a i - ν|) (x : E) : q * ‖x‖ ≤ ‖T x - ν • x‖ := by
  have hcoeff (i : ι) : inner ℝ (b i) (T x) = a i * inner ℝ (b i) x := by
    have hs := hT (b i) x
    change inner ℝ (T (b i)) x = inner ℝ (b i) (T x) at hs
    rw [← hs, hb, real_inner_smul_left]
  calc
    _ = ‖q • x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    _ ≤ ‖T x - ν • x‖ := by
      rw [← b.repr.norm_map (q • x), ← b.repr.norm_map (T x - ν • x)]
      apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
      intro i
      simp only [b.repr_apply_apply, Real.norm_eq_abs]
      rw [real_inner_smul_right, inner_sub_right, hcoeff, real_inner_smul_right,
        ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hq]
      exact mul_le_mul_of_nonneg_right (hbound i) (abs_nonneg _)

omit [CompleteSpace E] in
private lemma exclude_eigenvalue (T S : E →L[ℝ] E) (hT : T.IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hb : ∀ i, T (b i) = a i • b i) {ν q : ℝ} (hq : 0 < q)
    (hbound : ∀ i, q ≤ |a i - ν|) (hclose : ‖S - T‖ < q) :
    ¬ Module.End.HasEigenvalue S.toLinearMap ν := by
  intro hν
  obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
  have hx' : S x = ν • x := hx.apply_eq_smul
  have hlo := diagonal_lower T hT b a hb ν q hq.le hbound x
  have hup : ‖T x - ν • x‖ ≤ ‖S - T‖ * ‖x‖ := by
    rw [← hx', norm_sub_rev]
    exact (S - T).le_opNorm x
  exact (mul_lt_mul_of_pos_right hclose (norm_pos_iff.mpr hx.2)).not_ge (hlo.trans hup)

omit [CompleteSpace E] in
private lemma close_window_eigenvalue (T S : E →L[ℝ] E) (hT : T.IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hb : ∀ i, T (b i) = a i • b i) {μ r ν : ℝ}
    (hgap : ∀ i, a i = μ ∨ 2 * r ≤ |a i - μ|)
    (hclose : ‖S - T‖ < r) (hν : Module.End.HasEigenvalue S.toLinearMap ν)
    (hνw : |ν - μ| < r) : |ν - μ| ≤ ‖S - T‖ := by
  by_contra hbad
  let q := min |ν - μ| r
  have hq : ‖S - T‖ < q := lt_min (lt_of_not_ge hbad) hclose
  apply exclude_eigenvalue T S hT b a hb (lt_of_le_of_lt (norm_nonneg _) hq) (fun i ↦ ?_) hq hν
  rcases hgap i with hi | hi
  · rw [hi, abs_sub_comm]
    exact min_le_left _ _
  · have htri := abs_sub_le (a i) ν μ
    exact (min_le_right _ _).trans (by linarith)

omit [CompleteSpace E] in
private lemma eigenvalue_in_window_of_rank (T : E →L[ℝ] E) {μ r : ℝ}
    (hpos : 0 < Module.finrank ℝ (spectralWindow T μ r)) :
    ∃ ν, Module.End.HasEigenvalue T.toLinearMap ν ∧ |ν - μ| < r := by
  by_contra hno
  have hsup : (⨆ ν : {ν : ℝ // |ν - μ| < r},
      Module.End.eigenspace T.toLinearMap (ν : ℝ)) = ⊥ := by
    apply le_antisymm _ bot_le
    apply iSup_le
    intro ν
    have hν : ¬ Module.End.HasEigenvalue T.toLinearMap (ν : ℝ) :=
      fun hv ↦ hno ⟨ν, hv, ν.property⟩
    have hz : Module.End.eigenspace T.toLinearMap (ν : ℝ) = ⊥ := by
      simpa only [Module.End.hasEigenvalue_iff, not_not] using hν
    exact hz.le
  have hzero : Module.finrank ℝ (spectralWindow T μ r) = 0 := by
    change Module.finrank ℝ (⨆ ν : {ν : ℝ // |ν - μ| < r},
      Module.End.eigenspace T.toLinearMap (ν : ℝ)).topologicalClosure = 0
    rw [hsup, (⊥ : Submodule ℝ E).closed_of_finiteDimensional.submodule_topologicalClosure_eq]
    exact finrank_bot ℝ E
  exact hpos.ne' hzero

omit [CompleteSpace E] [CompleteSpace F] in
private lemma conjugate_data (U : F ≃ₗᵢ[ℝ] E) (T : F →L[ℝ] F)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℝ F) (a : ι → ℝ)
    (hb : ∀ i, T (b i) = a i • b i) :
    IsCompactOperator (conjugate U T) ∧ (conjugate U T).IsSymmetric ∧
      ∃ B : HilbertBasis ι ℝ E, ∀ i, conjugate U T (B i) = a i • B i := by
  classical
  have hpre : IsCompactOperator (fun x : E ↦ T (U.symm x)) :=
    hc.comp_clm (U.symm : E →L[ℝ] F)
  have hcompact : IsCompactOperator (conjugate U T) := hpre.clm_comp (U : F →L[ℝ] E)
  have hsym : (conjugate U T).IsSymmetric :=
    (LinearMap.isSymmetric_linearIsometryEquiv_conj_iff T.toLinearMap U).mpr hs
  let B : HilbertBasis ι ℝ E := HilbertBasis.ofRepr (U.symm.trans b.repr)
  refine ⟨hcompact, hsym, B, fun i ↦ ?_⟩
  change U (T (U.symm (U (b i)))) = a i • U (b i)
  rw [U.symm_apply_apply, hb, map_smul]

private lemma stable_window_count {J ι κ : Type*} [Fintype J]
    (T S : E →L[ℝ] E) (hTc : IsCompactOperator T) (hSc : IsCompactOperator S)
    (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (b : HilbertBasis ι ℝ E) (a : ι → ℝ) (hb : ∀ i, T (b i) = a i • b i)
    (c : HilbertBasis κ ℝ E) (d : κ → ℝ) (hc : ∀ i, S (c i) = d i • c i)
    (μ r : J → ℝ) (hμ : ∀ j, 0 < μ j) (hr : ∀ j, 0 < r j)
    (hrμ : ∀ j, 2 * r j < μ j)
    (heigen : ∀ j, Module.End.HasEigenvalue T.toLinearMap (μ j))
    (hgap : ∀ j i, a i = μ j ∨ 2 * r j ≤ |a i - μ j|)
    (hclose : ∀ j, ‖S - T‖ < r j / 2) :
    (windowEigenvalues S μ r).Finite ∧ Nat.card (windowEigenvalues S μ r) ≤
      ∑ j, Module.finrank ℝ (Module.End.eigenspace T.toLinearMap (μ j)) := by
  classical
  have hstab (j : J) := spectralWindow_stability T S hTc hSc hT hS b a hb c d hc
    (hμ j) (hr j) (hrμ j) (heigen j) (hgap j) (hclose j)
  have hcount := finite_card_windows S μ r (fun j ↦ (hstab j).1)
  refine ⟨hcount.1, hcount.2.trans_eq ?_⟩
  apply Finset.sum_congr rfl
  intro j _
  exact (hstab j).2.2.1

end Hilbert

section Geometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private def conformalIsometry (g : SmoothMetric M) (φ : C^∞⟮model, M; ℝ⟯) (t : ℝ) :
    Lp ℝ 2 (riemannianVolume (expConformalMetric g φ φ.contMDiff t)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (riemannianVolume g) := by
  change Lp ℝ 2 (riemannianVolume (conformalMetric g (fun x ↦ Real.exp (2 * t * φ x))
    (expConformalFactor_contMDiff φ φ.contMDiff t) (fun x ↦ Real.exp_pos (2 * t * φ x)))) ≃ₗᵢ[ℝ] _
  exact (exists_conformalL2LinearIsometryEquiv g (fun x ↦ Real.exp (2 * t * φ x))
    (expConformalFactor_contMDiff φ φ.contMDiff t) (fun x ↦ Real.exp_pos (2 * t * φ x))).choose

private lemma fixed_eq_conjugate (g : SmoothMetric M) (φ : C^∞⟮model, M; ℝ⟯) (t : ℝ) :
    fixedConformalGeometricResolvent g φ t = conjugate (conformalIsometry g φ t)
      (geometricResolvent (expConformalMetric g φ φ.contMDiff t)) := rfl

private lemma fixed_zero (g : SmoothMetric M) (φ : C^∞⟮model, M; ℝ⟯) :
    fixedConformalGeometricResolvent g φ 0 = geometricResolvent g := by
  have helper (h : SmoothMetric M) (hh : h = g)
      (U : Lp ℝ 2 (riemannianVolume h) ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume g))
      (hU : ∀ f, (U f : M → ℝ) =ᵐ[riemannianVolume g] (f : M → ℝ)) :
      conjugate U (geometricResolvent h) = geometricResolvent g := by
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
  rw [fixed_eq_conjugate]
  apply helper _ (expConformalMetric_zero g φ φ.contMDiff)
  intro f
  have hf := (exists_conformalL2LinearIsometryEquiv g (fun x ↦ Real.exp (2 * 0 * φ x))
    (expConformalFactor_contMDiff φ φ.contMDiff 0) (fun x ↦ Real.exp_pos (2 * 0 * φ x))).choose_spec.1 f
  filter_upwards [hf] with x hx
  have hc : Real.sqrt (Real.exp (2 * 0 * φ x)) = 1 := by norm_num
  exact hx.trans (by rw [hc, one_mul]; rfl)

private lemma fixed_continuousAt (g : SmoothMetric M) (φ : C^∞⟮model, M; ℝ⟯) :
    Tendsto (fixedConformalGeometricResolvent g φ) (𝓝 0) (𝓝 (geometricResolvent g)) := by
  have h := (hasDerivAt_fixedConformalGeometricResolvent_zero g φ).continuousAt.tendsto
  rw [fixed_zero] at h
  exact h

private lemma fixed_data (g : SmoothMetric M) (φ : C^∞⟮model, M; ℝ⟯) (t : ℝ) :
    IsCompactOperator (fixedConformalGeometricResolvent g φ t) ∧
    (fixedConformalGeometricResolvent g φ t).IsSymmetric ∧
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume g))) (a : ι → ℝ),
      ∀ i, fixedConformalGeometricResolvent g φ t (b i) = a i • b i := by
  let h := expConformalMetric g φ φ.contMDiff t
  obtain ⟨ι, _, b, a, hb⟩ := exists_geometricResolvent_hilbertBasis h
  obtain ⟨hc, hs, B, hB⟩ := conjugate_data (conformalIsometry g φ t) (geometricResolvent h)
    (isCompactOperator_geometricResolvent h) (geometricResolvent_isSymmetric h)
    b a (fun i ↦ (hb i).2.2)
  rw [fixed_eq_conjugate]
  exact ⟨hc, hs, ι, B, a, hB⟩

private lemma conjugate_trans {g h : SmoothMetric M} {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (U : G ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume g))
    (V : Lp ℝ 2 (riemannianVolume g) ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume h))
    (T : G →L[ℝ] G) : conjugate (U.trans V) T = conjugate V (conjugate U T) := by
  ext x
  rfl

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

private lemma radius_in_open (g : SmoothMetric M) {W : Set ℝ} (hW : IsOpen W)
    {μ : ℝ} (hμ : 0 < μ) (hμW : μ ∈ W) :
    ∃ r : ℝ, 0 < r ∧ 2 * r < μ ∧
      (∀ ν, Module.End.HasEigenvalue (geometricResolvent g).toLinearMap ν →
        ν = μ ∨ 2 * r ≤ |ν - μ|) ∧
      ∀ ν, |ν - μ| < r → ν ∈ W := by
  obtain ⟨r₀, hr₀, hr₀μ, hgap⟩ := exists_gap g hμ
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hμW)
  let r := min r₀ (δ / 2)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hr₁ : r ≤ r₀ := min_le_left _ _
  have hr₂ : r ≤ δ / 2 := min_le_right _ _
  refine ⟨r, hr, by linarith, fun ν hν ↦ ?_, fun ν hν ↦ ?_⟩
  · rcases hgap ν hν with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · apply hball
    change |ν - μ| < δ
    linarith

private def eigenvaluesIn (g : SmoothMetric M) (W : Set ℝ) : Set ℝ :=
  {ν | Module.End.HasEigenvalue (geometricResolvent g).toLinearMap ν ∧ ν ∈ W}

set_option maxHeartbeats 1000000 in
private lemma small_conformal_step {J : Type*} [Finite J] (g h : SmoothMetric M)
    (V : Lp ℝ 2 (riemannianVolume h) ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume g))
    (φ : C^∞⟮model, M; ℝ⟯) {O : Set (SmoothMetric M)} (hO : IsOpen O) (hhO : h ∈ O)
    {η σ : ℝ} (hV : ‖conjugate V (geometricResolvent h) - geometricResolvent g‖ < η)
    (hσ : 0 < σ) (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      expConformalMetric h φ φ.contMDiff t ∈ O ∧
      ‖conjugate ((conformalIsometry h φ t).trans V)
        (geometricResolvent (expConformalMetric h φ φ.contMDiff t)) - geometricResolvent g‖ < η ∧
      ‖fixedConformalGeometricResolvent h φ t - geometricResolvent h‖ < σ ∧
      ∀ j, ‖fixedConformalGeometricResolvent h φ t - geometricResolvent h‖ < r j / 2 := by
  have hfixed := fixed_continuousAt h φ
  have hnorm : Tendsto (fun t ↦ ‖fixedConformalGeometricResolvent h φ t - geometricResolvent h‖)
      (𝓝 0) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hfixed.sub_const (geometricResolvent h)).norm
  have hmetric : Tendsto (fun t : ℝ ↦ expConformalMetric h φ φ.contMDiff t) (𝓝 0) (𝓝 h) := by
    simpa only [expConformalMetric_zero] using (continuous_expConformalMetric h φ φ.contMDiff).tendsto (0 : ℝ)
  have hconj : Tendsto (fun t ↦ conjugate V (fixedConformalGeometricResolvent h φ t))
      (𝓝 0) (𝓝 (conjugate V (geometricResolvent h))) :=
    (V.toContinuousLinearEquiv.conjContinuousAlgEquiv.continuous.tendsto _).comp hfixed
  have hconjnorm := (hconj.sub_const (geometricResolvent g)).norm
  have hgood : ∀ᶠ t in 𝓝 (0 : ℝ),
      expConformalMetric h φ φ.contMDiff t ∈ O ∧
      ‖conjugate V (fixedConformalGeometricResolvent h φ t) - geometricResolvent g‖ < η ∧
      ‖fixedConformalGeometricResolvent h φ t - geometricResolvent h‖ < σ ∧
      ∀ j, ‖fixedConformalGeometricResolvent h φ t - geometricResolvent h‖ < r j / 2 := by
    exact (hmetric.eventually (hO.mem_nhds hhO)).and
      ((hconjnorm.eventually (gt_mem_nhds hV)).and
        ((hnorm.eventually (gt_mem_nhds hσ)).and
          (eventually_all.mpr fun j ↦ hnorm.eventually (gt_mem_nhds (div_pos (hr j) (by norm_num))))))
  obtain ⟨δ, hδ, hδgood⟩ := Metric.eventually_nhds_iff.mp hgood
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have ht' : dist t 0 < δ := by simpa only [Real.dist_eq, sub_zero] using ht
  obtain ⟨hm, hball, hσt, hrt⟩ := hδgood ht'
  refine ⟨hm, ?_, hσt, hrt⟩
  rw [conjugate_trans, ← fixed_eq_conjugate]
  exact hball

set_option maxHeartbeats 2000000 in
private lemma increase_count (g h : SmoothMetric M)
    (V : Lp ℝ 2 (riemannianVolume h) ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume g))
    {O : Set (SmoothMetric M)} (hO : IsOpen O) (hhO : h ∈ O)
    {η : ℝ} (hV : ‖conjugate V (geometricResolvent h) - geometricResolvent g‖ < η)
    {W : Set ℝ} (hW : IsOpen W) (hWpos : W ⊆ Set.Ioo 0 1)
    (hfinite : ∀ (k : SmoothMetric M)
      (U : Lp ℝ 2 (riemannianVolume k) ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume g)),
      ‖conjugate U (geometricResolvent k) - geometricResolvent g‖ < η →
        (eigenvaluesIn k W).Finite)
    {μ : ℝ} (hμW : μ ∈ W)
    (hmult : 2 ≤ Module.finrank ℝ (Module.End.eigenspace (geometricResolvent h).toLinearMap μ)) :
    ∃ (k : SmoothMetric M) (_ : k ∈ O)
      (U : Lp ℝ 2 (riemannianVolume k) ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume g)),
      ‖conjugate U (geometricResolvent k) - geometricResolvent g‖ < η ∧
      Nat.card (eigenvaluesIn h W) < Nat.card (eigenvaluesIn k W) := by
  classical
  let I := eigenvaluesIn h W
  let : Finite I := (hfinite h V hV).to_subtype
  have hμe : Module.End.HasEigenvalue (geometricResolvent h).toLinearMap μ := by
    apply Module.End.hasEigenvalue_iff.mpr
    intro hz
    rw [hz, finrank_bot] at hmult
    omega
  let i₀ : I := ⟨μ, hμe, hμW⟩
  have hex (i : I) := radius_in_open h hW (hWpos i.property.2).1 i.property.2
  choose r hr hrμ hgap hsub using hex
  obtain ⟨φ, r₀, hr₀, _, hgap₀, hsplit⟩ := exists_conformal_geometricResolvent_cluster_split h
    (hWpos hμW).1 (hWpos hμW).2 hmult
  let σ := min r₀ (r i₀)
  have hσ : 0 < σ := lt_min hr₀ (hr i₀)
  obtain ⟨δ, hδ, hgood⟩ := small_conformal_step g h V φ hO hhO hV hσ r hr
  obtain ⟨t, _, htδ, ν₁, ν₂, hne, hν₁, hν₂, hν₁r, hν₂r⟩ := hsplit δ hδ
  obtain ⟨hkO, hU, hsmall, hsmall_each⟩ := hgood t htδ
  let k := expConformalMetric h φ φ.contMDiff t
  let A := conformalIsometry h φ t
  let U := A.trans V
  let I' := eigenvaluesIn k W
  let : Fintype I := Fintype.ofFinite I
  let : Fintype I' := (hfinite k U hU).fintype
  let T := geometricResolvent h
  let S := fixedConformalGeometricResolvent h φ t
  have hS_eq : S = conjugate A (geometricResolvent k) := fixed_eq_conjugate h φ t
  obtain ⟨ι, _, b, a, hb⟩ := exists_geometricResolvent_hilbertBasis h
  obtain ⟨hSc, hS, κ, c, d, hc⟩ := fixed_data h φ t
  have ha_eig (i : ι) : Module.End.HasEigenvalue T.toLinearMap (a i) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (hb i).2.2, b.orthonormal.ne_zero i⟩
  have hnear {ν : ℝ} (he : Module.End.HasEigenvalue (geometricResolvent k).toLinearMap ν)
      (hw : |ν - μ| < r₀) : |ν - μ| < r i₀ := by
    have heS : Module.End.HasEigenvalue S.toLinearMap ν := by
      rw [hS_eq]
      exact (conjugate_hasEigenvalue A (geometricResolvent k) ν).mpr he
    have hcl : ‖S - T‖ < r₀ := hsmall.trans_le (min_le_left _ _)
    have hdist := close_window_eigenvalue T S (geometricResolvent_isSymmetric h)
      b a (fun i ↦ (hb i).2.2) (fun i ↦ hgap₀ (a i) (ha_eig i)) hcl heS hw
    exact hdist.trans_lt (hsmall.trans_le (min_le_right _ _))
  have hν₁w := hnear hν₁ hν₁r
  have hν₂w := hnear hν₂ hν₂r
  have hhit (i : I) : ∃ j : I', |(j : ℝ) - (i : ℝ)| < r i := by
    have hp := (spectralWindow_stability T S (isCompactOperator_geometricResolvent h) hSc
      (geometricResolvent_isSymmetric h) hS b a (fun j ↦ (hb j).2.2) c d hc
      (hWpos i.property.2).1 (hr i) (hrμ i) i.property.1
      (fun j ↦ hgap i (a j) (ha_eig j)) (hsmall_each i)).2.1
    obtain ⟨ν, hν, hνw⟩ := eigenvalue_in_window_of_rank S hp
    rw [hS_eq] at hν
    exact ⟨⟨ν, (conjugate_hasEigenvalue A (geometricResolvent k) ν).mp hν,
      hsub i ν hνw⟩, hνw⟩
  choose f hf using hhit
  have huniq {i j : I} {x : ℝ} (hi : |x - (i : ℝ)| < r i)
      (hj : |x - (j : ℝ)| < r j) : i = j := by
    by_contra hn
    have hne' : (j : ℝ) ≠ (i : ℝ) := fun he ↦ hn (Subtype.ext he.symm)
    have h₁ := (hgap i j j.property.1).resolve_left hne'
    have h₂ := (hgap j i i.property.1).resolve_left hne'.symm
    rw [abs_sub_comm (i : ℝ) (j : ℝ)] at h₂
    have htri := abs_sub_le (j : ℝ) x (i : ℝ)
    rw [abs_sub_comm (j : ℝ) x] at htri
    linarith
  have hfinj : Function.Injective f := by
    intro i j hij
    exact huniq (hf i) (by rw [hij]; exact hf j)
  let q₁ : I' := ⟨ν₁, hν₁, hsub i₀ ν₁ hν₁w⟩
  let q₂ : I' := ⟨ν₂, hν₂, hsub i₀ ν₂ hν₂w⟩
  have hqne : q₁ ≠ q₂ := fun he ↦ hne (congrArg (fun q : I' ↦ (q : ℝ)) he)
  have hq : ∃ q : I', |(q : ℝ) - (i₀ : ℝ)| < r i₀ ∧ q ≠ f i₀ := by
    by_cases he : q₁ = f i₀
    · exact ⟨q₂, hν₂w, fun hq₂ ↦ hqne (he.trans hq₂.symm)⟩
    · exact ⟨q₁, hν₁w, he⟩
  obtain ⟨q, hqw, hqf⟩ := hq
  have hnot : q ∉ Set.range f := by
    rintro ⟨i, hi⟩
    have hi₀ := huniq (show |(q : ℝ) - (i : ℝ)| < r i by rw [← hi]; exact hf i) hqw
    exact hqf (hi.symm.trans (congrArg f hi₀))
  refine ⟨k, hkO, U, hU, ?_⟩
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_injective_of_notMem f hfinj hnot

set_option maxHeartbeats 3000000 in
/-- In the actual smooth-metric topology, metrics whose actual resolvent
eigenspaces have dimension at most one throughout the indicated closed
positive band are dense. -/
theorem dense_finiteBand_simple_geometricResolvent (N : ℕ) :
    Dense {g : SmoothMetric M | ∀ μ : ℝ,
      (1 / (N + 2 : ℝ)) ≤ μ → μ ≤ 1 - 1 / (N + 2 : ℝ) →
        Module.finrank ℝ (Module.End.eigenspace (geometricResolvent g).toLinearMap μ) ≤ 1} := by
  classical
  apply dense_iff_inter_open.mpr
  intro O hO
  rintro ⟨g, hgO⟩
  let l : ℝ := 1 / (N + 2 : ℝ)
  have hl : 0 < l := by dsimp [l]; positivity
  let R := geometricResolvent g
  let J := {ν : ℝ | Module.End.HasEigenvalue R.toLinearMap ν ∧ l / 2 ≤ ν ∧ ν ≤ 1 - l / 2}
  have hJ : J.Finite :=
    (finite_geometricResolvent_eigenvalues_away_from_zero g (by positivity : 0 < l / 2)).subset
      (fun ν hν ↦ ⟨hν.1, hν.2.1.trans (le_abs_self ν)⟩)
  let : Fintype J := hJ.fintype
  let μ : J → ℝ := fun j ↦ (j : ℝ)
  have hμ (j : J) : μ j ∈ Set.Ioo (0 : ℝ) 1 := by
    have h₁ := j.property.2.1
    have h₂ := j.property.2.2
    change 0 < (j : ℝ) ∧ (j : ℝ) < 1
    constructor <;> linarith
  have hex (j : J) := radius_in_open g isOpen_Ioo (hμ j).1 (hμ j)
  choose r hr hrμ hgap hrange using hex
  let W := {ν : ℝ | ∃ j : J, |ν - μ j| < r j}
  have hW : IsOpen W := by
    have hEq : W = ⋃ j : J, Metric.ball (μ j) (r j) := by
      ext ν
      simp only [W, Set.mem_ofPred_eq, Set.mem_iUnion, Metric.mem_ball, Real.dist_eq]
    rw [hEq]
    exact isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hWpos : W ⊆ Set.Ioo (0 : ℝ) 1 := by
    rintro ν ⟨j, hj⟩
    exact hrange j ν hj
  have hsmall : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < l / 2 ∧ ∀ j : J, t < r j / 2 :=
    (gt_mem_nhds (by positivity : 0 < l / 2)).and
      (eventually_all.mpr fun j ↦ gt_mem_nhds (div_pos (hr j) (by norm_num)))
  obtain ⟨ε, hε, hsmallε⟩ := Metric.eventually_nhds_iff.mp hsmall
  let η := ε / 2
  have hη : 0 < η := div_pos hε (by norm_num)
  have hηdist : dist η 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη]
    dsimp [η]
    linarith
  obtain ⟨hηl, hηr⟩ := hsmallε hηdist
  obtain ⟨ι, _, b, a, hb⟩ := exists_geometricResolvent_hilbertBasis g
  have ha_eig (i : ι) : Module.End.HasEigenvalue R.toLinearMap (a i) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (hb i).2.2, b.orthonormal.ne_zero i⟩
  let K := ∑ j : J, Module.finrank ℝ (Module.End.eigenspace R.toLinearMap (μ j))
  have hcount (k : SmoothMetric M)
      (U : Lp ℝ 2 (riemannianVolume k) ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume g))
      (hU : ‖conjugate U (geometricResolvent k) - R‖ < η) :
      (eigenvaluesIn k W).Finite ∧ Nat.card (eigenvaluesIn k W) ≤ K := by
    let S := conjugate U (geometricResolvent k)
    obtain ⟨κ, _, B, d, hB⟩ := exists_geometricResolvent_hilbertBasis k
    obtain ⟨hSc, hS, c, hc⟩ := conjugate_data U (geometricResolvent k)
      (isCompactOperator_geometricResolvent k) (geometricResolvent_isSymmetric k)
      B d (fun i ↦ (hB i).2.2)
    have hc' := stable_window_count R S (isCompactOperator_geometricResolvent g) hSc
      (geometricResolvent_isSymmetric g) hS b a (fun i ↦ (hb i).2.2) c d hc μ r
      (fun j ↦ (hμ j).1) hr hrμ (fun j ↦ j.property.1)
      (fun j i ↦ hgap j (a i) (ha_eig i)) (fun j ↦ hU.trans (hηr j))
    have hEq : eigenvaluesIn k W = windowEigenvalues S μ r := by
      ext ν
      change Module.End.HasEigenvalue (geometricResolvent k).toLinearMap ν ∧
        (∃ j : J, |ν - μ j| < r j) ↔ Module.End.HasEigenvalue S.toLinearMap ν ∧
        (∃ j : J, |ν - μ j| < r j)
      rw [conjugate_hasEigenvalue U (geometricResolvent k) ν]
    rw [hEq]
    exact hc'
  have hcover (k : SmoothMetric M)
      (U : Lp ℝ 2 (riemannianVolume k) ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume g))
      (hU : ‖conjugate U (geometricResolvent k) - R‖ < η)
      {ν : ℝ} (hνL : l ≤ ν) (hνU : ν ≤ 1 - l)
      (hνe : Module.End.HasEigenvalue (geometricResolvent k).toLinearMap ν) : ν ∈ W := by
    by_contra hno
    let S := conjugate U (geometricResolvent k)
    have hdist (i : ι) : η ≤ |a i - ν| := by
      by_cases hL : l / 2 ≤ a i
      · by_cases hU' : a i ≤ 1 - l / 2
        · let j : J := ⟨a i, ha_eig i, hL, hU'⟩
          have hn : r j ≤ |ν - μ j| := le_of_not_gt (fun hj ↦ hno ⟨j, hj⟩)
          have hηj := hηr j
          change r j ≤ |ν - a i| at hn
          rw [abs_sub_comm]
          linarith
        · rw [abs_of_nonneg (by linarith)]
          linarith
      · rw [abs_of_nonpos (by linarith)]
        linarith
    exact exclude_eigenvalue R S (geometricResolvent_isSymmetric g) b a
      (fun i ↦ (hb i).2.2) hη hdist hU
      ((conjugate_hasEigenvalue U (geometricResolvent k) ν).mpr hνe)
  let Score := {m : ℕ | ∃ (k : SmoothMetric M) (_ : k ∈ O)
    (U : Lp ℝ 2 (riemannianVolume k) ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume g)),
      ‖conjugate U (geometricResolvent k) - R‖ < η ∧ m = Nat.card (eigenvaluesIn k W)}
  have hScore : Score.Finite := (Set.finite_Iic K).subset (by
    rintro m ⟨k, _, U, hU, rfl⟩
    exact (hcount k U hU).2)
  have hScore_ne : Score.Nonempty := by
    refine ⟨Nat.card (eigenvaluesIn g W), g, hgO, LinearIsometryEquiv.refl ℝ _, ?_, rfl⟩
    have hId : conjugate (LinearIsometryEquiv.refl ℝ (Lp ℝ 2 (riemannianVolume g))) R = R := by
      ext x
      rfl
    rw [hId, sub_self, norm_zero]
    exact hη
  obtain ⟨m, hm⟩ := hScore.exists_maximal hScore_ne
  obtain ⟨h, hhO, V, hV, rfl⟩ := hm.1
  refine ⟨h, hhO, ?_⟩
  intro ν hνL hνU
  by_contra hbad
  have hmult : 2 ≤ Module.finrank ℝ (Module.End.eigenspace (geometricResolvent h).toLinearMap ν) := by
    omega
  have hνe : Module.End.HasEigenvalue (geometricResolvent h).toLinearMap ν := by
    apply Module.End.hasEigenvalue_iff.mpr
    intro hz
    rw [hz, finrank_bot] at hmult
    omega
  have hνW := hcover h V hV hνL hνU hνe
  obtain ⟨k, hkO, U, hU, hinc⟩ := increase_count g h V hO hhO hV hW hWpos
    (fun k U hU ↦ (hcount k U hU).1) hνW hmult
  have hkScore : Nat.card (eigenvaluesIn k W) ∈ Score := ⟨k, hkO, U, hU, rfl⟩
  exact (not_lt_of_ge (hm.2 hkScore hinc.le)) hinc

end Geometry
end CriticalPoint
