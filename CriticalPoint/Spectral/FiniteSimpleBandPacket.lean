module

public import CriticalPoint.Spectral.SpectralWindowStability
public import CriticalPoint.Spectral.MetricResolventContinuity
public import CriticalPoint.Spectral.SmoothGeometricEigenfunctions
import CriticalPoint.Spectral.GeometricSpectralBasis
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite simple bands of the actual geometric resolvent

Assume that the literal eigenspaces of `geometricResolvent g` have dimension
at most one on the exact closed band `[1/(N+2), 1-1/(N+2)]`. The principal
result enumerates all its eigenvalues in that band by distinct centers, with
actual smooth eigenfunctions of the original metric normalized in native L2(g).
Each center has an isolated positive spectral window inside `(0,1)`. One open
neighborhood of `g` in the original C-infinity metric topology preserves rank
one in all these native windows and captures every target-band eigenvalue in
exactly one window, including at the closed-band endpoints. The corresponding
fixed-L2 orthogonal projections are continuous at `g`.

Proof sketch: compactness makes the eigenvalues away from zero finite. Normalize
native eigenvectors and use the proved smooth geometric realization. Finiteness
away from half of each positive center supplies a scalar spectral gap, which is
shrunk to stay inside `(0,1)`. The two-sided gaps imply pairwise disjoint windows.
Transport the actual Hilbert eigenbases by precisely the volume-ratio isometry
chosen in `conjugatedGeometricResolvent`. Its proved operator-norm continuity
feeds the existing spectral-window stability and projection convergence results.
For exclusion, the complement of the closed band together with the selected
open windows is an open set containing the entire base spectrum. Native upper
hemicontinuity of the spectrum, pulled back through resolvent continuity, keeps
the nearby spectrum in that set. Intersect the finitely many neighborhoods and
extract an open metric neighborhood. The same argument covers an empty list and
the singleton band at `N = 0`.

The manifold, metric, Laplacian, Riemannian volume, spectral windows and metric
topology are the production constructions. Source: the finite spectral
preparation for Uhlenbeck's genericity theorem cited by Gu–Yau,
`critical-points.pdf`, p. 2, Theorem 1.2. Morse properties and spatial C2
regularity of nearby eigenfunctions are separate downstream results.
-/

public section

open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private lemma packet_conjugation_data
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : F ≃ₗᵢ[ℝ] E) (T : F →L[ℝ] F)
    (hTc : IsCompactOperator T) (hTs : T.IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℝ F) (a : ι → ℝ) (hb : ∀ i, T (b i) = a i • b i) :
    let S := (U : F →L[ℝ] E).comp (T.comp (U.symm : E →L[ℝ] F))
    IsCompactOperator S ∧ S.IsSymmetric ∧
      ∃ B : HilbertBasis ι ℝ E, ∀ i, S (B i) = a i • B i := by
  have hpre : IsCompactOperator (fun x : E ↦ T (U.symm x)) :=
    hTc.comp_clm (U.symm : E →L[ℝ] F)
  have hcompact : IsCompactOperator
      ((U : F →L[ℝ] E).comp (T.comp (U.symm : E →L[ℝ] F))) :=
    hpre.clm_comp (U : F →L[ℝ] E)
  have hsym := (LinearMap.isSymmetric_linearIsometryEquiv_conj_iff T.toLinearMap U).mpr hTs
  let B : HilbertBasis ι ℝ E := HilbertBasis.ofRepr (U.symm.trans b.repr)
  refine ⟨hcompact, hsym, B, fun i ↦ ?_⟩
  change U (T (U.symm (U (b i)))) = a i • U (b i)
  rw [U.symm_apply_apply, hb, map_smul]

private lemma packet_conjugated_data (g h : SmoothMetric M) :
    IsCompactOperator (conjugatedGeometricResolvent g h) ∧
    (conjugatedGeometricResolvent g h).IsSymmetric ∧
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume g))) (a : ι → ℝ),
      ∀ i, conjugatedGeometricResolvent g h (b i) = a i • b i := by
  let U := (exists_metricL2LinearIsometryEquiv g h).choose
  obtain ⟨ι, _, b, a, hb⟩ := exists_geometricResolvent_hilbertBasis h
  obtain ⟨hc, hs, B, hB⟩ := packet_conjugation_data U (geometricResolvent h)
    (isCompactOperator_geometricResolvent h) (geometricResolvent_isSymmetric h)
    b a (fun i ↦ (hb i).2.2)
  exact ⟨hc, hs, ι, B, a, hB⟩

private lemma packet_conjugated_eigenvalue (g h : SmoothMetric M) {ν : ℝ}
    (hν : Module.End.HasEigenvalue (geometricResolvent h).toLinearMap ν) :
    Module.End.HasEigenvalue (conjugatedGeometricResolvent g h).toLinearMap ν := by
  let U := (exists_metricL2LinearIsometryEquiv g h).choose
  obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := U x)
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    change U (geometricResolvent h (U.symm (U x))) = ν • U x
    have hx' : geometricResolvent h x = ν • x := hx.apply_eq_smul
    rw [U.symm_apply_apply, hx', map_smul]
  · exact fun hz ↦ hx.2 (U.injective (hz.trans (map_zero U).symm))

private lemma packet_spectral_gap (g : SmoothMetric M) {μ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) :
    ∃ r : ℝ, 0 < r ∧ 2 * r < μ ∧ μ + 2 * r < 1 ∧
      ∀ ν ∈ spectrum ℝ (geometricResolvent g), ν = μ ∨ 2 * r ≤ |ν - μ| := by
  let A := {ν : ℝ | Module.End.HasEigenvalue (geometricResolvent g).toLinearMap ν ∧
    μ / 2 ≤ |ν| ∧ ν ≠ μ}
  have hA : A.Finite :=
    (finite_geometricResolvent_eigenvalues_away_from_zero g (by positivity : 0 < μ / 2)).subset
      (fun _ hν ↦ ⟨hν.1, hν.2.1⟩)
  have hnot : μ ∉ A := fun h ↦ h.2.2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hA.isClosed.isOpen_compl.mem_nhds hnot)
  let r := min (μ / 8) (min ((1 - μ) / 4) (ε / 4))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by linarith) (by positivity))
  have hr₁ : r ≤ μ / 8 := min_le_left _ _
  have hr₂ : r ≤ (1 - μ) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₃ : r ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr, by linarith, by linarith, fun ν hν ↦ ?_⟩
  by_cases hEq : ν = μ
  · exact Or.inl hEq
  · right
    by_cases hνabs : μ / 2 ≤ |ν|
    · have hν0 : ν ≠ 0 := by
        intro hz
        rw [hz, abs_zero] at hνabs
        linarith
      have hνeig := ((isCompactOperator_geometricResolvent g).hasEigenvalue_iff_mem_spectrum hν0).mpr hν
      have hνA : ν ∈ A := ⟨hνeig, hνabs, hEq⟩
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

private lemma packet_normalized_eigenfunction (g : SmoothMetric M) {μ : ℝ}
    (hμ : 0 < μ) (heigen : Module.End.HasEigenvalue (geometricResolvent g).toLinearMap μ) :
    let _packetMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ u : C^∞⟮model, M; ℝ⟯,
      ‖h1ToL2 g (smoothToH1 g u)‖ = 1 ∧ IsEigenfunction (u : M → ℝ) (μ⁻¹ - 1) := by
  let _packetMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨x, hx⟩ := heigen.exists_hasEigenvector
  let f := ‖x‖⁻¹ • x
  have hf : ‖f‖ = 1 := norm_smul_inv_norm hx.2
  have hf0 : f ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hf
    exact zero_ne_one hf
  have hTf : geometricResolvent g f = μ • f := by
    have hx' : geometricResolvent g x = μ • x := hx.apply_eq_smul
    dsimp only [f]
    rw [map_smul, hx', smul_comm]
  obtain ⟨u, hu, he⟩ := exists_smooth_geometricResolvent_eigenfunction g μ hμ f hf0 hTf
  exact ⟨u, hu ▸ hf, he⟩

set_option maxHeartbeats 1500000 in
/-- A simple closed resolvent band admits finitely many normalized actual smooth
pairs and disjoint rank-one spectral windows stable on one metric neighborhood. -/
theorem exists_finite_simple_band_packet (g : SmoothMetric M) (N : ℕ)
    (hSimple : ∀ ν : ℝ, 1 / (N + 2 : ℝ) ≤ ν → ν ≤ 1 - 1 / (N + 2 : ℝ) →
      Module.finrank ℝ (Module.End.eigenspace (geometricResolvent g).toLinearMap ν) ≤ 1) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (n : ℕ) (μ r : Fin n → ℝ) (u : Fin n → C^∞⟮model, M; ℝ⟯)
      (V : Set (SmoothMetric M)),
      IsOpen V ∧ g ∈ V ∧ Function.Injective μ ∧
      (∀ j : Fin n,
        1 / (N + 2 : ℝ) ≤ μ j ∧ μ j ≤ 1 - 1 / (N + 2 : ℝ) ∧
        0 < r j ∧ 2 * r j < μ j ∧ μ j + 2 * r j < 1 ∧
        ‖h1ToL2 g (smoothToH1 g (u j))‖ = 1 ∧
        IsEigenfunction (u j : M → ℝ) ((μ j)⁻¹ - 1) ∧
        Module.finrank ℝ
          (Module.End.eigenspace (geometricResolvent g).toLinearMap (μ j)) = 1 ∧
        ∀ ν ∈ spectrum ℝ (geometricResolvent g),
          ν = μ j ∨ 2 * r j ≤ |ν - μ j|) ∧
      (∀ j k : Fin n, j ≠ k → r j + r k ≤ |μ j - μ k|) ∧
      (∀ ν : ℝ,
        (Module.End.HasEigenvalue (geometricResolvent g).toLinearMap ν ∧
          1 / (N + 2 : ℝ) ≤ ν ∧ ν ≤ 1 - 1 / (N + 2 : ℝ)) ↔
        ∃ j : Fin n, μ j = ν) ∧
      (∀ j : Fin n, ContinuousAt
        (fun h : SmoothMetric M ↦
          spectralWindowProjection (conjugatedGeometricResolvent g h) (μ j) (r j)) g) ∧
      (∀ h ∈ V,
        (∀ j : Fin n,
          FiniteDimensional ℝ
            (spectralWindow (conjugatedGeometricResolvent g h) (μ j) (r j)) ∧
          Module.finrank ℝ
            (spectralWindow (conjugatedGeometricResolvent g h) (μ j) (r j)) = 1) ∧
        ∀ ν : ℝ, 1 / (N + 2 : ℝ) ≤ ν → ν ≤ 1 - 1 / (N + 2 : ℝ) →
          Module.End.HasEigenvalue (geometricResolvent h).toLinearMap ν →
          ∃! j : Fin n, |ν - μ j| < r j) := by
  classical
  let _packetMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let l : ℝ := 1 / (N + 2 : ℝ)
  have hl : 0 < l := by dsimp only [l]; positivity
  let A := {ν : ℝ | Module.End.HasEigenvalue (geometricResolvent g).toLinearMap ν ∧
    l ≤ ν ∧ ν ≤ 1 - l}
  have hA : A.Finite := (finite_geometricResolvent_eigenvalues_away_from_zero g hl).subset
    (fun ν hν ↦ ⟨hν.1, hν.2.1.trans (le_abs_self ν)⟩)
  let _packetBandFintype : Fintype A := hA.fintype
  let n := Fintype.card A
  let e : Fin n ≃ A := (Fintype.equivFin A).symm
  let μ : Fin n → ℝ := fun j ↦ e j
  have hμinj : Function.Injective μ :=
    Subtype.val_injective.comp e.injective
  have heigen (j : Fin n) : Module.End.HasEigenvalue (geometricResolvent g).toLinearMap (μ j) :=
    (e j).property.1
  have hμlo (j : Fin n) : l ≤ μ j := (e j).property.2.1
  have hμhi (j : Fin n) : μ j ≤ 1 - l := (e j).property.2.2
  have hμpos (j : Fin n) : 0 < μ j := hl.trans_le (hμlo j)
  have hμone (j : Fin n) : μ j < 1 := by have := hμhi j; linarith
  choose r hr hrμ hr1 hgap using fun j ↦ packet_spectral_gap g (hμpos j) (hμone j)
  choose u hu he using fun j ↦ packet_normalized_eigenfunction g (hμpos j) (heigen j)
  have hdim (j : Fin n) :
      Module.finrank ℝ (Module.End.eigenspace (geometricResolvent g).toLinearMap (μ j)) = 1 := by
    let _packetEigenspace : FiniteDimensional ℝ
        (Module.End.eigenspace (geometricResolvent g).toLinearMap (μ j)) :=
      ContinuousLinearMap.finite_dimensional_eigenspace
        (isCompactOperator_geometricResolvent g) (μ j) (hμpos j).ne'
    have hpos : 0 < Module.finrank ℝ
        (Module.End.eigenspace (geometricResolvent g).toLinearMap (μ j)) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
        (Module.End.hasEigenvalue_iff.mp (heigen j)))
    exact Nat.le_antisymm (hSimple (μ j) (hμlo j) (hμhi j)) hpos
  have hspec (j : Fin n) : μ j ∈ spectrum ℝ (geometricResolvent g) :=
    ((isCompactOperator_geometricResolvent g).hasEigenvalue_iff_mem_spectrum (hμpos j).ne').mp
      (heigen j)
  have hsep (j k : Fin n) (hjk : j ≠ k) : r j + r k ≤ |μ j - μ k| := by
    have hjk' : μ j ≠ μ k := fun h ↦ hjk (hμinj h)
    have h₁ := (hgap j (μ k) (hspec k)).resolve_left hjk'.symm
    have h₂ := (hgap k (μ j) (hspec j)).resolve_left hjk'
    rw [abs_sub_comm (μ k) (μ j)] at h₁
    linarith
  have hcover (ν : ℝ) :
      (Module.End.HasEigenvalue (geometricResolvent g).toLinearMap ν ∧
        l ≤ ν ∧ ν ≤ 1 - l) ↔ ∃ j : Fin n, μ j = ν := by
    constructor
    · intro hν
      obtain ⟨j, hj⟩ := e.surjective ⟨ν, hν⟩
      exact ⟨j, congrArg Subtype.val hj⟩
    · rintro ⟨j, rfl⟩
      exact (e j).property
  obtain ⟨ι, _, b, a, hb⟩ := exists_geometricResolvent_hilbertBasis g
  have hbgap (j : Fin n) (i : ι) : a i = μ j ∨ 2 * r j ≤ |a i - μ j| := by
    apply hgap j (a i)
    apply ((isCompactOperator_geometricResolvent g).hasEigenvalue_iff_mem_spectrum
      (hb i).1.ne').mp
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (hb i).2.2, b.orthonormal.ne_zero i⟩
  have hSdata := packet_conjugated_data g
  choose κ c d hc using fun h ↦ (hSdata h).2.2
  have hlim : Tendsto (conjugatedGeometricResolvent g) (𝓝 g) (𝓝 (geometricResolvent g)) := by
    simpa only [conjugatedGeometricResolvent_self] using
      (continuousAt_conjugated_geometricResolvent g).tendsto
  have hproj (j : Fin n) : ContinuousAt
      (fun h ↦ spectralWindowProjection (conjugatedGeometricResolvent g h) (μ j) (r j)) g := by
    change Tendsto _ _ (𝓝 (spectralWindowProjection (conjugatedGeometricResolvent g g) _ _))
    rw [conjugatedGeometricResolvent_self]
    exact tendsto_spectralWindowProjection (geometricResolvent g) (conjugatedGeometricResolvent g)
      (isCompactOperator_geometricResolvent g) (fun h ↦ (hSdata h).1)
      (geometricResolvent_isSymmetric g) (fun h ↦ (hSdata h).2.1)
      b a (fun i ↦ (hb i).2.2) κ c d hc (hμpos j) (hr j) (hrμ j) (heigen j) (hbgap j) hlim
  let W : Set ℝ := (Icc l (1 - l))ᶜ ∪ ⋃ j : Fin n, Metric.ball (μ j) (r j)
  have hW : IsOpen W := isClosed_Icc.isOpen_compl.union (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)
  have hTW : spectrum ℝ (geometricResolvent g) ⊆ W := by
    intro ν hν
    by_cases hνband : ν ∈ Icc l (1 - l)
    · have hνpos : 0 < ν := hl.trans_le hνband.1
      have hνe := ((isCompactOperator_geometricResolvent g).hasEigenvalue_iff_mem_spectrum
        hνpos.ne').mpr hν
      obtain ⟨j, hj⟩ := (hcover ν).mp ⟨hνe, hνband⟩
      apply Or.inr
      apply mem_iUnion.mpr
      exact ⟨j, by simpa only [← hj, Metric.mem_ball, dist_self] using hr j⟩
    · exact Or.inl hνband
  have hupper := UpperHemicontinuous.forall_isOpen (upperHemicontinuous_spectrum ℝ
    (Lp ℝ 2 (riemannianVolume g) →L[ℝ] Lp ℝ 2 (riemannianVolume g)))
      (geometricResolvent g) W hW hTW
  have heventSpec : ∀ᶠ h in 𝓝 g, spectrum ℝ (conjugatedGeometricResolvent g h) ⊆ W :=
    hlim.eventually hupper
  have heventSmall : ∀ᶠ h in 𝓝 g, ∀ j : Fin n,
      ‖conjugatedGeometricResolvent g h - geometricResolvent g‖ < r j / 2 := by
    apply eventually_all.mpr
    intro j
    exact (tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually
      (gt_mem_nhds (by have := hr j; positivity))
  obtain ⟨V, hVsub, hVopen, hgV⟩ := mem_nhds_iff.mp (heventSpec.and heventSmall)
  refine ⟨n, μ, r, u, V, hVopen, hgV, hμinj, ?_, hsep, hcover, hproj, ?_⟩
  · intro j
    exact ⟨hμlo j, hμhi j, hr j, hrμ j, hr1 j, hu j, he j, hdim j, hgap j⟩
  · intro h hh
    obtain ⟨hSW, hsmall⟩ := hVsub hh
    constructor
    · intro j
      have hstab := spectralWindow_stability (geometricResolvent g) (conjugatedGeometricResolvent g h)
        (isCompactOperator_geometricResolvent g) (hSdata h).1
        (geometricResolvent_isSymmetric g) (hSdata h).2.1
        b a (fun i ↦ (hb i).2.2) (c h) (d h) (hc h)
        (hμpos j) (hr j) (hrμ j) (heigen j) (hbgap j) (hsmall j)
      exact ⟨hstab.1, hstab.2.2.1.trans (hdim j)⟩
    · intro ν hνlo hνhi hνe
      have hνpos : 0 < ν := hl.trans_le hνlo
      have hνs : ν ∈ spectrum ℝ (conjugatedGeometricResolvent g h) :=
        ((hSdata h).1.hasEigenvalue_iff_mem_spectrum hνpos.ne').mp
          (packet_conjugated_eigenvalue g h hνe)
      have hνW := hSW hνs
      have hνunion : ν ∈ ⋃ j : Fin n, Metric.ball (μ j) (r j) :=
        hνW.resolve_left (fun hnot ↦ hnot ⟨hνlo, hνhi⟩)
      obtain ⟨j, hj⟩ := mem_iUnion.mp hνunion
      have hj' : |ν - μ j| < r j := by simpa only [Metric.mem_ball, Real.dist_eq] using hj
      refine ⟨j, hj', ?_⟩
      intro k hk
      by_contra hkj
      have hdisjoint := hsep k j hkj
      have htri := abs_sub_le (μ k) ν (μ j)
      rw [abs_sub_comm (μ k) ν] at htri
      linarith

end CriticalPoint
