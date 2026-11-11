module

public import CriticalPoint.Spectral.SimpleEigenbranch
public import CriticalPoint.Analysis.ConformalParametricRegularity
public import CriticalPoint.Spectral.ConformalResolventDerivative
public import CriticalPoint.Spectral.SmoothGeometricEigenfunctions
import CriticalPoint.Geometry.LaplacianLinearity
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Actual finite-parameter conformal eigenbranches

A normalized smooth eigenfunction with a simple positive eigenvalue on a compact
Hausdorff smooth Borel surface extends along any finite collection of smooth
conformal directions to a local eigenbranch. The eigenvalues and original-volume
L² classes are C² in the Euclidean parameters, and the eigenfunctions are jointly
C² in the parameters and every actual spatial chart. Each slice is smooth and
satisfies the Laplace equation for the exact metric
`expConformalMetric g (∑ i, t i • φ i) ... 1`.

The native compact geometric resolvent has a gap around its nonzero eigenvalue,
including in its full real spectrum. Finite-parameter operator-norm regularity
and the simple Hilbert eigenbranch theorem first give a C² branch for the
conjugated resolvent. Its actual conformal L² isometry and elliptic regularity
produce smooth representatives. Multiplication by `exp(-∑ i, t i * φ i)`
identifies their original-volume L² classes and preserves C² dependence.
We restrict to positive overlap with the initial eigenfunction and divide by
the original-volume norm. Thus the normalization uses the fixed original
Riemannian measure, as required by the subsequent orthogonal-response identity.

Finally `contDiffOn_conformal_eigenfamily` supplies the quantitative elliptic
upgrade from native L² dependence and the genuine eigen-equation to joint
chart C². The manifold, Levi-Civita Laplacians, metrics and Riemannian volumes
are unchanged. This is the local analytic input to Uhlenbeck's Theorem 8
(1976, pp. 1075–1076), cited in Gu–Yau, `critical-points.pdf`, p. 2, for generic
Morse eigenfunctions and regular zero values. The derivative-response identity
and the finite-band density assembly are separate consumers.
-/

public section

open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private theorem conjugate_identity (g h : SmoothMetric M) (hh : h = g)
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
  exact (hId _).symm.trans (U.apply_symm_apply f)

private theorem fixed_zero_function (g : SmoothMetric M) :
    fixedConformalGeometricResolvent g 0 1 = geometricResolvent g := by
  let φ : C^∞⟮model, M; ℝ⟯ := 0
  let h := expConformalMetric g φ φ.contMDiff 1
  let U := (exists_conformalL2LinearIsometryEquiv g (fun x ↦ Real.exp (2 * 1 * φ x))
    (expConformalFactor_contMDiff φ φ.contMDiff 1)
    (fun x ↦ Real.exp_pos (2 * 1 * φ x))).choose
  have hh : h = g := by
    cases g
    simp [h, φ, expConformalMetric, conformalMetric]
  apply conjugate_identity g h hh U
  intro f
  have hf := (exists_conformalL2LinearIsometryEquiv g (fun x ↦ Real.exp (2 * 1 * φ x))
    (expConformalFactor_contMDiff φ φ.contMDiff 1)
    (fun x ↦ Real.exp_pos (2 * 1 * φ x))).choose_spec.1 f
  change (U f : M → ℝ) =ᵐ[riemannianVolume g]
    (fun x ↦ Real.sqrt (Real.exp (2 * 1 * φ x)) * f x) at hf
  filter_upwards [hf] with x hx
  exact hx.trans (by simp [φ])

private theorem fixed_symmetric (g : SmoothMetric M) (φ : C^∞⟮model, M; ℝ⟯) (t : ℝ) :
    (fixedConformalGeometricResolvent g φ t).IsSymmetric := by
  let h := expConformalMetric g φ φ.contMDiff t
  let U := (exists_conformalL2LinearIsometryEquiv g (fun x ↦ Real.exp (2 * t * φ x))
    (expConformalFactor_contMDiff φ φ.contMDiff t)
    (fun x ↦ Real.exp_pos (2 * t * φ x))).choose
  exact (LinearMap.isSymmetric_linearIsometryEquiv_conj_iff
    (geometricResolvent h).toLinearMap U).mpr (geometricResolvent_isSymmetric h)

private theorem geometric_spectrum_gap (g : SmoothMetric M) (μ : ℝ) (hμ : 0 < μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν ∈ spectrum ℝ (geometricResolvent g),
      ν = μ ∨ δ ≤ |ν - μ| := by
  let A := {ν : ℝ | Module.End.HasEigenvalue (geometricResolvent g).toLinearMap ν ∧
    μ / 2 ≤ |ν| ∧ ν ≠ μ}
  have hA : A.Finite :=
    (finite_geometricResolvent_eigenvalues_away_from_zero g
      (by positivity : 0 < μ / 2)).subset (fun _ hν ↦ ⟨hν.1, hν.2.1⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hA.isClosed.isOpen_compl.mem_nhds (show μ ∉ A from fun h ↦ h.2.2 rfl))
  refine ⟨min (μ / 2) ε, lt_min (by positivity) hε, ?_⟩
  intro ν hν
  by_cases heq : ν = μ
  · exact Or.inl heq
  right
  by_cases hbig : μ / 2 ≤ |ν|
  · have hνne : ν ≠ 0 := by
      intro hz
      simp only [hz, abs_zero] at hbig
      linarith
    have hνe := ((isCompactOperator_geometricResolvent g).hasEigenvalue_iff_mem_spectrum
      hνne).mpr hν
    have hdist : ε ≤ |ν - μ| := by
      by_contra hn
      have hin : ν ∈ Metric.ball μ ε := by
        simpa only [Metric.mem_ball, Real.dist_eq] using lt_of_not_ge hn
      exact hball hin ⟨hνe, hbig, heq⟩
    exact (min_le_right _ _).trans hdist
  · have htri : μ ≤ |ν| + |ν - μ| := by
      have h := abs_sub_le μ ν 0
      simpa only [sub_zero, abs_of_pos hμ, abs_sub_comm μ ν, add_comm] using h
    exact (min_le_left _ _).trans (by linarith)

/-- Construct the Hilbert branch from the actual resolvent and its simple
positive eigenvalue, deriving all spectral and operator-regularity inputs. -/
private theorem exists_conformal_hilbert_branch (g : SmoothMetric M) (n : ℕ)
    (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (lam : ℝ) (hlam : 0 < lam) (u : C^∞⟮model, M; ℝ⟯)
    (heigen : letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      IsEigenfunction (u : M → ℝ) lam)
    (hnorm : ‖h1ToL2 g (smoothToH1 g u)‖ = 1)
    (hsimple : Module.finrank ℝ
      (Module.End.eigenspace (geometricResolvent g).toLinearMap (lam + 1)⁻¹) ≤ 1) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (e : EuclideanSpace ℝ (Fin n) → ℝ)
      (v : EuclideanSpace ℝ (Fin n) → Lp ℝ 2 (riemannianVolume g)),
      IsOpen Ω ∧ 0 ∈ Ω ∧ ContDiffOn ℝ 2 e Ω ∧ ContDiffOn ℝ 2 v Ω ∧
      e 0 = (lam + 1)⁻¹ ∧ v 0 = h1ToL2 g (smoothToH1 g u) ∧
      ∀ t ∈ Ω, 0 < e t ∧ e t < 1 ∧
        fixedConformalGeometricResolvent g (∑ i, t i • φ i) 1 (v t) = e t • v t ∧
        ‖v t‖ = 1 ∧ 0 < inner ℝ (h1ToL2 g (smoothToH1 g u)) (v t) := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := Lp ℝ 2 (riemannianVolume g)
  let T : EuclideanSpace ℝ (Fin n) → E →L[ℝ] E := fun t ↦
    fixedConformalGeometricResolvent g (∑ i, t i • φ i) 1
  let U : E := h1ToL2 g (smoothToH1 g u)
  let μ := (lam + 1)⁻¹
  have hμ : 0 < μ := inv_pos.mpr (by linarith)
  have hμlt : μ < 1 := by
    exact (inv_lt_one₀ (by linarith : 0 < lam + 1)).mpr (by linarith)
  have hT0 : T 0 = geometricResolvent g := by
    simp only [T, PiLp.zero_apply, zero_smul, Finset.sum_const_zero]
    exact fixed_zero_function g
  have hU0 : U ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  have he : geometricResolvent g U = μ • U := by
    apply (geometricResolvent_eigenvector_iff_smooth_eigenfunction g μ hμ U hU0).mpr
    refine ⟨u, rfl, ?_⟩
    have hlamValue : μ⁻¹ - 1 = lam := by simp [μ]
    rwa [hlamValue]
  let F := Module.End.eigenspace (geometricResolvent g).toLinearMap μ
  let : FiniteDimensional ℝ F := ContinuousLinearMap.finite_dimensional_eigenspace
    (isCompactOperator_geometricResolvent g) μ (ne_of_gt hμ)
  have hspan : F = Submodule.span ℝ {U} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Module.End.mem_eigenspace_iff.mpr he)))
    rw [finrank_span_singleton hU0]
    exact hsimple
  obtain ⟨Ω, e, v, hΩ, hzero, hec, hvc, he0, hv0, hbranch⟩ :=
    exists_contDiff_simple_eigenbranch T
      (contDiffAt_fixedConformalGeometricResolvent_finite g n φ)
      (fun t ↦ fixed_symmetric g (∑ i, t i • φ i) 1) μ U hnorm
      (by rw [hT0]; exact he) (by rw [hT0]; exact hspan)
      (by rw [hT0]; exact geometric_spectrum_gap g μ hμ)
  have heca : ContinuousOn e Ω := hec.continuousOn
  -- Keep positive Laplacian eigenvalues by restricting resolvent eigenvalues to (0, 1).
  let Ω' := Ω ∩ e ⁻¹' Set.Ioo 0 1
  have hΩ' : IsOpen Ω' := heca.isOpen_inter_preimage hΩ isOpen_Ioo
  have hzero' : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω' := by
    exact ⟨hzero, by change 0 < e 0 ∧ e 0 < 1; rw [he0]; exact ⟨hμ, hμlt⟩⟩
  refine ⟨Ω', e, v, hΩ', hzero', hec.mono inter_subset_left,
    hvc.mono inter_subset_left, he0, hv0, ?_⟩
  intro t ht
  exact ⟨ht.2.1, ht.2.2, hbranch t ht.1⟩

/-- Each vector of the transported eigenspace has an actual smooth eigenfunction
representative, with the exact fixed-volume unweighting law. -/
private theorem exists_smooth_conformal_representative (g : SmoothMetric M)
    (φ : C^∞⟮model, M; ℝ⟯) (t μ : ℝ) (hμ : 0 < μ)
    (f : Lp ℝ 2 (riemannianVolume g)) (hf : f ≠ 0)
    (heigen : fixedConformalGeometricResolvent g φ t f = μ • f) :
    let h := expConformalMetric g φ φ.contMDiff t
    ∃ w : C^∞⟮model, M; ℝ⟯,
      (letI _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨h.toRiemannianMetric⟩;
        IsEigenfunction (w : M → ℝ) (μ⁻¹ - 1)) ∧
      ‖h1ToL2 h (smoothToH1 h w)‖ = ‖f‖ ∧
      h1ToL2 g (smoothToH1 g w) =
        continuousL2Multiplier (riemannianVolume g)
          ⟨fun x ↦ Real.exp (-(t * φ x)),
            Real.continuous_exp.comp (continuous_const.mul φ.contMDiff.continuous).neg⟩ f := by
  let h := expConformalMetric g φ φ.contMDiff t
  let ρ : M → ℝ := fun x ↦ Real.exp (2 * t * φ x)
  let hρ := expConformalFactor_contMDiff φ φ.contMDiff t
  let hρpos := fun x ↦ Real.exp_pos (2 * t * φ x)
  let U : Lp ℝ 2 (riemannianVolume h) ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume g) :=
    (exists_conformalL2LinearIsometryEquiv g ρ hρ hρpos).choose
  have hactual : geometricResolvent h (U.symm f) = μ • U.symm f := by
    apply U.injective
    rw [map_smul, U.apply_symm_apply]
    exact heigen
  have hnonzero : U.symm f ≠ 0 := by
    intro hz
    apply hf
    rw [← U.apply_symm_apply f, hz, map_zero]
  obtain ⟨w, hw, hweigen⟩ :=
    exists_smooth_geometricResolvent_eigenfunction h μ hμ (U.symm f) hnonzero hactual
  have hac : riemannianVolume g ≪ riemannianVolume h := by
    change riemannianVolume g ≪ riemannianVolume (conformalMetric g ρ hρ hρpos)
    rw [riemannianVolume_conformalMetric]
    exact withDensity_absolutelyContinuous' hρ.continuous.measurable.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hρpos x)).ne')
  have hrep : (f : M → ℝ) =ᵐ[riemannianVolume g]
      fun x ↦ Real.exp (t * φ x) * w x := by
    have hforward := (exists_conformalL2LinearIsometryEquiv g ρ hρ hρpos).choose_spec.1
      (h1ToL2 h (smoothToH1 h w))
    change (U (h1ToL2 h (smoothToH1 h w)) : M → ℝ) =ᵐ[riemannianVolume g]
      (fun x ↦ Real.sqrt (ρ x) * (h1ToL2 h (smoothToH1 h w)) x) at hforward
    rw [hw, U.apply_symm_apply] at hforward
    have hwae : (U.symm f : M → ℝ) =ᵐ[riemannianVolume g] w := by
      rw [← hw]
      exact hac.ae_eq (h1ToL2_coeFn h w)
    filter_upwards [hforward, hwae] with x hx hxw
    rw [hx, hxw]
    congr 1
    change Real.sqrt (Real.exp (2 * t * φ x)) = Real.exp (t * φ x)
    rw [← Real.exp_half]
    congr 1
    ring
  refine ⟨w, hweigen, by rw [hw]; exact U.symm.norm_map f, ?_⟩
  apply Lp.ext
  filter_upwards [h1ToL2_coeFn g w, hrep,
    continuousL2Multiplier_ae (riemannianVolume g)
      ⟨fun x ↦ Real.exp (-(t * φ x)),
        Real.continuous_exp.comp (continuous_const.mul φ.contMDiff.continuous).neg⟩ f]
    with x hx hxrep hxmul
  rw [hx, hxmul, hxrep]
  change w x = Real.exp (-(t * φ x)) * (Real.exp (t * φ x) * w x)
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private def branchConformalLinear (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] C(M, ℝ) :=
  ∑ i, (EuclideanSpace.proj i).smulRight
    (⟨φ i, (φ i).contMDiff.continuous⟩ : C(M, ℝ))

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private lemma branchConformalLinear_apply (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (t : EuclideanSpace ℝ (Fin n)) (x : M) :
    branchConformalLinear n φ t x = (∑ i, t i • φ i) x := by
  change _ = (ContMDiffMap.coeFnAddMonoidHom (∑ i, t i • φ i)) x
  rw [map_sum]
  simp [branchConformalLinear, ContMDiffMap.coeFnAddMonoidHom]

private def branchUnweight (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (t : EuclideanSpace ℝ (Fin n)) : C(M, ℝ) :=
  NormedSpace.exp (-branchConformalLinear n φ t)

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private lemma branchUnweight_apply (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (t : EuclideanSpace ℝ (Fin n)) (x : M) :
    branchUnweight n φ t x = Real.exp (-(∑ i, t i • φ i) x) := by
  have h := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
    (continuous_eval_const x) (-branchConformalLinear n φ t)
  simpa only [branchUnweight, ContinuousMap.evalAlgHom_apply, Real.exp_eq_exp_ℝ,
    ContinuousMap.neg_apply, branchConformalLinear_apply] using h

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private lemma contDiff_branchUnweight (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯) :
    ContDiff ℝ 2 (branchUnweight n φ) := by
  have he : ContDiff ℝ 2 (NormedSpace.exp : C(M, ℝ) → C(M, ℝ)) :=
    AnalyticOnNhd.contDiff (fun x _ ↦ NormedSpace.exp_analytic (𝕂 := ℝ) x)
  exact he.comp (branchConformalLinear n φ).contDiff.neg

private theorem branch_smoothL2_injective (g : SmoothMetric M) :
    Function.Injective (fun u : C^∞⟮model, M; ℝ⟯ ↦ h1ToL2 g (smoothToH1 g u)) := by
  intro u v h
  change h1ToL2 g (smoothToH1 g u) = h1ToL2 g (smoothToH1 g v) at h
  have hu := h1ToL2_coeFn g u
  have hv := h1ToL2_coeFn g v
  rw [h] at hu
  apply Subtype.ext
  exact (riemannianVolume g).eq_of_ae_eq (hu.symm.trans hv)
    u.contMDiff.continuous v.contMDiff.continuous

private theorem branch_smoothL2_inner (g : SmoothMetric M)
    (u v : C^∞⟮model, M; ℝ⟯) :
    inner ℝ (h1ToL2 g (smoothToH1 g u)) (h1ToL2 g (smoothToH1 g v)) =
      ∫ x, u x * v x ∂riemannianVolume g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h1ToL2_coeFn g u, h1ToL2_coeFn g v] with x hu hv
  simp only [hu, hv, Real.inner_apply]

/-- A simple positive eigenpair extends under finite smooth conformal perturbations
to actual smooth eigenfunctions jointly C² in parameters and every spatial chart.
The eigenfunctions have unit norm in the original Riemannian volume. -/
theorem exists_C2_conformal_eigenbranch (g : SmoothMetric M) (n : ℕ)
    (φ : Fin n → C^∞⟮model, M; ℝ⟯) (lam : ℝ) (u : C^∞⟮model, M; ℝ⟯)
    (hlam : 0 < lam)
    (heigen : letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      IsEigenfunction (u : M → ℝ) lam)
    (hnorm : ‖h1ToL2 g (smoothToH1 g u)‖ = 1)
    (hsimple : Module.finrank ℝ
      (Module.End.eigenspace (geometricResolvent g).toLinearMap (lam + 1)⁻¹) ≤ 1) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (e : EuclideanSpace ℝ (Fin n) → ℝ)
      (U : EuclideanSpace ℝ (Fin n) → C^∞⟮model, M; ℝ⟯),
      IsOpen Ω ∧ 0 ∈ Ω ∧ ContDiffOn ℝ 2 e Ω ∧
      ContDiffOn ℝ 2 (fun t ↦ h1ToL2 g (smoothToH1 g (U t))) Ω ∧
      e 0 = lam ∧ U 0 = u ∧
      (∀ t ∈ Ω, 0 < e t ∧
        (let Φ : C^∞⟮model, M; ℝ⟯ := ∑ i, t i • φ i
         let _metricT : RiemannianBundle (TangentSpace model : M → Type _) :=
           ⟨(expConformalMetric g Φ Φ.contMDiff 1).toRiemannianMetric⟩
         IsEigenfunction (U t : M → ℝ) (e t)) ∧
        ‖h1ToL2 g (smoothToH1 g (U t))‖ = 1 ∧
        0 < ∫ x, U t x * u x ∂riemannianVolume g) ∧
      ∀ p : M, ContDiffOn ℝ 2
        (fun q : EuclideanSpace ℝ (Fin n) × Plane ↦
          U q.1 ((extChartAt model p).symm q.2))
        (Ω ×ˢ (extChartAt model p).target) := by
  classical
  obtain ⟨Ω, μ, v, hΩ, hzero, hμ, hv, hμ0, hv0, hbranch⟩ :=
    exists_conformal_hilbert_branch g n φ lam hlam u heigen hnorm hsimple
  let J := (h1ToL2 g).toLinearMap.comp (smoothToH1 g)
  change ‖J u‖ = 1 at hnorm
  -- Undo the conformal L² isometry before choosing the fixed-volume normalization.
  let w : EuclideanSpace ℝ (Fin n) → Lp ℝ 2 (riemannianVolume g) :=
    fun t ↦ continuousL2Multiplier (riemannianVolume g) (branchUnweight n φ t) (v t)
  have hw : ContDiffOn ℝ 2 w Ω :=
    ((continuousL2MultiplierCLM (riemannianVolume g)).contDiff.comp
      (contDiff_branchUnweight n φ)).contDiffOn.clm_apply hv
  have hw0 : w 0 = J u := by
    simp only [w, branchUnweight, map_zero, neg_zero, NormedSpace.exp_zero, map_one]
    exact hv0
  have hex : ∀ t : EuclideanSpace ℝ (Fin n), ∃ W : C^∞⟮model, M; ℝ⟯,
      t ∈ Ω →
        (let Φ : C^∞⟮model, M; ℝ⟯ := ∑ i, t i • φ i
         let _metricT : RiemannianBundle (TangentSpace model : M → Type _) :=
           ⟨(expConformalMetric g Φ Φ.contMDiff 1).toRiemannianMetric⟩
         IsEigenfunction (W : M → ℝ) ((μ t)⁻¹ - 1)) ∧ J W = w t := by
    intro t
    by_cases ht : t ∈ Ω
    · have hb := hbranch t ht
      obtain ⟨W, hWe, _, hW⟩ := exists_smooth_conformal_representative
        g (∑ i, t i • φ i) 1 (μ t) hb.1 (v t)
        (norm_ne_zero_iff.mp (by rw [hb.2.2.2.1]; norm_num)) hb.2.2.1
      refine ⟨W, fun _ ↦ ⟨hWe, ?_⟩⟩
      change h1ToL2 g (smoothToH1 g W) = _
      rw [hW]
      congr 2
      ext x
      simp only [ContinuousMap.coe_mk, branchUnweight_apply, one_mul]
    · exact ⟨0, fun ht' ↦ (ht ht').elim⟩
  choose W hW using hex
  have hW0 : W 0 = u := branch_smoothL2_injective g ((hW 0 hzero).2.trans hw0)
  -- Positive overlap gives a neighborhood where the original-volume norm is nonzero.
  let Ω' := Ω ∩ (fun t ↦ inner ℝ (w t) (J u)) ⁻¹' Set.Ioi 0
  have hΩ' : IsOpen Ω' :=
    (hw.continuousOn.inner continuousOn_const).isOpen_inter_preimage hΩ isOpen_Ioi
  have hzero' : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω' := by
    refine ⟨hzero, ?_⟩
    change 0 < inner ℝ (w 0) (J u)
    rw [hw0, real_inner_self_eq_norm_sq, hnorm]
    norm_num
  have hnonzero : ∀ t ∈ Ω', w t ≠ 0 := by
    intro t ht hz
    have hpos : 0 < inner ℝ (w t) (J u) := ht.2
    simp only [hz, inner_zero_left, lt_self_iff_false] at hpos
  let c : EuclideanSpace ℝ (Fin n) → ℝ := fun t ↦ ‖w t‖⁻¹
  have hc : ContDiffOn ℝ 2 c Ω' :=
    ((hw.mono inter_subset_left).norm ℝ hnonzero).inv
      (fun t ht ↦ norm_ne_zero_iff.mpr (hnonzero t ht))
  have hcpos (t) (ht : t ∈ Ω') : 0 < c t :=
    inv_pos.mpr (norm_pos_iff.mpr (hnonzero t ht))
  let U : EuclideanSpace ℝ (Fin n) → C^∞⟮model, M; ℝ⟯ :=
    fun t ↦ c t • W t
  have hJU (t) (ht : t ∈ Ω') : J (U t) = c t • w t := by
    dsimp only [U]
    rw [map_smul, (hW t ht.1).2]
  have hU : ContDiffOn ℝ 2 (fun t ↦ J (U t)) Ω' :=
    (hc.smul (hw.mono inter_subset_left)).congr (fun t ht ↦ hJU t ht)
  let e : EuclideanSpace ℝ (Fin n) → ℝ := fun t ↦ (μ t)⁻¹ - 1
  have he : ContDiffOn ℝ 2 e Ω' :=
    ((hμ.mono inter_subset_left).inv
      (fun t ht ↦ (hbranch t ht.1).1.ne')).sub contDiffOn_const
  have he0 : e 0 = lam := by simp only [e, hμ0, inv_inv, add_sub_cancel_right]
  have hU0 : U 0 = u := by
    simp only [U, c, hw0, hnorm, inv_one, one_smul, hW0]
  have hproperties : ∀ t ∈ Ω', 0 < e t ∧
      (let Φ : C^∞⟮model, M; ℝ⟯ := ∑ i, t i • φ i
       let _metricT : RiemannianBundle (TangentSpace model : M → Type _) :=
         ⟨(expConformalMetric g Φ Φ.contMDiff 1).toRiemannianMetric⟩
       IsEigenfunction (U t : M → ℝ) (e t)) ∧
      ‖J (U t)‖ = 1 ∧ 0 < ∫ x, U t x * u x ∂riemannianVolume g := by
    intro t ht
    have hunit : ‖J (U t)‖ = 1 := by
      rw [hJU t ht, norm_smul, Real.norm_eq_abs, abs_of_pos (hcpos t ht)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnonzero t ht))
    refine ⟨sub_pos.mpr ((one_lt_inv₀ (hbranch t ht.1).1).mpr
      (hbranch t ht.1).2.1), ?_, hunit, ?_⟩
    · let Φ : C^∞⟮model, M; ℝ⟯ := ∑ i, t i • φ i
      let _metricT : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(expConformalMetric g Φ Φ.contMDiff 1).toRiemannianMetric⟩
      have hWe := (hW t ht.1).1
      refine ⟨(U t).contMDiff, ?_, ?_⟩
      · intro hz
        have hz' : U t = 0 := Subtype.ext hz
        have hbad := hunit
        rw [hz', map_zero, norm_zero] at hbad
        norm_num at hbad
      · intro x
        have hlin := laplacian_linearCombination (W t) (W t)
          (W t).contMDiff (W t).contMDiff (c t) 0 x
        simp only [zero_mul, add_zero] at hlin
        change -laplacian (fun y ↦ c t * W t y) x = e t * (c t * W t x)
        rw [hlin, neg_mul_eq_mul_neg, hWe.2.2 x]
        ring
    · rw [← branch_smoothL2_inner g]
      change 0 < inner ℝ (J (U t)) (J u)
      rw [hJU t ht, real_inner_smul_left]
      exact mul_pos (hcpos t ht) ht.2
  refine ⟨Ω', e, U, hΩ', hzero', he, hU, he0, hU0, hproperties, ?_⟩
  -- The joint chart statement follows from the proved parametric elliptic upgrade.
  exact (contDiffOn_conformal_eigenfamily g n φ Ω' e U hΩ' he hU
    (fun t ht ↦ (hproperties t ht).2.1.2.2)).1

end CriticalPoint
