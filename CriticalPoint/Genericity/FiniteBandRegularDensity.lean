module

public import CriticalPoint.Genericity.FiniteBandRegular
import CriticalPoint.Genericity.FiniteBandSpectralDensity
import CriticalPoint.Spectral.FiniteSimpleBandPacket
import CriticalPoint.Spectral.ConformalEigenbranch
import CriticalPoint.Spectral.ConformalEigenbranchDerivative
import CriticalPoint.Genericity.ConformalFirstJet
import CriticalPoint.Geometry.FiniteJetSpanning
import CriticalPoint.Geometry.FiniteConformalMetricTopology
import CriticalPoint.Analysis.ParametricMorseRegular
import CriticalPoint.Geometry.MorseMetricInvariance
import CriticalPoint.Geometry.ScalarRegularityInvariance
import Mathlib.Tactic

/-!
# Density of finite bands of regular eigenfunctions

On a compact connected Hausdorff smooth Borel surface, the metrics satisfying
`MetricHasSimpleRegularBand g N` are dense in the actual C-infinity metric
topology. This is the shared condition of simplicity on the exact closed
resolvent band `[1/(N+2), 1-1/(N+2)]` and Morse/regular-zero properties for every
actual nonzero smooth eigenfunction whose positive eigenvalue corresponds to
a resolvent value in that band.

Inside an arbitrary open metric set, simple-spectrum density supplies a base
metric and the finite simple-band packet supplies normalized eigenfunctions
and stable rank-one spectral windows. The smooth orthogonal conformal responses
are onto at every first jet. Compactness selects one finite direction list
working separately for every branch and every point. Actual conformal
C2 eigenbranches, normalized in the original Riemannian volume, have precisely
these parameter responses by the variation theorem and response uniqueness.
Transport through the actual tangent trivialization gives the chart derivative
rank hypotheses of the finite-family parameter theorem.

That theorem supplies one full-measure parameter neighborhood where all
branches are simultaneously Morse and regular at zero. Continuity in the
C-infinity metric topology and continuity of all branch eigenvalues allow one
common parameter in the original open metric set, with every branch still in
its spectral window. The packet excludes entrants even at the band endpoints.
Native volume isometries embed eigenspaces into rank-one windows; full support
identifies smooth functions from their L2 classes. Metric independence of Morse
nondegeneracy and nonzero scalar invariance then give the shared band condition
for every eigenfunction, with no normalization premise in the conclusion.

All metrics, Levi-Civita operators, volumes and topologies are the production
constructions. This is the density input to the residual regular-eigenfunction
assembly of Uhlenbeck's Theorem 8, cited in Gu–Yau, `critical-points.pdf`, p. 2,
Theorem 1.2. The spectral transfer follows `FiniteBandRegularOpen`; the chart
calculation follows `FiniteJetSpanning` and `ParametricMorseRegular`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private lemma band_smooth_L2_injective (g : SmoothMetric M) :
    Function.Injective (fun u : C^∞⟮model, M; ℝ⟯ ↦ h1ToL2 g (smoothToH1 g u)) := by
  intro u v h
  change h1ToL2 g (smoothToH1 g u) = h1ToL2 g (smoothToH1 g v) at h
  have hu := h1ToL2_coeFn g u
  have hv := h1ToL2_coeFn g v
  rw [h] at hu
  apply Subtype.ext
  exact (riemannianVolume g).eq_of_ae_eq (hu.symm.trans hv)
    u.contMDiff.continuous v.contMDiff.continuous

private lemma band_smooth_eigenvector (g : SmoothMetric M) (μ : ℝ) (hμ : 0 < μ)
    (u : C^∞⟮model, M; ℝ⟯)
    (he : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction (u : M → ℝ) (μ⁻¹ - 1)) :
    geometricResolvent g (h1ToL2 g (smoothToH1 g u)) =
      μ • h1ToL2 g (smoothToH1 g u) := by
  have hf0 : h1ToL2 g (smoothToH1 g u) ≠ 0 := by
    intro hz
    have hu0 : u = 0 := band_smooth_L2_injective g (by simpa only [map_zero] using hz)
    exact he.2.1 (congrArg (fun v : C^∞⟮model, M; ℝ⟯ ↦ (v : M → ℝ)) hu0)
  exact (geometricResolvent_eigenvector_iff_smooth_eigenfunction g μ hμ _ hf0).mpr
    ⟨u, rfl, he⟩

private lemma band_transported_eigen_mem_window (g h : SmoothMetric M)
    {ν μ r : ℝ} (hnear : |ν - μ| < r)
    {f : Lp ℝ 2 (riemannianVolume h)} (he : geometricResolvent h f = ν • f) :
    (exists_metricL2LinearIsometryEquiv g h).choose f ∈
      spectralWindow (conjugatedGeometricResolvent g h) μ r := by
  let e := (exists_metricL2LinearIsometryEquiv g h).choose
  apply Submodule.le_topologicalClosure
  apply Submodule.mem_iSup_of_mem ⟨ν, hnear⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change e (geometricResolvent h (e.symm (e f))) = ν • e f
  rw [e.symm_apply_apply, he, map_smul]

private lemma band_eigenspace_finrank (g h : SmoothMetric M)
    {ν μ r : ℝ} (hnear : |ν - μ| < r)
    (hfinite : FiniteDimensional ℝ
      (spectralWindow (conjugatedGeometricResolvent g h) μ r))
    (hdim : Module.finrank ℝ
      (spectralWindow (conjugatedGeometricResolvent g h) μ r) = 1) :
    Module.finrank ℝ (Module.End.eigenspace (geometricResolvent h).toLinearMap ν) ≤ 1 := by
  let := hfinite
  let e := (exists_metricL2LinearIsometryEquiv g h).choose
  let L : Module.End.eigenspace (geometricResolvent h).toLinearMap ν →ₗ[ℝ]
      spectralWindow (conjugatedGeometricResolvent g h) μ r :=
    LinearMap.codRestrict _
      (e.toLinearEquiv.toLinearMap.comp
        (Module.End.eigenspace (geometricResolvent h).toLinearMap ν).subtype)
      (fun f ↦ band_transported_eigen_mem_window g h hnear
        (Module.End.mem_eigenspace_iff.mp f.property))
  have hinj : Function.Injective L := by
    intro x y hxy
    apply Subtype.ext
    exact e.injective (congrArg Subtype.val hxy)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [hdim] at hle

private lemma band_smul_of_window (g h : SmoothMetric M) {μ r : ℝ}
    (hdim : Module.finrank ℝ
      (spectralWindow (conjugatedGeometricResolvent g h) μ r) = 1)
    (u v : C^∞⟮model, M; ℝ⟯) (hu : (u : M → ℝ) ≠ 0)
    (hv : (v : M → ℝ) ≠ 0)
    (humem : (exists_metricL2LinearIsometryEquiv g h).choose
      (h1ToL2 h (smoothToH1 h u)) ∈
        spectralWindow (conjugatedGeometricResolvent g h) μ r)
    (hvmem : (exists_metricL2LinearIsometryEquiv g h).choose
      (h1ToL2 h (smoothToH1 h v)) ∈
        spectralWindow (conjugatedGeometricResolvent g h) μ r) :
    ∃ c : ℝ, c ≠ 0 ∧ (v : M → ℝ) = fun x ↦ c * u x := by
  let e := (exists_metricL2LinearIsometryEquiv g h).choose
  have hu0 : e (h1ToL2 h (smoothToH1 h u)) ≠ 0 := by
    intro hz
    have hf : h1ToL2 h (smoothToH1 h u) = 0 := e.injective (by simpa using hz)
    have hu' : u = 0 := band_smooth_L2_injective h (by simpa only [map_zero] using hf)
    exact hu (congrArg (fun w : C^∞⟮model, M; ℝ⟯ ↦ (w : M → ℝ)) hu')
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hdim humem hu0
  have hvspan : e (h1ToL2 h (smoothToH1 h v)) ∈
      ℝ ∙ e (h1ToL2 h (smoothToH1 h u)) := by
    rw [← hspan]
    exact hvmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvspan
  have hvc : v = c • u := by
    apply band_smooth_L2_injective h
    change h1ToL2 h (smoothToH1 h v) = h1ToL2 h (smoothToH1 h (c • u))
    rw [map_smul, map_smul]
    apply e.injective
    rw [e.map_smul]
    exact hc.symm
  have heq : (v : M → ℝ) = fun x ↦ c * u x :=
    congrArg (fun w : C^∞⟮model, M; ℝ⟯ ↦ (w : M → ℝ)) hvc
  refine ⟨c, ?_, heq⟩
  intro hc0
  apply hv
  simpa only [hc0, zero_mul, Pi.zero_def] using heq

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma band_conformal_metric_eq (g : SmoothMetric M) {d : ℕ}
    (φ : Fin d → C^∞⟮model, M; ℝ⟯) (t : EuclideanSpace ℝ (Fin d)) :
    finiteConformalMetric g φ ((EuclideanSpace.equiv (Fin d) ℝ) t) =
      expConformalMetric g (∑ i, t i • φ i : C^∞⟮model, M; ℝ⟯)
        (∑ i, t i • φ i : C^∞⟮model, M; ℝ⟯).contMDiff 1 := by
  have hs : finiteConformalScalar φ ((EuclideanSpace.equiv (Fin d) ℝ) t) =
      ∑ i, t i • φ i := by
    ext x
    change _ = (ContMDiffMap.coeFnAddMonoidHom (∑ i, t i • φ i)) x
    rw [map_sum]
    simp [ContMDiffMap.coeFnAddMonoidHom]
  exact congrArg (fun f : C^∞⟮model, M; ℝ⟯ ↦
    expConformalMetric g f f.contMDiff 1) hs

section ChartRanks
omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private theorem chart_differential_eq (u : M → ℝ) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z)) :
    fderiv ℝ (u ∘ (extChartAt model p).symm) z =
      (mvfderiv model u ((extChartAt model p).symm z)).comp
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
          ((extChartAt model p).symm z)) := by
  have heq : chartScalarLocalization p u =ᶠ[𝓝 z] u ∘ (extChartAt model p).symm := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
    dsimp only [chartScalarLocalization, Function.comp_apply]
    exact Subtype.val_injective.extend_apply _ _ ⟨w, hw⟩
  rw [← heq.fderiv_eq]
  exact (hasFDerivAt_chartScalarLocalization p u hz hu).fderiv

private theorem coordinate_response_surjective {d : ℕ}
    (R : C^∞⟮model, M; ℝ⟯ →ₗ[ℝ] C^∞⟮model, M; ℝ⟯)
    (φ : Fin d → C^∞⟮model, M; ℝ⟯) (p : M)
    (hspan : Function.Surjective (fun a : Fin d → ℝ ↦
      (R (∑ i, a i • φ i) p, mvfderiv model (R (∑ i, a i • φ i)) p))) :
    Function.Surjective (fun a : EuclideanSpace ℝ (Fin d) ↦
      (R (∑ i, a i • φ i) p,
        fderiv ℝ ((R (∑ i, a i • φ i) : M → ℝ) ∘ (extChartAt model p).symm)
          (extChartAt model p p))) := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hp : p ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (mem_extChartAt_source (I := model) p)
  let t := τ.continuousLinearEquivAt ℝ p hp
  have ht : τ.symmL ℝ p = t.symm.toContinuousLinearMap :=
    (τ.symm_continuousLinearEquivAt_eq' hp).symm
  rintro ⟨b, A⟩
  obtain ⟨c, hc⟩ := hspan (b, A.comp t.toContinuousLinearMap)
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let a : EuclideanSpace ℝ (Fin d) := e.symm c
  have ha : (fun i ↦ a i) = c := e.apply_symm_apply c
  have hsum : (∑ i, a i • φ i) = ∑ i, c i • φ i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [congrFun ha i]
  refine ⟨a, ?_⟩
  change (R (∑ i, a i • φ i) p,
    fderiv ℝ ((R (∑ i, a i • φ i) : M → ℝ) ∘ (extChartAt model p).symm)
      (extChartAt model p p)) = (b, A)
  rw [hsum]
  have hval : R (∑ i, c i • φ i) p = b := congrArg Prod.fst hc
  have hder : mvfderiv model (R (∑ i, c i • φ i)) p =
      A.comp t.toContinuousLinearMap := congrArg Prod.snd hc
  apply Prod.ext
  · exact hval
  change fderiv ℝ ((R (∑ i, c i • φ i) : M → ℝ) ∘ (extChartAt model p).symm)
    (extChartAt model p p) = A
  have hinv : (extChartAt model p).symm (extChartAt model p p) = p :=
    (extChartAt model p).left_inv (mem_extChartAt_source (I := model) p)
  have hchart : fderiv ℝ
      ((R (∑ i, c i • φ i) : M → ℝ) ∘ (extChartAt model p).symm)
      (extChartAt model p p) =
      (mvfderiv model (R (∑ i, c i • φ i)) p).comp (τ.symmL ℝ p) := by
    have hraw := chart_differential_eq (R (∑ i, c i • φ i)) p
      (mem_extChartAt_target (I := model) p)
      ((R (∑ i, c i • φ i)).contMDiff.mdifferentiable (by simp) _)
    exact hraw.trans (congrArg
      (fun q : M ↦ (mvfderiv model (R (∑ i, c i • φ i)) q).comp (τ.symmL ℝ q)) hinv)
  rw [hchart, hder]
  change (A.comp t.toContinuousLinearMap).comp (τ.symmL ℝ p) = A
  rw [ht]
  ext v
  exact congrArg A (t.apply_symm_apply v)

private theorem band_chart_parameter_ranks
    {J : Type*} {d : ℕ}
    (R : J → C^∞⟮model, M; ℝ⟯ →ₗ[ℝ] C^∞⟮model, M; ℝ⟯)
    (φ : Fin d → C^∞⟮model, M; ℝ⟯)
    (U : J → EuclideanSpace ℝ (Fin d) → M → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩopen : IsOpen Ω) (hΩzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω)
    (hU : ∀ j (p : M), ContDiffOn ℝ 2
      (fun q : EuclideanSpace ℝ (Fin d) × Plane ↦
        U j q.1 ((extChartAt model p).symm q.2))
      (Ω ×ˢ (extChartAt model p).target))
    (hspan : ∀ j (p : M), Function.Surjective (fun a : Fin d → ℝ ↦
      (R j (∑ i, a i • φ i) p, mvfderiv model (R j (∑ i, a i • φ i)) p)))
    (hvalue : ∀ j (a : EuclideanSpace ℝ (Fin d)) (p : M),
      fderiv ℝ (fun t ↦ U j t p) 0 a = R j (∑ i, a i • φ i) p)
    (hspatial : ∀ j (a : EuclideanSpace ℝ (Fin d)) (p : M),
      fderiv ℝ
        (fun t ↦ fderiv ℝ (U j t ∘ (extChartAt model p).symm) (extChartAt model p p)) 0 a =
      fderiv ℝ ((R j (∑ i, a i • φ i) : M → ℝ) ∘ (extChartAt model p).symm)
        (extChartAt model p p)) :
    (∀ j p, p ∈ criticalSet (U j 0) →
      Function.Surjective (fderiv ℝ
        (fun t ↦ fderiv ℝ (U j t ∘ (extChartAt model p).symm) (extChartAt model p p)) 0)) ∧
    (∀ j p, p ∈ criticalSet (U j 0) → U j 0 p = 0 →
      Function.Surjective (fderiv ℝ
        (fun t ↦ (U j t p,
          fderiv ℝ (U j t ∘ (extChartAt model p).symm) (extChartAt model p p))) 0)) := by
  have hdiff (j : J) (p : M) :
      DifferentiableAt ℝ (fun t ↦ U j t p) 0 ∧
      DifferentiableAt ℝ
        (fun t ↦ fderiv ℝ (U j t ∘ (extChartAt model p).symm) (extChartAt model p p)) 0 := by
    let z₀ := extChartAt model p p
    have hjoint : ContDiffAt ℝ 2
        (fun q : EuclideanSpace ℝ (Fin d) × Plane ↦ U j q.1 ((extChartAt model p).symm q.2))
        (0, z₀) :=
      (hU j p).contDiffAt
        ((hΩopen.prod (isOpen_extChartAt_target (I := model) p)).mem_nhds
          ⟨hΩzero, mem_extChartAt_target (I := model) p⟩)
    have hval : ContDiffAt ℝ 2 (fun t : EuclideanSpace ℝ (Fin d) ↦ U j t p) 0 := by
      simpa only [Function.comp_def, id_eq, z₀, extChartAt_to_inv] using
        hjoint.comp 0 (contDiffAt_id.prodMk (contDiffAt_const (c := z₀)))
    have hder : ContDiffAt ℝ 1
        (fun t ↦ fderiv ℝ (U j t ∘ (extChartAt model p).symm) z₀) 0 :=
      hjoint.fderiv (contDiffAt_const (c := z₀)) (by norm_num)
    exact ⟨hval.differentiableAt (by norm_num), hder.differentiableAt (by norm_num)⟩
  have hfull (j : J) (p : M) : Function.Surjective (fderiv ℝ
      (fun t ↦ (U j t p,
        fderiv ℝ (U j t ∘ (extChartAt model p).symm) (extChartAt model p p))) 0) := by
    intro y
    obtain ⟨a, ha⟩ := coordinate_response_surjective (R j) φ p (hspan j p) y
    refine ⟨a, ?_⟩
    rw [(hdiff j p).1.fderiv_prodMk (hdiff j p).2]
    simpa only [ContinuousLinearMap.prod_apply, hvalue, hspatial] using ha
  constructor
  · intro j p _ B
    obtain ⟨a, ha⟩ := hfull j p (0, B)
    refine ⟨a, ?_⟩
    rw [(hdiff j p).1.fderiv_prodMk (hdiff j p).2] at ha
    exact congrArg Prod.snd ha
  · intro j p _ _
    exact hfull j p

end ChartRanks

/-- The actual simple Morse/regular-zero closed spectral-band condition is dense
in the C-infinity topology on smooth Riemannian metrics. -/
public theorem dense_finiteBand_regular_eigenfunctions [ConnectedSpace M] (N : ℕ) :
    Dense {g : SmoothMetric M | MetricHasSimpleRegularBand g N} := by
  classical
  apply dense_iff_inter_open.mpr
  intro O hO hOne
  obtain ⟨g, hgO, hg⟩ :=
    (dense_finiteBand_simple_geometricResolvent (M := M) N).inter_open_nonempty O hO hOne
  let _densityMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨m, μ, r, u₀, V, hVopen, hgV, _, hdata, _, _, _, hV⟩ :=
    exists_finite_simple_band_packet g N hg
  let lam₀ : Fin m → ℝ := fun j ↦ (μ j)⁻¹ - 1
  have hμpos (j : Fin m) : 0 < μ j := by
    have := (hdata j).1
    have : 0 < 1 / (N + 2 : ℝ) := by positivity
    linarith
  have hlam₀ (j : Fin m) : 0 < lam₀ j := by
    have hμlt : μ j < 1 := by
      have := (hdata j).2.1
      have : 0 < 1 / (N + 2 : ℝ) := by positivity
      linarith
    have := (one_lt_inv₀ (hμpos j)).mpr hμlt
    dsimp only [lam₀]
    linarith
  have hinv (j : Fin m) : (lam₀ j + 1)⁻¹ = μ j := by
    simp only [lam₀, sub_add_cancel, inv_inv]
  have hnorm (j : Fin m) : ‖h1ToL2 g (smoothToH1 g (u₀ j))‖ = 1 :=
    (hdata j).2.2.2.2.2.1
  have heigen₀ (j : Fin m) : IsEigenfunction (u₀ j : M → ℝ) (lam₀ j) :=
    (hdata j).2.2.2.2.2.2.1
  have hsimple (j : Fin m) : Module.finrank ℝ
      (Module.End.eigenspace (geometricResolvent g).toLinearMap (lam₀ j + 1)⁻¹) ≤ 1 := by
    rw [hinv j]
    exact hg (μ j) (hdata j).1 (hdata j).2.1
  -- One common finite list spans every branch response jet.
  choose R hR hRonto using fun j ↦
    surjective_conformal_eigenfunction_firstJet_response g (lam₀ j) (hlam₀ j)
      (u₀ j) (heigen₀ j) (hnorm j) (hsimple j)
  obtain ⟨d, φ, hspan⟩ := exists_finite_simultaneous_firstJet_spanning R hRonto
  let G : EuclideanSpace ℝ (Fin d) → SmoothMetric M :=
    fun t ↦ finiteConformalMetric g φ ((EuclideanSpace.equiv (Fin d) ℝ) t)
  have hG : Continuous G :=
    (continuous_finiteConformalMetric g φ).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous
  have hGzero : G 0 = g := by simp only [G, map_zero, finiteConformalMetric_zero]
  choose Ω₀ lam U hΩ₀ hzero hLam hUL2 hLam0 hU0 hb hchart using fun j ↦
    exists_C2_conformal_eigenbranch g d φ (lam₀ j) (u₀ j)
      (hlam₀ j) (heigen₀ j) (hnorm j) (hsimple j)
  let Ω := ⋂ j : Fin m, Ω₀ j
  have hΩopen : IsOpen Ω := isOpen_iInter_of_finite hΩ₀
  have hΩzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω := mem_iInter.mpr hzero
  have hΩsub (j : Fin m) : Ω ⊆ Ω₀ j := iInter_subset Ω₀ j
  -- Identify the actual derivatives using the unique orthogonal response.
  have hderiv (j : Fin m) (a : EuclideanSpace ℝ (Fin d)) :
      (∀ x, fderiv ℝ (fun t ↦ U j t x) 0 a = R j (∑ i, a i • φ i) x) ∧
      ∀ (p : M) (z : Plane), z ∈ (extChartAt model p).target →
        fderiv ℝ (fun t ↦ fderiv ℝ ((U j t : M → ℝ) ∘ (extChartAt model p).symm) z) 0 a =
          fderiv ℝ ((R j (∑ i, a i • φ i) : M → ℝ) ∘ (extChartAt model p).symm) z := by
    obtain ⟨_, v, _, hpoint, hpde, horth, hmixed⟩ :=
      conformal_eigenfamily_parameter_response g d φ (Ω₀ j) (lam j) (U j)
        (hΩ₀ j) (hzero j) (hLam j) (hUL2 j)
        (fun t ht ↦ (hb j t ht).2.1.2.2) (fun t ht ↦ (hb j t ht).2.2.1) a
    have hv : v = R j (∑ i, a i • φ i) :=
      (hR j (∑ i, a i • φ i)).2.2 v
        (by simpa only [hLam0 j, hU0 j] using hpde)
        (by simpa only [hU0 j] using horth)
    exact ⟨fun x ↦ (hpoint x).trans (congrArg (fun w : C^∞⟮model, M; ℝ⟯ ↦ w x) hv),
      fun p z hz ↦ by simpa only [hv] using hmixed p z hz⟩
  have hchartΩ (j : Fin m) (p : M) :=
    (hchart j p).mono (Set.prod_mono (hΩsub j) Subset.rfl)
  obtain ⟨hd, hj⟩ := band_chart_parameter_ranks R φ (fun j t ↦ (U j t : M → ℝ))
    Ω hΩopen hΩzero hchartΩ hspan (fun j a ↦ (hderiv j a).1)
    (fun j a p ↦ (hderiv j a).2 p (extChartAt model p p) (mem_extChartAt_target p))
  obtain ⟨A, hAopen, hAzero, hAsub, hAe⟩ := ae_morse_regular_finite_family_near_zero
    (fun j t ↦ (U j t : M → ℝ)) Ω hΩopen hΩzero
    (fun j t _ ↦ (U j t).contMDiff)
    hchartΩ hd hj
  have hnear : ∀ᶠ t in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
      ∀ j : Fin m, |(lam j t + 1)⁻¹ - μ j| < r j := by
    apply eventually_all.mpr
    intro j
    have hc : ContinuousAt (fun t ↦ (lam j t + 1)⁻¹) 0 :=
      (((hLam j).continuousOn.continuousAt ((hΩ₀ j).mem_nhds (hzero j))).add
        continuousAt_const).inv₀ (by
          change lam j 0 + 1 ≠ 0
          rw [hLam0 j]
          linarith [hlam₀ j])
    have hz : (lam j 0 + 1)⁻¹ = μ j := by rw [hLam0 j, hinv j]
    exact ((hc.sub continuousAt_const).abs).eventually (gt_mem_nhds (by
      change |(lam j 0 + 1)⁻¹ - μ j| < r j
      rw [hz, sub_self, abs_zero]
      exact (hdata j).2.2.1))
  have hmetric : ∀ᶠ t in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), G t ∈ O ∩ V := by
    apply hG.continuousAt.eventually
    rw [hGzero]
    exact (hO.inter hVopen).mem_nhds ⟨hgO, hgV⟩
  -- A single parameter satisfies every branch and spectral-window condition.
  obtain ⟨t, htgood, htA, htmetric, htnear⟩ := (volume.dense_of_ae hAe).inter_nhds_nonempty
    (inter_mem (hAopen.mem_nhds hAzero) (inter_mem hmetric hnear))
  have htΩ := hAsub htA
  let h := G t
  have hhV : h ∈ V := htmetric.2
  have hregular := htgood htA
  let _densityMetricH : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨h.toRiemannianMetric⟩
  have hbeigen (j : Fin m) : IsEigenfunction (U j t : M → ℝ) (lam j t) := by
    have he := (hb j t (hΩsub j htΩ)).2.1
    let P (k : SmoothMetric M) : Prop :=
      letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨k.toRiemannianMetric⟩
      IsEigenfunction (U j t : M → ℝ) (lam j t)
    exact (congrArg P (band_conformal_metric_eq g φ t)).mpr he
  -- Transfer the chosen representatives to all native band eigenfunctions.
  refine ⟨h, htmetric.1, ?_⟩
  constructor
  · intro ξ hξlo hξhi
    by_cases he : Module.End.HasEigenvalue (geometricResolvent h).toLinearMap ξ
    · obtain ⟨j, hj, _⟩ := (hV h hhV).2 ξ hξlo hξhi he
      exact band_eigenspace_finrank g h hj ((hV h hhV).1 j).1 ((hV h hhV).1 j).2
    · have hbot : Module.End.eigenspace (geometricResolvent h).toLinearMap ξ = ⊥ :=
        not_ne_iff.mp (fun hne ↦ he (Module.End.hasEigenvalue_iff.mpr hne))
      rw [hbot, _root_.finrank_bot]
      exact Nat.zero_le _
  · intro v lamv hv hlamv hlo hhi
    let v' : C^∞⟮model, M; ℝ⟯ := ⟨v, hv.1⟩
    let ξ := (lamv + 1)⁻¹
    have hξpos : 0 < ξ := by dsimp only [ξ]; positivity
    have hv' : IsEigenfunction (v' : M → ℝ) (ξ⁻¹ - 1) := by
      change IsEigenfunction v (((lamv + 1)⁻¹)⁻¹ - 1)
      simpa only [inv_inv, add_sub_cancel_right] using hv
    have hveigen := band_smooth_eigenvector h ξ hξpos v' hv'
    have hv0 : h1ToL2 h (smoothToH1 h v') ≠ 0 := by
      intro hz
      have : v' = 0 := band_smooth_L2_injective h (by simpa only [map_zero] using hz)
      exact hv.2.1 (congrArg (fun w : C^∞⟮model, M; ℝ⟯ ↦ (w : M → ℝ)) this)
    have he : Module.End.HasEigenvalue (geometricResolvent h).toLinearMap ξ :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hveigen, hv0⟩
    obtain ⟨j, hj, _⟩ := (hV h hhV).2 ξ hlo hhi he
    have hνpos : 0 < (lam j t + 1)⁻¹ := by
      have := (hb j t (hΩsub j htΩ)).1
      positivity
    have hueigen := band_smooth_eigenvector h (lam j t + 1)⁻¹ hνpos (U j t)
      (by simpa only [inv_inv, add_sub_cancel_right] using hbeigen j)
    obtain ⟨c, hc, hvc⟩ := band_smul_of_window g h ((hV h hhV).1 j).2
      (U j t) v' (hbeigen j).2.1 hv.2.1
      (band_transported_eigen_mem_window g h (htnear j) hueigen)
      (band_transported_eigen_mem_window g h hj hveigen)
    have hmorse : IsMorse (U j t : M → ℝ) :=
      (isMorse_metric_iff g h (U j t)).mp (hregular j).1
    change v = (fun x ↦ c * U j t x) at hvc
    rw [hvc]
    exact (morse_regular_smul_iff (U j t : M → ℝ) c hc).mpr ⟨hmorse, (hregular j).2⟩

end CriticalPoint
