module

public import CriticalPoint.Analysis.H1ChartLocalization
public import CriticalPoint.Geometry.ChartEllipticCoefficient
public import CriticalPoint.Geometry.GreenIdentity
public import CriticalPoint.Geometry.ChartEnergyPairing
public import CriticalPoint.Geometry.ChartScalarExtension
import CriticalPoint.Geometry.MetricChartVolumeBochner
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Native H1 weak equations in actual metric charts

For the original smooth Riemannian surface metric and the native Dirichlet H1
completion, the exact weak eigen-equation and forced weak equations imply the
genuine planar weak PDE with coefficient `metricDensity * coordinateMetricInverse`.
Forcing may be globally smooth, or globally L2 and smooth only on the open set
where the weak equation is tested. A chart cutoff is supported in the actual
chart source and is one locally on the chosen inverse subchart. Every native
compact smooth planar test is allowed. Both displayed PDE integrals are proved
integrable, and the density-weighted eigenvalue term is locally L2 on each
relatively compact subchart.

The actual smooth energy transport and literal completed-gradient action give
an L2 pairing against the compact coefficient-gradient test. Density of smooth
functions in the native H1 completion extends this identity continuously. The
original metric-chart Bochner formula identifies the mass and forcing terms,
and a genuine smooth compact chart extension supplies all planar tests. In the
local case, its support lies in the prescribed open set, so its product with
the locally smooth force is globally continuous and integrable. Thus the local
weak equation suffices. Support identities then restrict the equation to the
original open subchart.

This is the coordinate weak-equation step in the standard interior elliptic
regularity proof for surface Laplace eigenfunctions and forced solutions, needed
for the geometric spectral realization behind Gu–Yau, `critical-points.pdf`,
p. 2, Theorem 1.2, and Uhlenbeck, pp. 1062–1064, 1067–1069.
The metric, H1 space, chart localization, coefficient, and measures are the
existing geometric constructions; no weak-gradient or PDE-transfer premise is
introduced.
-/

public section

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

private theorem localCoefficientTest_memLp
    (U : TopologicalSpace.Opens Plane) (A : Plane → Plane →L[ℝ] Plane)
    (hA : ContinuousOn A U) (ψ : TestFunction U ℝ ⊤) :
    MemLp (fun x ↦ A x ((InnerProductSpace.toDual ℝ Plane).symm
      (fderiv ℝ (ψ : Plane → ℝ) x))) 2 (volume : Measure Plane) := by
  let d : Plane → Plane := fun x ↦ (InnerProductSpace.toDual ℝ Plane).symm
    (fderiv ℝ (ψ : Plane → ℝ) x)
  have hd : Continuous d := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (ψ.contDiff.continuous_fderiv (by simp))
  have hds : tsupport d ⊆ tsupport (ψ : Plane → ℝ) := by
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    have heq : (ψ : Plane → ℝ) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hn
    have hderiv := heq.fderiv_eq (𝕜 := ℝ)
    rw [(hasFDerivAt_const (0 : ℝ) x).fderiv] at hderiv
    apply hx
    change (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) x) = 0
    rw [hderiv, map_zero]
  have hsupport : tsupport (fun x ↦ A x (d x)) ⊆ tsupport d := by
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    apply subset_tsupport
    intro hxzero
    apply hx
    change A x (d x) = 0
    rw [hxzero, map_zero]
  have hc : Continuous (fun x ↦ A x (d x)) :=
    (hA.clm_apply hd.continuousOn).continuous_of_tsupport_subset U.isOpen
      (hsupport.trans (hds.trans ψ.tsupport_subset))
  exact hc.memLp_of_hasCompactSupport
    (ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (hsupport.trans hds))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem chartEnergyCoefficientTest_memLp (g : SmoothMetric M) (p : M)
    (v : C^∞⟮model, M; ℝ⟯)
    (hvs : tsupport (v : M → ℝ) ⊆ (extChartAt model p).source) :
    MemLp (fun x ↦ chartEllipticCoefficient g p x
      ((InnerProductSpace.toDual ℝ Plane).symm
        (fderiv ℝ (chartScalarLocalization p v) x))) 2 (volume : Measure Plane) := by
  let U : TopologicalSpace.Opens Plane :=
    ⟨(extChartAt model p).target, isOpen_extChartAt_target p⟩
  have hv := contDiff_hasCompactSupport_chartScalarLocalization p v v.contMDiff
    (HasCompactSupport.of_compactSpace _) hvs
  let ψ : TestFunction U ℝ ⊤ := ⟨chartScalarLocalization p v, by simpa using hv.1, hv.2.1, hv.2.2⟩
  exact localCoefficientTest_memLp U (chartEllipticCoefficient g p)
    (chartEllipticCoefficient_properties g p).1.continuousOn ψ

private def chartEnergyCoefficientTest (g : SmoothMetric M) (p : M)
    (v : C^∞⟮model, M; ℝ⟯)
    (hvs : tsupport (v : M → ℝ) ⊆ (extChartAt model p).source) :
    Lp Plane 2 (volume : Measure Plane) :=
  (chartEnergyCoefficientTest_memLp g p v hvs).toLp _

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem chartEnergyCoefficientTest_coeFn (g : SmoothMetric M) (p : M)
    (v : C^∞⟮model, M; ℝ⟯)
    (hvs : tsupport (v : M → ℝ) ⊆ (extChartAt model p).source) :
    chartEnergyCoefficientTest g p v hvs =ᵐ[volume]
      fun x ↦ chartEllipticCoefficient g p x
        ((InnerProductSpace.toDual ℝ Plane).symm
          (fderiv ℝ (chartScalarLocalization p v) x)) :=
  (chartEnergyCoefficientTest_memLp g p v hvs).coeFn_toLp

private theorem smooth_chart_energy_pairing (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (v : C^∞⟮model, M; ℝ⟯)
    (hvs : tsupport (v : M → ℝ) ⊆ (extChartAt model p).source)
    (hχ : ∀ x ∈ tsupport (v : M → ℝ), (χ : M → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ))
    (u : C^∞⟮model, M; ℝ⟯) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∫ x, inner ℝ (gradient u x) (gradient v x) ∂riemannianVolume g) =
      inner ℝ (h1ChartGradient g p χ hs (smoothToH1 g u))
        (chartEnergyCoefficientTest g p v hvs) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let q : C^∞⟮model, M; ℝ⟯ := ⟨fun x ↦ χ x * u x, χ.contMDiff.mul u.contMDiff⟩
  have henergy : (∫ x, inner ℝ (gradient u x) (gradient v x) ∂riemannianVolume g) =
      ∫ x, inner ℝ (gradient q x) (gradient v x) ∂riemannianVolume g := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport (v : M → ℝ)
    · have heq : (q : M → ℝ) =ᶠ[𝓝 x] u := by
        filter_upwards [hχ x hx] with y hy
        change χ y * u y = u y
        rw [hy, one_mul]
      have hd : mfderiv model 𝓘(ℝ, ℝ) q x = mfderiv model 𝓘(ℝ, ℝ) u x := by
        ext w
        exact congrArg (fun L ↦ L w) (heq.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ)))
      simp only [gradient, hd]
    · have heq : (v : M → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hx
      have hd : mfderiv model 𝓘(ℝ, ℝ) v x = 0 := by
        have h := heq.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
        rw [mfderiv_const] at h
        simpa using h
      have hdv : mvfderiv model v x = 0 := by
        simp only [mvfderiv, hd, ContinuousLinearMap.comp_zero]
      have hg : gradient v x = 0 := by
        change (InnerProductSpace.toDual ℝ (TangentSpace model x)).symm
          (mvfderiv model v x) = 0
        rw [hdv, map_zero]
      change inner ℝ (gradient u x) (gradient v x) =
        inner ℝ (gradient q x) (gradient v x)
      rw [hg, inner_zero_right, inner_zero_right]
  have hchart := (integral_gradient_pairing_chartEllipticCoefficient g p q v
    q.contMDiff v.contMDiff hvs).2
  have hinner : inner ℝ (h1ChartGradient g p χ hs (smoothToH1 g u))
      (chartEnergyCoefficientTest g p v hvs) =
      ∫ x, inner ℝ
        ((InnerProductSpace.toDual ℝ Plane).symm
          (fderiv ℝ (chartScalarLocalization p q) x))
        (chartEllipticCoefficient g p x ((InnerProductSpace.toDual ℝ Plane).symm
          (fderiv ℝ (chartScalarLocalization p v) x))) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h1ChartGradient_smooth g p χ hs u,
      chartEnergyCoefficientTest_coeFn g p v hvs] with x hu hv
    rw [hu, hv]
    rfl
  dsimp only
  rw [henergy, hchart, hinner]
  calc
    _ = ∫ x in (extChartAt model p).target, inner ℝ
        ((InnerProductSpace.toDual ℝ Plane).symm
          (fderiv ℝ (chartScalarLocalization p q) x))
        (chartEllipticCoefficient g p x ((InnerProductSpace.toDual ℝ Plane).symm
          (fderiv ℝ (chartScalarLocalization p v) x))) := by
      apply setIntegral_congr_fun (isOpen_extChartAt_target (I := model) p).measurableSet
      intro x hx
      exact ((chartEllipticCoefficient_properties g p).2.1 x hx).1 _ _
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hvloc := contDiff_hasCompactSupport_chartScalarLocalization p v v.contMDiff
        (HasCompactSupport.of_compactSpace _) hvs
      have hxs : x ∉ tsupport (chartScalarLocalization p v) := fun h ↦ hx (hvloc.2.2 h)
      have heq := notMem_tsupport_iff_eventuallyEq.mp hxs
      have hd : fderiv ℝ (chartScalarLocalization p v) x = 0 := by
        simpa using heq.fderiv_eq (𝕜 := ℝ)
      rw [hd, map_zero, map_zero, inner_zero_right]

private theorem completed_chart_energy_pairing
    (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (v : C^∞⟮model, M; ℝ⟯) (W : Lp Plane 2 (volume : Measure Plane))
    (henergy : ∀ u : C^∞⟮model, M; ℝ⟯,
      let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      (∫ x, inner ℝ (gradient u x) (gradient v x) ∂riemannianVolume g) =
        inner ℝ (h1ChartGradient g p χ hs (smoothToH1 g u)) W)
    (z : H1 g) :
    inner ℝ z (smoothToH1 g v) =
      inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g v)) +
        inner ℝ (h1ChartGradient g p χ hs z) W := by
  have hclosed : IsClosed {z : H1 g | inner ℝ z (smoothToH1 g v) =
      inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g v)) +
        inner ℝ (h1ChartGradient g p χ hs z) W} :=
    isClosed_eq (continuous_id.inner continuous_const)
      (((h1ToL2 g).continuous.inner continuous_const).add
        ((h1ChartGradient g p χ hs).continuous.inner continuous_const))
  refine (smoothToH1_denseRange g).induction_on
    (p := fun z ↦ inner ℝ z (smoothToH1 g v) =
      inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g v)) +
        inner ℝ (h1ChartGradient g p χ hs z) W) z hclosed ?_
  intro u
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hmass : Integrable (fun x ↦ u x * v x) (riemannianVolume g) :=
    (u.contMDiff.mul v.contMDiff).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgrad := (integral_gradient_pairing_eq_neg_laplacian g u v u.contMDiff v.contMDiff).1
  have hL2 : inner ℝ (h1ToL2 g (smoothToH1 g u))
      (h1ToL2 g (smoothToH1 g v)) =
        ∫ x, u x * v x ∂riemannianVolume g := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h1ToL2_coeFn g u, h1ToL2_coeFn g v] with x hu hv
    simp only [hu, hv, Real.inner_apply, mul_comm]
  rw [smoothToH1_inner, hL2]
  change (∫ x, u x * v x + inner ℝ (gradient u x) (gradient v x)
    ∂riemannianVolume g) = _
  rw [integral_add hmass hgrad, henergy u]

private theorem completed_weak_eigen_chart_energy
    (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (v : C^∞⟮model, M; ℝ⟯) (W : Lp Plane 2 (volume : Measure Plane))
    (henergy : ∀ u : C^∞⟮model, M; ℝ⟯,
      let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      (∫ x, inner ℝ (gradient u x) (gradient v x) ∂riemannianVolume g) =
        inner ℝ (h1ChartGradient g p χ hs (smoothToH1 g u)) W)
    (z : H1 g) (lam : ℝ)
    (heigen : ∀ t : C^∞⟮model, M; ℝ⟯,
      inner ℝ z (smoothToH1 g t) =
        (1 + lam) * inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g t))) :
    inner ℝ (h1ChartGradient g p χ hs z) W =
      lam * inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g v)) := by
  have hpair := completed_chart_energy_pairing g p χ hs v W henergy z
  have hev := heigen v
  linarith

/-- The exact native H1 weak eigen-equation implies the genuine planar
coefficient-gradient energy equation for every supported smooth surface test.
The cutoff is required to be one on a neighborhood of the test's support. -/
private theorem h1_weak_eigen_chart_gradient_pairing
    (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (v : C^∞⟮model, M; ℝ⟯)
    (hvs : tsupport (v : M → ℝ) ⊆ (extChartAt model p).source)
    (hχ : ∀ x ∈ tsupport (v : M → ℝ), (χ : M → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ))
    (z : H1 g) (lam : ℝ)
    (heigen : ∀ t : C^∞⟮model, M; ℝ⟯,
      inner ℝ z (smoothToH1 g t) =
        (1 + lam) * inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g t))) :
    let E : Plane → ℝ := fun x ↦
      inner ℝ (chartEllipticCoefficient g p x (h1ChartGradient g p χ hs z x))
        ((InnerProductSpace.toDual ℝ Plane).symm
          (fderiv ℝ (chartScalarLocalization p v) x))
    Integrable E (volume : Measure Plane) ∧
      (∫ x, E x) = lam * ∫ y, h1ToL2 g z y * v y ∂riemannianVolume g := by
  let W := chartEnergyCoefficientTest g p v hvs
  have hpair := completed_weak_eigen_chart_energy g p χ hs v W
    (smooth_chart_energy_pairing g p χ hs v hvs hχ) z lam heigen
  have hformula : (fun x ↦ inner ℝ (h1ChartGradient g p χ hs z x) (W x)) =ᵐ[volume]
      fun x ↦ inner ℝ (chartEllipticCoefficient g p x (h1ChartGradient g p χ hs z x))
        ((InnerProductSpace.toDual ℝ Plane).symm
          (fderiv ℝ (chartScalarLocalization p v) x)) := by
    filter_upwards [chartEnergyCoefficientTest_coeFn g p v hvs] with x hx
    rw [hx]
    by_cases hxt : x ∈ (extChartAt model p).target
    · exact (((chartEllipticCoefficient_properties g p).2.1 x hxt).1 _ _).symm
    · have hvloc := contDiff_hasCompactSupport_chartScalarLocalization p v v.contMDiff
        (HasCompactSupport.of_compactSpace _) hvs
      have hxs : x ∉ tsupport (chartScalarLocalization p v) := fun h ↦ hxt (hvloc.2.2 h)
      have heq := notMem_tsupport_iff_eventuallyEq.mp hxs
      have hd : fderiv ℝ (chartScalarLocalization p v) x = 0 := by
        simpa using heq.fderiv_eq (𝕜 := ℝ)
      rw [hd, map_zero, map_zero, inner_zero_right, inner_zero_right]
  have hL2 : inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g v)) =
      ∫ x, h1ToL2 g z x * v x ∂riemannianVolume g := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h1ToL2_coeFn g v] with x hx
    simp only [hx, Real.inner_apply]
  dsimp only
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (h1ChartGradient g p χ hs z) W).congr hformula, ?_⟩
  rw [← integral_congr_ae hformula, ← L2.inner_def, hpair, hL2]

private theorem h1_chart_mass_pairing
    (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (v : C^∞⟮model, M; ℝ⟯)
    (hvs : tsupport (v : M → ℝ) ⊆ (extChartAt model p).source)
    (hχ : ∀ x ∈ tsupport (v : M → ℝ), χ x = 1)
    (z : H1 g) :
    Integrable (fun x ↦ metricDensity g p x * h1ChartScalar g p χ hs z x *
      chartScalarLocalization p v x) (volume : Measure Plane) ∧
      (∫ y, h1ToL2 g z y * v y ∂riemannianVolume g) =
        ∫ x, metricDensity g p x * h1ChartScalar g p χ hs z x *
          chartScalarLocalization p v x := by
  have hmass : Integrable (fun y ↦ h1ToL2 g z y * v y) (riemannianVolume g) := by
    refine (L2.integrable_inner (𝕜 := ℝ) (h1ToL2 g z)
      (h1ToL2 g (smoothToH1 g v))).congr ?_
    filter_upwards [h1ToL2_coeFn g v] with y hy
    simp only [Real.inner_apply, hy]
  have hvol : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hmassc : Integrable (fun y ↦ h1ToL2 g z y * v y) (metricChartVolume g p) := by
    rw [← hvol]
    exact hmass.restrict
  have hmassMeas : Measurable (fun y ↦ h1ToL2 g z y * v y) :=
    (Lp.stronglyMeasurable _).measurable.mul v.contMDiff.continuous.measurable
  obtain ⟨hmi, hme⟩ := integral_metricChartVolume g p _ hmassMeas hmassc
  have htarget := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hformula :
      (fun x ↦ metricDensity g p x *
        (h1ToL2 g z ((extChartAt model p).symm x) * v ((extChartAt model p).symm x)))
        =ᵐ[(volume : Measure Plane).restrict (extChartAt model p).target]
      fun x ↦ metricDensity g p x * h1ChartScalar g p χ hs z x *
        chartScalarLocalization p v x := by
    filter_upwards [ae_restrict_mem htarget,
      ae_restrict_of_ae (h1ChartScalar_coeFn g p χ hs z)] with x hx hscalar
    have hloc (f : M → ℝ) : chartScalarLocalization p f x =
        f ((extChartAt model p).symm x) := by
      dsimp only [chartScalarLocalization]
      exact Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩
    rw [hscalar, hloc, hloc]
    by_cases hvx : v ((extChartAt model p).symm x) = 0
    · simp only [hvx, mul_zero]
    · rw [hχ _ (subset_tsupport _ hvx), one_mul, mul_assoc]
  have hoff : ∀ x ∉ (extChartAt model p).target,
      metricDensity g p x * h1ChartScalar g p χ hs z x *
        chartScalarLocalization p v x = 0 := by
    intro x hx
    have hz : chartScalarLocalization p v x = 0 := by
      dsimp only [chartScalarLocalization]
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨y, hy⟩
      exact hx (hy ▸ y.property)
    rw [hz, mul_zero]
  have hall : Integrable (fun x ↦ metricDensity g p x * h1ChartScalar g p χ hs z x *
      chartScalarLocalization p v x) (volume : Measure Plane) := by
    rw [← integrableOn_univ, ← union_compl_self (extChartAt model p).target]
    apply IntegrableOn.union
    · exact hmi.congr hformula
    · have heq : (fun x ↦ metricDensity g p x * h1ChartScalar g p χ hs z x *
          chartScalarLocalization p v x) =ᵐ[
            (volume : Measure Plane).restrict (extChartAt model p).targetᶜ] 0 := by
        filter_upwards [ae_restrict_mem htarget.compl] with x hx
        exact hoff x hx
      exact (integrable_zero _ _ _).congr heq.symm
  refine ⟨hall, ?_⟩
  calc
    _ = ∫ y, h1ToL2 g z y * v y ∂metricChartVolume g p := by
      rw [← hvol]
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hvs h)), mul_zero]
    _ = _ := hme.trans ((integral_congr_ae hformula).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hoff))

/-- Actual weighted planar divergence equation of a native H1 weak eigenfunction,
for localized smooth tests. Both displayed integrals are genuinely integrable. -/
private theorem h1_weak_eigen_chart_divergence_smoothTest
    (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (v : C^∞⟮model, M; ℝ⟯)
    (hvs : tsupport (v : M → ℝ) ⊆ (extChartAt model p).source)
    (hχ : ∀ x ∈ tsupport (v : M → ℝ), (χ : M → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ))
    (z : H1 g) (lam : ℝ)
    (heigen : ∀ t : C^∞⟮model, M; ℝ⟯,
      inner ℝ z (smoothToH1 g t) =
        (1 + lam) * inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g t))) :
    let E : Plane → ℝ := fun x ↦
      inner ℝ (chartEllipticCoefficient g p x (h1ChartGradient g p χ hs z x))
        ((InnerProductSpace.toDual ℝ Plane).symm
          (fderiv ℝ (chartScalarLocalization p v) x))
    let F : Plane → ℝ := fun x ↦ lam * metricDensity g p x *
      h1ChartScalar g p χ hs z x * chartScalarLocalization p v x
    Integrable E (volume : Measure Plane) ∧ Integrable F (volume : Measure Plane) ∧
      (∫ x, E x) = ∫ x, F x := by
  obtain ⟨hEi, hEe⟩ := h1_weak_eigen_chart_gradient_pairing g p χ hs v hvs hχ z lam heigen
  obtain ⟨hFi, hFe⟩ := h1_chart_mass_pairing g p χ hs v hvs
    (fun x hx ↦ (hχ x hx).eq_of_nhds) z
  dsimp only at hEi hEe hFi hFe ⊢
  have hF : (fun x ↦ lam * metricDensity g p x * h1ChartScalar g p χ hs z x *
      chartScalarLocalization p v x) =
      fun x ↦ lam * (metricDensity g p x * h1ChartScalar g p χ hs z x *
        chartScalarLocalization p v x) := by
    funext x
    ring
  refine ⟨hEi, ?_, ?_⟩
  · rw [hF]
    exact hFi.const_mul lam
  · rw [hF, integral_const_mul, hEe, hFe]

omit [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem chartLocalization_extension (p : M) (φ : Plane → ℝ)
    (hφ : tsupport φ ⊆ (extChartAt model p).target) :
    chartScalarLocalization p (chartScalarExtension p φ) = φ := by
  funext x
  by_cases hx : x ∈ (extChartAt model p).target
  · have hloc : chartScalarLocalization p (chartScalarExtension p φ) x =
        chartScalarExtension p φ ((extChartAt model p).symm x) := by
      dsimp only [chartScalarLocalization]
      exact Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩
    rw [hloc]
    change (extChartAt model p).source.indicator (φ ∘ extChartAt model p)
      ((extChartAt model p).symm x) = φ x
    rw [indicator_of_mem ((extChartAt model p).map_target hx)]
    simp only [Function.comp_apply, (extChartAt model p).right_inv hx]
  · have hzero : chartScalarLocalization p (chartScalarExtension p φ) x = 0 := by
      dsimp only [chartScalarLocalization]
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨y, hy⟩
      exact hx (hy ▸ y.property)
    rw [hzero]
    symm
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ h))

omit [IsManifold model ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem chartExtension_support (p : M) (φ : Plane → ℝ)
    (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ (extChartAt model p).target) :
    tsupport (chartScalarExtension p φ) ⊆ (extChartAt model p).symm '' tsupport φ := by
  have hK : IsCompact ((extChartAt model p).symm '' tsupport φ) :=
    hc.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono ht)
  apply closure_minimal ?_ hK.isClosed
  intro x hx
  have hxs : x ∈ (extChartAt model p).source := by
    by_contra hn
    apply hx
    exact indicator_of_notMem hn _
  refine ⟨extChartAt model p x, ?_, (extChartAt model p).left_inv hxs⟩
  apply subset_tsupport
  change φ (extChartAt model p x) ≠ 0
  have hval : chartScalarExtension p φ x = φ (extChartAt model p x) :=
    indicator_of_mem hxs _
  exact hval ▸ hx

/-- Genuine native compact-test divergence equation in any open subchart on
which the original cutoff is one locally. No weak-gradient or PDE transfer is
assumed: both come from the actual H1 completion and original eigen identity. -/
private theorem h1_weak_eigen_chart_divergence
    (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (hU : (U : Set Plane) ⊆ (extChartAt model p).target)
    (hχ : ∀ x ∈ U, (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm x)] fun _ ↦ (1 : ℝ))
    (z : H1 g) (lam : ℝ)
    (heigen : ∀ t : C^∞⟮model, M; ℝ⟯,
      inner ℝ z (smoothToH1 g t) =
        (1 + lam) * inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g t)))
    (ψ : TestFunction U ℝ ⊤) :
    let E : Plane → ℝ := fun x ↦
      inner ℝ (chartEllipticCoefficient g p x (h1ChartGradient g p χ hs z x))
        ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) x))
    let F : Plane → ℝ := fun x ↦ lam * metricDensity g p x *
      h1ChartScalar g p χ hs z x * ψ x
    Integrable E (volume : Measure Plane) ∧ Integrable F (volume : Measure Plane) ∧
      (∫ x, E x) = ∫ x, F x := by
  have hψs : tsupport (ψ : Plane → ℝ) ⊆ (extChartAt model p).target :=
    ψ.tsupport_subset.trans hU
  obtain ⟨hv, _, hvs⟩ := contMDiff_hasCompactSupport_chartScalarExtension p ψ
    (by simpa using ψ.contDiff) ψ.hasCompactSupport hψs
  let v : C^∞⟮model, M; ℝ⟯ := ⟨chartScalarExtension p ψ, hv⟩
  have hvχ : ∀ x ∈ tsupport (v : M → ℝ), (χ : M → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := chartExtension_support p ψ ψ.hasCompactSupport hψs hx
    exact hχ y (ψ.tsupport_subset hy)
  have h := h1_weak_eigen_chart_divergence_smoothTest g p χ hs v hvs hvχ z lam heigen
  have hloc : chartScalarLocalization p v = (ψ : Plane → ℝ) :=
    chartLocalization_extension p ψ hψs
  dsimp only at h ⊢
  rwa [hloc] at h

/-- The actual density-weighted eigenfunction source is L2 on every compact
subchart. The bound is derived from smoothness of the original metric density. -/
theorem h1_chart_eigen_source_memLp
    (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (z : H1 g) (lam : ℝ) (U : TopologicalSpace.Opens Plane)
    (K : Set Plane) (hK : IsCompact K) (hUK : (U : Set Plane) ⊆ K)
    (hKt : K ⊆ (extChartAt model p).target) :
    MemLp (fun x ↦ lam * metricDensity g p x * h1ChartScalar g p χ hs z x)
      2 ((volume : Measure Plane).restrict U) := by
  have hρc := (metricDensity_pos_and_contDiffOn g p).2.continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hρc.mono hKt)
  have hρm : AEStronglyMeasurable (metricDensity g p)
      ((volume : Measure Plane).restrict U) :=
    (hρc.mono (hUK.trans hKt)).aestronglyMeasurable U.isOpen.measurableSet
  have hρ : MemLp (metricDensity g p) ⊤ ((volume : Measure Plane).restrict U) := by
    apply memLp_top_of_bound hρm C
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    exact hC x (hUK hx)
  have hscalar : MemLp (h1ChartScalar g p χ hs z) 2
      ((volume : Measure Plane).restrict U) :=
    (Lp.memLp (h1ChartScalar g p χ hs z)).restrict U
  have hsource : MemLp (fun x ↦ metricDensity g p x * h1ChartScalar g p χ hs z x)
      2 ((volume : Measure Plane).restrict U) := hρ.mul hscalar
  simpa only [mul_assoc] using hsource.const_mul lam

/-- The exact native compact-test equation on the original open chart domain,
with actual local integrability conclusions. -/
theorem h1_weak_eigen_chart_divergence_on
    (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (hU : (U : Set Plane) ⊆ (extChartAt model p).target)
    (hχ : ∀ x ∈ U, (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm x)] fun _ ↦ (1 : ℝ))
    (z : H1 g) (lam : ℝ)
    (heigen : ∀ t : C^∞⟮model, M; ℝ⟯,
      inner ℝ z (smoothToH1 g t) =
        (1 + lam) * inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g t)))
    (ψ : TestFunction U ℝ ⊤) :
    let E : Plane → ℝ := fun x ↦
      inner ℝ (chartEllipticCoefficient g p x (h1ChartGradient g p χ hs z x))
        ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) x))
    let F : Plane → ℝ := fun x ↦ lam * metricDensity g p x *
      h1ChartScalar g p χ hs z x * ψ x
    IntegrableOn E U (volume : Measure Plane) ∧ IntegrableOn F U (volume : Measure Plane) ∧
      (∫ x in U, E x) = ∫ x in U, F x := by
  obtain ⟨hE, hF, he⟩ := h1_weak_eigen_chart_divergence g p χ hs U hU hχ z lam heigen ψ
  dsimp only at hE hF he ⊢
  refine ⟨hE.integrableOn, hF.integrableOn, ?_⟩
  calc
    _ = ∫ x, inner ℝ (chartEllipticCoefficient g p x (h1ChartGradient g p χ hs z x))
        ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) x)) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxs : x ∉ tsupport (ψ : Plane → ℝ) := fun h ↦ hx (ψ.tsupport_subset h)
      have heq := notMem_tsupport_iff_eventuallyEq.mp hxs
      have hd : fderiv ℝ (ψ : Plane → ℝ) x = 0 := by
        simpa using heq.fderiv_eq (𝕜 := ℝ)
      rw [hd, map_zero, inner_zero_right]
    _ = _ := he
    _ = _ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]

/-- The actual completed chart scalar and gradient satisfy the native local
compact-test weak-gradient identity on every open planar domain. -/
theorem h1ChartGradient_weakGradient_on
    (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (z : H1 g) (U : TopologicalSpace.Opens Plane)
    (v : Plane) (ψ : TestFunction U ℝ ⊤) :
    (∫ x in U, h1ChartScalar g p χ hs z x * fderiv ℝ (ψ : Plane → ℝ) x v) =
      -(∫ x in U, inner ℝ (h1ChartGradient g p χ hs z x) v * ψ x) := by
  let ψ₀ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩
  have h := h1ChartGradient_weakGradient g p χ hs z v ψ₀
  change (∫ x, h1ChartScalar g p χ hs z x * fderiv ℝ (ψ : Plane → ℝ) x v) =
    -(∫ x, inner ℝ (h1ChartGradient g p χ hs z x) v * ψ x) at h
  have hscalar : (∫ x in U, h1ChartScalar g p χ hs z x *
      fderiv ℝ (ψ : Plane → ℝ) x v) =
      ∫ x, h1ChartScalar g p χ hs z x * fderiv ℝ (ψ : Plane → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxs : x ∉ tsupport (ψ : Plane → ℝ) := fun h ↦ hx (ψ.tsupport_subset h)
    simp only [fderiv_of_notMem_tsupport ℝ hxs, zero_apply, mul_zero]
  have hvector : (∫ x in U, inner ℝ (h1ChartGradient g p χ hs z x) v * ψ x) =
      ∫ x, inner ℝ (h1ChartGradient g p χ hs z x) v * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
  rw [hscalar, hvector]
  exact h

private theorem smooth_chart_forcing_pairing
    (g : SmoothMetric M) (p : M) (f v : C^∞⟮model, M; ℝ⟯)
    (hvs : tsupport (v : M → ℝ) ⊆ (extChartAt model p).source) :
    Integrable (fun x ↦ metricDensity g p x * f ((extChartAt model p).symm x) *
      chartScalarLocalization p v x) (volume : Measure Plane) ∧
      inner ℝ (h1ToL2 g (smoothToH1 g f)) (h1ToL2 g (smoothToH1 g v)) =
        ∫ x, metricDensity g p x * f ((extChartAt model p).symm x) *
          chartScalarLocalization p v x := by
  have hmass : Integrable (fun y ↦ f y * v y) (riemannianVolume g) :=
    (f.contMDiff.mul v.contMDiff).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hvol : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hmassc : Integrable (fun y ↦ f y * v y) (metricChartVolume g p) := by
    rw [← hvol]
    exact hmass.restrict
  obtain ⟨hmi, hme⟩ := integral_metricChartVolume g p _
    (f.contMDiff.continuous.measurable.mul v.contMDiff.continuous.measurable) hmassc
  have hformula :
      (fun x ↦ metricDensity g p x *
        (f ((extChartAt model p).symm x) * v ((extChartAt model p).symm x)))
        =ᵐ[(volume : Measure Plane).restrict (extChartAt model p).target]
      fun x ↦ metricDensity g p x * f ((extChartAt model p).symm x) *
        chartScalarLocalization p v x := by
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := model) p).measurableSet]
      with x hx
    have hloc : chartScalarLocalization p v x = v ((extChartAt model p).symm x) := by
      dsimp only [chartScalarLocalization]
      exact Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩
    rw [hloc, mul_assoc]
  have hoff : ∀ x ∉ (extChartAt model p).target,
      metricDensity g p x * f ((extChartAt model p).symm x) *
        chartScalarLocalization p v x = 0 := by
    intro x hx
    have hvloc := contDiff_hasCompactSupport_chartScalarLocalization p v v.contMDiff
      (HasCompactSupport.of_compactSpace _) hvs
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hvloc.2.2 h)), mul_zero]
  refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero (hmi.congr hformula) hoff, ?_⟩
  calc
    _ = ∫ y, f y * v y ∂riemannianVolume g := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [h1ToL2_coeFn g f, h1ToL2_coeFn g v] with y hf hv
      simp only [hf, hv, Real.inner_apply]
    _ = ∫ y, f y * v y ∂metricChartVolume g p := by
      rw [← hvol]
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hvs h)), mul_zero]
    _ = _ := hme.trans ((integral_congr_ae hformula).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hoff))

/-- The native forced H1 equation gives the actual divergence equation on the
original chart domain, including integrability of both displayed integrands.
The forcing is the inverse-chart pullback of the original smooth surface
function, weighted by the original metric density. -/
theorem h1_weak_forced_chart_divergence_on
    (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane) (hU : (U : Set Plane) ⊆ (extChartAt model p).target)
    (hχ : ∀ x ∈ U, (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm x)] fun _ ↦ (1 : ℝ))
    (z : H1 g) (lam : ℝ) (f : C^∞⟮model, M; ℝ⟯)
    (hforced : ∀ t : C^∞⟮model, M; ℝ⟯,
      inner ℝ z (smoothToH1 g t) =
        (1 + lam) * inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g t)) +
          inner ℝ (h1ToL2 g (smoothToH1 g f)) (h1ToL2 g (smoothToH1 g t)))
    (ψ : TestFunction U ℝ ⊤) :
    let E : Plane → ℝ := fun x ↦
      inner ℝ (chartEllipticCoefficient g p x (h1ChartGradient g p χ hs z x))
        ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) x))
    let F : Plane → ℝ := fun x ↦
      (metricDensity g p x * f ((extChartAt model p).symm x) +
        (lam * metricDensity g p x) * h1ChartScalar g p χ hs z x) * ψ x
    IntegrableOn E U (volume : Measure Plane) ∧ IntegrableOn F U (volume : Measure Plane) ∧
      (∫ x in U, E x) = ∫ x in U, F x := by
  have hψs : tsupport (ψ : Plane → ℝ) ⊆ (extChartAt model p).target :=
    ψ.tsupport_subset.trans hU
  obtain ⟨hv, _, hvs⟩ := contMDiff_hasCompactSupport_chartScalarExtension p ψ
    (by simpa using ψ.contDiff) ψ.hasCompactSupport hψs
  let v : C^∞⟮model, M; ℝ⟯ := ⟨chartScalarExtension p ψ, hv⟩
  have hvχ : ∀ x ∈ tsupport (v : M → ℝ), (χ : M → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := chartExtension_support p ψ ψ.hasCompactSupport hψs hx
    exact hχ y (ψ.tsupport_subset hy)
  have hloc : chartScalarLocalization p v = (ψ : Plane → ℝ) :=
    chartLocalization_extension p ψ hψs
  let W := chartEnergyCoefficientTest g p v hvs
  have hpair := completed_chart_energy_pairing g p χ hs v W
    (smooth_chart_energy_pairing g p χ hs v hvs hvχ) z
  obtain ⟨hMi, hMe⟩ := h1_chart_mass_pairing g p χ hs v hvs
    (fun x hx ↦ (hvχ x hx).eq_of_nhds) z
  obtain ⟨hSi, hSe⟩ := smooth_chart_forcing_pairing g p f v hvs
  rw [hloc] at hMi hMe hSi hSe
  have hL2 : inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g v)) =
      ∫ y, h1ToL2 g z y * v y ∂riemannianVolume g := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h1ToL2_coeFn g v] with y hy
    simp only [hy, Real.inner_apply]
  have hbalance : inner ℝ (h1ChartGradient g p χ hs z) W =
      lam * (∫ x, metricDensity g p x * h1ChartScalar g p χ hs z x * ψ x) +
        ∫ x, metricDensity g p x * f ((extChartAt model p).symm x) * ψ x := by
    have h := hforced v
    rw [hL2, hMe] at hpair h
    rw [hSe] at h
    linarith
  have hformula : (fun x ↦ inner ℝ (h1ChartGradient g p χ hs z x) (W x)) =ᵐ[volume]
      fun x ↦ inner ℝ (chartEllipticCoefficient g p x (h1ChartGradient g p χ hs z x))
        ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) x)) := by
    filter_upwards [chartEnergyCoefficientTest_coeFn g p v hvs] with x hx
    rw [hloc] at hx
    rw [hx]
    by_cases hxt : x ∈ (extChartAt model p).target
    · exact (((chartEllipticCoefficient_properties g p).2.1 x hxt).1 _ _).symm
    · have hd : fderiv ℝ (ψ : Plane → ℝ) x = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h ↦ hxt (hψs h))
      rw [hd, map_zero, map_zero, inner_zero_right, inner_zero_right]
  have hEi := (L2.integrable_inner (𝕜 := ℝ) (h1ChartGradient g p χ hs z) W).congr hformula
  have hF : (fun x ↦
      (metricDensity g p x * f ((extChartAt model p).symm x) +
        (lam * metricDensity g p x) * h1ChartScalar g p χ hs z x) * ψ x) =
      fun x ↦ metricDensity g p x * f ((extChartAt model p).symm x) * ψ x +
        lam * (metricDensity g p x * h1ChartScalar g p χ hs z x * ψ x) := by
    funext x
    ring
  dsimp only
  refine ⟨hEi.integrableOn, ?_, ?_⟩
  · rw [hF]
    exact (hSi.add (hMi.const_mul lam)).integrableOn
  · calc
      _ = ∫ x, inner ℝ (chartEllipticCoefficient g p x (h1ChartGradient g p χ hs z x))
          ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) x)) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hd : fderiv ℝ (ψ : Plane → ℝ) x = 0 :=
          fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (ψ.tsupport_subset h))
        rw [hd, map_zero, inner_zero_right]
      _ = ∫ x, (metricDensity g p x * f ((extChartAt model p).symm x) +
          (lam * metricDensity g p x) * h1ChartScalar g p χ hs z x) * ψ x := by
        rw [← integral_congr_ae hformula, ← L2.inner_def, hbalance,
          hF, integral_add hSi (hMi.const_mul lam), integral_const_mul, add_comm]
      _ = _ := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]

private theorem local_chart_forcing_pairing
    (g : SmoothMetric M) (p : M) (f : M → ℝ) (v : C^∞⟮model, M; ℝ⟯)
    (hvs : tsupport (v : M → ℝ) ⊆ (extChartAt model p).source)
    (hfv : Continuous (fun x ↦ f x * v x)) :
    Integrable (fun y ↦ f y * v y) (riemannianVolume g) ∧
    Integrable (fun x ↦ metricDensity g p x * f ((extChartAt model p).symm x) *
      chartScalarLocalization p v x) (volume : Measure Plane) ∧
      (∫ y, f y * v y ∂riemannianVolume g) =
        ∫ x, metricDensity g p x * f ((extChartAt model p).symm x) *
          chartScalarLocalization p v x := by
  have hmass : Integrable (fun y ↦ f y * v y) (riemannianVolume g) :=
    hfv.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hvol : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hmassc : Integrable (fun y ↦ f y * v y) (metricChartVolume g p) := by
    rw [← hvol]
    exact hmass.restrict
  obtain ⟨hmi, hme⟩ := integral_metricChartVolume g p _
    hfv.measurable hmassc
  have hformula :
      (fun x ↦ metricDensity g p x *
        (f ((extChartAt model p).symm x) * v ((extChartAt model p).symm x)))
        =ᵐ[(volume : Measure Plane).restrict (extChartAt model p).target]
      fun x ↦ metricDensity g p x * f ((extChartAt model p).symm x) *
        chartScalarLocalization p v x := by
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := model) p).measurableSet]
      with x hx
    have hloc : chartScalarLocalization p v x = v ((extChartAt model p).symm x) := by
      dsimp only [chartScalarLocalization]
      exact Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩
    rw [hloc, mul_assoc]
  have hoff : ∀ x ∉ (extChartAt model p).target,
      metricDensity g p x * f ((extChartAt model p).symm x) *
        chartScalarLocalization p v x = 0 := by
    intro x hx
    have hvloc := contDiff_hasCompactSupport_chartScalarLocalization p v v.contMDiff
      (HasCompactSupport.of_compactSpace _) hvs
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hvloc.2.2 h)), mul_zero]
  refine ⟨hmass, IntegrableOn.integrable_of_forall_notMem_eq_zero (hmi.congr hformula) hoff, ?_⟩
  calc
    _ = ∫ y, f y * v y ∂metricChartVolume g p := by
      rw [← hvol]
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hvs h)), mul_zero]
    _ = _ := hme.trans ((integral_congr_ae hformula).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hoff))

/-- A native H1 equation tested only inside an open set gives the actual
chart divergence equation there. The force is globally L2 and smooth only on
that open set; both chart test integrands are proved integrable. -/
theorem h1_local_forcing_chart_divergence_on
    (g : SmoothMetric M) (z : H1 g) (f : M → ℝ)
    (_hfL2 : MemLp f 2 (riemannianVolume g)) (O : Set M) (hO : IsOpen O)
    (hf : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f O) (lam : ℝ)
    (hweak : ∀ t : C^∞⟮model, M; ℝ⟯, tsupport (t : M → ℝ) ⊆ O →
      inner ℝ z (smoothToH1 g t) =
        ∫ x, ((1 + lam) * h1ToL2 g z x + f x) * t x ∂riemannianVolume g)
    (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TopologicalSpace.Opens Plane)
    (hUt : (U : Set Plane) ⊆ (extChartAt model p).target)
    (hUO : ∀ x ∈ U, (extChartAt model p).symm x ∈ O)
    (hχ : ∀ x ∈ U, (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm x)]
      fun _ ↦ (1 : ℝ)) (ψ : TestFunction U ℝ ⊤) :
    let E : Plane → ℝ := fun x ↦
      inner ℝ (chartEllipticCoefficient g p x (h1ChartGradient g p χ hs z x))
        ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) x))
    let F : Plane → ℝ := fun x ↦
      (metricDensity g p x * f ((extChartAt model p).symm x) +
        (lam * metricDensity g p x) * h1ChartScalar g p χ hs z x) * ψ x
    IntegrableOn E U (volume : Measure Plane) ∧
      IntegrableOn F U (volume : Measure Plane) ∧
      (∫ x in U, E x) = ∫ x in U, F x := by
  have hψs : tsupport (ψ : Plane → ℝ) ⊆ (extChartAt model p).target :=
    ψ.tsupport_subset.trans hUt
  obtain ⟨hv, _, hvs⟩ := contMDiff_hasCompactSupport_chartScalarExtension p ψ
    (by simpa using ψ.contDiff) ψ.hasCompactSupport hψs
  let v : C^∞⟮model, M; ℝ⟯ := ⟨chartScalarExtension p ψ, hv⟩
  have hvχ : ∀ x ∈ tsupport (v : M → ℝ), (χ : M → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := chartExtension_support p ψ ψ.hasCompactSupport hψs hx
    exact hχ y (ψ.tsupport_subset hy)
  have hvO : tsupport (v : M → ℝ) ⊆ O := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := chartExtension_support p ψ ψ.hasCompactSupport hψs hx
    exact hUO y (ψ.tsupport_subset hy)
  have hfv : Continuous (fun x ↦ f x * v x) :=
    (hf.continuousOn.mul v.contMDiff.continuous.continuousOn).continuous_of_tsupport_subset
      hO (tsupport_mul_subset_right.trans hvO)
  have hloc : chartScalarLocalization p v = (ψ : Plane → ℝ) :=
    chartLocalization_extension p ψ hψs
  let W := chartEnergyCoefficientTest g p v hvs
  have hpair := completed_chart_energy_pairing g p χ hs v W
    (smooth_chart_energy_pairing g p χ hs v hvs hvχ) z
  obtain ⟨hMi, hMe⟩ := h1_chart_mass_pairing g p χ hs v hvs
    (fun x hx ↦ (hvχ x hx).eq_of_nhds) z
  obtain ⟨hfvi, hSi, hSe⟩ := local_chart_forcing_pairing g p f v hvs hfv
  rw [hloc] at hMi hMe hSi hSe
  have hL2 : inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g v)) =
      ∫ y, h1ToL2 g z y * v y ∂riemannianVolume g := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h1ToL2_coeFn g v] with y hy
    simp only [hy, Real.inner_apply]
  have hmassi : Integrable (fun y ↦ h1ToL2 g z y * v y) (riemannianVolume g) := by
    refine (L2.integrable_inner (𝕜 := ℝ) (h1ToL2 g z)
      (h1ToL2 g (smoothToH1 g v))).congr ?_
    filter_upwards [h1ToL2_coeFn g v] with y hy
    simp only [Real.inner_apply, hy]
  have hweakv : inner ℝ z (smoothToH1 g v) =
      (1 + lam) * (∫ y, h1ToL2 g z y * v y ∂riemannianVolume g) +
        ∫ y, f y * v y ∂riemannianVolume g := by
    rw [hweak v hvO]
    calc
      _ = ∫ y, (1 + lam) * (h1ToL2 g z y * v y) + f y * v y ∂riemannianVolume g := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun y ↦ by ring)
      _ = _ := by
        rw [integral_add (hmassi.const_mul (1 + lam)) hfvi, integral_const_mul]
  have hbalance : inner ℝ (h1ChartGradient g p χ hs z) W =
      lam * (∫ x, metricDensity g p x * h1ChartScalar g p χ hs z x * ψ x) +
        ∫ x, metricDensity g p x * f ((extChartAt model p).symm x) * ψ x := by
    rw [hL2, hMe] at hpair
    rw [hMe, hSe] at hweakv
    linarith
  have hformula : (fun x ↦ inner ℝ (h1ChartGradient g p χ hs z x) (W x)) =ᵐ[volume]
      fun x ↦ inner ℝ (chartEllipticCoefficient g p x (h1ChartGradient g p χ hs z x))
        ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) x)) := by
    filter_upwards [chartEnergyCoefficientTest_coeFn g p v hvs] with x hx
    rw [hloc] at hx
    rw [hx]
    by_cases hxt : x ∈ (extChartAt model p).target
    · exact (((chartEllipticCoefficient_properties g p).2.1 x hxt).1 _ _).symm
    · have hd : fderiv ℝ (ψ : Plane → ℝ) x = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h ↦ hxt (hψs h))
      rw [hd, map_zero, map_zero, inner_zero_right, inner_zero_right]
  have hEi := (L2.integrable_inner (𝕜 := ℝ) (h1ChartGradient g p χ hs z) W).congr hformula
  have hF : (fun x ↦
      (metricDensity g p x * f ((extChartAt model p).symm x) +
        (lam * metricDensity g p x) * h1ChartScalar g p χ hs z x) * ψ x) =
      fun x ↦ metricDensity g p x * f ((extChartAt model p).symm x) * ψ x +
        lam * (metricDensity g p x * h1ChartScalar g p χ hs z x * ψ x) := by
    funext x
    ring
  dsimp only
  refine ⟨hEi.integrableOn, ?_, ?_⟩
  · rw [hF]
    exact (hSi.add (hMi.const_mul lam)).integrableOn
  · calc
      _ = ∫ x, inner ℝ (chartEllipticCoefficient g p x (h1ChartGradient g p χ hs z x))
          ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) x)) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hd : fderiv ℝ (ψ : Plane → ℝ) x = 0 :=
          fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (ψ.tsupport_subset h))
        rw [hd, map_zero, inner_zero_right]
      _ = ∫ x, (metricDensity g p x * f ((extChartAt model p).symm x) +
          (lam * metricDensity g p x) * h1ChartScalar g p χ hs z x) * ψ x := by
        rw [← integral_congr_ae hformula, ← L2.inner_def, hbalance,
          hF, integral_add hSi (hMi.const_mul lam), integral_const_mul, add_comm]
      _ = _ := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]

end CriticalPoint
