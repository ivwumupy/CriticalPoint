module

public import CriticalPoint.Analysis.H1ChartWeakEigen
public import CriticalPoint.Analysis.WeakL2JetSmooth
public import CriticalPoint.Analysis.LocalEllipticBootstrap
public import CriticalPoint.Analysis.LocalEllipticSystemRegularity
public import CriticalPoint.Spectral.H1Inclusion
public import CriticalPoint.Geometry.RiemannianVolumePositive
public import CriticalPoint.Geometry.ChartScalarExtension

/-!
# Smoothness of native H1 weak solutions for the original surface metric

For any smooth Riemannian metric on a compact Hausdorff smooth Borel surface,
`exists_smooth_representative_of_h1_weak_eigen` and
`exists_smooth_representative_of_h1_weak_forced` prove that every element of the
native Dirichlet H1 completion satisfying its actual weak eigen-equation, or
that equation with a smooth forcing term, is exactly the H1 image of a genuine
smooth real function. The spectral parameter is an arbitrary real number.
No nonemptiness, connectedness, isothermal atlas, simplicity, coefficient bound
or regularity premise is required.

In a true metric chart we construct a genuine global smooth cutoff supported
inside the chart source and locally equal to one on an inverse coordinate ball.
The actual completed chart scalar and gradient obey their native weak gradient
identity and the original density-weighted divergence equation. The actual
coefficient is smooth and uniformly coercive on the compact coordinate ball.
The native local elliptic bootstrap therefore supplies all actual L2 weak jets
on a smaller fixed ball. In the forced case, the smooth source is the original
forcing pulled back by the inverse chart and multiplied by the metric density;
the finite-system bootstrap applies with one component, zero first-order terms,
and zeroth-order coefficient equal to the spectral parameter times that density.
The proved Sobolev bridge yields a true local smooth representative of the
original completed chart scalar.

A second compact chart cutoff extends that representative to a genuine smooth
surface function. The actual completed-scalar representative formula and the
locally-one first cutoff identify it with the original H1-to-L2 representative.
The genuine metric-chart map/comap and density formula transport this planar
almost-everywhere equality to the original Riemannian volume. Full support makes
the smooth local representatives equal on overlaps; compactness supplies a
finite cover for their glued almost-everywhere identification. Finally the
proved injectivity of the original H1-to-L2 inclusion gives the exact H1 equality.

This is standard elliptic regularity for the original geometric spectral
realization and smooth forced inverse used in the Uhlenbeck input underlying
Gu–Yau, `critical-points.pdf`, p. 2, Theorem 1.2; see Uhlenbeck, pp. 1063–1064,
for the elliptic inverse background. The actual chart PDE, elliptic bootstraps
and Sobolev representative arguments are supplied by `H1ChartWeakEigen`,
`LocalEllipticBootstrap`, `LocalEllipticSystemRegularity` and `WeakL2JetSmooth`;
the construction never replaces the original metric, H1 space, weak equation
or volume.
-/

public section

open Bundle Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- Genuine planar almost-everywhere data on an open subchart push to the
original restricted Riemannian volume through the actual metric chart measure. -/
private theorem ae_chart_preimage_of_ae (g : SmoothMetric M) (p : M)
    (W : TopologicalSpace.Opens Plane) (P : M → Prop)
    (hPm : MeasurableSet {x | P x})
    (hP : ∀ᵐ z ∂(volume : Measure Plane).restrict W,
      P ((extChartAt model p).symm z)) :
    ∀ᵐ x ∂(riemannianVolume g).restrict
      ((extChartAt model p).source ∩ (extChartAt model p) ⁻¹' (W : Set Plane)), P x := by
  let e := extChartAt model p
  let T : Set Plane := e.target
  let V : Set M := e.source ∩ e ⁻¹' (W : Set Plane)
  let ρ : Plane → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (metricDensity g p z)
  let ν : Measure Plane := ((volume : Measure Plane).restrict T).withDensity ρ
  have hT : MeasurableSet T := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hV : IsOpen V := (continuousOn_extChartAt (I := model) p).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := model) p) W.isOpen
  have hP₀ : ∀ᵐ z ∂(volume : Measure Plane), z ∈ (W : Set Plane) → P (e.symm z) :=
    (ae_restrict_iff' W.isOpen.measurableSet).mp hP
  have hPν : ∀ᵐ z ∂ν, z ∈ (W : Set Plane) → P (e.symm z) :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae hP₀)
  have hPi : ∀ᵐ z : T ∂ν.comap (Subtype.val : T → Plane),
      e.symm z ∈ V → P (e.symm z) := by
    have ht : ∀ᵐ z : T ∂ν.comap (Subtype.val : T → Plane), z.val ∈ (W : Set Plane) → P (e.symm z) :=
      (ae_restrict_iff_subtype hT).mp (ae_restrict_of_ae hPν)
    filter_upwards [ht] with z hz hzV
    apply hz
    have hy := hzV.2
    change e (e.symm z) ∈ (W : Set Plane) at hy
    rwa [e.right_inv z.property] at hy
  have hi : Measurable (fun z : T ↦ e.symm z) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable
  have hmeas : MeasurableSet {x | x ∈ V → P x} := by
    have hset : {x | x ∈ V → P x} = Vᶜ ∪ {x | P x} := by
      ext x
      change (x ∈ V → P x) ↔ (x ∉ V ∨ P x)
      exact imp_iff_not_or
    rw [hset]
    exact hV.measurableSet.compl.union hPm
  have hPc : ∀ᵐ x ∂metricChartVolume g p, x ∈ V → P x := by
    change ∀ᵐ x ∂(ν.comap (Subtype.val : T → Plane)).map (fun z : T ↦ e.symm z),
      x ∈ V → P x
    exact (ae_map_iff hi.aemeasurable hmeas).mpr hPi
  have hvol : (riemannianVolume g).restrict e.source = metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  rw [← hvol] at hPc
  have hPV := (ae_restrict_iff' hV.measurableSet).mpr hPc
  rw [Measure.restrict_restrict_of_subset (show V ⊆ e.source from inter_subset_left)] at hPV
  exact hPV

/-- Local smooth representatives glue for the actual full-support surface volume. -/
private theorem exists_smooth_ae_eq_of_local_representatives (g : SmoothMetric M) (w : M → ℝ)
    (hlocal : ∀ x : M, ∃ U : TopologicalSpace.Opens M, x ∈ U ∧
      ∃ f : M → ℝ, ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f U ∧
        f =ᵐ[(riemannianVolume g).restrict U] w) :
    ∃ u : C^∞⟮model, M; ℝ⟯, (u : M → ℝ) =ᵐ[riemannianVolume g] w := by
  classical
  choose U hx f hf heq using hlocal
  have hover (p q : M) : EqOn (f p) (f q) ((U p : Set M) ∩ U q) := by
    have hp : f p =ᵐ[(riemannianVolume g).restrict ((U p : Set M) ∩ U q)] w :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (heq p)
    have hq : f q =ᵐ[(riemannianVolume g).restrict ((U p : Set M) ∩ U q)] w :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (heq q)
    exact (riemannianVolume g).eqOn_open_of_ae_eq (hp.trans hq.symm)
      ((U p).isOpen.inter (U q).isOpen)
      ((hf p).continuousOn.mono inter_subset_left)
      ((hf q).continuousOn.mono inter_subset_right)
  let u : M → ℝ := fun x ↦ f x x
  have hueq (p : M) : EqOn u (f p) (U p) := by
    intro x hxp
    exact hover x p ⟨hx x, hxp⟩
  have hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u := by
    apply contMDiff_of_locally_contMDiffOn
    intro x
    refine ⟨U x, (U x).isOpen, hx x, ?_⟩
    exact (hf x).congr (hueq x)
  refine ⟨⟨u, hu⟩, ?_⟩
  change u =ᵐ[riemannianVolume g] w
  have hcover : (univ : Set M) ⊆ ⋃ p : M, (U p : Set M) := by
    intro x _
    exact mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun p ↦ (U p : Set M))
    (fun p ↦ (U p).isOpen) hcover
  have hfull : (⋃ p ∈ s, (U p : Set M)) = univ :=
    Subset.antisymm (subset_univ _) hs
  have hs_ae : u =ᵐ[(riemannianVolume g).restrict (⋃ p ∈ s, (U p : Set M))] w := by
    apply (ae_eq_restrict_biUnion_finset_iff _ _ _ _).mpr
    intro p _
    filter_upwards [heq p, ae_restrict_mem (U p).isOpen.measurableSet] with x hxw hxp
    exact (hueq p hxp).trans hxw
  simpa only [hfull, Measure.restrict_univ] using hs_ae


omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem exists_chart_cutoff_ball (p : M) :
    ∃ (χ : C^∞⟮model, M; ℝ⟯) (r : ℝ), 0 < r ∧
      tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source ∧
      closedBall (extChartAt model p p) (2 * r) ⊆ (extChartAt model p).target ∧
      ∀ z ∈ ball (extChartAt model p p) (2 * r),
        (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm z)] fun _ ↦ (1 : ℝ) := by
  let e := extChartAt model p
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := model) p).mem_nhds (mem_extChartAt_target p))
  let η : ContDiffBump (e p) := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  have hηs : tsupport (η : Plane → ℝ) ⊆ e.target := by
    rw [η.tsupport_eq]
    exact (closedBall_subset_closedBall (by dsimp [η]; linarith)).trans hball
  obtain ⟨hχ, _, hχs⟩ := contMDiff_hasCompactSupport_chartScalarExtension p η
    η.contDiff η.hasCompactSupport hηs
  let χ : C^∞⟮model, M; ℝ⟯ := ⟨chartScalarExtension p η, hχ⟩
  refine ⟨χ, R / 4, by positivity, hχs, ?_, ?_⟩
  · exact (closedBall_subset_closedBall (by linarith)).trans hball
  · intro z hz
    have hzt : z ∈ e.target := hball
      ((closedBall_subset_closedBall (by linarith)) (ball_subset_closedBall hz))
    have hxs := e.map_target hzt
    have hcont : ContinuousAt e (e.symm z) :=
      (continuousOn_extChartAt (I := model) p).continuousAt
        ((isOpen_extChartAt_source (I := model) p).mem_nhds hxs)
    have hballz : ball (e p) (R / 2) ∈ 𝓝 z := by
      apply isOpen_ball.mem_nhds
      simpa only [show 2 * (R / 4) = R / 2 by ring] using hz
    have hpre : ∀ᶠ x in 𝓝 (e.symm z), e x ∈ ball (e p) (R / 2) := by
      apply hcont.tendsto.eventually
      change ball (e p) (R / 2) ∈ 𝓝 (e (e.symm z))
      rwa [e.right_inv hzt]
    have hnear : ∀ᶠ x in 𝓝 (e.symm z), x ∈ e.source ∧ e x ∈ ball (e p) (R / 2) := by
      filter_upwards [(isOpen_extChartAt_source (I := model) p).mem_nhds hxs, hpre] with x hx hy
      exact ⟨hx, hy⟩
    filter_upwards [hnear] with x hx
    change e.source.indicator (η ∘ e) x = 1
    rw [indicator_of_mem hx.1]
    exact η.one_of_mem_closedBall (ball_subset_closedBall hx.2)

private theorem smooth_representative_of_chart_weakJets
    (g : SmoothMetric M) (z : H1 g)
    (hlocal : ∀ p : M, ∃ (χ : C^∞⟮model, M; ℝ⟯)
      (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
      (U : TopologicalSpace.Opens Plane),
      extChartAt model p p ∈ U ∧ (U : Set Plane) ⊆ (extChartAt model p).target ∧
      (∀ x ∈ U, (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm x)] fun _ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ, ∃ C : ℝ, HasL2WeakJet U n (h1ChartScalar g p χ hs z) C) :
    ∃ u : C^∞⟮model, M; ℝ⟯, smoothToH1 g u = z := by
  have hlocalSmooth : ∀ p : M, ∃ V : TopologicalSpace.Opens M, p ∈ V ∧
      ∃ F : M → ℝ, ContMDiffOn model 𝓘(ℝ, ℝ) ∞ F V ∧
        F =ᵐ[(riemannianVolume g).restrict V] (h1ToL2 g z) := by
    intro p
    obtain ⟨χ, hs, U, hpU, hUt, hχ, hjets⟩ := hlocal p
    let e := extChartAt model p
    obtain ⟨r, hr, hball, f, hf, hfeq⟩ :=
      exists_local_smooth_ae_eq_of_all_weakJet hjets (e p) hpU
    let η : ContDiffBump (e p) := ⟨r, 3 * r / 2, hr, by linarith⟩
    have hηs : tsupport (fun x ↦ η x * f x) ⊆ e.target := by
      apply (tsupport_mul_subset_left (f := (η : Plane → ℝ)) (g := f)).trans
      rw [η.tsupport_eq]
      exact (closedBall_subset_closedBall (by dsimp [η]; linarith)).trans (hball.trans hUt)
    obtain ⟨hF, _hFc, _hFs⟩ := contMDiff_hasCompactSupport_chartScalarExtension p
      (fun x ↦ η x * f x) (η.contDiff.mul hf) η.hasCompactSupport.mul_right hηs
    let F : C^∞⟮model, M; ℝ⟯ := ⟨chartScalarExtension p (fun x ↦ η x * f x), hF⟩
    let W : TopologicalSpace.Opens Plane := ⟨ball (e p) r, isOpen_ball⟩
    let V : TopologicalSpace.Opens M := ⟨e.source ∩ e ⁻¹' (W : Set Plane),
      (continuousOn_extChartAt (I := model) p).isOpen_inter_preimage
        (isOpen_extChartAt_source (I := model) p) W.isOpen⟩
    have hWUt : (W : Set Plane) ⊆ (U : Set Plane) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball
    have hWtarget : (W : Set Plane) ⊆ e.target := hWUt.trans hUt
    have hplane : ∀ᵐ x ∂(volume : Measure Plane).restrict W,
        F (e.symm x) = h1ToL2 g z (e.symm x) := by
      filter_upwards [hfeq, ae_restrict_of_ae (h1ChartScalar_coeFn g p χ hs z),
        ae_restrict_mem W.isOpen.measurableSet] with x hfx hscalar hx
      have hxt := hWtarget hx
      have hloc : chartScalarLocalization p (fun y ↦ χ y * h1ToL2 g z y) x =
          χ (e.symm x) * h1ToL2 g z (e.symm x) := by
        dsimp only [chartScalarLocalization]
        exact Subtype.val_injective.extend_apply _ _ ⟨x, hxt⟩
      calc
        F (e.symm x) = η x * f x := by
          change e.source.indicator (fun y ↦ η (e y) * f (e y)) (e.symm x) = _
          rw [indicator_of_mem (e.map_target hxt), e.right_inv hxt]
        _ = f x := by rw [η.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]
        _ = h1ChartScalar g p χ hs z x := hfx
        _ = χ (e.symm x) * h1ToL2 g z (e.symm x) := hscalar.trans hloc
        _ = h1ToL2 g z (e.symm x) := by rw [(hχ x (hWUt hx)).eq_of_nhds, one_mul]
    have hmeas : MeasurableSet {x | F x = h1ToL2 g z x} :=
      measurableSet_eq_fun F.contMDiff.continuous.measurable (Lp.stronglyMeasurable (h1ToL2 g z)).measurable
    refine ⟨V, ⟨mem_extChartAt_source p, mem_ball_self hr⟩,
      F, F.contMDiff.contMDiffOn, ?_⟩
    exact ae_chart_preimage_of_ae g p W _ hmeas hplane
  obtain ⟨u, huae⟩ := exists_smooth_ae_eq_of_local_representatives g (h1ToL2 g z) hlocalSmooth
  refine ⟨u, h1ToL2_injective g ?_⟩
  apply Lp.ext
  exact (h1ToL2_coeFn g u).trans huae

/-- Every eigenfunction for the original native H1 weak surface equation has
an actual smooth representative in that same H1 completion. -/
theorem exists_smooth_representative_of_h1_weak_eigen
    (g : SmoothMetric M) (z : H1 g) (lam : ℝ)
    (heigen : ∀ t : C^∞⟮model, M; ℝ⟯,
      inner ℝ z (smoothToH1 g t) =
        (1 + lam) * inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g t))) :
    ∃ u : C^∞⟮model, M; ℝ⟯, smoothToH1 g u = z := by
  apply smooth_representative_of_chart_weakJets g z
  intro p
  obtain ⟨χ, r, hr, hs, hball, hχ⟩ := exists_chart_cutoff_ball p
  let a : Plane := extChartAt model p p
  let U : TopologicalSpace.Opens Plane := ⟨ball a (2 * r), isOpen_ball⟩
  let V : TopologicalSpace.Opens Plane := ⟨ball a r, isOpen_ball⟩
  have hUt : (U : Set Plane) ⊆ (extChartAt model p).target :=
    ball_subset_closedBall.trans hball
  have hVU : (V : Set Plane) ⊆ (U : Set Plane) := ball_subset_ball (by linarith)
  have hu : MemLp (h1ChartScalar g p χ hs z) 2 ((volume : Measure Plane).restrict U) :=
    (Lp.memLp (h1ChartScalar g p χ hs z)).restrict U
  have hG : MemLp (h1ChartGradient g p χ hs z) 2 ((volume : Measure Plane).restrict U) :=
    (Lp.memLp (h1ChartGradient g p χ hs z)).restrict U
  have hgrad := h1ChartGradient_weakGradient_on g p χ hs z U
  have hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, inner ℝ (chartEllipticCoefficient g p x (h1ChartGradient g p χ hs z x))
        ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) x))) =
      ∫ x in U, ((lam * metricDensity g p x) * h1ChartScalar g p χ hs z x) * ψ x := by
    intro ψ
    exact (h1_weak_eigen_chart_divergence_on g p χ hs U hUt hχ z lam heigen ψ).2.2
  obtain ⟨c, _L, hc, _hL, hAc⟩ := (chartEllipticCoefficient_properties g p).2.2
    (closedBall a (2 * r)) (isCompact_closedBall _ _) hball
  have hA : ContDiffOn ℝ ∞ (chartEllipticCoefficient g p) (U : Set Plane) :=
    (chartEllipticCoefficient_properties g p).1.mono hUt
  have hb : ContDiffOn ℝ ∞ (fun x ↦ lam * metricDensity g p x) (U : Set Plane) :=
    contDiffOn_const.mul ((metricDensity_pos_and_contDiffOn g p).2.mono hUt)
  have hjets := local_elliptic_eigen_all_weak_jets hr (by linarith : r < 2 * r) hc
    hu hG hgrad hweak hA hb
    (fun x hx v ↦ (hAc x (ball_subset_closedBall hx) v).1)
  exact ⟨χ, hs, V, mem_ball_self hr, hVU.trans hUt,
    fun x hx ↦ hχ x (hVU hx), hjets⟩

/-- Every solution of the original native H1 weak surface equation with smooth
forcing has an actual smooth representative in that same H1 completion. -/
theorem exists_smooth_representative_of_h1_weak_forced
    (g : SmoothMetric M) (z : H1 g) (lam : ℝ) (f : C^∞⟮model, M; ℝ⟯)
    (hforced : ∀ t : C^∞⟮model, M; ℝ⟯,
      inner ℝ z (smoothToH1 g t) =
        (1 + lam) * inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g t)) +
          inner ℝ (h1ToL2 g (smoothToH1 g f)) (h1ToL2 g (smoothToH1 g t))) :
    ∃ v : C^∞⟮model, M; ℝ⟯, smoothToH1 g v = z := by
  apply smooth_representative_of_chart_weakJets g z
  intro p
  obtain ⟨χ, r, hr, hs, hball, hχ⟩ := exists_chart_cutoff_ball p
  let a : Plane := extChartAt model p p
  let U : TopologicalSpace.Opens Plane := ⟨ball a (2 * r), isOpen_ball⟩
  let V : TopologicalSpace.Opens Plane := ⟨ball a r, isOpen_ball⟩
  have hUt : (U : Set Plane) ⊆ (extChartAt model p).target :=
    ball_subset_closedBall.trans hball
  have hVU : (V : Set Plane) ⊆ (U : Set Plane) := ball_subset_ball (by linarith)
  have hu : MemLp (h1ChartScalar g p χ hs z) 2 ((volume : Measure Plane).restrict U) :=
    (Lp.memLp (h1ChartScalar g p χ hs z)).restrict U
  have hG : MemLp (h1ChartGradient g p χ hs z) 2 ((volume : Measure Plane).restrict U) :=
    (Lp.memLp (h1ChartGradient g p χ hs z)).restrict U
  have hgrad := h1ChartGradient_weakGradient_on g p χ hs z U
  have hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, inner ℝ (chartEllipticCoefficient g p x (h1ChartGradient g p χ hs z x))
        ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) x))) =
      ∫ x in U, (metricDensity g p x * f ((extChartAt model p).symm x) +
        (lam * metricDensity g p x) * h1ChartScalar g p χ hs z x) * ψ x := by
    intro ψ
    exact (h1_weak_forced_chart_divergence_on g p χ hs U hUt hχ z lam f hforced ψ).2.2
  obtain ⟨c, _L, hc, _hL, hAc⟩ := (chartEllipticCoefficient_properties g p).2.2
    (closedBall a (2 * r)) (isCompact_closedBall _ _) hball
  have hA : ContDiffOn ℝ ∞ (chartEllipticCoefficient g p) (U : Set Plane) :=
    (chartEllipticCoefficient_properties g p).1.mono hUt
  have hf : ContDiffOn ℝ ∞ (fun x ↦ f ((extChartAt model p).symm x))
      (extChartAt model p).target := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) p)
  have hF : ContDiffOn ℝ ∞
      (fun x ↦ metricDensity g p x * f ((extChartAt model p).symm x)) (U : Set Plane) :=
    ((metricDensity_pos_and_contDiffOn g p).2.mul hf).mono hUt
  have hb : ContDiffOn ℝ ∞ (fun x ↦ lam * metricDensity g p x) (U : Set Plane) :=
    contDiffOn_const.mul ((metricDensity_pos_and_contDiffOn g p).2.mono hUt)
  refine ⟨χ, hs, V, mem_ball_self hr, hVU.trans hUt,
    fun x hx ↦ hχ x (hVU hx), ?_⟩
  intro n
  obtain ⟨D, hD⟩ := local_elliptic_system_all_weak_jets (I := Unit)
    hr (by linarith : r < 2 * r) hc
    (u := fun _ ↦ (h1ChartScalar g p χ hs z : Plane → ℝ))
    (F := fun _ x ↦ metricDensity g p x * f ((extChartAt model p).symm x))
    (G := fun _ ↦ (h1ChartGradient g p χ hs z : Plane → Plane))
    (B := fun _ _ _ _ ↦ 0) (Z := fun _ _ x ↦ lam * metricDensity g p x)
    (fun _ ↦ hu) (fun _ ↦ hG) (fun _ ↦ hgrad)
    (fun _ ψ ↦ by
      simpa only [zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_unique] using hweak ψ)
    hA (fun _ ↦ hF) (fun _ _ _ ↦ contDiffOn_const) (fun _ _ ↦ hb)
    (fun x hx v ↦ (hAc x (ball_subset_closedBall hx) v).1) n
  exact ⟨D, hD ()⟩

end CriticalPoint
