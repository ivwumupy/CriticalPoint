module

public import CriticalPoint.Analysis.H1ChartWeakEigen
public import CriticalPoint.Analysis.WeakL2JetSmooth
public import CriticalPoint.Analysis.LocalEllipticSystemRegularity
public import CriticalPoint.Geometry.RiemannianVolumePositive
public import CriticalPoint.Geometry.ChartScalarExtension
import Mathlib.Topology.Compactness.Lindelof

/-!
# Local smoothness of forced native H1 solutions

For a smooth metric on a compact Hausdorff smooth Borel surface, a solution in
the original Dirichlet H1 completion has a smooth representative on any open
set where its L2 forcing is smooth. The hypothesis is the completed weak
equation tested against actual smooth scalars supported in that open set. The
representative agrees almost everywhere there for the original Riemannian
volume. Neither the force nor the representative needs to be smooth outside
the prescribed open set.

Choose a chart cutoff equal to one on a smaller ball lying in the open set.
`h1_local_forcing_chart_divergence_on` supplies the actual metric divergence
equation with density-weighted forcing and potential. Specializing
`local_elliptic_system_all_weak_jets` to one scalar component gives all weak
jets; `exists_local_smooth_ae_eq_of_all_weakJet` then gives local smooth
representatives. The metric chart measure transports their almost-everywhere
identities back to the surface. Full support of the volume forces pointwise
agreement on overlaps, and a countable open subcover gives one representative
on the entire open set, which need not be compact.

This is the local elliptic regularity needed for the H1 reduced Green correction
away from its pole in Uhlenbeck (1976), pp. 1062–1063, 1067–1069, supporting the
genericity input cited in Gu–Yau, `critical-points.pdf`, p. 2. The argument uses
the existing metric, H1 localization, elliptic coefficient and volume, and
proves regularity from the genuine weak equation.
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

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem exists_chart_cutoff_ball (p : M) (O : Set M) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ (χ : C^∞⟮model, M; ℝ⟯) (r : ℝ), 0 < r ∧
      tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source ∧
      closedBall (extChartAt model p p) (2 * r) ⊆ (extChartAt model p).target ∧
      (∀ z ∈ closedBall (extChartAt model p p) (2 * r),
        (extChartAt model p).symm z ∈ O) ∧
      ∀ z ∈ ball (extChartAt model p p) (2 * r),
        (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model p).symm z)] fun _ ↦ (1 : ℝ) := by
  let e := extChartAt model p
  have hnear : IsOpen (e.target ∩ e.symm ⁻¹' O) :=
    (continuousOn_extChartAt_symm (I := model) p).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := model) p) hO
  have hpnear : e p ∈ e.target ∩ e.symm ⁻¹' O :=
    ⟨mem_extChartAt_target p, by simpa only [mem_preimage, e.left_inv (mem_extChartAt_source p)] using hpO⟩
  obtain ⟨R, hR, hballO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hnear.mem_nhds hpnear)
  have hball : closedBall (e p) R ⊆ e.target := hballO.trans inter_subset_left
  let η : ContDiffBump (e p) := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  have hηs : tsupport (η : Plane → ℝ) ⊆ e.target := by
    rw [η.tsupport_eq]
    exact (closedBall_subset_closedBall (by dsimp [η]; linarith)).trans hball
  obtain ⟨hχ, _, hχs⟩ := contMDiff_hasCompactSupport_chartScalarExtension p η
    η.contDiff η.hasCompactSupport hηs
  let χ : C^∞⟮model, M; ℝ⟯ := ⟨chartScalarExtension p η, hχ⟩
  refine ⟨χ, R / 4, by positivity, hχs, ?_, ?_, ?_⟩
  · exact (closedBall_subset_closedBall (by linarith)).trans hball
  · intro z hz
    exact (hballO ((closedBall_subset_closedBall (by linarith)) hz)).2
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

/-- Local representatives glue on the prescribed open set, using a countable
cover rather than compactness of that open set. -/
private theorem smoothOn_of_local_representatives
    (g : SmoothMetric M) (O : Set M) (w : M → ℝ)
    (hlocal : ∀ p : O, ∃ V : TopologicalSpace.Opens M,
      (p : M) ∈ V ∧ (V : Set M) ⊆ O ∧
      ∃ F : M → ℝ, ContMDiffOn model 𝓘(ℝ, ℝ) ∞ F V ∧
        F =ᵐ[(riemannianVolume g).restrict V] w) :
    ∃ f : M → ℝ, ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f O ∧
      f =ᵐ[(riemannianVolume g).restrict O] w := by
  classical
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact Plane M
  choose V hpV hVO F hF heq using hlocal
  have hover (p q : O) : EqOn (F p) (F q) ((V p : Set M) ∩ V q) := by
    have hp : F p =ᵐ[(riemannianVolume g).restrict ((V p : Set M) ∩ V q)] w :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (heq p)
    have hq : F q =ᵐ[(riemannianVolume g).restrict ((V p : Set M) ∩ V q)] w :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (heq q)
    exact (riemannianVolume g).eqOn_open_of_ae_eq (hp.trans hq.symm)
      ((V p).isOpen.inter (V q).isOpen)
      ((hF p).continuousOn.mono inter_subset_left)
      ((hF q).continuousOn.mono inter_subset_right)
  let f : M → ℝ := fun x ↦ if hx : x ∈ O then F ⟨x, hx⟩ x else 0
  have hfF (p : O) : EqOn f (F p) (V p) := by
    intro x hx
    have hxO : x ∈ O := hVO p hx
    simp only [f, dite_eq_left hxO]
    exact hover ⟨x, hxO⟩ p ⟨hpV ⟨x, hxO⟩, hx⟩
  have hf : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f O := by
    intro x hx
    let p : O := ⟨x, hx⟩
    have hloc : f =ᶠ[𝓝 x] F p := by
      filter_upwards [(V p).isOpen.mem_nhds (hpV p)] with y hy
      exact hfF p hy
    exact (((hF p x (hpV p)).contMDiffAt ((V p).isOpen.mem_nhds (hpV p))).congr_of_eventuallyEq
      hloc).contMDiffWithinAt
  refine ⟨f, hf, ?_⟩
  have hcover : (⋃ p : O, (V p : Set M)) = O := by
    apply Subset.antisymm
    · exact iUnion_subset hVO
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hpV ⟨x, hx⟩⟩
  obtain ⟨s, hs, hsu⟩ := eq_open_union_countable (fun p : O ↦ (V p : Set M))
    (fun p ↦ (V p).isOpen)
  have hsae : f =ᵐ[(riemannianVolume g).restrict (⋃ p ∈ s, (V p : Set M))] w := by
    apply (ae_eq_restrict_biUnion_iff (fun p : O ↦ (V p : Set M)) hs f w).mpr
    intro p _
    filter_upwards [heq p, ae_restrict_mem (V p).isOpen.measurableSet] with x hxe hxV
    exact (hfF p hxV).trans hxe
  simpa only [hsu, hcover] using hsae

private theorem smoothOn_representative_of_chart_weakJets
    (g : SmoothMetric M) (z : H1 g) (O : Set M)
    (hlocal : ∀ p : O, ∃ (χ : C^∞⟮model, M; ℝ⟯)
      (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model (p : M)).source)
      (U : TopologicalSpace.Opens Plane),
      extChartAt model (p : M) p ∈ U ∧ (U : Set Plane) ⊆ (extChartAt model (p : M)).target ∧
      (∀ x ∈ U, (extChartAt model (p : M)).symm x ∈ O) ∧
      (∀ x ∈ U, (χ : M → ℝ) =ᶠ[𝓝 ((extChartAt model (p : M)).symm x)] fun _ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ, ∃ C : ℝ, HasL2WeakJet U n (h1ChartScalar g (p : M) χ hs z) C) :
    ∃ u : M → ℝ, ContMDiffOn model 𝓘(ℝ, ℝ) ∞ u O ∧
      u =ᵐ[(riemannianVolume g).restrict O] h1ToL2 g z := by
  have hlocalSmooth : ∀ p : O, ∃ V : TopologicalSpace.Opens M, (p : M) ∈ V ∧
      (V : Set M) ⊆ O ∧
      ∃ F : M → ℝ, ContMDiffOn model 𝓘(ℝ, ℝ) ∞ F V ∧
        F =ᵐ[(riemannianVolume g).restrict V] (h1ToL2 g z) := by
    intro p
    obtain ⟨χ, hs, U, hpU, hUt, hUO, hχ, hjets⟩ := hlocal p
    let e := extChartAt model (p : M)
    obtain ⟨r, hr, hball, f, hf, hfeq⟩ :=
      exists_local_smooth_ae_eq_of_all_weakJet hjets (e (p : M)) hpU
    let η : ContDiffBump (e (p : M)) := ⟨r, 3 * r / 2, hr, by linarith⟩
    have hηs : tsupport (fun x ↦ η x * f x) ⊆ e.target := by
      apply (tsupport_mul_subset_left (f := (η : Plane → ℝ)) (g := f)).trans
      rw [η.tsupport_eq]
      exact (closedBall_subset_closedBall (by dsimp [η]; linarith)).trans (hball.trans hUt)
    obtain ⟨hF, _hFc, _hFs⟩ := contMDiff_hasCompactSupport_chartScalarExtension (p : M)
      (fun x ↦ η x * f x) (η.contDiff.mul hf) η.hasCompactSupport.mul_right hηs
    let F : C^∞⟮model, M; ℝ⟯ := ⟨chartScalarExtension (p : M) (fun x ↦ η x * f x), hF⟩
    let W : TopologicalSpace.Opens Plane := ⟨ball (e (p : M)) r, isOpen_ball⟩
    let V : TopologicalSpace.Opens M := ⟨e.source ∩ e ⁻¹' (W : Set Plane),
      (continuousOn_extChartAt (I := model) (p : M)).isOpen_inter_preimage
        (isOpen_extChartAt_source (I := model) (p : M)) W.isOpen⟩
    have hWUt : (W : Set Plane) ⊆ (U : Set Plane) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball
    have hWtarget : (W : Set Plane) ⊆ e.target := hWUt.trans hUt
    have hplane : ∀ᵐ x ∂(volume : Measure Plane).restrict W,
        F (e.symm x) = h1ToL2 g z (e.symm x) := by
      filter_upwards [hfeq, ae_restrict_of_ae (h1ChartScalar_coeFn g (p : M) χ hs z),
        ae_restrict_mem W.isOpen.measurableSet] with x hfx hscalar hx
      have hxt := hWtarget hx
      have hloc : chartScalarLocalization (p : M) (fun y ↦ χ y * h1ToL2 g z y) x =
          χ (e.symm x) * h1ToL2 g z (e.symm x) := by
        dsimp only [chartScalarLocalization]
        exact Subtype.val_injective.extend_apply _ _ ⟨x, hxt⟩
      calc
        F (e.symm x) = η x * f x := by
          change e.source.indicator (fun y ↦ η (e y) * f (e y)) (e.symm x) = _
          rw [indicator_of_mem (e.map_target hxt), e.right_inv hxt]
        _ = f x := by rw [η.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]
        _ = h1ChartScalar g (p : M) χ hs z x := hfx
        _ = χ (e.symm x) * h1ToL2 g z (e.symm x) := hscalar.trans hloc
        _ = h1ToL2 g z (e.symm x) := by rw [(hχ x (hWUt hx)).eq_of_nhds, one_mul]
    have hmeas : MeasurableSet {x | F x = h1ToL2 g z x} :=
      measurableSet_eq_fun F.contMDiff.continuous.measurable (Lp.stronglyMeasurable (h1ToL2 g z)).measurable
    refine ⟨V, ⟨mem_extChartAt_source (p : M), mem_ball_self hr⟩,
      ?_, F, F.contMDiff.contMDiffOn, ?_⟩
    · intro x hx
      have h := hUO (e x) (hWUt hx.2)
      rwa [e.left_inv hx.1] at h
    · exact ae_chart_preimage_of_ae g (p : M) W _ hmeas hplane
  exact smoothOn_of_local_representatives g O (h1ToL2 g z) hlocalSmooth

/-- A native H1 solution with globally L2 forcing smooth on an open set has
one smooth representative there. The completed weak equation is required only
for genuine smooth scalar tests whose support lies in that open set. -/
theorem exists_smoothOn_representative_of_h1_local_forcing
    (g : SmoothMetric M) (z : H1 g) (f : M → ℝ)
    (hfL2 : MemLp f 2 (riemannianVolume g)) (O : Set M) (hO : IsOpen O)
    (hf : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f O) (lam : ℝ)
    (hweak : ∀ t : C^∞⟮model, M; ℝ⟯, tsupport (t : M → ℝ) ⊆ O →
      inner ℝ z (smoothToH1 g t) =
        ∫ x, ((1 + lam) * h1ToL2 g z x + f x) * t x ∂riemannianVolume g) :
    ∃ u : M → ℝ, ContMDiffOn model 𝓘(ℝ, ℝ) ∞ u O ∧
      u =ᵐ[(riemannianVolume g).restrict O] h1ToL2 g z := by
  apply smoothOn_representative_of_chart_weakJets g z O
  intro p
  obtain ⟨χ, r, hr, hs, hball, hballO, hχ⟩ := exists_chart_cutoff_ball (p : M) O hO p.property
  let a : Plane := extChartAt model (p : M) p
  let U : TopologicalSpace.Opens Plane := ⟨ball a (2 * r), isOpen_ball⟩
  let V : TopologicalSpace.Opens Plane := ⟨ball a r, isOpen_ball⟩
  have hUt : (U : Set Plane) ⊆ (extChartAt model (p : M)).target :=
    ball_subset_closedBall.trans hball
  have hUO : ∀ x ∈ U, (extChartAt model (p : M)).symm x ∈ O :=
    fun x hx ↦ hballO x (ball_subset_closedBall hx)
  have hVU : (V : Set Plane) ⊆ (U : Set Plane) := ball_subset_ball (by linarith)
  have hu : MemLp (h1ChartScalar g (p : M) χ hs z) 2 ((volume : Measure Plane).restrict U) :=
    (Lp.memLp (h1ChartScalar g (p : M) χ hs z)).restrict U
  have hG : MemLp (h1ChartGradient g (p : M) χ hs z) 2 ((volume : Measure Plane).restrict U) :=
    (Lp.memLp (h1ChartGradient g (p : M) χ hs z)).restrict U
  have hgrad := h1ChartGradient_weakGradient_on g (p : M) χ hs z U
  let F : Plane → ℝ := fun x ↦ metricDensity g (p : M) x *
    f ((extChartAt model (p : M)).symm x)
  let b : Plane → ℝ := fun x ↦ lam * metricDensity g (p : M) x
  have hweakChart : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, inner ℝ
        (chartEllipticCoefficient g (p : M) x (h1ChartGradient g (p : M) χ hs z x))
        ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) x))) =
      ∫ x in U, (F x + b x * h1ChartScalar g (p : M) χ hs z x) * ψ x := by
    intro ψ
    exact (h1_local_forcing_chart_divergence_on g z f hfL2 O hO hf lam hweak
      (p : M) χ hs U hUt hUO hχ ψ).2.2
  obtain ⟨c, _L, hc, _hL, hAc⟩ := (chartEllipticCoefficient_properties g (p : M)).2.2
    (closedBall a (2 * r)) (isCompact_closedBall _ _) hball
  have hA : ContDiffOn ℝ ∞ (chartEllipticCoefficient g (p : M)) (U : Set Plane) :=
    (chartEllipticCoefficient_properties g (p : M)).1.mono hUt
  have hρ : ContDiffOn ℝ ∞ (metricDensity g (p : M)) (U : Set Plane) :=
    ((metricDensity_pos_and_contDiffOn g (p : M)).2.mono hUt)
  have hF : ContDiffOn ℝ ∞ F (U : Set Plane) := by
    apply hρ.mul
    exact (hf.comp ((contMDiffOn_extChartAt_symm (I := model) (p : M)).mono hUt) hUO).contDiffOn
  have hb : ContDiffOn ℝ ∞ b (U : Set Plane) := contDiffOn_const.mul hρ
  have hsystem := local_elliptic_system_all_weak_jets (I := Unit)
    (a := a) hr (by linarith : r < 2 * r) hc
    (u := fun _ ↦ (h1ChartScalar g (p : M) χ hs z : Plane → ℝ))
    (G := fun _ ↦ (h1ChartGradient g (p : M) χ hs z : Plane → Plane))
    (F := fun _ ↦ F) (A := chartEllipticCoefficient g (p : M))
    (B := fun _ _ _ _ ↦ 0) (Z := fun _ _ ↦ b)
    (fun _ ↦ hu) (fun _ ↦ hG) (fun _ ↦ hgrad)
    (fun _ ψ ↦ by simpa [U] using hweakChart ψ)
    hA (fun _ ↦ hF) (fun _ _ _ ↦ contDiffOn_const) (fun _ _ ↦ hb)
    (fun x hx v ↦ (hAc x (ball_subset_closedBall hx) v).1)
  refine ⟨χ, hs, V, mem_ball_self hr, hVU.trans hUt,
    fun x hx ↦ hUO x (hVU hx), fun x hx ↦ hχ x (hVU hx), ?_⟩
  intro n
  obtain ⟨D, hD⟩ := hsystem n
  exact ⟨D, hD ()⟩

end CriticalPoint
