module

public import CriticalPoint.Geometry.RiemannianVolume
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Ring

/-!
# Actual Riemannian volume in an arbitrary smooth chart

For the given compact Hausdorff smooth Borel surface and its actual smooth
metric, any open partial homeomorphism to the complex plane whose forward and
inverse maps are smooth sends the source restriction of Riemannian volume to
complex volume weighted by the square root of the inverse-chart Gram determinant.
The Gram matrix uses the literal manifold derivative and canonical tangent-space
identifications in `Complex.orthonormalBasisOneI`. The chart need not be canonical,
conformal, or orientation preserving.

On a canonical-chart overlap, differentiate the inverse-composition identity.
Keep the tangent-space cast until the partial inverse law identifies the
basepoints. Pulling back the original metric gives a mixed-basis Gram congruence;
taking its determinant yields the absolute-Jacobian density law. The explicit
isometry `Complex.orthonormalBasisOneI.repr` identifies complex and planar volume,
so the native Euclidean Jacobian integral theorem applies with its actual
injectivity and differentiability hypotheses.

A private auxiliary measure pulls the weighted complex measure through the true
inverse on the target subtype. Its overlap integrals agree with those of the
existing canonical chart measures. The proved characterization of
`riemannianVolume` and a finite canonical-chart cover identify this auxiliary
measure with the source restriction of the original volume. Finally the true
inverse law and AE-measurable map composition give the stated pushforward.
Only restricted/subtype measurability is needed for partial charts.

Source: the coordinate-volume formula underlying Gu–Yau, `critical-points.pdf`
§5.1, p.16, and geometric integration in Uhlenbeck (1976), p.1063 and
Proposition 2.10, pp.1067–1069. This supplies the arbitrary-chart formula from
which the isothermal density `exp(2σ)` is obtained by evaluating the Gram matrix.
-/

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal Topology Matrix

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

local notation "ℂm" => 𝓘(ℝ, ℂ)

private def chartDensity (g : SmoothMetric M) (c : OpenPartialHomeomorph M ℂ)
    (z : ℂ) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of (fun i j : Fin 2 ↦
    g.inner (c.symm z)
      (mfderiv ℂm model c.symm z
        ((NormedSpace.fromTangentSpace z).symm (Complex.orthonormalBasisOneI i)))
      (mfderiv ℂm model c.symm z
        ((NormedSpace.fromTangentSpace z).symm (Complex.orthonormalBasisOneI j))))))

private lemma inverseChart_mdifferentiableAt (p : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target) :
    MDifferentiableAt model model (extChartAt model p).symm x := by
  simpa [model, mdifferentiableWithinAt_univ] using
    (mdifferentiableWithinAt_extChartAt_symm (I := model) hx)

private lemma smoothChart_transition_mfderiv (p : M)
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    {x : Plane} (hx : x ∈ (extChartAt model p).target)
    (hq : (extChartAt model p).symm x ∈ c.source) (v : Plane) :
    let ψ : Plane → ℂ := c ∘ (extChartAt model p).symm
    (mfderiv ℂm model c.symm (ψ x))
      ((NormedSpace.fromTangentSpace (ψ x)).symm ((fderiv ℝ ψ x) v)) =
    (tangentSpaceCast model ((extChartAt model p).symm x) (c.symm (ψ x)))
      ((mfderiv model model (extChartAt model p).symm x)
        ((NormedSpace.fromTangentSpace x).symm v)) := by
  dsimp only
  let ψ : Plane → ℂ := c ∘ (extChartAt model p).symm
  have hp := inverseChart_mdifferentiableAt p hx
  have hq' := ((hc _ hq).contMDiffAt (c.open_source.mem_nhds hq)).mdifferentiableAt
    (by simp)
  have hψ : MDifferentiableAt model ℂm ψ x := hq'.comp x hp
  have hqi := ((hci _ (c.map_source hq)).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hq))).mdifferentiableAt (by simp)
  have heq : c.symm ∘ ψ =ᶠ[𝓝 x] (extChartAt model p).symm := by
    filter_upwards [hp.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hq)]
      with y hy
    exact c.left_inv hy
  have hd := heq.mfderiv_eq (I := model) (I' := model)
  rw [mfderiv_comp x hqi hψ, mfderiv_eq_fderiv] at hd
  have h := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace x).symm v)) hd
  simpa only [ψ, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using h

private lemma smoothChart_transition_differentiableAt (p : M)
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    {x : Plane} (hx : x ∈ (extChartAt model p).target)
    (hq : (extChartAt model p).symm x ∈ c.source) :
    DifferentiableAt ℝ (c ∘ (extChartAt model p).symm) x := by
  have hq' := ((hc _ hq).contMDiffAt (c.open_source.mem_nhds hq)).mdifferentiableAt
    (by simp)
  exact (hq'.comp x (inverseChart_mdifferentiableAt p hx)).differentiableAt

private lemma smoothChart_density_transition (g : SmoothMetric M) (p : M)
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    {x : Plane} (hx : x ∈ (extChartAt model p).target)
    (hq : (extChartAt model p).symm x ∈ c.source) :
    let ψ : Plane → ℂ := c ∘ (extChartAt model p).symm
    let e := Complex.orthonormalBasisOneI.repr
    metricDensity g p x = |(fderiv ℝ (e ∘ ψ) x).det| * chartDensity g c (ψ x) := by
  let ψ : Plane → ℂ := c ∘ (extChartAt model p).symm
  let e := Complex.orthonormalBasisOneI.repr
  let D : Plane →ₗ[ℝ] ℂ := (fderiv ℝ ψ x).toLinearMap
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let bC := Complex.orthonormalBasisOneI.toBasis
  let J := LinearMap.toMatrix b bC D
  let Lp : Plane →ₗ[ℝ] TangentSpace model ((extChartAt model p).symm x) :=
    (mfderiv model model (extChartAt model p).symm x).toLinearMap.comp
      (NormedSpace.fromTangentSpace x).symm.toLinearMap
  let Lq : ℂ →ₗ[ℝ] TangentSpace model (c.symm (ψ x)) :=
    (mfderiv ℂm model c.symm (ψ x)).toLinearMap.comp
      (NormedSpace.fromTangentSpace (ψ x)).symm.toLinearMap
  let Bp : LinearMap.BilinForm ℝ Plane :=
    (g.inner ((extChartAt model p).symm x)).toBilinForm.comp Lp Lp
  let Bq : LinearMap.BilinForm ℝ ℂ :=
    (g.inner (c.symm (ψ x))).toBilinForm.comp Lq Lq
  have hbase : c.symm (ψ x) = (extChartAt model p).symm x := c.left_inv hq
  have hB : Bp = Bq.comp D D := by
    ext v w
    change g.inner ((extChartAt model p).symm x) (Lp v) (Lp w) =
      g.inner (c.symm (ψ x)) (Lq (D v)) (Lq (D w))
    have hv : Lq (D v) = tangentSpaceCast model ((extChartAt model p).symm x)
        (c.symm (ψ x)) (Lp v) := smoothChart_transition_mfderiv p c hc hci hx hq v
    have hw : Lq (D w) = tangentSpaceCast model ((extChartAt model p).symm x)
        (c.symm (ψ x)) (Lp w) := smoothChart_transition_mfderiv p c hc hci hx hq w
    rw [hv, hw, hbase]
    rfl
  have hp : LinearMap.BilinForm.toMatrix b Bp =
      Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j x) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, Matrix.of_apply]
    rfl
  have hM : LinearMap.BilinForm.toMatrix b Bp =
      J.transpose * LinearMap.BilinForm.toMatrix bC Bq * J := by
    rw [hB]
    exact LinearMap.BilinForm.toMatrix_comp bC b Bq D D
  have hJ : J = LinearMap.toMatrix b b (fderiv ℝ (e ∘ ψ) x).toLinearMap := by
    have hf : fderiv ℝ (e ∘ ψ) x = e.toContinuousLinearMap.comp (fderiv ℝ ψ x) :=
      (e.toContinuousLinearMap.hasFDerivAt.comp x
        (smoothChart_transition_differentiableAt p c hc hx hq).hasFDerivAt).fderiv
    rw [hf]
    ext i j
    simp [J, LinearMap.toMatrix_apply, b, bC, D, e,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  have hdet : Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j x)) =
      (fderiv ℝ (e ∘ ψ) x).det ^ 2 * Matrix.det (LinearMap.BilinForm.toMatrix bC Bq) := by
    rw [← hp, hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hJ,
      LinearMap.det_toMatrix]
    ring
  change Real.sqrt (Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j x))) = _
  rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  congr 1
  unfold chartDensity
  congr 2
  ext i j
  simp only [LinearMap.BilinForm.toMatrix_apply, bC, OrthonormalBasis.coe_toBasis,
    Matrix.of_apply]
  rfl

variable [MeasurableSpace M] [BorelSpace M]

omit [IsManifold model ∞ M] in
private lemma chartImage_measurable (p : M) {S : Set M} (hS : MeasurableSet S)
    (hSp : S ⊆ (extChartAt model p).source) :
    MeasurableSet ((extChartAt model p) '' S) := by
  let U : Set Plane := (extChartAt model p).target
  have hi : Measurable (fun z : U ↦ (extChartAt model p).symm z) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable
  have he : MeasurableEmbedding (Subtype.val : U → Plane) :=
    MeasurableEmbedding.subtype_coe (isOpen_extChartAt_target (I := model) p).measurableSet
  have hpre : MeasurableSet ((Subtype.val : U → Plane) ⁻¹'
      ((extChartAt model p).symm ⁻¹' S)) := hi hS
  have himg := he.measurableSet_preimage.mp hpre
  rw [(extChartAt model p).image_eq_target_inter_inv_preimage hSp]
  simpa only [Subtype.range_coe, inter_comm] using himg

private lemma smoothChart_integral_overlap (g : SmoothMetric M) (p : M)
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    {W : Set M} (hW : MeasurableSet W)
    (hWp : W ⊆ (extChartAt model p).source) (hWc : W ⊆ c.source) :
    metricChartVolume g p W =
      ∫⁻ z in c '' W, ENNReal.ofReal (chartDensity g c z) := by
  let A : Set Plane := (extChartAt model p) '' W
  let e := Complex.orthonormalBasisOneI.repr
  let ψ : Plane → Plane := e ∘ c ∘ (extChartAt model p).symm
  have hA : MeasurableSet A := chartImage_measurable p hW hWp
  have hAoverlap : ∀ x ∈ A, x ∈ (extChartAt model p).target ∧
      (extChartAt model p).symm x ∈ c.source := by
    rintro x ⟨y, hy, rfl⟩
    refine ⟨(extChartAt model p).map_source (hWp hy), ?_⟩
    simpa only [(extChartAt model p).left_inv (hWp hy)] using hWc hy
  have hderiv : ∀ x ∈ A, HasFDerivWithinAt ψ (fderiv ℝ ψ x) A x := by
    intro x hx
    exact (e.toContinuousLinearEquiv.differentiableAt.comp x
      (smoothChart_transition_differentiableAt p c hc
        (hAoverlap x hx).1 (hAoverlap x hx).2)).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn ψ A := by
    intro x hx y hy hxy
    apply (extChartAt model p).symm.injOn (hAoverlap x hx).1 (hAoverlap y hy).1
    exact c.injOn (hAoverlap x hx).2 (hAoverlap y hy).2 (e.injective hxy)
  have hImage : ψ '' A = e '' (c '' W) := by
    change ψ '' ((extChartAt model p) '' W) = _
    rw [Set.image_image, Set.image_image]
    apply Set.EqOn.image_eq
    intro y hy
    change e (c ((extChartAt model p).symm ((extChartAt model p) y))) = e (c y)
    rw [(extChartAt model p).left_inv (hWp hy)]
  have hJac := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure Plane) hA hderiv hinj
    (fun y ↦ ENNReal.ofReal (chartDensity g c (e.symm y)))
  have hVol := Complex.orthonormalBasisOneI.measurePreserving_repr.setLIntegral_comp_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y ↦ ENNReal.ofReal (chartDensity g c (e.symm y))) (c '' W)
  simp only [e, LinearIsometryEquiv.symm_apply_apply] at hVol
  rw [metricChartVolume_apply g p hW, inter_eq_left.mpr hWp, hVol, ← hImage, hJac]
  apply setLIntegral_congr_fun hA
  intro x hx
  dsimp only
  rw [smoothChart_density_transition g p c hc hci
    (hAoverlap x hx).1 (hAoverlap x hx).2, ENNReal.ofReal_mul (abs_nonneg _)]
  simp only [ψ, e, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]

private def smoothChartMeasure (g : SmoothMetric M) (c : OpenPartialHomeomorph M ℂ) :
    Measure M :=
  ((((volume : Measure ℂ).restrict c.target).withDensity
    (fun z ↦ ENNReal.ofReal (chartDensity g c z))).comap
    (Subtype.val : c.target → ℂ)).map (fun z : c.target ↦ c.symm z)

private lemma smoothChartMeasure_apply (g : SmoothMetric M) (c : OpenPartialHomeomorph M ℂ)
    {S : Set M} (hS : MeasurableSet S) :
    smoothChartMeasure g c S =
      ∫⁻ z in c '' (S ∩ c.source), ENNReal.ofReal (chartDensity g c z) := by
  let f : c.target → M := fun z ↦ c.symm z
  have hf : Measurable f := c.symm.continuousOn.domRestrict.measurable
  have he : MeasurableEmbedding (Subtype.val : c.target → ℂ) :=
    MeasurableEmbedding.subtype_coe c.open_target.measurableSet
  let A : Set ℂ := (Subtype.val : c.target → ℂ) '' (f ⁻¹' S)
  have hA : MeasurableSet A := he.measurableSet_image.mpr (hf hS)
  have hAU : A ⊆ c.target := by
    rintro z ⟨u, _, rfl⟩
    exact u.property
  have hImage : A = c '' (S ∩ c.source) := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨c.symm u, ⟨hu, c.map_target u.property⟩, c.right_inv u.property⟩
    · rintro ⟨y, ⟨hyS, hyC⟩, rfl⟩
      refine ⟨⟨c y, c.map_source hyC⟩, ?_, rfl⟩
      change c.symm (c y) ∈ S
      simpa only [c.left_inv hyC] using hyS
  unfold smoothChartMeasure
  rw [Measure.map_apply hf hS, he.comap_apply, withDensity_apply _ hA,
    Measure.restrict_restrict_of_subset hAU]
  exact congrArg (fun T : Set ℂ ↦
    ∫⁻ z in T, ENNReal.ofReal (chartDensity g c z)) hImage

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private lemma exists_fin_chartCover [CompactSpace M] :
    ∃ n : ℕ, ∃ c : Fin n → M, (⋃ i, (extChartAt model (c i)).source) = univ := by
  classical
  have hcover : (univ : Set M) ⊆ ⋃ p : M, (extChartAt model p).source := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M ↦ (extChartAt model p).source)
    (fun p ↦ isOpen_extChartAt_source (I := model) p) hcover
  let c : Fin (Fintype.card s) → M := fun i ↦ (Fintype.equivFin s).symm i
  refine ⟨_, c, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨a, hax⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨ha, hxa⟩ := mem_iUnion.mp hax
  refine mem_iUnion.mpr ⟨(Fintype.equivFin s) ⟨a, ha⟩, ?_⟩
  simpa only [c, Equiv.symm_apply_apply] using hxa

variable [CompactSpace M] [T2Space M]

private lemma riemannianVolume_restrict_smoothChart (g : SmoothMetric M)
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) :
    (riemannianVolume g).restrict c.source = smoothChartMeasure g c := by
  obtain ⟨n, a, ha⟩ := exists_fin_chartCover (M := M)
  apply Measure.ext_of_iUnion_eq_univ ha
  intro i
  apply Measure.ext
  intro S hS
  let p := a i
  have hp : MeasurableSet (extChartAt model p).source :=
    (isOpen_extChartAt_source (I := model) p).measurableSet
  let W := (S ∩ (extChartAt model p).source) ∩ c.source
  have hW : MeasurableSet W := (hS.inter hp).inter c.open_source.measurableSet
  have hWp : W ⊆ (extChartAt model p).source := fun _ hx ↦ hx.1.2
  have hWc : W ⊆ c.source := inter_subset_right
  have hloc : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hval := congrArg (fun μ : Measure M ↦ μ W) hloc
  rw [Measure.restrict_apply hW, inter_eq_left.mpr hWp] at hval
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
    Measure.restrict_apply (hS.inter hp), smoothChartMeasure_apply g c (hS.inter hp)]
  exact hval.trans (smoothChart_integral_overlap g p c hc hci hW hWp hWc)

/-- An arbitrary smooth chart sends the actual Riemannian volume to its literal
inverse-chart Gram density times normalized complex volume. -/
theorem map_riemannianVolume_smoothChart (g : SmoothMetric M)
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target) :
    ((riemannianVolume g).restrict c.source).map c =
      ((volume : Measure ℂ).restrict c.target).withDensity (fun z ↦
        ENNReal.ofReal (Real.sqrt (Matrix.det (Matrix.of (fun i j : Fin 2 ↦
          g.inner (c.symm z)
            (mfderiv ℂm model c.symm z
              ((NormedSpace.fromTangentSpace z).symm (Complex.orthonormalBasisOneI i)))
            (mfderiv ℂm model c.symm z
              ((NormedSpace.fromTangentSpace z).symm (Complex.orthonormalBasisOneI j)))))))) := by
  let ν := ((volume : Measure ℂ).restrict c.target).withDensity
    (fun z ↦ ENNReal.ofReal (chartDensity g c z))
  let f : c.target → M := fun z ↦ c.symm z
  have hf : Measurable f := c.symm.continuousOn.domRestrict.measurable
  have hmap : AEMeasurable c ((ν.comap (Subtype.val : c.target → ℂ)).map f) := by
    change AEMeasurable c (smoothChartMeasure g c)
    rw [← riemannianVolume_restrict_smoothChart g c hc hci]
    exact aemeasurable_restrict_of_measurable_subtype c.open_source.measurableSet
      c.continuousOn.domRestrict.measurable
  rw [riemannianVolume_restrict_smoothChart g c hc hci]
  change ((ν.comap (Subtype.val : c.target → ℂ)).map f).map c = ν
  rw [hmap.map_map_of_aemeasurable hf.aemeasurable]
  have hcomp : c ∘ f = (Subtype.val : c.target → ℂ) := by
    funext z
    exact c.right_inv z.property
  rw [hcomp, map_comap_subtype_coe c.open_target.measurableSet]
  exact (restrict_withDensity c.open_target.measurableSet _).trans
    (congrArg (fun μ : Measure ℂ ↦ μ.withDensity
      (fun z ↦ ENNReal.ofReal (chartDensity g c z)))
      (Measure.restrict_restrict_of_subset (Subset.refl c.target)))

end CriticalPoint
