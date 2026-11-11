module

public import CriticalPoint.Geometry.CurvatureCoordinates
public import CriticalPoint.Geometry.LaplacianCoordinates
import CriticalPoint.Geometry.MetricComponentSmoothness
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Continuity of the actual curvature-invariant differentials

For a fixed point and tangent vector on a smooth real surface, evaluation of
`dK_g` and `d(Δ_g K_g)` is continuous in the actual compact-open C∞ topology on
smooth metrics. Joint injectivity of these two covectors at a fixed point is
therefore open. No compactness, Hausdorff, orientation, or further continuity
hypothesis on the invariant operators is needed.

Singleton chart-compacts first give continuity of every actual metric jet.
A private jet calculus closes this property under smooth composition, products,
finite sums, inversion of nonzero scalars, differentiation, and equality of
germs. The genuine Christoffel and curvature coordinate formulas give the chart
jets of the actual Gaussian curvature; the actual Laplacian coordinate formula
gives the chart jets of its Laplacian. Positivity of the actual metric Gram
determinant justifies every inversion. Thus the two final differential
evaluations use metric derivatives through orders three and five, respectively.
The inverse-chart chain rule transports these chart derivatives back to the
actual manifold differential. All metric-dependent operators install exactly
the bundle induced by their metric argument.

For openness, transport the tangent domain through its fixed canonical
trivialization to the model plane. Evaluation continuity gives continuity into
the finite-dimensional space of linear maps, where injectivity is open. The
trivialization's bijectivity identifies this with the literal invariant predicate.

Source: the finite-jet openness argument for curvature invariants in
Beig–Chruściel–Schoen, *KIDs are non-generic*, Theorem 3.1 and §4, as used by
Gu–Yau, `critical-points.pdf`, p. 2. The coordinate identities are those of the
actual Levi-Civita curvature and Hessian-trace Laplacian proved in the imports.
-/

public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology UniformConvergence

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]


private theorem continuous_metricJet_evaluation (p : M) (i j : Fin 2) (n : ℕ)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    Continuous (fun g : SmoothMetric M ↦ iteratedFDeriv ℝ n (metricComponent g p i j) z) := by
  have hJ : Continuous (metricJets (M := M)) := continuous_induced_dom
  have hC : Continuous (fun g : SmoothMetric M ↦ metricJets g p i j n) :=
    (continuous_apply n).comp ((continuous_apply j).comp
      ((continuous_apply i).comp ((continuous_apply p).comp hJ)))
  have hS : ({z} : Set Plane) ∈ chartCompacts p :=
    ⟨isCompact_singleton, singleton_subset_iff.mpr hz⟩
  exact (UniformOnFun.uniformContinuous_eval_of_mem
    (Plane [×n]→L[ℝ] ℝ) (chartCompacts p) (mem_singleton z) hS).continuous.comp hC

section Jets
variable {A E F G : Type*} [TopologicalSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private structure JetContinuousAt (f : A → E → F) (x : E) : Prop where
  smooth : ∀ a, ContDiffAt ℝ ∞ (f a) x
  jet : ∀ n : ℕ, Continuous (fun a ↦ iteratedFDeriv ℝ n (f a) x)

private theorem JetContinuousAt.value {f : A → E → F} {x : E}
    (hf : JetContinuousAt f x) : Continuous (fun a ↦ f a x) := by
  simpa only [iteratedFDeriv_zero_apply] using (hf.jet 0).eval_const (0 : Fin 0 → E)

private theorem JetContinuousAt.comp {f : A → E → F} {x : E}
    (hf : JetContinuousAt f x) (φ : F → G)
    (hφ : ∀ a, ContDiffAt ℝ ∞ φ (f a x)) :
    JetContinuousAt (fun a ↦ φ ∘ f a) x := by
  refine ⟨fun a ↦ (hφ a).comp x (hf.smooth a), fun n ↦ ?_⟩
  have houter (k : ℕ) : Continuous (fun a ↦ iteratedFDeriv ℝ k φ (f a x)) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have hv : ContinuousAt (fun b : A ↦ f b x) a := hf.value.continuousAt
    exact ContinuousAt.comp (x := a)
      ((hφ a).continuousAt_iteratedFDeriv (by simp)) hv
  have hcomp (a : A) : iteratedFDeriv ℝ n (φ ∘ f a) x =
      (ftaylorSeries ℝ φ (f a x)).taylorComp (ftaylorSeries ℝ (f a) x) n :=
    iteratedFDeriv_comp (hφ a) (hf.smooth a) (by simp)
  simp_rw [hcomp, FormalMultilinearSeries.taylorComp,
    FormalMultilinearSeries.compAlongOrderedFinpartition, ftaylorSeries]
  apply continuous_finsetSum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  change Continuous (fun a ↦ B (iteratedFDeriv ℝ c.length φ (f a x))
    (fun i ↦ iteratedFDeriv ℝ (c.partSize i) (f a) x))
  exact (B.continuous.comp (houter c.length)).eval (continuous_pi (fun i ↦ hf.jet _))

private theorem JetContinuousAt.prodMk {f : A → E → F} {g : A → E → G} {x : E}
    (hf : JetContinuousAt f x) (hg : JetContinuousAt g x) :
    JetContinuousAt (fun a y ↦ (f a y, g a y)) x := by
  refine ⟨fun a ↦ (hf.smooth a).prodMk (hg.smooth a), fun n ↦ ?_⟩
  have heq (a : A) : iteratedFDeriv ℝ n (fun y ↦ (f a y, g a y)) x =
      (iteratedFDeriv ℝ n (f a) x).prod (iteratedFDeriv ℝ n (g a) x) :=
    iteratedFDeriv_prodMk (hf.smooth a) (hg.smooth a) (by simp)
  simp_rw [heq]
  exact (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n ↦ E) F G).continuous.comp
    ((hf.jet n).prodMk (hg.jet n))

private theorem JetContinuousAt.derivative {f : A → E → F} {x : E}
    (hf : JetContinuousAt f x) :
    JetContinuousAt (fun a ↦ fderiv ℝ (f a)) x := by
  refine ⟨fun a ↦ (hf.smooth a).fderiv_right (by simp), fun n ↦ ?_⟩
  let e := continuousMultilinearCurryRightEquiv' ℝ n E F
  have heq (a : A) : iteratedFDeriv ℝ n (fderiv ℝ (f a)) x =
      e (iteratedFDeriv ℝ (n + 1) (f a) x) := by
    have h := congrArg e (iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := f a) (x := x) (n := n))
    exact (h.trans (e.apply_symm_apply _)).symm
  simp_rw [heq]
  exact e.continuous.comp (hf.jet (n + 1))

private theorem JetContinuousAt.const (c : F) (x : E) :
    JetContinuousAt (fun _ : A ↦ fun _ : E ↦ c) x :=
  ⟨fun _ ↦ contDiffAt_const, fun _ ↦ continuous_const⟩

private theorem JetContinuousAt.add {f g : A → E → F} {x : E}
    (hf : JetContinuousAt f x) (hg : JetContinuousAt g x) :
    JetContinuousAt (fun a y ↦ f a y + g a y) x :=
  (hf.prodMk hg).comp (fun z ↦ z.1 + z.2) (fun _ ↦ contDiff_add.contDiffAt)

private theorem JetContinuousAt.mul {f g : A → E → ℝ} {x : E}
    (hf : JetContinuousAt f x) (hg : JetContinuousAt g x) :
    JetContinuousAt (fun a y ↦ f a y * g a y) x :=
  (hf.prodMk hg).comp (fun z ↦ z.1 * z.2) (fun _ ↦ contDiff_mul.contDiffAt)

private theorem JetContinuousAt.inv {f : A → E → ℝ} {x : E}
    (hf : JetContinuousAt f x) (hne : ∀ a, f a x ≠ 0) :
    JetContinuousAt (fun a y ↦ (f a y)⁻¹) x :=
  hf.comp Inv.inv (fun a ↦ contDiffAt_inv ℝ (hne a))

private theorem JetContinuousAt.deriv {f : A → E → ℝ} {x : E}
    (hf : JetContinuousAt f x) (v : E) :
    JetContinuousAt (fun a y ↦ fderiv ℝ (f a) y v) x :=
  hf.derivative.comp (fun L ↦ L v) (fun _ ↦ (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt)

private theorem JetContinuousAt.neg {f : A → E → F} {x : E}
    (hf : JetContinuousAt f x) : JetContinuousAt (fun a y ↦ -f a y) x :=
  hf.comp Neg.neg (fun _ ↦ contDiff_neg.contDiffAt)

private theorem JetContinuousAt.sub {f g : A → E → F} {x : E}
    (hf : JetContinuousAt f x) (hg : JetContinuousAt g x) :
    JetContinuousAt (fun a y ↦ f a y - g a y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem JetContinuousAt.div {f g : A → E → ℝ} {x : E}
    (hf : JetContinuousAt f x) (hg : JetContinuousAt g x) (hne : ∀ a, g a x ≠ 0) :
    JetContinuousAt (fun a y ↦ f a y / g a y) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hne)

private theorem JetContinuousAt.sum {ι : Type*} (s : Finset ι)
    {f : ι → A → E → F} {x : E} (hf : ∀ i ∈ s, JetContinuousAt (f i) x) :
    JetContinuousAt (fun a y ↦ ∑ i ∈ s, f i a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using JetContinuousAt.const (A := A) (0 : F) x
  | @insert i s hi ih =>
    have hi' := hf i (Finset.mem_insert_self i s)
    have hs' := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using hi'.add hs'

private theorem JetContinuousAt.congr {f g : A → E → F} {x : E}
    (hf : JetContinuousAt f x) (hfg : ∀ a, f a =ᶠ[𝓝 x] g a) :
    JetContinuousAt g x := by
  refine ⟨fun a ↦ (hf.smooth a).congr_of_eventuallyEq (hfg a).symm, fun n ↦ ?_⟩
  exact (hf.jet n).congr (fun a ↦ ((hfg a).iteratedFDeriv ℝ n).eq_of_nhds)

end Jets

private theorem metricComponent_jetContinuous (p : M) (i j : Fin 2) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    JetContinuousAt (fun g : SmoothMetric M ↦ metricComponent g p i j) z :=
  ⟨fun g ↦ (metricComponent_contDiffOn g p i j).contDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hz),
    fun n ↦ continuous_metricJet_evaluation p i j n hz⟩

private theorem metricDeterminant_jetContinuous (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    JetContinuousAt (fun g : SmoothMetric M ↦ fun w ↦
      Matrix.det (fun a b : Fin 2 ↦ metricComponent g p a b w)) z := by
  have heq : (fun g : SmoothMetric M ↦ fun w ↦
      Matrix.det (fun a b : Fin 2 ↦ metricComponent g p a b w)) =
      (fun g w ↦ metricComponent g p 0 0 w * metricComponent g p 1 1 w -
        metricComponent g p 0 1 w * metricComponent g p 1 0 w) := by
    funext g w
    exact Matrix.det_fin_two _
  rw [heq]
  exact ((metricComponent_jetContinuous p 0 0 hz).mul
    (metricComponent_jetContinuous p 1 1 hz)).sub
    ((metricComponent_jetContinuous p 0 1 hz).mul (metricComponent_jetContinuous p 1 0 hz))

private theorem coordinateMetricInverse_jetContinuous (p : M) (i j : Fin 2) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    JetContinuousAt (fun g : SmoothMetric M ↦ fun w ↦ coordinateMetricInverse g p w i j) z := by
  have h00 := metricComponent_jetContinuous p 0 0 hz
  have h01 := metricComponent_jetContinuous p 0 1 hz
  have h10 := metricComponent_jetContinuous p 1 0 hz
  have h11 := metricComponent_jetContinuous p 1 1 hz
  have hI := (metricDeterminant_jetContinuous p hz).inv
    (fun g ↦ (metricComponent_posDef g p hz).det_pos.ne')
  fin_cases i <;> fin_cases j
  · exact hI.mul h11
  · exact hI.mul h01.neg
  · exact hI.mul h10.neg
  · exact hI.mul h00

private theorem coordinateChristoffel_jetContinuous (p : M) (k i j : Fin 2) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    JetContinuousAt (fun g : SmoothMetric M ↦ fun w ↦ coordinateChristoffel g p w k i j) z := by
  have hsum : JetContinuousAt (fun g : SmoothMetric M ↦ fun w ↦
      ∑ l : Fin 2, coordinateMetricInverse g p w k l *
        (coordinatePartial (metricComponent g p j l) w i +
          coordinatePartial (metricComponent g p i l) w j -
          coordinatePartial (metricComponent g p i j) w l)) z := by
    apply JetContinuousAt.sum
    intro l _
    exact (coordinateMetricInverse_jetContinuous p k l hz).mul
      ((((metricComponent_jetContinuous p j l hz).deriv (EuclideanSpace.single i 1)).add
        ((metricComponent_jetContinuous p i l hz).deriv (EuclideanSpace.single j 1))).sub
        ((metricComponent_jetContinuous p i j hz).deriv (EuclideanSpace.single l 1)))
  exact (JetContinuousAt.const (1 / 2 : ℝ) z).mul hsum

private theorem metricLaplacianExpression_jetContinuous (p : M)
    (f : SmoothMetric M → Plane → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) (hf : JetContinuousAt f z) :
    JetContinuousAt (fun g : SmoothMetric M ↦ fun w ↦
      ∑ i : Fin 2, ∑ j : Fin 2, coordinateMetricInverse g p w i j *
        (coordinatePartial (fun y ↦ coordinatePartial (f g) y j) w i -
          ∑ k : Fin 2, coordinateChristoffel g p w k i j * coordinatePartial (f g) w k)) z := by
  apply JetContinuousAt.sum
  intro i _
  apply JetContinuousAt.sum
  intro j _
  apply (coordinateMetricInverse_jetContinuous p i j hz).mul
  apply ((hf.deriv (EuclideanSpace.single j 1)).deriv (EuclideanSpace.single i 1)).sub
  apply JetContinuousAt.sum
  intro k _
  exact (coordinateChristoffel_jetContinuous p k i j hz).mul
    (hf.deriv (EuclideanSpace.single k 1))

omit [IsManifold model ∞ M] in
private theorem scalar_chart_derivative (f : M → ℝ) (p : M)
    (hF : ContDiffAt ℝ ∞ (f ∘ (extChartAt model p).symm) (extChartAt model p p))
    (v : TangentSpace model p) :
    mvfderiv model f p v =
      fderiv ℝ (f ∘ (extChartAt model p).symm) (extChartAt model p p)
        ((NormedSpace.fromTangentSpace (extChartAt model p p))
          (mfderiv model model (extChartAt model p) p v)) := by
  let c := extChartAt model p
  let F : Plane → ℝ := f ∘ c.symm
  have hcomp : F ∘ c =ᶠ[𝓝 p] f := by
    filter_upwards [(isOpen_extChartAt_source (I := model) p).mem_nhds
      (mem_extChartAt_source (I := model) p)] with q hq
    change f (c.symm (c q)) = f q
    rw [c.left_inv hq]
  have hc : MDifferentiableAt model model c p :=
    (contMDiffAt_extChartAt (I := model) (n := ∞) (x := p)).mdifferentiableAt (by simp)
  have hFc : MDifferentiableAt model 𝓘(ℝ, ℝ) F (c p) :=
    (hF.differentiableAt (by simp)).mdifferentiableAt
  have h := mvfderiv_comp_apply p hFc hc v
  have hd : mvfderiv model (F ∘ c) p = mvfderiv model f p := by
    unfold mvfderiv
    rw [hcomp.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))]
    ext t
    rfl
  rw [hd] at h
  simpa only [F, c, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] using h

omit [IsManifold model ∞ M] in
private theorem continuous_mvfderiv_of_chartJets {A : Type*} [TopologicalSpace A]
    (f : A → M → ℝ) (p : M)
    (hF : JetContinuousAt (fun a ↦ f a ∘ (extChartAt model p).symm)
      (extChartAt model p p)) (v : TangentSpace model p) :
    Continuous (fun a ↦ mvfderiv model (f a) p v) := by
  let w : Plane := NormedSpace.fromTangentSpace (extChartAt model p p)
    (mfderiv model model (extChartAt model p) p v)
  have h := (hF.deriv w).value
  exact h.congr (fun a ↦ (scalar_chart_derivative (f a) p (hF.smooth a) v).symm)

private theorem gaussianCurvature_chart_jetContinuous (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    JetContinuousAt (fun g : SmoothMetric M ↦
      letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      gaussianCurvature (M := M) ∘ (extChartAt model p).symm) z := by
  have hN : JetContinuousAt (fun g : SmoothMetric M ↦ fun w ↦
      ∑ k : Fin 2, metricComponent g p 0 k w *
        (coordinatePartial (fun y ↦ coordinateChristoffel g p y k 1 1) w 0 -
          coordinatePartial (fun y ↦ coordinateChristoffel g p y k 0 1) w 1 +
          ∑ l : Fin 2, (coordinateChristoffel g p w l 1 1 * coordinateChristoffel g p w k 0 l -
            coordinateChristoffel g p w l 0 1 * coordinateChristoffel g p w k 1 l))) z := by
    apply JetContinuousAt.sum
    intro k _
    apply (metricComponent_jetContinuous p 0 k hz).mul
    apply (((coordinateChristoffel_jetContinuous p k 1 1 hz).deriv
      (EuclideanSpace.single 0 1)).sub
      ((coordinateChristoffel_jetContinuous p k 0 1 hz).deriv
        (EuclideanSpace.single 1 1))).add
    apply JetContinuousAt.sum
    intro l _
    exact ((coordinateChristoffel_jetContinuous p l 1 1 hz).mul
      (coordinateChristoffel_jetContinuous p k 0 l hz)).sub
      ((coordinateChristoffel_jetContinuous p l 0 1 hz).mul
        (coordinateChristoffel_jetContinuous p k 1 l hz))
  apply (hN.div (metricDeterminant_jetContinuous p hz)
    (fun g ↦ (metricComponent_posDef g p hz).det_pos.ne')).congr
  intro g
  filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
  exact (gaussianCurvature_coordinate_formula g p hw).symm

private theorem laplacian_gaussianCurvature_chart_jetContinuous (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    JetContinuousAt (fun g : SmoothMetric M ↦
      letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      laplacian (gaussianCurvature (M := M)) ∘ (extChartAt model p).symm) z := by
  have hK := gaussianCurvature_chart_jetContinuous p hz
  apply (metricLaplacianExpression_jetContinuous p _ hz hK).congr
  intro g
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
  exact (laplacian_coordinate_formula g p (gaussianCurvature (M := M))
    gaussianCurvature_contMDiff hw).symm

/-- For a fixed tangent vector, the actual curvature differential and the actual
Laplacian-of-curvature differential vary continuously with the smooth metric in
its compact-open C∞ topology. Each invariant uses exactly its metric's bundle. -/
theorem continuous_curvatureInvariant_evaluation (p : M) (v : TangentSpace model p) :
    Continuous (fun g : SmoothMetric M ↦
      letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      (mvfderiv model (gaussianCurvature (M := M)) p v,
        mvfderiv model (laplacian (gaussianCurvature (M := M))) p v)) := by
  have hz := mem_extChartAt_target (I := model) p
  exact (continuous_mvfderiv_of_chartJets _ p
    (gaussianCurvature_chart_jetContinuous p hz) v).prodMk
    (continuous_mvfderiv_of_chartJets _ p
      (laplacian_gaussianCurvature_chart_jetContinuous p hz) v)

/-- At a fixed point, joint injectivity of the two actual curvature-invariant
covectors is open in the smooth metric topology. This is the literal predicate
used by `dense_independent_curvature_differentials`. -/
theorem isOpen_independent_curvature_differentials (p : M) :
    IsOpen {g : SmoothMetric M |
      letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      Function.Injective (fun v : TangentSpace model p ↦
        (mvfderiv model (gaussianCurvature (M := M)) p v,
          mvfderiv model (laplacian (gaussianCurvature (M := M))) p v))} := by
  let e := VectorBundle.continuousLinearEquivAt ℝ Plane
    (TangentSpace model : M → Type _) p
  let L : SmoothMetric M → Plane →L[ℝ] ℝ × ℝ := fun g ↦
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ((mvfderiv model (gaussianCurvature (M := M)) p).prod
      (mvfderiv model (laplacian (gaussianCurvature (M := M))) p)).comp
        e.symm.toContinuousLinearMap
  have hL : Continuous L := continuous_clm_apply.mpr fun v ↦
    continuous_curvatureInvariant_evaluation p (e.symm v)
  have hopen := ContinuousLinearMap.isOpen_injective.preimage hL
  convert hopen using 1
  ext g
  constructor
  · intro h
    exact h.comp e.symm.injective
  · intro h v w hvw
    have heq : e v = e w := h (by simpa only [L, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.prod_apply, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hvw)
    exact e.injective heq

end CriticalPoint
