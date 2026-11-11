module

public import CriticalPoint.Analysis.LocalBeltrami
public import CriticalPoint.Geometry.MetricComponentSmoothness
public import CriticalPoint.Geometry.MetricComponentPosDef
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Actual smooth isothermal coordinates for an arbitrary smooth surface metric

Every actual smooth Riemannian surface metric has a genuine smooth local chart
to the complex plane at every point, with a smooth inverse and smooth real σ
such that the full bilinear pullback of the original metric by the inverse chart
is exp(2σ) times the Euclidean real inner product. No conformal atlas,
isothermal-chart premise, analytic solvability premise, compactness or
orientation is assumed. The original manifold and metric instances are retained.

This is the local coordinate fact used in Section 5.1 of Gu–Yau,
`critical-points.pdf`, pp.16–19. The inverse-chart tangent Gram matrix is the
actual production metricComponent. Its smoothness and positive definiteness
give the smooth upper-half-plane coefficient
q=F/E+i sqrt(EG−F²)/E and the exact quadratic metric identity. The genuine local
Beltrami theorem supplies a smooth solution with nonzero first derivative.
The positive imaginary part makes its real derivative invertible. The native
inverse function theorem yields an actual open partial homeomorphism with
smooth inverse; continuity retains nonzero differential throughout its source.

Compose that actual local diffeomorphism with the original canonical surface
chart and the fixed plane–complex isometry. The smooth logarithmic conformal
factor is half the logarithm of E/|f_x|², evaluated along the actual inverse.
The precise inverse-derivative identities and the actual chart metric give the
quadratic pullback equality, and real polarization gives the full bilinear
identity in the conclusion. Thus no canonical chart is silently assumed to
already be isothermal and no replacement metric or tangent action is used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Bundle Set Complex
open scoped Manifold ContDiff

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- The positive-imaginary coefficient for the genuine coordinate metric. -/
private def isothermalCoefficient (g : SmoothMetric M) (p : M) (x : Plane) : ℂ :=
  (metricComponent g p 0 1 x : ℂ) / (metricComponent g p 0 0 x : ℂ) +
    ((Real.sqrt ((metricComponent g p 0 0 x) * (metricComponent g p 1 1 x) -
      (metricComponent g p 0 1 x) ^ 2) / metricComponent g p 0 0 x : ℝ) : ℂ) * I

private theorem coefficient_pos (g : SmoothMetric M) (p : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target) :
    0 < metricComponent g p 0 0 x ∧
      0 < metricComponent g p 0 0 x * metricComponent g p 1 1 x -
        metricComponent g p 0 1 x ^ 2 := by
  have hA := metricComponent_posDef g p hx
  have hsym : metricComponent g p 1 0 x = metricComponent g p 0 1 x := by
    simpa using hA.isHermitian.apply 0 1
  refine ⟨hA.diag_pos, ?_⟩
  have hd : 0 < Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j x)) := hA.det_pos
  rw [Matrix.det_fin_two] at hd
  simpa [hsym, pow_two] using hd

 private theorem isothermalCoefficient_contDiffOn (g : SmoothMetric M) (p : M) :
    ContDiffOn ℝ ∞ (isothermalCoefficient g p) (extChartAt model p).target := by
  have hE := metricComponent_contDiffOn g p 0 0
  have hF := metricComponent_contDiffOn g p 0 1
  have hG := metricComponent_contDiffOn g p 1 1
  have hD := (hE.mul hG).sub (hF.pow 2)
  have hds := hD.sqrt (fun x hx ↦ (coefficient_pos g p hx).2.ne')
  have hden : ∀ x ∈ (extChartAt model p).target, metricComponent g p 0 0 x ≠ 0 :=
    fun x hx ↦ (coefficient_pos g p hx).1.ne'
  have hr := Complex.ofRealCLM.contDiff.comp_contDiffOn (hF.div hE hden)
  have hi := Complex.ofRealCLM.contDiff.comp_contDiffOn (hds.div hE hden)
  change ContDiffOn ℝ ∞
    (fun x ↦ (metricComponent g p 0 1 x : ℂ) / (metricComponent g p 0 0 x : ℂ) +
      ((Real.sqrt ((metricComponent g p 0 0 x) * (metricComponent g p 1 1 x) -
        (metricComponent g p 0 1 x) ^ 2) / metricComponent g p 0 0 x : ℝ) : ℂ) * I)
    (extChartAt model p).target
  simpa only [ofReal_div, Function.comp_apply, Complex.ofRealCLM_apply, Pi.div_apply]
    using hr.add (hi.mul (contDiffOn_const (c := I)))

 private theorem isothermalCoefficient_im_pos (g : SmoothMetric M) (p : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target) :
    0 < (isothermalCoefficient g p x).im := by
  have h := coefficient_pos g p hx
  simpa [isothermalCoefficient] using div_pos (Real.sqrt_pos.2 h.2) h.1

private theorem coefficient_normSq_identity (E F G a b : ℝ) (hE : 0 < E)
    (hD : 0 < E * G - F ^ 2) :
    E * Complex.normSq ((a : ℂ) +
      ((F / E : ℝ) + ((Real.sqrt (E * G - F ^ 2) / E : ℝ) : ℂ) * I) * b) =
      E * a ^ 2 + 2 * F * a * b + G * b ^ 2 := by
  have hs : Real.sqrt (E * G - F ^ 2) ^ 2 = E * G - F ^ 2 :=
    Real.sq_sqrt hD.le
  simp only [Complex.normSq_apply, add_re, mul_re, ofReal_re, ofReal_im, mul_im,
    I_re, I_im, add_im]
  field_simp
  nlinarith [sq_nonneg (E * a + F * b)]

 private theorem isothermalCoefficient_quadratic (g : SmoothMetric M) (p : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target) (a b : ℝ) :
    metricComponent g p 0 0 x *
      Complex.normSq ((a : ℂ) + isothermalCoefficient g p x * b) =
        metricComponent g p 0 0 x * a ^ 2 +
          2 * metricComponent g p 0 1 x * a * b + metricComponent g p 1 1 x * b ^ 2 := by
  have h := coefficient_pos g p hx
  simpa only [isothermalCoefficient, Complex.ofReal_div] using
    coefficient_normSq_identity (metricComponent g p 0 0 x) (metricComponent g p 0 1 x)
      (metricComponent g p 1 1 x) a b h.1 h.2

private theorem linear_expansion (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = (z.re : ℂ) * L 1 + (z.im : ℂ) * L I := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [map_add]
  congr 1
  · simpa using L.map_smul z.re (1 : ℂ)
  · simpa [Complex.real_smul] using L.map_smul z.im I

private theorem elliptic_linear_expansion (q : ℂ) (L : ℂ →L[ℝ] ℂ)
    (hL : L I = q * L 1) (z : ℂ) :
    L z = L 1 * ((z.re : ℂ) + q * z.im) := by
  rw [linear_expansion L z, hL]
  ring

private theorem elliptic_linear_injective (q : ℂ) (hq : 0 < q.im)
    (L : ℂ →L[ℝ] ℂ) (hL : L I = q * L 1) (h1 : L 1 ≠ 0) :
    Function.Injective L := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  change L z = 0 at hz
  rw [elliptic_linear_expansion q L hL z] at hz
  have hh : (z.re : ℂ) + q * z.im = 0 := (mul_eq_zero.mp hz).resolve_left h1
  have him := congrArg Complex.im hh
  have hzim : z.im = 0 := by
    simp only [add_im, ofReal_im, mul_im, ofReal_re, mul_zero, zero_add,
      zero_im] at him
    exact (mul_eq_zero.mp him).resolve_left hq.ne'
  have hzre := congrArg Complex.re hh
  simp only [hzim, ofReal_zero, mul_zero, add_zero, ofReal_re, zero_re] at hzre
  exact Complex.ext hzre hzim

private noncomputable def elliptic_linear_equiv (q : ℂ) (hq : 0 < q.im)
    (L : ℂ →L[ℝ] ℂ) (hL : L I = q * L 1) (h1 : L 1 ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.ofBijective L.toLinearMap ⟨elliptic_linear_injective q hq L hL h1,
    LinearMap.injective_iff_surjective.mp (elliptic_linear_injective q hq L hL h1)⟩).toContinuousLinearEquiv

private theorem elliptic_linear_normSq (g : SmoothMetric M) (p : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target) (L : ℂ →L[ℝ] ℂ)
    (hL : L I = isothermalCoefficient g p x * L 1) (z : ℂ) :
    metricComponent g p 0 0 x * Complex.normSq (L z) =
      Complex.normSq (L 1) *
        (metricComponent g p 0 0 x * z.re ^ 2 +
          2 * metricComponent g p 0 1 x * z.re * z.im +
          metricComponent g p 1 1 x * z.im ^ 2) := by
  rw [elliptic_linear_expansion (isothermalCoefficient g p x) L hL z,
    Complex.normSq_mul]
  rw [mul_left_comm, isothermalCoefficient_quadratic g p hx z.re z.im]

private theorem plane_expansion (v : Plane) :
    v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

private theorem plane_bilinear_expansion (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) (v w : Plane) :
    B v w =
      B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) * v 0 * w 0 +
      B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) * v 0 * w 1 +
      B (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) * v 1 * w 0 +
      B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) * v 1 * w 1 := by
  conv_lhs => rw [plane_expansion v, plane_expansion w]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

private def chartMetricForm (g : SmoothMetric M) (p : M) (x : Plane) :
    Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let D := (mfderiv model model (extChartAt model p).symm x).comp
    (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap
  (g.inner ((extChartAt model p).symm x)).bilinearComp D D

private theorem chartMetricForm_components (g : SmoothMetric M) (p : M) (x : Plane)
    (i j : Fin 2) :
    chartMetricForm g p x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      metricComponent g p i j x := rfl

private theorem chartMetricForm_quadratic (g : SmoothMetric M) (p : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target) (v : Plane) :
    chartMetricForm g p x v v = metricComponent g p 0 0 x * v 0 ^ 2 +
      2 * metricComponent g p 0 1 x * v 0 * v 1 + metricComponent g p 1 1 x * v 1 ^ 2 := by
  have hsym : metricComponent g p 1 0 x = metricComponent g p 0 1 x := by
    simpa using (metricComponent_posDef g p hx).isHermitian.apply 0 1
  rw [plane_bilinear_expansion]
  simp only [chartMetricForm_components, hsym]
  ring

private def planeComplex : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private theorem planeComplex_symm_coords (z : ℂ) :
    (planeComplex.symm z) 0 = z.re ∧ (planeComplex.symm z) 1 = z.im := by
  simp [planeComplex, Complex.orthonormalBasisOneI_repr_apply]

private theorem actual_metric_conformality_reduction (g : SmoothMetric M) (p : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target) (L : ℂ →L[ℝ] ℂ)
    (hL : L I = isothermalCoefficient g p x * L 1) (h1 : L 1 ≠ 0) (z : ℂ) :
    chartMetricForm g p x (planeComplex.symm z) (planeComplex.symm z) =
      (metricComponent g p 0 0 x / Complex.normSq (L 1)) * Complex.normSq (L z) := by
  rw [chartMetricForm_quadratic g p hx]
  rw [(planeComplex_symm_coords z).1, (planeComplex_symm_coords z).2]
  have h := elliptic_linear_normSq g p hx L hL z
  have hn : Complex.normSq (L 1) ≠ 0 := (Complex.normSq_pos.mpr h1).ne'
  apply (mul_right_inj' hn).mp
  field_simp
  nlinarith [h]

/-- A noncritical smooth solution of the elliptic first-order equation supplies a
smooth local coordinate. This reduction assumes the actual PDE solution only in scratch. -/
private theorem exists_smooth_local_chart_of_elliptic_solution
    (U : Set ℂ) (hU : IsOpen U) (p : ℂ) (hp : p ∈ U) (q f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) (hq : ∀ z ∈ U, 0 < (q z).im)
    (hPDE : ∀ z ∈ U, fderiv ℝ f z I = q z * fderiv ℝ f z 1)
    (h1 : fderiv ℝ f p 1 ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      p ∈ e.source ∧ e.source ⊆ U ∧ (e : ℂ → ℂ) = f ∧
        ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
          ∀ z ∈ e.source, fderiv ℝ f z 1 ≠ 0 := by
  have hfp : ContDiffAt ℝ ∞ f p := (hf p hp).contDiffAt (hU.mem_nhds hp)
  have hd : ContinuousAt (fun z ↦ fderiv ℝ f z 1) p :=
    (hfp.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hne : ∀ᶠ z in nhds p, fderiv ℝ f z 1 ≠ 0 := hd.eventually_ne h1
  obtain ⟨V, hVprop, hV, hpV⟩ := eventually_nhds_iff.mp
    (hne.and (hU.mem_nhds hp))
  let L := elliptic_linear_equiv (q p) (hq p hp) (fderiv ℝ f p) (hPDE p hp) h1
  have hdf : HasFDerivAt f (L : ℂ →L[ℝ] ℂ) p :=
    hfp.differentiableAt (by simp) |>.hasFDerivAt
  let e₀ := hfp.toOpenPartialHomeomorph f hdf (by simp)
  let e := e₀.restr V
  have hes : ∀ z ∈ e.source, z ∈ U ∧ fderiv ℝ f z 1 ≠ 0 := by
    intro z hz
    have hzV : z ∈ V := interior_subset (show z ∈ e₀.source ∩ interior V from hz).2
    exact ⟨(hVprop z hzV).2, (hVprop z hzV).1⟩
  refine ⟨e, ⟨hfp.mem_toOpenPartialHomeomorph_source hdf (by simp), ?_⟩,
    fun z hz ↦ (hes z hz).1, rfl, ?_, ?_, fun z hz ↦ (hes z hz).2⟩
  · simpa [hV.interior_eq] using hpV
  · exact hf.mono (fun z hz ↦ (hes z hz).1)
  · intro y hy
    have hz := hes (e.symm y) (e.map_target hy)
    let Ly := elliptic_linear_equiv (q (e.symm y)) (hq _ hz.1)
      (fderiv ℝ f (e.symm y)) (hPDE _ hz.1) hz.2
    have hs : ContDiffAt ℝ ∞ f (e.symm y) :=
      (hf _ hz.1).contDiffAt (hU.mem_nhds hz.1)
    have hdLy : HasFDerivAt e (Ly : ℂ →L[ℝ] ℂ) (e.symm y) :=
      hs.differentiableAt (by simp) |>.hasFDerivAt
    exact (e.contDiffAt_symm hy hdLy hs).contDiffWithinAt

private def beltramiCoefficient (q : ℂ) : ℂ := (I - q) / (I + q)

private theorem beltramiCoefficient_norm_lt_one (q : ℂ) (hq : 0 < q.im) :
    ‖beltramiCoefficient q‖ < 1 := by
  have hd : 0 < Complex.normSq (I + q) := by
    rw [Complex.normSq_apply]
    simp only [add_re, I_re, add_im, I_im]
    nlinarith [sq_nonneg q.re]
  have hlt : Complex.normSq (I - q) < Complex.normSq (I + q) := by
    simp only [Complex.normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
    nlinarith
  have hs : ‖beltramiCoefficient q‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq, beltramiCoefficient, Complex.normSq_div]
    exact (div_lt_one hd).mpr hlt
  nlinarith [norm_nonneg (beltramiCoefficient q)]

private theorem beltramiCoefficient_equation (q : ℂ) (hq : 0 < q.im) :
    I * ((1 - beltramiCoefficient q) / (1 + beltramiCoefficient q)) = q := by
  have hden : I + q ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [add_im, I_im, zero_im] at hi
    linarith
  have hsum : 1 + (I - q) / (I + q) ≠ 0 := by
    rw [← div_self hden, ← add_div]
    convert div_ne_zero (show (2 : ℂ) * I ≠ 0 by simp) hden using 1
    ring
  unfold beltramiCoefficient
  field_simp
  ring

private def conformalScale (g : SmoothMetric M) (p : M) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  metricComponent g p 0 0 (planeComplex.symm z) / Complex.normSq (fderiv ℝ f z 1)

private theorem conformalScale_pos (g : SmoothMetric M) (p : M) (f : ℂ → ℂ) {z : ℂ}
    (hz : planeComplex.symm z ∈ (extChartAt model p).target)
    (hf : fderiv ℝ f z 1 ≠ 0) : 0 < conformalScale g p f z :=
  div_pos (coefficient_pos g p hz).1 (Complex.normSq_pos.mpr hf)

private theorem conformalScale_contDiffOn (g : SmoothMetric M) (p : M) (f : ℂ → ℂ)
    (V : Set ℂ) (hV : IsOpen V)
    (hVs : ∀ z ∈ V, planeComplex.symm z ∈ (extChartAt model p).target)
    (hf : ContDiffOn ℝ ∞ f V) (hne : ∀ z ∈ V, fderiv ℝ f z 1 ≠ 0) :
    ContDiffOn ℝ ∞ (conformalScale g p f) V := by
  have hE := (metricComponent_contDiffOn g p 0 0).comp
    planeComplex.symm.toContinuousLinearEquiv.contDiff.contDiffOn hVs
  have hdf : ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ f z 1) V := by
    intro z hz
    exact ((((hf z hz).contDiffAt (hV.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hre := Complex.reCLM.contDiff.comp_contDiffOn hdf
  have him := Complex.imCLM.contDiff.comp_contDiffOn hdf
  have hn : ContDiffOn ℝ ∞ (fun z ↦ Complex.normSq (fderiv ℝ f z 1)) V := by
    simpa only [Complex.normSq_apply, Function.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, pow_two] using (hre.pow 2).add (him.pow 2)
  exact hE.div hn (fun z hz ↦ (Complex.normSq_pos.mpr (hne z hz)).ne')

private def conformalSigma (g : SmoothMetric M) (p : M) (f : ℂ → ℂ)
    (e : OpenPartialHomeomorph ℂ ℂ) (y : ℂ) : ℝ :=
  Real.log (conformalScale g p f (e.symm y)) / 2

private theorem conformalSigma_contDiffOn (g : SmoothMetric M) (p : M) (f : ℂ → ℂ)
    (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ∀ z ∈ e.source, planeComplex.symm z ∈ (extChartAt model p).target)
    (hf : ContDiffOn ℝ ∞ f e.source) (hne : ∀ z ∈ e.source, fderiv ℝ f z 1 ≠ 0)
    (hinv : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (conformalSigma g p f e) e.target := by
  have hs := (conformalScale_contDiffOn g p f e.source e.open_source he hf hne).comp
    hinv e.mapsTo_symm
  exact (hs.log (fun y hy ↦ (conformalScale_pos g p f
    (he _ (e.map_target hy)) (hne _ (e.map_target hy))).ne')).div_const 2

private theorem exp_conformalSigma (g : SmoothMetric M) (p : M) (f : ℂ → ℂ)
    (e : OpenPartialHomeomorph ℂ ℂ) {y : ℂ} (hy : y ∈ e.target)
    (he : ∀ z ∈ e.source, planeComplex.symm z ∈ (extChartAt model p).target)
    (hne : ∀ z ∈ e.source, fderiv ℝ f z 1 ≠ 0) :
    Real.exp (2 * conformalSigma g p f e y) = conformalScale g p f (e.symm y) := by
  unfold conformalSigma
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact Real.exp_log (conformalScale_pos g p f (he _ (e.map_target hy))
    (hne _ (e.map_target hy)))

private theorem inverseChart_composite_metric (g : SmoothMetric M) (p : M)
    (r : ℂ → Plane) (y : ℂ) (hy : r y ∈ (extChartAt model p).target)
    (hr : ContDiffAt ℝ ∞ r y) (v w : ℂ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    g.inner ((extChartAt model p).symm (r y))
      (mfderiv 𝓘(ℝ, ℂ) model ((extChartAt model p).symm ∘ r) y
        ((NormedSpace.fromTangentSpace y).symm v))
      (mfderiv 𝓘(ℝ, ℂ) model ((extChartAt model p).symm ∘ r) y
        ((NormedSpace.fromTangentSpace y).symm w)) =
      chartMetricForm g p (r y) (fderiv ℝ r y v) (fderiv ℝ r y w) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hc : MDifferentiableAt model model (extChartAt model p).symm (r y) :=
    ((contMDiffOn_extChartAt_symm (I := model) (n := ∞) p _ hy).contMDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hy)).mdifferentiableAt (by simp)
  have hr' : MDifferentiableAt 𝓘(ℝ, ℂ) model r y :=
    (contMDiffAt_iff_contDiffAt.mpr hr).mdifferentiableAt (by simp)
  rw [mfderiv_comp y hc hr']
  simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
  rfl

private theorem fderiv_inverse_apply (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hinv : ContDiffOn ℝ ∞ e.symm e.target)
    {y : ℂ} (hy : y ∈ e.target) (v : ℂ) :
    fderiv ℝ e (e.symm y) (fderiv ℝ e.symm y v) = v := by
  have hd := (he _ (e.map_target hy)).contDiffAt
    (e.open_source.mem_nhds (e.map_target hy)) |>.differentiableAt (by simp)
  have hi := (hinv _ hy).contDiffAt (e.open_target.mem_nhds hy) |>.differentiableAt (by simp)
  have hEq : (e ∘ e.symm : ℂ → ℂ) =ᶠ[nhds y] id := e.eventually_right_inverse hy
  have hD := hEq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y hd hi, fderiv_id] at hD
  exact DFunLike.congr_fun hD v

private theorem isothermal_inverseChart_quadratic (g : SmoothMetric M) (p : M)
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hdom : ∀ z ∈ e.source, planeComplex.symm z ∈ (extChartAt model p).target)
    (he : ContDiffOn ℝ ∞ e e.source) (hinv : ContDiffOn ℝ ∞ e.symm e.target)
    (hPDE : ∀ z ∈ e.source, fderiv ℝ e z I =
      isothermalCoefficient g p (planeComplex.symm z) * fderiv ℝ e z 1)
    (hne : ∀ z ∈ e.source, fderiv ℝ e z 1 ≠ 0) {y : ℂ} (hy : y ∈ e.target) (v : ℂ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let κ : ℂ → M := (extChartAt model p).symm ∘ (planeComplex.symm ∘ e.symm)
    g.inner (κ y)
      (mfderiv 𝓘(ℝ, ℂ) model κ y ((NormedSpace.fromTangentSpace y).symm v))
      (mfderiv 𝓘(ℝ, ℂ) model κ y ((NormedSpace.fromTangentSpace y).symm v)) =
      Real.exp (2 * conformalSigma g p e e y) * Complex.normSq v := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  have hs : e.symm y ∈ e.source := e.map_target hy
  have hi : ContDiffAt ℝ ∞ e.symm y := (hinv y hy).contDiffAt (e.open_target.mem_nhds hy)
  have hr : ContDiffAt ℝ ∞ (planeComplex.symm ∘ e.symm) y :=
    planeComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y hi
  refine (inverseChart_composite_metric g p (planeComplex.symm ∘ e.symm) y
    (hdom _ hs) hr v v).trans ?_
  have hd : fderiv ℝ (planeComplex.symm ∘ e.symm) y =
      planeComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ e.symm y) := by
    convert (planeComplex.symm.toContinuousLinearEquiv.hasFDerivAt.comp y
      (hi.differentiableAt (by simp)).hasFDerivAt).fderiv using 1
    rfl
  rw [hd]
  change chartMetricForm g p (planeComplex.symm (e.symm y))
    (planeComplex.symm (fderiv ℝ e.symm y v)) (planeComplex.symm (fderiv ℝ e.symm y v)) = _
  rw [actual_metric_conformality_reduction g p (hdom _ hs) (fderiv ℝ e (e.symm y))
    (hPDE _ hs) (hne _ hs) (fderiv ℝ e.symm y v)]
  rw [fderiv_inverse_apply e he hinv hy v, exp_conformalSigma g p e e hy hdom hne]
  rfl

private theorem beltramiCoefficient_contDiffOn {V : Set ℂ} {q : ℂ → ℂ}
    (hq : ContDiffOn ℝ ∞ q V) (hpos : ∀ z ∈ V, 0 < (q z).im) :
    ContDiffOn ℝ ∞ (fun z ↦ beltramiCoefficient (q z)) V := by
  have hden : ∀ z ∈ V, I + q z ≠ 0 := by
    intro z hz hh
    have hi := congrArg Complex.im hh
    simp only [add_im, I_im, zero_im] at hi
    linarith [hpos z hz]
  convert ((contDiffOn_const (c := I)).sub hq).mul
    (((contDiffOn_const (c := I)).add hq).inv hden) using 1
  simp only [beltramiCoefficient, Pi.inv_apply, div_eq_mul_inv]

private theorem complex_inner_self (z : ℂ) : inner ℝ z z = Complex.normSq z := by
  rw [real_inner_self_eq_norm_sq, Complex.normSq_eq_norm_sq]

private theorem isothermal_inverseChart_bilinear (g : SmoothMetric M) (p : M)
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hdom : ∀ z ∈ e.source, planeComplex.symm z ∈ (extChartAt model p).target)
    (he : ContDiffOn ℝ ∞ e e.source) (hinv : ContDiffOn ℝ ∞ e.symm e.target)
    (hPDE : ∀ z ∈ e.source, fderiv ℝ e z I =
      isothermalCoefficient g p (planeComplex.symm z) * fderiv ℝ e z 1)
    (hne : ∀ z ∈ e.source, fderiv ℝ e z 1 ≠ 0) {y : ℂ} (hy : y ∈ e.target) (v w : ℂ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let κ : ℂ → M := (extChartAt model p).symm ∘ (planeComplex.symm ∘ e.symm)
    g.inner (κ y)
      (mfderiv 𝓘(ℝ, ℂ) model κ y ((NormedSpace.fromTangentSpace y).symm v))
      (mfderiv 𝓘(ℝ, ℂ) model κ y ((NormedSpace.fromTangentSpace y).symm w)) =
      Real.exp (2 * conformalSigma g p e e y) * inner ℝ v w := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let κ : ℂ → M := (extChartAt model p).symm ∘ (planeComplex.symm ∘ e.symm)
  let D := (mfderiv 𝓘(ℝ, ℂ) model κ y).comp
    (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap
  have hdiag (z : ℂ) : inner ℝ (D z) (D z) =
      Real.exp (2 * conformalSigma g p e e y) * inner ℝ z z := by
    rw [complex_inner_self]
    exact isothermal_inverseChart_quadratic g p e hdom he hinv hPDE hne hy z
  have hv := hdiag v
  have hw := hdiag w
  have hvw := hdiag (v + w)
  simp only [map_add, inner_add_left, inner_add_right, real_inner_comm] at hvw
  change inner ℝ (D v) (D w) = _
  nlinarith

omit [IsManifold model ∞ M] in
private theorem extChart_eq_chart (p : M) :
    extChartAt model p = (chartAt Plane p).toPartialEquiv := by
  simp [extChartAt, OpenPartialHomeomorph.extend, model]

private def complexChart (p : M) : OpenPartialHomeomorph M ℂ :=
  (chartAt Plane p).trans planeComplex.toHomeomorph.toOpenPartialHomeomorph

omit [IsManifold model ∞ M] in
private theorem complexChart_apply (p : M) (x : M) :
    complexChart p x = planeComplex (extChartAt model p x) := by
  simp [complexChart]

omit [IsManifold model ∞ M] in
private theorem complexChart_symm (p : M) :
    ((complexChart p).symm : ℂ → M) = (extChartAt model p).symm ∘ planeComplex.symm := by
  simp [complexChart]

omit [IsManifold model ∞ M] in
private theorem complexChart_target (p : M) :
    (complexChart p).target = planeComplex.symm ⁻¹' (extChartAt model p).target := by
  simp [complexChart]

private theorem complexChart_smooth (p : M) :
    ContMDiffOn model 𝓘(ℝ, ℂ) ∞ (complexChart p) (complexChart p).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) model ∞ (complexChart p).symm (complexChart p).target := by
  have hJ : ContMDiff model 𝓘(ℝ, ℂ) ∞ planeComplex :=
    contMDiff_iff_contDiff.mpr planeComplex.toContinuousLinearEquiv.contDiff
  have hJi : ContMDiff 𝓘(ℝ, ℂ) model ∞ planeComplex.symm :=
    contMDiff_iff_contDiff.mpr planeComplex.symm.toContinuousLinearEquiv.contDiff
  constructor
  · have hc : ContMDiffOn model model ∞ (extChartAt model p) (extChartAt model p).source :=
      by simpa only [extChartAt_source] using
        (contMDiffOn_extChartAt (I := model) (n := ∞) (x := p))
    simpa [complexChart, extChart_eq_chart, OpenPartialHomeomorph.trans_source]
      using hJ.comp_contMDiffOn hc
  · rw [complexChart_symm, complexChart_target]
    exact (contMDiffOn_extChartAt_symm (I := model) (n := ∞) p).comp hJi.contMDiffOn
      (fun z hz ↦ hz)

private theorem exists_actual_isothermal_chart_of_elliptic_chart
    (g : SmoothMetric M) (p : M) (e : OpenPartialHomeomorph ℂ ℂ)
    (hp : planeComplex (extChartAt model p p) ∈ e.source)
    (hdom : ∀ z ∈ e.source, planeComplex.symm z ∈ (extChartAt model p).target)
    (he : ContDiffOn ℝ ∞ e e.source) (hinv : ContDiffOn ℝ ∞ e.symm e.target)
    (hPDE : ∀ z ∈ e.source, fderiv ℝ e z I =
      isothermalCoefficient g p (planeComplex.symm z) * fderiv ℝ e z 1)
    (hne : ∀ z ∈ e.source, fderiv ℝ e z 1 ≠ 0) :
    ∃ (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ),
      p ∈ c.source ∧ ContMDiffOn model 𝓘(ℝ, ℂ) ∞ c c.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) model ∞ c.symm c.target ∧ ContDiffOn ℝ ∞ σ c.target ∧
          ∀ y ∈ c.target, ∀ v w : ℂ,
            g.inner (c.symm y)
              (mfderiv 𝓘(ℝ, ℂ) model c.symm y ((NormedSpace.fromTangentSpace y).symm v))
              (mfderiv 𝓘(ℝ, ℂ) model c.symm y ((NormedSpace.fromTangentSpace y).symm w)) =
                Real.exp (2 * σ y) * inner ℝ v w := by
  let c := (complexChart p).trans e
  have hct : c.target ⊆ e.target := inter_subset_left
  have hcInv : (c.symm : ℂ → M) =
      (extChartAt model p).symm ∘ (planeComplex.symm ∘ e.symm) := by
    rw [show (c.symm : ℂ → M) = (complexChart p).symm ∘ e.symm from rfl,
      complexChart_symm]
    rfl
  have hσ := conformalSigma_contDiffOn g p e e hdom he hne hinv
  refine ⟨c, conformalSigma g p e e, ?_, ?_, ?_, hσ.mono hct, ?_⟩
  · exact ⟨⟨mem_chart_source Plane p, Set.mem_univ _⟩, by simpa [complexChart_apply] using hp⟩
  · exact he.contMDiffOn.comp ((complexChart_smooth p).1.mono inter_subset_left)
      inter_subset_right
  · exact (complexChart_smooth p).2.comp (hinv.contMDiffOn.mono hct) inter_subset_right
  · intro y hy v w
    rw [hcInv]
    exact isothermal_inverseChart_bilinear g p e hdom he hinv hPDE hne (hct hy) v w

/-- Every actual smooth surface metric has genuine smooth local isothermal
coordinates, with the full original tangent pullback metric identity. -/
theorem exists_isothermal_coordinates (g : SmoothMetric M) (p : M) :
    ∃ (c : OpenPartialHomeomorph M ℂ) (σ : ℂ → ℝ),
      p ∈ c.source ∧ ContMDiffOn model 𝓘(ℝ, ℂ) ∞ c c.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) model ∞ c.symm c.target ∧ ContDiffOn ℝ ∞ σ c.target ∧
          ∀ y ∈ c.target, ∀ v w : ℂ,
            g.inner (c.symm y)
              (mfderiv 𝓘(ℝ, ℂ) model c.symm y ((NormedSpace.fromTangentSpace y).symm v))
              (mfderiv 𝓘(ℝ, ℂ) model c.symm y ((NormedSpace.fromTangentSpace y).symm w)) =
                Real.exp (2 * σ y) * inner ℝ v w := by
  let U := (complexChart p).target
  let z₀ := planeComplex (extChartAt model p p)
  let q : ℂ → ℂ := fun z ↦ isothermalCoefficient g p (planeComplex.symm z)
  have hpU : z₀ ∈ U := by
    rw [show U = planeComplex.symm ⁻¹' (extChartAt model p).target from complexChart_target p]
    simp [z₀]
  have hU : IsOpen U := (complexChart p).open_target
  have hdom : ∀ z ∈ U, planeComplex.symm z ∈ (extChartAt model p).target := by
    rw [show U = planeComplex.symm ⁻¹' (extChartAt model p).target from complexChart_target p]
    exact fun _ hz ↦ hz
  have hq : ContDiffOn ℝ ∞ q U :=
    (isothermalCoefficient_contDiffOn g p).comp
      planeComplex.symm.toContinuousLinearEquiv.contDiff.contDiffOn hdom
  have hqpos : ∀ z ∈ U, 0 < (q z).im :=
    fun z hz ↦ isothermalCoefficient_im_pos g p (hdom z hz)
  obtain ⟨V, hV, hpV, hVU, f, hf, hPDE, h1⟩ :=
    exists_local_smooth_beltrami_solution (μ := fun z ↦ beltramiCoefficient (q z)) hU hpU
      (beltramiCoefficient_contDiffOn hq hqpos)
      (fun z hz ↦ beltramiCoefficient_norm_lt_one (q z) (hqpos z hz))
  have hPDEq : ∀ z ∈ V, fderiv ℝ f z I = q z * fderiv ℝ f z 1 := by
    intro z hz
    rw [hPDE z hz, beltramiCoefficient_equation (q z) (hqpos z (hVU hz))]
  obtain ⟨e, hpe, heV, heq, he, hinv, hne⟩ :=
    exists_smooth_local_chart_of_elliptic_solution V hV z₀ hpV q f hf
      (fun z hz ↦ hqpos z (hVU hz)) hPDEq h1
  have hePDE : ∀ z ∈ e.source, fderiv ℝ e z I =
      isothermalCoefficient g p (planeComplex.symm z) * fderiv ℝ e z 1 := by
    rw [heq]
    exact fun z hz ↦ hPDEq z (heV hz)
  have hene : ∀ z ∈ e.source, fderiv ℝ e z 1 ≠ 0 := by
    rw [heq]
    exact hne
  exact exists_actual_isothermal_chart_of_elliptic_chart g p e hpe
    (fun z hz ↦ hdom z (hVU (heV hz))) he hinv hePDE hene


end CriticalPoint
