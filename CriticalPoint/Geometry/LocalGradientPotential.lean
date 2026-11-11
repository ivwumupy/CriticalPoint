module

public import CriticalPoint.Geometry.CoordinateFrameBracket
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Local potentials for fields with symmetric covariant derivative

On an open subset of the production smooth surface, a smooth tangent field
whose actual Levi-Civita derivative is self-adjoint is locally the Riemannian
gradient of a smooth real function. All constructions use the caller's exact
Riemannian bundle and its smooth-metric instance.

Pull the metric-dual one-form into the canonical chart. Its evaluations on
constant model vectors are the smooth scalar pairings with coordinate fields.
Metric compatibility expresses their directional derivatives using the
Levi-Civita derivative. The self-adjointness hypothesis cancels the terms
involving the input field; torsion-freeness and the commuting-coordinate-field
theorem cancel the remaining connection terms. Thus the chart one-form has a
symmetric ordinary derivative.

Choose an open convex chart ball contained in the original domain. Mathlib's
Poincaré lemma supplies a primitive, which is smooth because its derivative is
the smooth one-form. Pull the primitive back to the manifold; chart derivative
inversion and metric duality give the required gradient identity.

Source: Gu–Yau, `critical-points.pdf`, Proposition 5.5 proof, p. 20, the local
Poincaré-lemma step. The chart-transfer helpers follow the existing actual-frame
calculus in `Geometry.MetricDensityDerivative`.
-/

@[expose] public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private lemma coordinateFrame_contMDiffAt (p : M) (v : Plane) {x : M}
    (hx : x ∈ (extChartAt model p).source) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ TotalSpace.mk' Plane y
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ y v)) x := by
  let : IsManifold model (∞ + 1) M := by
    simpa using (inferInstance : IsManifold model ∞ M)
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  rw [τ.contMDiffAt_section_iff hτ]
  apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hτ] with y hy
  change (τ ⟨y, τ.symmL ℝ y v⟩).2 = v
  rw [τ.symmL_apply hy]
  exact congrArg Prod.snd (τ.apply_mk_symm hy v)

private lemma coordinateFrame_eq_inverseChart (p : M) (v : Plane) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v =
      mfderiv model model (extChartAt model p).symm z
        ((NormedSpace.fromTangentSpace z).symm v) := by
  have hx : (extChartAt model p).symm z ∈ (chartAt Plane p).source := by
    simpa only [extChartAt_source] using (extChartAt model p).map_target hz
  have h := congrArg
    (fun L : Plane →L[ℝ] TangentSpace model ((extChartAt model p).symm z) ↦ L v)
    (TangentBundle.symmL_trivializationAt (I := model) hx)
  change (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
      ((extChartAt model p).symm z) v =
    mfderivWithin model model (extChartAt model p).symm (Set.range model)
      (extChartAt model p ((extChartAt model p).symm z))
      ((NormedSpace.fromTangentSpace (extChartAt model p ((extChartAt model p).symm z))).symm v)
    at h
  rw [(extChartAt model p).right_inv hz] at h
  simpa [model] using h

private lemma fderiv_comp_inverseChart (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f ((extChartAt model p).symm z)) (v : Plane) :
    fderiv ℝ (f ∘ (extChartAt model p).symm) z v =
      mvfderiv model f ((extChartAt model p).symm z)
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
          ((extChartAt model p).symm z) v) := by
  have hc := (contMDiffOn_extChartAt_symm (n := ∞) p z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  have h := mvfderiv_comp_apply z hf (hc.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace z).symm v)
  simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ← coordinateFrame_eq_inverseChart p v hz] using h

variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance localPotentialMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private def chartOneForm (p : M) (Y : ∀ y : M, TangentSpace model y)
    (z : Plane) : Plane →L[ℝ] ℝ :=
  (innerSL ℝ (Y ((extChartAt model p).symm z))).comp
    ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
      ((extChartAt model p).symm z))

private lemma chartOneForm_smooth (p : M) (Y : ∀ y : M, TangentSpace model y)
    {D : Set M} (hD : IsOpen D)
    (hY : ContMDiffOn model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) D) :
    ContDiffOn ℝ ∞ (chartOneForm p Y)
      ((extChartAt model p).target ∩ (extChartAt model p).symm ⁻¹' D) := by
  apply contDiffOn_clm_apply.mpr
  intro v z hz
  have hYs := hY.contMDiffAt (hD.mem_nhds hz.2)
  have hE := coordinateFrame_contMDiffAt p v ((extChartAt model p).map_target hz.1)
  have hc := (contMDiffOn_extChartAt_symm (n := ∞) p z hz.1).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz.1)
  have hi := (hYs.inner_bundle (IB := model) hE).comp z hc
  exact (contMDiffAt_iff_contDiffAt.mp hi).contDiffWithinAt

private lemma chartOneForm_symmetric (p : M) (Y : ∀ y : M, TangentSpace model y)
    {D : Set M} (hD : IsOpen D)
    (hY : ContMDiffOn model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) D)
    (hsym : ∀ y ∈ D, ∀ a b, inner ℝ (∇ Y y a) b = inner ℝ a (∇ Y y b))
    {z : Plane} (hz : z ∈ (extChartAt model p).target ∩ (extChartAt model p).symm ⁻¹' D)
    (v w : Plane) :
    fderiv ℝ (chartOneForm p Y) z v w = fderiv ℝ (chartOneForm p Y) z w v := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let q := (extChartAt model p).symm z
  let E (a : Plane) (y : M) : TangentSpace model y := τ.symmL ℝ y a
  have hq : q ∈ (extChartAt model p).source := (extChartAt model p).map_target hz.1
  have hYs := hY.contMDiffAt (hD.mem_nhds hz.2)
  have hYd := hYs.mdifferentiableAt (by simp)
  have hE (a : Plane) : ContMDiffAt model model.tangent ∞
      (fun y ↦ (E a y : TangentBundle model M)) q := coordinateFrame_contMDiffAt p a hq
  have hopen : IsOpen ((extChartAt model p).target ∩ (extChartAt model p).symm ⁻¹' D) :=
    (contMDiffOn_extChartAt_symm (n := ∞) p).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target (I := model) p) hD
  have hηd := ((chartOneForm_smooth p Y hD hY) z hz).contDiffAt (hopen.mem_nhds hz)
    |>.differentiableAt (by simp)
  have hd (a b : Plane) : fderiv ℝ (chartOneForm p Y) z a b =
      mvfderiv model (fun y ↦ inner ℝ (Y y) (E b y)) q (E a q) := by
    have heval : fderiv ℝ (fun t ↦ chartOneForm p Y t b) z a =
        fderiv ℝ (chartOneForm p Y) z a b := by
      rw [fderiv_clm_apply hηd (differentiableAt_const b)]
      simp
    rw [← heval]
    exact fderiv_comp_inverseChart p _ hz.1
      ((hYs.inner_bundle (IB := model) (hE b)).mdifferentiableAt (by simp)) a
  have hm := CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)
  have ht := (CovariantDerivative.torsion_eq_zero_iff (∇)).mp
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero model (M := M))
      ((hE v).mdifferentiableAt (by simp)) ((hE w).mdifferentiableAt (by simp))
  have hb : VectorField.mlieBracket model (E v) (E w) q = 0 :=
    mlieBracket_coordinateConstant_eq_zero p v w hq
  rw [hb] at ht
  have ht' := sub_eq_zero.mp ht
  rw [hd v w, hd w v, hm.mvfderiv_inner_eq (E v) hYd ((hE w).mdifferentiableAt (by simp)),
    hm.mvfderiv_inner_eq (E w) hYd ((hE v).mdifferentiableAt (by simp))]
  dsimp only
  rw [ht', hsym q hz.2 (E v q) (E w q), real_inner_comm (E v q)]

/-- A smooth field with self-adjoint Levi-Civita derivative is locally a gradient. -/
theorem exists_local_gradient_of_symmetric_covariantDerivative
    {D : Set M} (hD : IsOpen D) (Y : ∀ y : M, TangentSpace model y)
    (hY : ContMDiffOn model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) D)
    (hsym : ∀ y ∈ D, ∀ z w, inner ℝ (∇ Y y z) w = inner ℝ z (∇ Y y w))
    {x : M} (hx : x ∈ D) :
    ∃ (W : Set M) (s : M → ℝ), IsOpen W ∧ x ∈ W ∧ W ⊆ D ∧
      ContMDiffOn model 𝓘(ℝ, ℝ) ∞ s W ∧ ∀ y ∈ W, gradient s y = Y y := by
  let c := extChartAt model x
  let U := c.target ∩ c.symm ⁻¹' D
  have hU : IsOpen U :=
    (contMDiffOn_extChartAt_symm (n := ∞) x).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target (I := model) x) hD
  have hxU : c x ∈ U := ⟨mem_extChartAt_target x, by simpa [c] using hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (c x) hxU
  have hη := (chartOneForm_smooth x Y hD hY).mono hball
  obtain ⟨f, hdf⟩ := (convex_ball (c x) r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball (hη.differentiableOn (by simp))
    (fun z hz v w ↦ chartOneForm_symmetric x Y hD hY hsym (hball hz) v w)
  have hf : ContDiffOn ℝ ∞ f (Metric.ball (c x) r) := by
    apply (contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mpr
    refine ⟨fun z hz ↦ (hdf z hz).differentiableAt.differentiableWithinAt, ?_⟩
    exact hη.congr (fun z hz ↦ (hdf z hz).fderiv)
  let W := c.source ∩ c ⁻¹' Metric.ball (c x) r
  have hc : ContMDiffOn model model ∞ c c.source := by
    intro y hy
    exact (contMDiffAt_extChartAt' (by simpa only [c, extChartAt_source] using hy)).contMDiffWithinAt
  have hW : IsOpen W := hc.continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_source (I := model) x) Metric.isOpen_ball
  refine ⟨W, f ∘ c, hW, ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩, ?_, ?_, ?_⟩
  · intro y hy
    have h := (hball hy.2).2
    simpa only [mem_preimage, c.left_inv hy.1] using h
  · intro y hy
    have hfy := (hf (c y) hy.2).contDiffAt (Metric.isOpen_ball.mem_nhds hy.2)
    exact (hfy.contMDiffAt.comp y
      ((hc y hy.1).contMDiffAt ((isOpen_extChartAt_source (I := model) x).mem_nhds hy.1))).contMDiffWithinAt
  · intro y hy
    apply ext_inner_right ℝ
    intro v
    have hcy := (hc y hy.1).contMDiffAt
      ((isOpen_extChartAt_source (I := model) x).mem_nhds hy.1)
    have hfy := (hdf (c y) hy.2).differentiableAt.mdifferentiableAt
    rw [show inner ℝ (gradient (f ∘ c) y) v = mvfderiv model (f ∘ c) y v from
      InnerProductSpace.toDual_symm_apply,
      mvfderiv_comp_apply y hfy (hcy.mdifferentiableAt (by simp)), mvfderiv_eq_fderiv,
      (hdf (c y) hy.2).fderiv]
    change inner ℝ (Y (c.symm (c y)))
      ((trivializationAt Plane (TangentSpace model : M → Type _) x).symmL ℝ
        (c.symm (c y)) (mfderiv model model c y v)) = inner ℝ (Y y) v
    rw [c.left_inv hy.1]
    have hbase : y ∈ (trivializationAt Plane (TangentSpace model : M → Type _) x).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, c, extChartAt_source] using hy.1
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt
      (by simpa only [c, extChartAt_source] using hy.1)]
    exact congrArg (fun w : TangentSpace model y ↦ inner ℝ (Y y) w)
      ((trivializationAt Plane (TangentSpace model : M → Type _) x).symmL_continuousLinearMapAt hbase v)

end CriticalPoint
