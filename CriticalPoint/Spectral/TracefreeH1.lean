module

public import CriticalPoint.Geometry.TracefreeCoercivity
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import CriticalPoint.Geometry.EndomorphismTraceSmoothness
import CriticalPoint.Geometry.RiemannianVolumeFinite
import CriticalPoint.Geometry.RiemannianVolumePositive
import CriticalPoint.Geometry.RiemannianDivergence
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import CriticalPoint.Geometry.Gradient
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The genuine tracefree tensor H1 completion and its coercive form

For a compact Hausdorff smooth Borel surface and a fixed smooth metric `g`, the
smooth domain is the submodule of native smooth tangent Hom sections consisting
exactly of metric self-adjoint, trace-zero endomorphisms. Its H1 pairing is the
actual integral of the Hilbert–Schmidt mass and genuine induced Levi-Civita
derivative pairings. We use the native separated Hilbert completion; the mass
term and full support of the actual volume prove that the smooth-to-H1 map is
injective.

The mass, derivative and canonical divergence codomains are native completions
of copies of that same smooth domain with their respective actual integral
pairings. Their seminorm kernels are separated by the native completion. The
canonical identity-on-smooth maps extend continuously from H1, have dense smooth
ranges, and preserve the exact actual smooth pairings. These are completed
pairing spaces: this module does not identify their elements with measurable
dependent bundle fields or assert an injective completed H1-to-bundle-L2 map.
That representation result is a later obligation for strong PDE regularity.

The bounded bilinear form is the completed divergence pairing plus mass pairing,
so on smooth inputs it is exactly `a(U,V) = integral <div U,div V> + integral <U,V>`.
For a metric-only nonnegative bound `kappa` on absolute Gaussian curvature, the
proved geometric tracefree identity gives
`H1(U)^2 <= (3 + 2*kappa) * a(U,U)` and
`a(U,U) <= (1 + kappa) * H1(U)^2` on smooth sections. Actual integrability is proved
first: the pointwise geometric identity controls derivative square integrability,
and polarization gives derivative cross pairings. Native completion and density
then yield the principal `IsCoercive` result with positive witness
`(3 + 2*kappa)^(-1)`. The form has exactly the bundled continuous bilinear shape
required by Mathlib's Lax–Milgram theorem; no solver or PDE estimate is assumed.

Source: Gu–Yau, `critical-points.pdf`, Theorem 3.6, the coercive divergence-plus-mass
form in its H1 variational construction, using the smooth identity cited there
from [5, Proposition 3.2].
-/

@[expose] public section

open Bundle MeasureTheory ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
noncomputable section
namespace CriticalPoint

private lemma continuous_bilinear_diagonal {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) :
    Continuous (fun U : E ↦ B U U) := B.continuous.clm_apply continuous_id

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- Native smooth tangent endomorphism sections, with the actual Hom bundle. -/
abbrev TangentHomSmooth (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold model ∞ M] :=
  ContMDiffSection model (Plane →L[ℝ] Plane) ∞
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x)

/-- Smooth actual tangent endomorphisms which are metric self-adjoint and trace-zero. -/
def tracefreeSmoothSubmodule (g : SmoothMetric M) : Submodule ℝ (TangentHomSmooth M) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact {
    carrier := {U | (∀ x v w, inner ℝ (U x v) w = inner ℝ v (U x w)) ∧
      ∀ x, LinearMap.trace ℝ (TangentSpace model x) (U x).toLinearMap = 0}
    zero_mem' := by simp
    add_mem' := by
      intro U V hU hV
      constructor
      · intro x v w
        change inner ℝ (U x v + V x v) w = inner ℝ v (U x w + V x w)
        rw [inner_add_left, inner_add_right, hU.1 x, hV.1 x]
      · intro x
        change LinearMap.trace ℝ (TangentSpace model x)
          ((U x).toLinearMap + (V x).toLinearMap) = 0
        rw [map_add, hU.2, hV.2, add_zero]
    smul_mem' := by
      intro r U hU
      constructor
      · intro x v w
        change inner ℝ (r • U x v) w = inner ℝ v (r • U x w)
        rw [real_inner_smul_left, inner_smul_right, hU.1 x]
      · intro x
        change LinearMap.trace ℝ (TangentSpace model x) (r • (U x).toLinearMap) = 0
        rw [map_smul, hU.2, smul_zero] }

/-- The real module of genuine smooth symmetric tracefree tangent endomorphisms. -/
abbrev TracefreeSmooth (g : SmoothMetric M) := ↥(tracefreeSmoothSubmodule g)

theorem TracefreeSmooth.selfAdjoint (g : SmoothMetric M) (U : TracefreeSmooth g) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ x v w, inner ℝ (U.1 x v) w = inner ℝ v (U.1 x w) := U.2.1

theorem TracefreeSmooth.trace_zero (g : SmoothMetric M) (U : TracefreeSmooth g) :
    ∀ x, LinearMap.trace ℝ (TangentSpace model x) (U.1 x).toLinearMap = 0 := U.2.2

section ActualMetric
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private abbrev homSection
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) :=
  fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
    (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (U y)

local instance : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma derivative_add
    (U V : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U))
    (hV : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection V))
    (x : M) :
    endomorphismDerivative (U + V) x = endomorphismDerivative U x + endomorphismDerivative V x := by
  ext v w
  let Z : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane w
  have hZ := FiberBundle.contMDiffAt_extend (k := ∞) model Plane w
  have hUZ := (hU x).clm_bundle_apply hZ
  have hVZ := (hV x).clm_bundle_apply hZ
  have hsum : (fun y ↦ (U + V) y (Z y)) =
      (fun y ↦ U y (Z y)) + (fun y ↦ V y (Z y)) := rfl
  have hsumD := endomorphismDerivative_apply (U + V)
    (((hU x).add_section (hV x)).mdifferentiableAt (by simp)) Z
    (hZ.mdifferentiableAt (by simp)) v
  have huD := endomorphismDerivative_apply U ((hU x).mdifferentiableAt (by simp)) Z
    (hZ.mdifferentiableAt (by simp)) v
  have hvD := endomorphismDerivative_apply V ((hV x).mdifferentiableAt (by simp)) Z
    (hZ.mdifferentiableAt (by simp)) v
  simp only [Z, FiberBundle.extend_apply_self] at hsumD huD hvD
  rw [hsum, (∇).isCovariantDerivativeOnUniv.add
    (hUZ.mdifferentiableAt (by simp)) (hVZ.mdifferentiableAt (by simp))] at hsumD
  simpa only [Pi.add_apply, add_apply, sub_add_sub_comm, huD, hvD] using hsumD

private lemma derivative_smul
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U))
    (r : ℝ) (x : M) :
    endomorphismDerivative (r • U) x = r • endomorphismDerivative U x := by
  ext v w
  let Z : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane w
  have hZ := FiberBundle.contMDiffAt_extend (k := ∞) model Plane w
  have hUZ := (hU x).clm_bundle_apply hZ
  have hsum : (fun y ↦ (r • U) y (Z y)) = r • (fun y ↦ U y (Z y)) := rfl
  have hd := endomorphismDerivative_apply (r • U)
    (((hU x).const_smul_section).mdifferentiableAt (by simp)) Z
    (hZ.mdifferentiableAt (by simp)) v
  have huD := endomorphismDerivative_apply U ((hU x).mdifferentiableAt (by simp)) Z
    (hZ.mdifferentiableAt (by simp)) v
  simp only [Z, FiberBundle.extend_apply_self] at hd huD
  rw [hsum, (∇).isCovariantDerivativeOnUniv.smul_const r
    (hUZ.mdifferentiableAt (by simp))] at hd
  simpa only [Pi.smul_apply, smul_apply, smul_sub, huD] using hd

private lemma divergence_add
    (U V : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U))
    (hV : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection V))
    (x : M) :
    endomorphismDivergence (U + V) x = endomorphismDivergence U x + endomorphismDivergence V x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_endomorphismDivergence, inner_add_left, inner_endomorphismDivergence,
    inner_endomorphismDivergence, derivative_add U V hU hV]
  simp only [flip_add, add_apply, toLinearMap_add, map_add]

private lemma divergence_smul
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U))
    (r : ℝ) (x : M) : endomorphismDivergence (r • U) x = r • endomorphismDivergence U x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_endomorphismDivergence, real_inner_smul_left, inner_endomorphismDivergence,
    derivative_smul U hU]
  simp only [flip_smul, smul_apply, toLinearMap_smul, map_smul, smul_eq_mul]

omit [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma clm_smooth_of_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : M → Plane →L[ℝ] F} {x : M}
    (h : ∀ v : Plane, ContMDiffAt model 𝓘(ℝ, F) ∞ (fun y ↦ A y v) x) :
    ContMDiffAt model 𝓘(ℝ, Plane →L[ℝ] F) ∞ A x := by
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_clm_apply.mpr (fun v ↦ (h v).continuousAt), ?_⟩
  apply contDiffWithinAt_clm_apply.mpr
  intro v
  exact (contMDiffAt_iff.mp (h v)).2

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma hom_smooth_of_apply
    (A : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (h : ∀ Z : ∀ y : M, TangentSpace model y,
      ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x →
      ContMDiffAt model model.tangent ∞ (fun y ↦ (A y (Z y) : TangentBundle model M)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (A y)) x := by
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply clm_smooth_of_apply
  intro v
  let e := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hv : ContMDiffAt model (model.prod 𝓘(ℝ, Plane)) ∞
      (fun y : M ↦ TotalSpace.mk' Plane (E := fun _ : M ↦ Plane) y v) x := by
    rw [contMDiffAt_section]
    exact contMDiffAt_const
  have hZ := (e.contMDiffAt_symmL (n := ∞) hx).clm_bundle_apply hv
  have hAZ := h (fun y ↦ e.symmL ℝ y v) hZ
  have hc := (e.contMDiffAt_section_iff hx).mp hAZ
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  change e.continuousLinearMapAt ℝ y (A y (e.symmL ℝ y v)) =
    (e ⟨y, A y (e.symmL ℝ y v)⟩).2
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy _

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma dual_smooth_of_apply
    (A : ∀ y : M, TangentSpace model y →L[ℝ] ℝ) {x : M}
    (h : ∀ Z : ∀ y : M, TangentSpace model y,
      ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x →
      ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (fun y ↦ A y (Z y)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] ℝ) y (A y)) x := by
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply clm_smooth_of_apply
  intro v
  let e := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hv : ContMDiffAt model (model.prod 𝓘(ℝ, Plane)) ∞
      (fun y : M ↦ TotalSpace.mk' Plane (E := fun _ : M ↦ Plane) y v) x := by
    rw [contMDiffAt_section]
    exact contMDiffAt_const
  have hZ := (e.contMDiffAt_symmL (n := ∞) hx).clm_bundle_apply hv
  have hAZ := h (fun y ↦ e.symmL ℝ y v) hZ
  convert hAZ using 1
  funext y
  simp [inCoordinates, e]

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma hom_comp_smooth
    (U V : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hU : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection U) x)
    (hV : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ (homSection V) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (homSection (fun y ↦ (U y).comp (V y))) x := by
  apply hom_smooth_of_apply
  intro Z hZ
  exact hU.clm_bundle_apply (hV.clm_bundle_apply hZ)


end ActualMetric

/-- A chosen actual metric orthonormal basis; no regularity of this family is assumed. -/
def tracefreeBasis (g : SmoothMetric M) (x : M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    OrthonormalBasis (Fin 2) ℝ (TangentSpace model x) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hd : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  exact (stdOrthonormalBasis ℝ (TangentSpace model x)).reindex (finCongr hd)

/-- Actual metric Hilbert–Schmidt mass pairing, computed in a chosen actual ONB. -/
def tracefreeMassIntegrand (g : SmoothMetric M) (U V : TracefreeSmooth g) (x : M) : ℝ :=
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∑ i, inner ℝ (U.1 x (tracefreeBasis g x i)) (V.1 x (tracefreeBasis g x i))

/-- Actual metric Hilbert–Schmidt pairing of the induced LC derivatives. -/
def tracefreeDerivativeIntegrand (g : SmoothMetric M) (U V : TracefreeSmooth g) (x : M) : ℝ :=
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∑ i, ∑ j, inner ℝ
    (endomorphismDerivative U.1 x (tracefreeBasis g x i) (tracefreeBasis g x j))
    (endomorphismDerivative V.1 x (tracefreeBasis g x i) (tracefreeBasis g x j))

/-- Actual metric pairing of the canonical LC divergences. -/
def tracefreeDivergenceIntegrand (g : SmoothMetric M) (U V : TracefreeSmooth g) (x : M) : ℝ :=
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  inner ℝ (endomorphismDivergence U.1 x) (endomorphismDivergence V.1 x)

private theorem mass_eq_trace (g : SmoothMetric M) (U V : TracefreeSmooth g) (x : M) :
    tracefreeMassIntegrand g U V x =
      LinearMap.trace ℝ (TangentSpace model x) ((U.1 x).comp (V.1 x)).toLinearMap := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [LinearMap.trace_eq_sum_inner _ (tracefreeBasis g x)]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (U.1 x _) (V.1 x _) = inner ℝ _ (U.1 x (V.1 x _))
  exact U.selfAdjoint g x _ _

private lemma mass_continuous (g : SmoothMetric M) (U V : TracefreeSmooth g) :
    Continuous (tracefreeMassIntegrand g U V) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hc : ContMDiff model 𝓘(ℝ, ℝ) ∞ (tracefreeMassIntegrand g U V) := by
    have he : tracefreeMassIntegrand g U V = fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((U.1 x).comp (V.1 x)).toLinearMap := funext (mass_eq_trace g U V)
    rw [he]
    exact fun x ↦ contMDiffAt_trace_endomorphism _
      (hom_comp_smooth U.1 V.1 (U.1.contMDiff x) (V.1.contMDiff x))
  exact hc.continuous

private lemma divergence_continuous (g : SmoothMetric M) (U V : TracefreeSmooth g) :
    Continuous (tracefreeDivergenceIntegrand g U V) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hc : ContMDiff model 𝓘(ℝ, ℝ) ∞ (tracefreeDivergenceIntegrand g U V) := by
    intro x
    exact (endomorphismDivergence_contMDiffAt U.1 (U.1.contMDiff x)).inner_bundle
      (endomorphismDivergence_contMDiffAt V.1 (V.1.contMDiff x))
  exact hc.continuous

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private lemma mass_integrable (g : SmoothMetric M) (U V : TracefreeSmooth g) :
    Integrable (tracefreeMassIntegrand g U V) (riemannianVolume g) :=
  (mass_continuous g U V).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma divergence_integrable (g : SmoothMetric M) (U V : TracefreeSmooth g) :
    Integrable (tracefreeDivergenceIntegrand g U V) (riemannianVolume g) :=
  (divergence_continuous g U V).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma derivative_diag_integrable (g : SmoothMetric M) (U : TracefreeSmooth g) :
    Integrable (tracefreeDerivativeIntegrand g U U) (riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let f : M → ℝ := fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
    ((U.1 x).comp (U.1 x)).toLinearMap
  let V : ∀ x : M, TangentSpace model x := fun x ↦ U.1 x (endomorphismDivergence U.1 x)
  have hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f := fun x ↦ contMDiffAt_trace_endomorphism _
    (hom_comp_smooth U.1 U.1 (U.1.contMDiff x) (U.1.contMDiff x))
  have hdiv : ContMDiff model model.tangent ∞
      (fun x ↦ (endomorphismDivergence U.1 x : TangentBundle model M)) :=
    fun x ↦ endomorphismDivergence_contMDiffAt U.1 (U.1.contMDiff x)
  have hV : ContMDiff model model.tangent ∞ (fun x ↦ (V x : TangentBundle model M)) :=
    U.1.contMDiff.clm_bundle_apply hdiv
  have hVL := (integral_trace_leviCivita_eq_zero g V hV).1
  have hFL := (integral_trace_leviCivita_eq_zero g (gradient f) (gradient_contMDiff f hf)).1
  have hkL : Integrable (fun x ↦ gaussianCurvature x * f x) (riemannianVolume g) :=
    (gaussianCurvature_contMDiff.continuous.mul hf.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdL := divergence_integrable g U U
  have hsum := (((hdL.const_mul 2).add (hFL.const_mul (1 / 2 : ℝ))).sub
    (hkL.const_mul 2)).sub (hVL.const_mul 2)
  apply hsum.congr
  apply Filter.Eventually.of_forall
  intro x
  have hp := tracefree_endomorphism_pointwise_identity U.1 U.1.contMDiff
    (U.selfAdjoint g) (U.trace_zero g) x (tracefreeBasis g x)
  have hm := mass_eq_trace g U U x
  simp only [tracefreeMassIntegrand, tracefreeDerivativeIntegrand, tracefreeDivergenceIntegrand,
    real_inner_self_eq_norm_sq] at *
  dsimp only [Pi.add_apply, Pi.sub_apply, f, V] at *
  rw [hm] at hp
  dsimp only [laplacian, hessian] at hp
  linarith

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma derivative_polarization (g : SmoothMetric M) (U V : TracefreeSmooth g) (x : M) :
    tracefreeDerivativeIntegrand g U V x = (1 / 2 : ℝ) *
      (tracefreeDerivativeIntegrand g (U + V) (U + V) x -
        tracefreeDerivativeIntegrand g U U x - tracefreeDerivativeIntegrand g V V x) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hd := derivative_add U.1 V.1 U.1.contMDiff V.1.contMDiff x
  change endomorphismDerivative (fun y ↦ U.1 y + V.1 y) x = _ at hd
  have he : tracefreeDerivativeIntegrand g (U + V) (U + V) x =
      tracefreeDerivativeIntegrand g U U x + 2 * tracefreeDerivativeIntegrand g U V x +
      tracefreeDerivativeIntegrand g V V x := by
    unfold tracefreeDerivativeIntegrand
    change (∑ i, ∑ j, inner ℝ
      (endomorphismDerivative (fun y ↦ U.1 y + V.1 y) x _ _)
      (endomorphismDerivative (fun y ↦ U.1 y + V.1 y) x _ _)) = _
    rw [hd]
    simp only [add_apply, inner_add_left, inner_add_right, Finset.sum_add_distrib]
    have hc : (∑ i, ∑ j, inner ℝ
        (endomorphismDerivative V.1 x (tracefreeBasis g x i) (tracefreeBasis g x j))
        (endomorphismDerivative U.1 x (tracefreeBasis g x i) (tracefreeBasis g x j))) =
        ∑ i, ∑ j, inner ℝ
        (endomorphismDerivative U.1 x (tracefreeBasis g x i) (tracefreeBasis g x j))
        (endomorphismDerivative V.1 x (tracefreeBasis g x i) (tracefreeBasis g x j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact real_inner_comm _ _
    rw [hc]
    ring
  linarith

private lemma derivative_integrable (g : SmoothMetric M) (U V : TracefreeSmooth g) :
    Integrable (tracefreeDerivativeIntegrand g U V) (riemannianVolume g) := by
  have h := (((derivative_diag_integrable g (U + V)).sub
    (derivative_diag_integrable g U)).sub (derivative_diag_integrable g V)).const_mul (1 / 2 : ℝ)
  apply h.congr
  exact Filter.Eventually.of_forall fun x ↦ (derivative_polarization g U V x).symm

/-- The four actual integral pairings used to construct the tensor H1 maps. -/
inductive TracefreePairingPart
  | mass | derivative | divergence | h1
  deriving DecidableEq

/-- The selected actual smooth tensor integrand. -/
def tracefreeIntegrand (g : SmoothMetric M) (p : TracefreePairingPart)
    (U V : TracefreeSmooth g) : M → ℝ :=
  match p with
  | .mass => tracefreeMassIntegrand g U V
  | .derivative => tracefreeDerivativeIntegrand g U V
  | .divergence => tracefreeDivergenceIntegrand g U V
  | .h1 => tracefreeMassIntegrand g U V + tracefreeDerivativeIntegrand g U V

private lemma tracefree_integrable (g : SmoothMetric M) (p : TracefreePairingPart)
    (U V : TracefreeSmooth g) : Integrable (tracefreeIntegrand g p U V) (riemannianVolume g) := by
  cases p with
  | mass => exact mass_integrable g U V
  | derivative => exact derivative_integrable g U V
  | divergence => exact divergence_integrable g U V
  | h1 => exact (mass_integrable g U V).add (derivative_integrable g U V)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma tracefree_integrand_symm (g : SmoothMetric M) (p : TracefreePairingPart)
    (U V : TracefreeSmooth g) (x : M) :
    tracefreeIntegrand g p U V x = tracefreeIntegrand g p V U x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hm : tracefreeMassIntegrand g U V x = tracefreeMassIntegrand g V U x := by
    apply Finset.sum_congr rfl
    intro i _
    exact real_inner_comm _ _
  have hd : tracefreeDerivativeIntegrand g U V x = tracefreeDerivativeIntegrand g V U x := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact real_inner_comm _ _
  have hv : tracefreeDivergenceIntegrand g U V x = tracefreeDivergenceIntegrand g V U x :=
    real_inner_comm _ _
  cases p with
  | mass => exact hm
  | derivative => exact hd
  | divergence => exact hv
  | h1 => exact congrArg₂ (· + ·) hm hd

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma tracefree_integrand_nonneg (g : SmoothMetric M) (p : TracefreePairingPart)
    (U : TracefreeSmooth g) (x : M) : 0 ≤ tracefreeIntegrand g p U U x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  cases p <;> simp only [tracefreeIntegrand, tracefreeMassIntegrand, tracefreeDerivativeIntegrand,
    tracefreeDivergenceIntegrand, Pi.add_apply, real_inner_self_eq_norm_sq]
  all_goals positivity

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma tracefree_integrand_add (g : SmoothMetric M) (p : TracefreePairingPart)
    (U V W : TracefreeSmooth g) (x : M) :
    tracefreeIntegrand g p (U + V) W x =
      tracefreeIntegrand g p U W x + tracefreeIntegrand g p V W x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hd := derivative_add U.1 V.1 U.1.contMDiff V.1.contMDiff x
  have hv := divergence_add U.1 V.1 U.1.contMDiff V.1.contMDiff x
  cases p <;>
    change _ = _
  all_goals
    simp only [tracefreeIntegrand, tracefreeMassIntegrand, tracefreeDerivativeIntegrand,
      tracefreeDivergenceIntegrand, Pi.add_apply, Submodule.coe_add, ContMDiffSection.coe_add,
      hd, hv, add_apply, inner_add_left, Finset.sum_add_distrib]
  ring

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma tracefree_integrand_smul (g : SmoothMetric M) (p : TracefreePairingPart)
    (r : ℝ) (U V : TracefreeSmooth g) (x : M) :
    tracefreeIntegrand g p (r • U) V x = r * tracefreeIntegrand g p U V x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hd := derivative_smul U.1 U.1.contMDiff r x
  have hv := divergence_smul U.1 U.1.contMDiff r x
  cases p <;>
    simp only [tracefreeIntegrand, tracefreeMassIntegrand, tracefreeDerivativeIntegrand,
      tracefreeDivergenceIntegrand, Pi.add_apply, Submodule.coe_smul, ContMDiffSection.coe_smul,
      Pi.smul_apply, hd, hv, smul_apply, real_inner_smul_left, ← Finset.mul_sum]
  ring

/-- Actual integral pairing for the selected tensor component. -/
def tracefreePair (g : SmoothMetric M) (p : TracefreePairingPart) (U V : TracefreeSmooth g) : ℝ :=
  ∫ x, tracefreeIntegrand g p U V x ∂riemannianVolume g

private lemma tracefree_pair_symm (g : SmoothMetric M) (p : TracefreePairingPart)
    (U V : TracefreeSmooth g) : tracefreePair g p U V = tracefreePair g p V U := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (tracefree_integrand_symm g p U V)

private lemma tracefree_pair_nonneg (g : SmoothMetric M) (p : TracefreePairingPart)
    (U : TracefreeSmooth g) : 0 ≤ tracefreePair g p U U :=
  integral_nonneg (tracefree_integrand_nonneg g p U)

private lemma tracefree_pair_add (g : SmoothMetric M) (p : TracefreePairingPart)
    (U V W : TracefreeSmooth g) :
    tracefreePair g p (U + V) W = tracefreePair g p U W + tracefreePair g p V W := by
  unfold tracefreePair
  calc
    _ = ∫ x, (tracefreeIntegrand g p U W x + tracefreeIntegrand g p V W x)
        ∂riemannianVolume g := integral_congr_ae
      (Filter.Eventually.of_forall (tracefree_integrand_add g p U V W))
    _ = _ := integral_add (tracefree_integrable g p U W) (tracefree_integrable g p V W)

private lemma tracefree_pair_smul (g : SmoothMetric M) (p : TracefreePairingPart)
    (r : ℝ) (U V : TracefreeSmooth g) :
    tracefreePair g p (r • U) V = r * tracefreePair g p U V := by
  unfold tracefreePair
  calc
    _ = ∫ x, r * tracefreeIntegrand g p U V x ∂riemannianVolume g := integral_congr_ae
      (Filter.Eventually.of_forall (tracefree_integrand_smul g p r U V))
    _ = _ := integral_const_mul _ _

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- Compactness bounds the actual absolute Gaussian curvature of the fixed metric. -/
theorem exists_tracefree_curvature_bound (g : SmoothMetric M) :
    ∃ κ : ℝ, 0 ≤ κ ∧
      letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      ∀ x : M, |gaussianCurvature x| ≤ κ := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (gaussianCurvature_contMDiff (M := M)).continuous.continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro x
  have hx : |gaussianCurvature x| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC x (Set.mem_univ x)
  exact hx.trans (le_max_right _ _)

/-- A nonnegative bound for absolute Gaussian curvature, chosen from compactness. -/
def tracefreeCurvatureBound (g : SmoothMetric M) : ℝ :=
  (exists_tracefree_curvature_bound g).choose

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private lemma tracefree_curvature_bound_nonneg (g : SmoothMetric M) :
    0 ≤ tracefreeCurvatureBound g := (exists_tracefree_curvature_bound g).choose_spec.1

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private lemma tracefree_curvature_bound (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ x : M, |gaussianCurvature x| ≤ tracefreeCurvatureBound g :=
  (exists_tracefree_curvature_bound g).choose_spec.2

private lemma tracefree_pair_h1 (g : SmoothMetric M) (U V : TracefreeSmooth g) :
    tracefreePair g .h1 U V = tracefreePair g .mass U V + tracefreePair g .derivative U V :=
  integral_add (mass_integrable g U V) (derivative_integrable g U V)

private lemma tracefree_smooth_energy_bounds (g : SmoothMetric M) (U : TracefreeSmooth g) :
    tracefreePair g .divergence U U + tracefreePair g .mass U U ≤
      (1 + tracefreeCurvatureBound g) * tracefreePair g .h1 U U ∧
    tracefreePair g .h1 U U ≤ (3 + 2 * tracefreeCurvatureBound g) *
      (tracefreePair g .divergence U U + tracefreePair g .mass U U) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let m := tracefreePair g .mass U U
  let d := tracefreePair g .divergence U U
  let s := tracefreePair g .derivative U U
  let κ := tracefreeCurvatureBound g
  let k : M → ℝ := fun x ↦ gaussianCurvature x * tracefreeMassIntegrand g U U x
  have hκ : 0 ≤ κ := tracefree_curvature_bound_nonneg g
  have hm : 0 ≤ m := tracefree_pair_nonneg g .mass U
  have hd : 0 ≤ d := tracefree_pair_nonneg g .divergence U
  have hs : 0 ≤ s := tracefree_pair_nonneg g .derivative U
  have hkL : Integrable k (riemannianVolume g) :=
    (gaussianCurvature_contMDiff.continuous.mul (mass_continuous g U U)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hkm : Integrable (fun x ↦ κ * tracefreeMassIntegrand g U U x) (riemannianVolume g) :=
    (mass_integrable g U U).const_mul κ
  have hk_upper : (∫ x, k x ∂riemannianVolume g) ≤ κ * m := by
    calc
      _ ≤ ∫ x, κ * tracefreeMassIntegrand g U U x ∂riemannianVolume g :=
        integral_mono hkL hkm fun x ↦ mul_le_mul_of_nonneg_right
          (le_trans (le_abs_self _) (tracefree_curvature_bound g x))
          (tracefree_integrand_nonneg g .mass U x)
      _ = _ := integral_const_mul _ _
  have hk_lower : -(κ * m) ≤ ∫ x, k x ∂riemannianVolume g := by
    have hnegL := (mass_integrable g U U).const_mul (-κ)
    calc
      _ = ∫ x, (-κ) * tracefreeMassIntegrand g U U x ∂riemannianVolume g := by
        rw [integral_const_mul]
        change -(κ * m) = (-κ) * m
        ring
      _ ≤ _ := integral_mono hnegL hkL fun x ↦ mul_le_mul_of_nonneg_right
        (neg_le_of_abs_le (tracefree_curvature_bound g x))
        (tracefree_integrand_nonneg g .mass U x)
  have hsource := integral_tracefree_endomorphism_coercive_identity g U.1
    (tracefreeBasis g) U.1.contMDiff (U.selfAdjoint g) (U.trace_zero g)
  change 2 * (∫ x, ‖endomorphismDivergence U.1 x‖ ^ 2 ∂riemannianVolume g) =
    (∫ x, ∑ i, ∑ j, ‖endomorphismDerivative U.1 x (tracefreeBasis g x i)
      (tracefreeBasis g x j)‖ ^ 2 ∂riemannianVolume g) +
    2 * (∫ x, gaussianCurvature x * (∑ i, ‖U.1 x (tracefreeBasis g x i)‖ ^ 2)
      ∂riemannianVolume g) at hsource
  have he : 2 * d = s + 2 * (∫ x, k x ∂riemannianVolume g) := by
    simpa only [d, s, k, tracefreePair, tracefreeIntegrand, tracefreeDivergenceIntegrand,
      tracefreeDerivativeIntegrand, tracefreeMassIntegrand, real_inner_self_eq_norm_sq] using hsource
  rw [tracefree_pair_h1]
  change d + m ≤ (1 + κ) * (m + s) ∧ m + s ≤ (3 + 2 * κ) * (d + m)
  constructor <;> nlinarith

private lemma tracefree_mass_pos (g : SmoothMetric M) (U : TracefreeSmooth g) (hU : U ≠ 0) :
    0 < tracefreePair g .mass U U := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hpoint : ∃ x, U.1 x ≠ 0 := by
    by_contra hn
    apply hU
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    exact not_not.mp fun hx ↦ hn ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hpoint
  have hm : tracefreeMassIntegrand g U U x ≠ 0 := by
    intro hz
    apply hx
    have hs : ∀ i : Fin 2, U.1 x (tracefreeBasis g x i) = 0 := by
      simp only [tracefreeMassIntegrand, real_inner_self_eq_norm_sq] at hz
      have he := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖U.1 x (tracefreeBasis g x i)‖)).mp hz
      intro i
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (he i (Finset.mem_univ i)))
    have hlin : (U.1 x).toLinearMap = 0 := (tracefreeBasis g x).toBasis.ext hs
    ext v
    exact congrArg (fun A : TangentSpace model x →ₗ[ℝ] TangentSpace model x ↦ A v) hlin
  exact (mass_continuous g U U).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (tracefree_integrand_nonneg g .mass U) hm

private lemma tracefree_h1_pair_definite (g : SmoothMetric M) (U : TracefreeSmooth g)
    (hU : tracefreePair g .h1 U U = 0) : U = 0 := by
  by_contra h
  have hp := tracefree_mass_pos g U h
  have hs := tracefree_pair_nonneg g .derivative U
  rw [tracefree_pair_h1] at hU
  linarith

/-- Smooth actual tracefree sections equipped with one of their integral pairings. -/
def TracefreeSmoothPart (g : SmoothMetric M) (_p : TracefreePairingPart) : Type _ :=
  TracefreeSmooth g

instance (g : SmoothMetric M) (p : TracefreePairingPart) :
    AddCommGroup (TracefreeSmoothPart g p) := inferInstanceAs (AddCommGroup (TracefreeSmooth g))

instance (g : SmoothMetric M) (p : TracefreePairingPart) :
    Module ℝ (TracefreeSmoothPart g p) := inferInstanceAs (Module ℝ (TracefreeSmooth g))

/-- The pairing wrapper preserves the underlying actual smooth section and real module. -/
def tracefreeSmoothPartEquiv (g : SmoothMetric M) (p : TracefreePairingPart) :
    TracefreeSmoothPart g p ≃ₗ[ℝ] TracefreeSmooth g := LinearEquiv.refl ℝ _

instance (g : SmoothMetric M) (p : TracefreePairingPart) :
    PreInnerProductSpace.Core ℝ (TracefreeSmoothPart g p) where
  inner U V := tracefreePair g p U V
  conj_inner_symm U V := by exact tracefree_pair_symm g p V U
  re_inner_nonneg U := by exact tracefree_pair_nonneg g p U
  add_left U V W := by exact tracefree_pair_add g p U V W
  smul_left U V r := by exact tracefree_pair_smul g p r U V

instance (g : SmoothMetric M) (p : TracefreePairingPart) :
    SeminormedAddCommGroup (TracefreeSmoothPart g p) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ _ _ _ _
    (inferInstance : PreInnerProductSpace.Core ℝ (TracefreeSmoothPart g p))

instance (g : SmoothMetric M) (p : TracefreePairingPart) :
    InnerProductSpace ℝ (TracefreeSmoothPart g p) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (TracefreeSmoothPart g p))

theorem tracefreeSmoothPart_inner (g : SmoothMetric M) (p : TracefreePairingPart)
    (U V : TracefreeSmoothPart g p) : inner ℝ U V = tracefreePair g p U V := rfl

theorem tracefreeSmoothPart_norm_sq (g : SmoothMetric M) (p : TracefreePairingPart)
    (U : TracefreeSmoothPart g p) : ‖U‖ ^ 2 = tracefreePair g p U U :=
  (real_inner_self_eq_norm_sq U).symm

/-- Native separated Hilbert completion for the indicated actual integral pairing. -/
def TracefreeCompletion (g : SmoothMetric M) (p : TracefreePairingPart) :=
  UniformSpace.Completion (TracefreeSmoothPart g p)

instance (g : SmoothMetric M) (p : TracefreePairingPart) :
    NormedAddCommGroup (TracefreeCompletion g p) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (TracefreeSmoothPart g p)))

instance (g : SmoothMetric M) (p : TracefreePairingPart) :
    InnerProductSpace ℝ (TracefreeCompletion g p) :=
  inferInstanceAs (InnerProductSpace ℝ (UniformSpace.Completion (TracefreeSmoothPart g p)))

instance (g : SmoothMetric M) (p : TracefreePairingPart) :
    CompleteSpace (TracefreeCompletion g p) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (TracefreeSmoothPart g p)))

/-- The genuine H1 completion of smooth symmetric tracefree tangent endomorphisms. -/
abbrev TracefreeH1 (g : SmoothMetric M) := TracefreeCompletion g .h1

/-- Canonical map of actual smooth sections into the selected native completion. -/
def tracefreeSmoothToCompletion (g : SmoothMetric M) (p : TracefreePairingPart) :
    TracefreeSmooth g →ₗ[ℝ] TracefreeCompletion g p :=
  (UniformSpace.Completion.toComplₗᵢ : TracefreeSmoothPart g p →ₗᵢ[ℝ]
    UniformSpace.Completion (TracefreeSmoothPart g p)).toLinearMap.comp
      (tracefreeSmoothPartEquiv g p).symm.toLinearMap

theorem tracefreeSmoothToCompletion_inner (g : SmoothMetric M) (p : TracefreePairingPart)
    (U V : TracefreeSmooth g) :
    inner ℝ (tracefreeSmoothToCompletion g p U) (tracefreeSmoothToCompletion g p V) =
      tracefreePair g p U V := UniformSpace.Completion.inner_coe _ _

theorem tracefreeSmoothToCompletion_denseRange (g : SmoothMetric M) (p : TracefreePairingPart) :
    DenseRange (tracefreeSmoothToCompletion g p) := by
  have h : DenseRange ((↑) : TracefreeSmoothPart g p →
      UniformSpace.Completion (TracefreeSmoothPart g p)) := UniformSpace.Completion.denseRange_coe
  apply h.mono
  rintro _ ⟨U, rfl⟩
  exact ⟨tracefreeSmoothPartEquiv g p U, rfl⟩

/-- The native H1 completion retains every actual smooth tracefree section. -/
theorem tracefreeSmoothToH1_injective (g : SmoothMetric M) :
    Function.Injective (tracefreeSmoothToCompletion g .h1) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro U hU
  have he : inner ℝ (tracefreeSmoothToCompletion g .h1 U)
      (tracefreeSmoothToCompletion g .h1 U) = 0 := by rw [hU]; exact inner_zero_left _
  rw [tracefreeSmoothToCompletion_inner] at he
  exact tracefree_h1_pair_definite g U he

private lemma tracefree_pair_component_bound (g : SmoothMetric M) (p : TracefreePairingPart)
    (U : TracefreeSmooth g) :
    tracefreePair g p U U ≤ (1 + tracefreeCurvatureBound g) * tracefreePair g .h1 U U := by
  have hκ := tracefree_curvature_bound_nonneg g
  have hm := tracefree_pair_nonneg g .mass U
  have hs := tracefree_pair_nonneg g .derivative U
  have hd := tracefree_pair_nonneg g .divergence U
  have hh := tracefree_pair_nonneg g .h1 U
  have he := (tracefree_smooth_energy_bounds g U).1
  have hsum := tracefree_pair_h1 g U U
  cases p <;> nlinarith

private def tracefreeH1SmoothToComponentLinear (g : SmoothMetric M) (p : TracefreePairingPart) :
    TracefreeSmoothPart g .h1 →ₗ[ℝ] TracefreeCompletion g p :=
  (tracefreeSmoothToCompletion g p).comp (tracefreeSmoothPartEquiv g .h1).toLinearMap

private lemma tracefreeH1SmoothToComponent_bound (g : SmoothMetric M) (p : TracefreePairingPart)
    (U : TracefreeSmoothPart g .h1) :
    ‖tracefreeH1SmoothToComponentLinear g p U‖ ≤
      (1 + tracefreeCurvatureBound g) * ‖U‖ := by
  have hκ := tracefree_curvature_bound_nonneg g
  have he := tracefree_pair_component_bound g p (tracefreeSmoothPartEquiv g .h1 U)
  have htar : ‖tracefreeH1SmoothToComponentLinear g p U‖ ^ 2 =
      tracefreePair g p (tracefreeSmoothPartEquiv g .h1 U) (tracefreeSmoothPartEquiv g .h1 U) := by
    rw [← real_inner_self_eq_norm_sq]
    exact tracefreeSmoothToCompletion_inner g p _ _
  have hsrc := tracefreeSmoothPart_norm_sq g .h1 U
  have hn := norm_nonneg U
  have ht := norm_nonneg (tracefreeH1SmoothToComponentLinear g p U)
  have hsrc' : ‖U‖ ^ 2 = tracefreePair g .h1
      (tracefreeSmoothPartEquiv g .h1 U) (tracefreeSmoothPartEquiv g .h1 U) := hsrc
  rw [← htar, ← hsrc'] at he
  have hC : 1 + tracefreeCurvatureBound g ≤ (1 + tracefreeCurvatureBound g) ^ 2 := by
    nlinarith [sq_nonneg (tracefreeCurvatureBound g)]
  have hsq := he.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg ‖U‖))
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (by linarith : 0 ≤ 1 + tracefreeCurvatureBound g) hn)
  nlinarith only [hsq]

/-- Canonical continuous extension of the indicated actual smooth component pairing. -/
def tracefreeH1ToComponent (g : SmoothMetric M) (p : TracefreePairingPart) :
    TracefreeH1 g →L[ℝ] TracefreeCompletion g p :=
  (((tracefreeSmoothToCompletion g p).comp (tracefreeSmoothPartEquiv g .h1).toLinearMap).mkContinuous
    (1 + tracefreeCurvatureBound g) (by exact tracefreeH1SmoothToComponent_bound g p)).fromCompletion

theorem tracefreeH1ToComponent_smooth (g : SmoothMetric M) (p : TracefreePairingPart)
    (U : TracefreeSmooth g) :
    tracefreeH1ToComponent g p (tracefreeSmoothToCompletion g .h1 U) =
      tracefreeSmoothToCompletion g p U :=
  ContinuousLinearMap.fromCompletion_apply_coe _ _

theorem tracefreeH1ToComponent_denseRange (g : SmoothMetric M) (p : TracefreePairingPart) :
    DenseRange (tracefreeH1ToComponent g p) := by
  apply (tracefreeSmoothToCompletion_denseRange g p).mono
  rintro _ ⟨U, rfl⟩
  exact ⟨tracefreeSmoothToCompletion g .h1 U, tracefreeH1ToComponent_smooth g p U⟩

/-- The actual mass component, completed from smooth H1 sections. -/
abbrev tracefreeH1Mass (g : SmoothMetric M) := tracefreeH1ToComponent g .mass

/-- The actual induced LC derivative component, completed from smooth H1 sections. -/
abbrev tracefreeH1Derivative (g : SmoothMetric M) := tracefreeH1ToComponent g .derivative

/-- The actual canonical divergence component, completed from smooth H1 sections. -/
abbrev tracefreeH1Divergence (g : SmoothMetric M) := tracefreeH1ToComponent g .divergence

/-- The completed H1 norm is exactly the sum of its completed mass and actual
LC derivative energies. -/
theorem tracefreeH1_norm_sq (g : SmoothMetric M) (U : TracefreeH1 g) :
    ‖U‖ ^ 2 = ‖tracefreeH1Mass g U‖ ^ 2 + ‖tracefreeH1Derivative g U‖ ^ 2 := by
  refine (tracefreeSmoothToCompletion_denseRange g .h1).induction_on
    (p := fun W : TracefreeH1 g ↦ ‖W‖ ^ 2 =
      ‖tracefreeH1Mass g W‖ ^ 2 + ‖tracefreeH1Derivative g W‖ ^ 2) U ?_ ?_
  · exact isClosed_eq (continuous_norm.pow 2)
      (((tracefreeH1Mass g).continuous.norm.pow 2).add
        ((tracefreeH1Derivative g).continuous.norm.pow 2))
  · intro W
    simp only [tracefreeH1Mass, tracefreeH1Derivative, tracefreeH1ToComponent_smooth,
      ← real_inner_self_eq_norm_sq, tracefreeSmoothToCompletion_inner]
    exact tracefree_pair_h1 g W W

/-- Bounded bilinear form induced by one completed actual component pairing. -/
def tracefreeH1ComponentForm (g : SmoothMetric M) (p : TracefreePairingPart) :
    TracefreeH1 g →L[ℝ] TracefreeH1 g →L[ℝ] ℝ :=
  ((tracefreeH1ToComponent g p).precomp ℝ).comp
    ((innerSL ℝ).comp (tracefreeH1ToComponent g p))

/-- Bounded divergence-plus-mass bilinear form on the genuine tracefree H1 completion. -/
def tracefreeH1DivergenceForm (g : SmoothMetric M) :
    TracefreeH1 g →L[ℝ] TracefreeH1 g →L[ℝ] ℝ :=
  tracefreeH1ComponentForm g .divergence + tracefreeH1ComponentForm g .mass

theorem tracefreeH1DivergenceForm_apply (g : SmoothMetric M) (U V : TracefreeH1 g) :
    tracefreeH1DivergenceForm g U V =
      inner ℝ (tracefreeH1Divergence g U) (tracefreeH1Divergence g V) +
      inner ℝ (tracefreeH1Mass g U) (tracefreeH1Mass g V) := rfl

theorem tracefreeH1DivergenceForm_smooth (g : SmoothMetric M) (U V : TracefreeSmooth g) :
    tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 U)
      (tracefreeSmoothToCompletion g .h1 V) =
      (∫ x, tracefreeDivergenceIntegrand g U V x ∂riemannianVolume g) +
      (∫ x, tracefreeMassIntegrand g U V x ∂riemannianVolume g) := by
  rw [tracefreeH1DivergenceForm_apply]
  simp only [tracefreeH1Divergence, tracefreeH1Mass, tracefreeH1ToComponent_smooth,
    tracefreeSmoothToCompletion_inner]
  rfl

/-- The native divergence-plus-mass form is coercive, with a positive constant
which depends only on the fixed smooth metric. -/
theorem tracefreeH1DivergenceForm_isCoercive (g : SmoothMetric M) :
    IsCoercive (tracefreeH1DivergenceForm g) := by
  let C := 3 + 2 * tracefreeCurvatureBound g
  have hC : 0 < C := by dsimp only [C]; linarith [tracefree_curvature_bound_nonneg g]
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro U
  have he : ‖U‖ ^ 2 ≤ C * tracefreeH1DivergenceForm g U U := by
    refine (tracefreeSmoothToCompletion_denseRange g .h1).induction_on
      (p := fun W : TracefreeH1 g ↦ ‖W‖ ^ 2 ≤ C * tracefreeH1DivergenceForm g W W) U ?_ ?_
    · exact isClosed_le (continuous_norm.pow 2)
        (continuous_const.mul (continuous_bilinear_diagonal (tracefreeH1DivergenceForm g)))
    · intro W
      have hn : ‖tracefreeSmoothToCompletion g .h1 W‖ ^ 2 = tracefreePair g .h1 W W := by
        rw [← real_inner_self_eq_norm_sq, tracefreeSmoothToCompletion_inner]
      rw [hn, tracefreeH1DivergenceForm_smooth]
      exact (tracefree_smooth_energy_bounds g W).2
  calc
    C⁻¹ * ‖U‖ * ‖U‖ = ‖U‖ ^ 2 / C := by ring
    _ ≤ _ := (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using he)

end CriticalPoint
