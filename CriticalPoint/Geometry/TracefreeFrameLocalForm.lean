module

public import CriticalPoint.Geometry.TracefreePolarization
public import CriticalPoint.Geometry.MetricChartVolumeBochner
public import CriticalPoint.Geometry.MetricCoordinateContraction
public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import CriticalPoint.Analysis.CompactSupportDivergence
public import CriticalPoint.Geometry.TracefreeLocalFrame
public import CriticalPoint.Geometry.EndomorphismCoordinates
public import CriticalPoint.Geometry.EndomorphismDerivativeSmoothness
public import CriticalPoint.Geometry.EndomorphismDerivativeMetric
public import CriticalPoint.Geometry.ChartEllipticCoefficient
public import CriticalPoint.Geometry.ChartScalarExtension
public import CriticalPoint.Geometry.GaussianCurvatureSmoothness
public import CriticalPoint.Analysis.TracefreeH1ChartLocalization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth tracefree frame local energy formula

On a compact Hausdorff smooth Borel surface, fix the original smooth metric and
an actual chart. The principal theorem constructs a genuine global smooth
symmetric tracefree test `ψ Tᵢ` for each compactly supported scalar chart test.
For every original smooth tensor its native divergence-plus-mass form is the
explicit scalar-principal chart energy with the displayed first- and zeroth-order
coefficients. The forcing pairing is the actual density-weighted component
integral. No tensor equation or variational solution is an input.

Choose the proved local metric Hilbert--Schmidt orthonormal tracefree frame.
Chart conjugacy and self-adjointness identify its literal trace components with
the original metric pairings, giving actual frame reconstruction. Differentiate
that reconstruction using the induced Levi-Civita coordinate formula. Metric
compatibility preserves derivative self-adjointness; the genuine inverse-metric
bilinear contraction then expands the derivative energy. Polarization fixes the
principal coefficient to half the densitized inverse metric and contributes the
curvature-plus-one potential.

The compact test vanishes on a neighborhood outside the chart, together with its
actual covariant derivative. Riemannian-volume chart transport identifies the
integrable energy on the plane. Integrating the divergence of the compactly
supported field `ψ ∑ⱼ uⱼ Fluxᵢⱼ` produces exactly the stated B/Z signs. Continuity
and compact support supply all integrability guards before splitting integrals.
The metric instance, connection and Riemannian volume are the caller's original
ones; coordinate conjugacy does not identify operator and Hilbert--Schmidt norms.

The public coefficients and reconstruction lemmas also support the separate
native H1 component transfer. The precise `SmoothFrameLocalForm` contract is
preserved from the saved tracefree-dual-chart construction.

Source: Gu--Yau, `critical-points.pdf`, Theorem 3.6, p. 11, the polarized identity
after (3.4) and its local scalar-principal rough-Laplacian formulation.
-/

@[expose] public section

open Bundle ContinuousLinearMap MeasureTheory Set Filter
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- A fixed choice of the proved actual metric-orthonormal tracefree frame. -/
def tracefreeChartFrame (g : SmoothMetric M) (p : M) :
    Fin 2 → ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x :=
  Classical.choose (exists_tracefree_local_orthonormal_frame g p)

theorem tracefreeChartFrame_contMDiffOn (g : SmoothMetric M) (p : M) (i : Fin 2) :
    ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (tracefreeChartFrame g p i x))
      (extChartAt model p).source :=
  (Classical.choose_spec (exists_tracefree_local_orthonormal_frame g p)).1 i

/-- The ordinary linear trace on the fixed model endomorphism space. -/
def tracefreeChartTrace : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.trace ℝ Plane A.toLinearMap
      map_add' := fun A B ↦ (LinearMap.trace ℝ Plane).map_add A.toLinearMap B.toLinearMap
      map_smul' := fun a A ↦ (LinearMap.trace ℝ Plane).map_smul a A.toLinearMap }

/-- Actual frame matrices in the canonical tangent chart. -/
def tracefreeChartFrameMatrix (g : SmoothMetric M) (p : M) (i : Fin 2) :
    Plane → Plane →L[ℝ] Plane :=
  endomorphismCoordinate p (tracefreeChartFrame g p i)

/-- Actual covariant frame derivatives in coordinate directions, conjugated
by the same tangent chart. This is not an assumed connection formula. -/
def tracefreeChartFrameDerivative (g : SmoothMetric M) (p : M) (i a : Fin 2) :
    Plane → Plane →L[ℝ] Plane := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact endomorphismCoordinate p (fun x ↦
    endomorphismDerivative (tracefreeChartFrame g p i) x (coordinateFrame p a x))

/-- The scalar principal coefficient forced by polarization, including volume density. -/
def tracefreeChartPrincipal (g : SmoothMetric M) (p : M) (z : Plane) : Plane →L[ℝ] Plane :=
  (1 / 2 : ℝ) • chartEllipticCoefficient g p z

/-- Density-weighted inverse-metric contraction, direction of the first factor first. -/
def tracefreeChartPrincipalEntry (g : SmoothMetric M) (p : M) (a b : Fin 2)
    (z : Plane) : ℝ :=
  inner ℝ (tracefreeChartPrincipal g p z (EuclideanSpace.single a 1))
    (EuclideanSpace.single b 1)

/-- Literal scalar component functional. On the true target, for self-adjoint
fields, this trace is the original metric HS coefficient by conjugacy invariance. -/
def tracefreeChartComponent (g : SmoothMetric M) (p : M) (i : Fin 2)
    (C : Plane → Plane →L[ℝ] Plane) (z : Plane) : ℝ :=
  tracefreeChartTrace ((C z).comp (tracefreeChartFrameMatrix g p i z))

/-- Product-rule gradient of the component functional, when `D` is the weak
ordinary derivative of `C`. For native H1 data, `D` is the sum of the existing
derivative chart and mass-correction chart, not the covariant derivative alone. -/
def tracefreeChartComponentGradient (g : SmoothMetric M) (p : M) (i : Fin 2)
    (C : Plane → Plane →L[ℝ] Plane)
    (D : Plane → Plane →L[ℝ] (Plane →L[ℝ] Plane)) (z : Plane) : Plane :=
  ∑ a : Fin 2,
    (tracefreeChartTrace ((D z (EuclideanSpace.single a 1)).comp
      (tracefreeChartFrameMatrix g p i z)) +
    tracefreeChartTrace ((C z).comp
      (fderiv ℝ (tracefreeChartFrameMatrix g p i) z (EuclideanSpace.single a 1)))) •
    EuclideanSpace.single a 1

/-- The coefficient of `u_j grad ψ` in the polarized energy of the test `ψ T_i`. -/
def tracefreeChartFlux (g : SmoothMetric M) (p : M) (i j : Fin 2) (z : Plane) : Plane :=
  ∑ a : Fin 2,
    tracefreeChartTrace ((tracefreeChartFrameDerivative g p j a z).comp
      (tracefreeChartFrameMatrix g p i z)) •
    tracefreeChartPrincipal g p z (EuclideanSpace.single a 1)

/-- The coefficient of `grad u_j ψ` in that same energy, before integration by parts. -/
def tracefreeChartTestDrift (g : SmoothMetric M) (p : M) (i j : Fin 2)
    (z : Plane) : Plane :=
  ∑ a : Fin 2, ∑ b : Fin 2,
    (tracefreeChartPrincipalEntry g p a b z *
      tracefreeChartTrace ((tracefreeChartFrameMatrix g p j z).comp
        (tracefreeChartFrameDerivative g p i b z))) • EuclideanSpace.single a 1

/-- The zeroth-order term in the polarized energy before the flux is integrated by parts. -/
def tracefreeChartPotential (g : SmoothMetric M) (p : M) (i j : Fin 2)
    (z : Plane) : ℝ := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact (∑ a : Fin 2, ∑ b : Fin 2,
    tracefreeChartPrincipalEntry g p a b z *
      tracefreeChartTrace ((tracefreeChartFrameDerivative g p j a z).comp
        (tracefreeChartFrameDerivative g p i b z))) +
    if i = j then metricDensity g p z * (gaussianCurvature ((extChartAt model p).symm z) + 1)
      else 0

/-- First-order coefficient in exactly the basis used by the planar system theorem. -/
def tracefreeChartFirstOrder (g : SmoothMetric M) (p : M) (i j : Fin 2)
    (k : Fin (Module.finrank ℝ Plane)) (z : Plane) : ℝ :=
  inner ℝ (tracefreeChartFlux g p i j z - tracefreeChartTestDrift g p i j z)
    (stdOrthonormalBasis ℝ Plane k)

/-- Flux divergence minus the geometric potential; this is on the right side of the weak PDE. -/
def tracefreeChartZerothOrder (g : SmoothMetric M) (p : M) (i j : Fin 2)
    (z : Plane) : ℝ :=
  tracefreeChartTrace (fderiv ℝ (tracefreeChartFlux g p i j) z) -
    tracefreeChartPotential g p i j z

/-- Original smooth forcing component, multiplied by the actual Riemannian density. -/
def tracefreeChartForcing (g : SmoothMetric M) (p : M) (φ : TracefreeSmooth g)
    (i : Fin 2) (z : Plane) : ℝ :=
  metricDensity g p z * tracefreeChartComponent g p i (endomorphismCoordinate p φ.1) z

private theorem local_endomorphismCoordinate_contDiffOn (p : M)
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hT : ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (T x))
      (extChartAt model p).source) :
    ContDiffOn ℝ ∞ (endomorphismCoordinate p T) (extChartAt model p).target := by
  intro z hz
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) p
  have hx := (extChartAt model p).map_target hz
  have he : (extChartAt model p).symm z ∈ e.baseSet := by
    simpa only [e, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
      extChartAt_source, mem_inter_iff, and_self] using hx
  have hc := (e.contMDiffAt_section_iff (IB := model) (n := ∞) he).mp
    (hT.contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hx))
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) p z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  exact (hc.comp z hi).contDiffAt.contDiffWithinAt

theorem tracefreeChartFrameMatrix_contDiffOn (g : SmoothMetric M) (p : M) (i : Fin 2) :
    ContDiffOn ℝ ∞ (tracefreeChartFrameMatrix g p i) (extChartAt model p).target :=
  local_endomorphismCoordinate_contDiffOn p _ (tracefreeChartFrame_contMDiffOn g p i)

theorem tracefreeChartFrameDerivative_contDiffOn (g : SmoothMetric M) (p : M)
    (i a : Fin 2) :
    ContDiffOn ℝ ∞ (tracefreeChartFrameDerivative g p i a) (extChartAt model p).target := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  unfold tracefreeChartFrameDerivative
  apply local_endomorphismCoordinate_contDiffOn
  intro x hx
  exact (endomorphismDerivative_hom_contMDiffAt (tracefreeChartFrame g p i)
    (coordinateFrame p a)
    ((tracefreeChartFrame_contMDiffOn g p i).contMDiffAt
      ((isOpen_extChartAt_source p).mem_nhds hx))
    (coordinateFrame_contMDiffAt p a hx)).contMDiffWithinAt

/-- The derivative matrices are genuinely the Levi-Civita chart expression. -/
theorem tracefreeChartFrameDerivative_eq (g : SmoothMetric M) (p : M) (i a : Fin 2)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    tracefreeChartFrameDerivative g p i a z =
      fderiv ℝ (tracefreeChartFrameMatrix g p i) z (EuclideanSpace.single a 1) +
        (endomorphismConnectionCoordinate g p z (EuclideanSpace.single a 1)).comp
          (tracefreeChartFrameMatrix g p i z) -
        (tracefreeChartFrameMatrix g p i z).comp
          (endomorphismConnectionCoordinate g p z (EuclideanSpace.single a 1)) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hT := (tracefreeChartFrame_contMDiffOn g p i).contMDiffAt
    ((isOpen_extChartAt_source p).mem_nhds ((extChartAt model p).map_target hz))
  have h := fderiv_endomorphismCoordinate g p (tracefreeChartFrame g p i) hz
    (hT.mdifferentiableAt (by simp)) (EuclideanSpace.single a 1)
  change fderiv ℝ (tracefreeChartFrameMatrix g p i) z (EuclideanSpace.single a 1) =
    tracefreeChartFrameDerivative g p i a z - _ + _ at h
  rw [h]
  dsimp only [tracefreeChartFrameMatrix]
  abel

private theorem principal_smooth (g : SmoothMetric M) (p : M) :
    ContDiffOn ℝ ∞ (tracefreeChartPrincipal g p) (extChartAt model p).target :=
  (contDiffOn_const (c := (1 / 2 : ℝ))).smul (chartEllipticCoefficient_properties g p).1

private theorem principal_entry_smooth (g : SmoothMetric M) (p : M) (a b : Fin 2) :
    ContDiffOn ℝ ∞ (tracefreeChartPrincipalEntry g p a b) (extChartAt model p).target :=
  ((principal_smooth g p).clm_apply contDiffOn_const).inner ℝ contDiffOn_const

private theorem flux_smooth (g : SmoothMetric M) (p : M) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (tracefreeChartFlux g p i j) (extChartAt model p).target := by
  apply ContDiffOn.sum
  intro a _
  exact (tracefreeChartTrace.contDiff.comp_contDiffOn
    ((tracefreeChartFrameDerivative_contDiffOn g p j a).clm_comp
      (tracefreeChartFrameMatrix_contDiffOn g p i))).smul
    ((principal_smooth g p).clm_apply contDiffOn_const)

private theorem drift_smooth (g : SmoothMetric M) (p : M) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (tracefreeChartTestDrift g p i j) (extChartAt model p).target := by
  apply ContDiffOn.sum
  intro a _
  apply ContDiffOn.sum
  intro b _
  exact ((principal_entry_smooth g p a b).mul
    (tracefreeChartTrace.contDiff.comp_contDiffOn
      ((tracefreeChartFrameMatrix_contDiffOn g p j).clm_comp
        (tracefreeChartFrameDerivative_contDiffOn g p i b)))).smul contDiffOn_const

private theorem potential_smooth (g : SmoothMetric M) (p : M) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (tracefreeChartPotential g p i j) (extChartAt model p).target := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  unfold tracefreeChartPotential
  apply ContDiffOn.add
  · apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.sum
    intro b _
    exact (principal_entry_smooth g p a b).mul
      (tracefreeChartTrace.contDiff.comp_contDiffOn
        ((tracefreeChartFrameDerivative_contDiffOn g p j a).clm_comp
          (tracefreeChartFrameDerivative_contDiffOn g p i b)))
  · by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      have hK : ContDiffOn ℝ ∞ (fun z ↦ gaussianCurvature ((extChartAt model p).symm z))
          (extChartAt model p).target :=
        contMDiffOn_iff_contDiffOn.mp
          (gaussianCurvature_contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
      exact (metricDensity_pos_and_contDiffOn g p).2.mul (hK.add contDiffOn_const)
    · simp only [hij, ↓reduceIte]
      exact contDiffOn_const

/-- All displayed coefficients come from the fixed actual smooth geometry.
These coefficients are fixed before either the test or the input tensor. -/
theorem tracefreeChart_coefficients_contDiffOn (g : SmoothMetric M) (p : M) :
    ContDiffOn ℝ ∞ (tracefreeChartPrincipal g p) (extChartAt model p).target ∧
    (∀ i j k, ContDiffOn ℝ ∞ (tracefreeChartFirstOrder g p i j k)
      (extChartAt model p).target) ∧
    (∀ i j, ContDiffOn ℝ ∞ (tracefreeChartZerothOrder g p i j)
      (extChartAt model p).target) ∧
    ∀ (φ : TracefreeSmooth g) i, ContDiffOn ℝ ∞ (tracefreeChartForcing g p φ i)
      (extChartAt model p).target := by
  refine ⟨principal_smooth g p, ?_, ?_, ?_⟩
  · intro i j k
    exact ((flux_smooth g p i j).sub (drift_smooth g p i j)).inner ℝ contDiffOn_const
  · intro i j
    exact (tracefreeChartTrace.contDiff.comp_contDiffOn
      ((flux_smooth g p i j).fderiv_of_isOpen (isOpen_extChartAt_target p) (by simp))).sub
      (potential_smooth g p i j)
  · intro φ i
    exact (metricDensity_pos_and_contDiffOn g p).2.mul
      (tracefreeChartTrace.contDiff.comp_contDiffOn
        ((endomorphismCoordinate_contDiffOn p φ.1 φ.1.contMDiff).clm_comp
          (tracefreeChartFrameMatrix_contDiffOn g p i)))

/-- Uniform ellipticity on every compact subchart, with constants before any solution. -/
theorem tracefreeChartPrincipal_uniformElliptic (g : SmoothMetric M) (p : M)
    {K : Set Plane} (hK : IsCompact K) (hKt : K ⊆ (extChartAt model p).target) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z ∈ K, ∀ v : Plane,
      c * ‖v‖ ^ 2 ≤ inner ℝ (tracefreeChartPrincipal g p z v) v ∧
      ‖tracefreeChartPrincipal g p z v‖ ≤ C * ‖v‖ := by
  obtain ⟨c, C, hc, hC, h⟩ := (chartEllipticCoefficient_properties g p).2.2 K hK hKt
  refine ⟨c / 2, C / 2, by positivity, by positivity, ?_⟩
  intro z hz v
  obtain ⟨hl, hu⟩ := h z hz v
  simp only [tracefreeChartPrincipal, smul_apply, real_inner_smul_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  constructor <;> linarith

section Tests
variable [T2Space M]

/-- Every scalar compact chart test gives the genuine smooth STF frame test.
The principal theorem below identifies its energy and forcing pairings. -/
theorem exists_tracefreeSmooth_frame_test (g : SmoothMetric M) (p : M)
    (U : TopologicalSpace.Opens Plane) (hU : (U : Set Plane) ⊆ (extChartAt model p).target)
    (i : Fin 2) (ψ : TestFunction U ℝ ⊤) :
    ∃ V : TracefreeSmooth g, ∀ x : M,
      V.1 x = chartScalarExtension p ψ x • tracefreeChartFrame g p i x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hχ, _, hχs⟩ := contMDiff_hasCompactSupport_chartScalarExtension p ψ
    (by simpa using ψ.contDiff) ψ.hasCompactSupport (ψ.tsupport_subset.trans hU)
  let χ := chartScalarExtension p ψ
  let T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x :=
    fun x ↦ χ x • tracefreeChartFrame g p i x
  have hT : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (T x)) :=
    hχ.contMDiffOn.smul_section_of_tsupport (isOpen_extChartAt_source p) hχs
      (tracefreeChartFrame_contMDiffOn g p i)
  have hzero (x : M) (hx : x ∉ tsupport χ) : T x = 0 := by
    simp only [T, (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds, Pi.zero_apply, zero_smul]
  refine ⟨⟨⟨T, hT⟩, ?_, ?_⟩, fun _ ↦ rfl⟩
  · intro x v w
    change inner ℝ (T x v) w = inner ℝ v (T x w)
    by_cases hx : x ∈ tsupport χ
    · have hf := ((Classical.choose_spec (exists_tracefree_local_orthonormal_frame g p)).2
        x (hχs hx)).1 i v w
      change inner ℝ (tracefreeChartFrame g p i x v) w =
        inner ℝ v (tracefreeChartFrame g p i x w) at hf
      simp only [T, smul_apply, real_inner_smul_left, real_inner_smul_right, hf]
    · simp only [hzero x hx, zero_apply, inner_zero_left, inner_zero_right]
  · intro x
    change LinearMap.trace ℝ (TangentSpace model x) (T x).toLinearMap = 0
    by_cases hx : x ∈ tsupport χ
    · have hf := ((Classical.choose_spec (exists_tracefree_local_orthonormal_frame g p)).2
        x (hχs hx)).2.1 i
      change LinearMap.trace ℝ (TangentSpace model x)
        (tracefreeChartFrame g p i x).toLinearMap = 0 at hf
      simp only [T, ContinuousLinearMap.toLinearMap_smul, map_smul, hf, smul_zero]
    · simp only [hzero x hx, ContinuousLinearMap.toLinearMap_zero, map_zero]

end Tests

private theorem coordinate_trace_comp (p : M)
    (A B : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    tracefreeChartTrace ((endomorphismCoordinate p A z).comp
      (endomorphismCoordinate p B z)) =
    LinearMap.trace ℝ (TangentSpace model ((extChartAt model p).symm z))
      ((A ((extChartAt model p).symm z)).comp (B ((extChartAt model p).symm z))).toLinearMap := by
  let x := (extChartAt model p).symm z
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hτ : x ∈ τ.baseSet := by
    simpa only [x, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  have hc : (endomorphismCoordinate p A z).comp (endomorphismCoordinate p B z) =
      inCoordinates Plane (TangentSpace model : M → Type _) Plane
        (TangentSpace model : M → Type _) p x p x ((A x).comp (B x)) := by
    apply ContinuousLinearMap.ext
    intro v
    change τ.continuousLinearMapAt ℝ x
      (A x (τ.symmL ℝ x (τ.continuousLinearMapAt ℝ x (B x (τ.symmL ℝ x v))))) = _
    rw [τ.symmL_continuousLinearMapAt hτ]
    rfl
  rw [hc]
  change LinearMap.trace ℝ Plane (inCoordinates Plane (TangentSpace model : M → Type _)
    Plane (TangentSpace model : M → Type _) p x p x ((A x).comp (B x))).toLinearMap = _
  rw [ContinuousLinearMap.inCoordinates_eq hτ hτ]
  simpa only [LinearEquiv.conj_apply, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.comp_assoc, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    ContinuousLinearEquiv.toLinearEquiv_symm] using
    LinearMap.trace_conj' ((A x).comp (B x)).toLinearMap
      (τ.continuousLinearEquivAt ℝ x hτ).toLinearEquiv

/-- The literal coordinate trace is the original metric Hilbert--Schmidt
coefficient; the chart is only a linear conjugacy, not an isometry. -/
theorem tracefreeChartComponent_eq (g : SmoothMetric M) (p : M) (i : Fin 2)
    (W : TracefreeSmooth g) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let x := (extChartAt model p).symm z
    tracefreeChartComponent g p i (endomorphismCoordinate p W.1) z =
      ∑ k, inner ℝ (W.1 x (tracefreeBasis g x k))
        (tracefreeChartFrame g p i x (tracefreeBasis g x k)) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [tracefreeChartComponent, tracefreeChartFrameMatrix, coordinate_trace_comp p _ _ hz,
    LinearMap.trace_eq_sum_inner _ (tracefreeBasis g ((extChartAt model p).symm z))]
  apply Finset.sum_congr rfl
  intro k _
  exact (W.selfAdjoint g _ _ _).symm

/-- Actual self-adjoint tracefree tensors are reconstructed in the chosen
frame from the displayed coordinate components. -/
theorem tracefreeChartFrame_reconstruct (g : SmoothMetric M) (p : M)
    (W : TracefreeSmooth g) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    W.1 ((extChartAt model p).symm z) =
      ∑ i, tracefreeChartComponent g p i (endomorphismCoordinate p W.1) z •
        tracefreeChartFrame g p i ((extChartAt model p).symm z) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  simp_rw [tracefreeChartComponent_eq g p _ W hz]
  exact (((Classical.choose_spec (exists_tracefree_local_orthonormal_frame g p)).2 _
    ((extChartAt model p).map_target hz)).2.2 (tracefreeBasis g _)).2 _
      (W.selfAdjoint g _) (W.trace_zero g _)

/-- Reconstruction commutes with the actual canonical tangent trivialization. -/
theorem tracefreeChartFrameMatrix_reconstruct (g : SmoothMetric M) (p : M)
    (W : TracefreeSmooth g) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    endomorphismCoordinate p W.1 z =
      ∑ i, tracefreeChartComponent g p i (endomorphismCoordinate p W.1) z •
        tracefreeChartFrameMatrix g p i z := by
  apply ContinuousLinearMap.ext
  intro v
  change ((trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt
    ℝ ((extChartAt model p).symm z)) (W.1 ((extChartAt model p).symm z) _) = _
  rw [tracefreeChartFrame_reconstruct g p W hz]
  simp only [sum_apply, smul_apply, map_sum, map_smul]
  rfl

/-- Smoothness of the actual frame component of a smooth tensor. -/
theorem tracefreeChartComponent_contDiffOn (g : SmoothMetric M) (p : M)
    (W : TracefreeSmooth g) (i : Fin 2) :
    ContDiffOn ℝ ∞ (tracefreeChartComponent g p i (endomorphismCoordinate p W.1))
      (extChartAt model p).target :=
  tracefreeChartTrace.contDiff.comp_contDiffOn
    ((endomorphismCoordinate_contDiffOn p W.1 W.1.contMDiff).clm_comp
      (tracefreeChartFrameMatrix_contDiffOn g p i))

/-- Differentiating actual frame reconstruction with the induced Levi-Civita
connection gives the component derivative and frame-connection terms. -/
theorem tracefreeChartFrameDerivative_reconstruct (g : SmoothMetric M) (p : M)
    (W : TracefreeSmooth g) (a : Fin 2)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    endomorphismCoordinate p (fun x ↦ endomorphismDerivative W.1 x (coordinateFrame p a x)) z =
      ∑ i, (fderiv ℝ (tracefreeChartComponent g p i (endomorphismCoordinate p W.1)) z
          (EuclideanSpace.single a 1) • tracefreeChartFrameMatrix g p i z +
        tracefreeChartComponent g p i (endomorphismCoordinate p W.1) z •
          tracefreeChartFrameDerivative g p i a z) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let u := fun i ↦ tracefreeChartComponent g p i (endomorphismCoordinate p W.1)
  let T := tracefreeChartFrameMatrix g p
  have hu (i : Fin 2) : DifferentiableAt ℝ (u i) z :=
    ((tracefreeChartComponent_contDiffOn g p W i).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
  have hT (i : Fin 2) : DifferentiableAt ℝ (T i) z :=
    ((tracefreeChartFrameMatrix_contDiffOn g p i).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
  have he : endomorphismCoordinate p W.1 =ᶠ[𝓝 z] fun y ↦ ∑ i, u i y • T i y := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz] with y hy
    exact tracefreeChartFrameMatrix_reconstruct g p W hy
  have hd : fderiv ℝ (endomorphismCoordinate p W.1) z (EuclideanSpace.single a 1) =
      ∑ i, (u i z • fderiv ℝ (T i) z (EuclideanSpace.single a 1) +
        fderiv ℝ (u i) z (EuclideanSpace.single a 1) • T i z) := by
    rw [he.fderiv_eq, fderiv_fun_sum (u := Finset.univ)
      (A := fun i y ↦ u i y • T i y) (fun i _ ↦ (hu i).smul (hT i))]
    simp only [fderiv_fun_smul (hu _) (hT _), sum_apply, add_apply, smul_apply,
      smulRight_apply]
  have hconn := fderiv_endomorphismCoordinate g p W.1 hz
    (W.1.contMDiff.mdifferentiableAt (by simp)) (EuclideanSpace.single a 1)
  change fderiv ℝ (endomorphismCoordinate p W.1) z (EuclideanSpace.single a 1) =
    endomorphismCoordinate p (fun x ↦ endomorphismDerivative W.1 x (coordinateFrame p a x)) z -
      (endomorphismConnectionCoordinate g p z (EuclideanSpace.single a 1)).comp
        (endomorphismCoordinate p W.1 z) +
      (endomorphismCoordinate p W.1 z).comp
        (endomorphismConnectionCoordinate g p z (EuclideanSpace.single a 1)) at hconn
  rw [hd, tracefreeChartFrameMatrix_reconstruct g p W hz] at hconn
  simp_rw [tracefreeChartFrameDerivative_eq g p _ a hz]
  simp only [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp] at hconn
  dsimp only [u, T] at hd hconn
  rw [Finset.sum_add_distrib] at hconn
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination (norm := abel) -hconn

/-- The actual frame is trace-orthonormal in canonical coordinates. -/
theorem tracefreeChartFrameMatrix_trace_comp (g : SmoothMetric M) (p : M)
    (i j : Fin 2) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    tracefreeChartTrace ((tracefreeChartFrameMatrix g p i z).comp
      (tracefreeChartFrameMatrix g p j z)) = if i = j then 1 else 0 := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let x := (extChartAt model p).symm z
  have hf := (Classical.choose_spec (exists_tracefree_local_orthonormal_frame g p)).2 x
    ((extChartAt model p).map_target hz)
  rw [tracefreeChartFrameMatrix, tracefreeChartFrameMatrix, coordinate_trace_comp p _ _ hz,
    LinearMap.trace_eq_sum_inner _ (tracefreeBasis g x)]
  calc
    _ = ∑ k, inner ℝ (tracefreeChartFrame g p i x (tracefreeBasis g x k))
        (tracefreeChartFrame g p j x (tracefreeBasis g x k)) := by
      apply Finset.sum_congr rfl
      intro k _
      exact (hf.1 i _ _).symm
    _ = _ := (hf.2.2 (tracefreeBasis g x)).1 i j

private theorem frame_test_mass_pointwise (g : SmoothMetric M) (p : M)
    (U : TopologicalSpace.Opens Plane) (i : Fin 2) (ψ : TestFunction U ℝ ⊤)
    (V : TracefreeSmooth g)
    (hV : ∀ x, V.1 x = chartScalarExtension p ψ x • tracefreeChartFrame g p i x)
    (W : TracefreeSmooth g) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    tracefreeMassIntegrand g W V ((extChartAt model p).symm z) =
      tracefreeChartComponent g p i (endomorphismCoordinate p W.1) z * ψ z := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [tracefreeChartComponent_eq g p i W hz]
  simp only [tracefreeMassIntegrand, hV, smul_apply, real_inner_smul_right,
    ← Finset.mul_sum, chartScalarExtension,
    indicator_of_mem ((extChartAt model p).map_target hz), Function.comp_apply,
    (extChartAt model p).right_inv hz]
  exact mul_comm _ _

private theorem principal_entry_eq (g : SmoothMetric M) (p : M) (a b : Fin 2) (z : Plane) :
    tracefreeChartPrincipalEntry g p a b z =
      (1 / 2 : ℝ) * metricDensity g p z * coordinateMetricInverse g p z b a := by
  simp [tracefreeChartPrincipalEntry, tracefreeChartPrincipal,
    EuclideanSpace.inner_single_right, chartEllipticCoefficient_apply, mul_assoc]

private theorem derivative_chart_pairing (g : SmoothMetric M) (p : M)
    (W V : TracefreeSmooth g) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (1 / 2 : ℝ) * metricDensity g p z *
        tracefreeDerivativeIntegrand g W V ((extChartAt model p).symm z) =
      ∑ a : Fin 2, ∑ b : Fin 2, tracefreeChartPrincipalEntry g p a b z *
        tracefreeChartTrace
          ((endomorphismCoordinate p (fun x ↦
            endomorphismDerivative W.1 x (coordinateFrame p a x)) z).comp
          (endomorphismCoordinate p (fun x ↦
            endomorphismDerivative V.1 x (coordinateFrame p b x)) z)) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let x := (extChartAt model p).symm z
  let _homNorm : NormedAddCommGroup (TangentSpace model x →L[ℝ] TangentSpace model x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _homSpace : NormedSpace ℝ (TangentSpace model x →L[ℝ] TangentSpace model x) :=
    ContinuousLinearMap.toNormedSpace
  let b := tracefreeBasis g x
  let P := ∑ k : Fin 2, (innerSL ℝ (E := TangentSpace model x)).bilinearComp
    (ContinuousLinearMap.apply ℝ (TangentSpace model x) (b k))
    (ContinuousLinearMap.apply ℝ (TangentSpace model x) (b k))
  have hP (A B : TangentSpace model x →L[ℝ] TangentSpace model x) :
      P A B = ∑ k, inner ℝ (A (b k)) (B (b k)) := by
    simp only [P, sum_apply, bilinearComp_apply, ContinuousLinearMap.apply_apply]
    rfl
  have h := sum_bilinear_coordinate_contraction
    (F := TangentSpace model x →L[ℝ] TangentSpace model x) g p hz b P
    (endomorphismDerivative W.1 x) (endomorphismDerivative V.1 x)
  simp only [hP] at h
  change (1 / 2 : ℝ) * metricDensity g p z *
    (∑ a, ∑ k, inner ℝ (endomorphismDerivative W.1 x (b a) (b k))
      (endomorphismDerivative V.1 x (b a) (b k))) = _
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [principal_entry_eq, coordinate_trace_comp p _ _ hz,
    LinearMap.trace_eq_sum_inner _ b]
  have hsym : (coordinateMetricInverse g p z).IsHermitian := by
    rw [coordinateMetricInverse_eq_inv]
    exact (metricComponent_posDef g p hz).inv.isHermitian
  have hcoeff : coordinateMetricInverse g p z a c = coordinateMetricInverse g p z c a := by
    have hc := congrFun (congrFun hsym a) c
    simpa only [Matrix.conjTranspose_apply, RCLike.star_def, conj_trivial] using hc.symm
  rw [hcoeff, ← mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  exact (by
    simpa only [one_mul] using endomorphismDerivative_inner_relation W.1 1
      (W.1.contMDiff x) (Eventually.of_forall fun y v w ↦ by
        simpa only [one_mul] using W.selfAdjoint g y v w)
      (coordinateFrame p a x) (b k)
      (endomorphismDerivative V.1 x (coordinateFrame p c x) (b k)))

private theorem frame_test_derivative (g : SmoothMetric M) (p : M)
    (U : TopologicalSpace.Opens Plane) (i : Fin 2) (ψ : TestFunction U ℝ ⊤)
    (V : TracefreeSmooth g)
    (hV : ∀ x, V.1 x = chartScalarExtension p ψ x • tracefreeChartFrame g p i x)
    (a : Fin 2) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    endomorphismCoordinate p (fun x ↦ endomorphismDerivative V.1 x (coordinateFrame p a x)) z =
      fderiv ℝ (ψ : Plane → ℝ) z (EuclideanSpace.single a 1) • tracefreeChartFrameMatrix g p i z +
        ψ z • tracefreeChartFrameDerivative g p i a z := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have he : endomorphismCoordinate p V.1 =ᶠ[𝓝 z] fun y ↦ ψ y • tracefreeChartFrameMatrix g p i y := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz] with y hy
    apply ContinuousLinearMap.ext
    intro w
    simp only [endomorphismCoordinate_apply, hV, smul_apply, map_smul,
      chartScalarExtension, indicator_of_mem ((extChartAt model p).map_target hy),
      Function.comp_apply, (extChartAt model p).right_inv hy]
    rfl
  have hT := ((tracefreeChartFrameMatrix_contDiffOn g p i).contDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
  have hd := fderiv_endomorphismCoordinate g p V.1 hz
    (V.1.contMDiff.mdifferentiableAt (by simp)) (EuclideanSpace.single a 1)
  change fderiv ℝ (endomorphismCoordinate p V.1) z (EuclideanSpace.single a 1) =
    endomorphismCoordinate p (fun x ↦ endomorphismDerivative V.1 x (coordinateFrame p a x)) z -
      (endomorphismConnectionCoordinate g p z (EuclideanSpace.single a 1)).comp
        (endomorphismCoordinate p V.1 z) +
      (endomorphismCoordinate p V.1 z).comp
        (endomorphismConnectionCoordinate g p z (EuclideanSpace.single a 1)) at hd
  rw [he.fderiv_eq, fderiv_fun_smul (ψ.contDiff.differentiable (by simp) z) hT,
    he.self_of_nhds] at hd
  simp only [add_apply, smul_apply, smulRight_apply, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp] at hd
  rw [tracefreeChartFrameDerivative_eq g p i a hz]
  simp only [smul_add, smul_sub]
  linear_combination (norm := abel) -hd

private abbrev planeGradient (f : Plane → ℝ) (z : Plane) : Plane :=
  (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f z)

private theorem planeGradient_coord (f : Plane → ℝ) (z : Plane) (a : Fin 2) :
    planeGradient f z a = fderiv ℝ f z (EuclideanSpace.single a 1) := by
  simpa only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] using
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Plane)
      (y := fderiv ℝ f z) (x := EuclideanSpace.single a 1))

private theorem inner_planeGradient (v : Plane) (f : Plane → ℝ) (z : Plane) :
    inner ℝ v (planeGradient f z) =
      ∑ a : Fin 2, inner ℝ v (EuclideanSpace.single a 1) *
        fderiv ℝ f z (EuclideanSpace.single a 1) := by
  simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  simp only [PiLp.inner_apply, Real.inner_apply, planeGradient_coord]

private theorem single_inner_planeGradient (a : Fin 2) (f : Plane → ℝ) (z : Plane) :
    inner ℝ (EuclideanSpace.single a 1) (planeGradient f z) =
      fderiv ℝ f z (EuclideanSpace.single a 1) := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

private theorem principal_gradient_expansion (g : SmoothMetric M) (p : M)
    (f q : Plane → ℝ) (z : Plane) :
    inner ℝ (tracefreeChartPrincipal g p z (planeGradient f z)) (planeGradient q z) =
      ∑ a : Fin 2, ∑ b : Fin 2, tracefreeChartPrincipalEntry g p a b z *
        fderiv ℝ f z (EuclideanSpace.single a 1) * fderiv ℝ q z (EuclideanSpace.single b 1) := by
  have hrep : planeGradient f z = ∑ a : Fin 2,
      fderiv ℝ f z (EuclideanSpace.single a 1) • EuclideanSpace.single a 1 := by
    ext a
    fin_cases a <;> simp [planeGradient_coord]
  rw [hrep]
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, inner_planeGradient,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [tracefreeChartPrincipalEntry]
  ring

private def framePreEnergy (g : SmoothMetric M) (p : M) (W : TracefreeSmooth g)
    (i : Fin 2) (ψ : Plane → ℝ) (z : Plane) : ℝ :=
  let u := fun j ↦ tracefreeChartComponent g p j (endomorphismCoordinate p W.1)
  inner ℝ (tracefreeChartPrincipal g p z (planeGradient (u i) z)) (planeGradient ψ z) +
    ∑ j : Fin 2, (u j z * inner ℝ (tracefreeChartFlux g p i j z) (planeGradient ψ z) +
      (inner ℝ (tracefreeChartTestDrift g p i j z) (planeGradient (u j) z) +
        tracefreeChartPotential g p i j z * u j z) * ψ z)

private theorem frame_test_energy_pointwise (g : SmoothMetric M) (p : M)
    (U : TopologicalSpace.Opens Plane) (i : Fin 2) (ψ : TestFunction U ℝ ⊤)
    (V : TracefreeSmooth g)
    (hV : ∀ x, V.1 x = chartScalarExtension p ψ x • tracefreeChartFrame g p i x)
    (W : TracefreeSmooth g) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    metricDensity g p z * ((1 / 2 : ℝ) *
        tracefreeDerivativeIntegrand g W V ((extChartAt model p).symm z) +
      (gaussianCurvature ((extChartAt model p).symm z) + 1) *
        tracefreeMassIntegrand g W V ((extChartAt model p).symm z)) =
      framePreEnergy g p W i ψ z := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  rw [mul_add, ← mul_assoc, mul_comm (metricDensity g p z) (1 / 2 : ℝ),
    derivative_chart_pairing g p W V hz, frame_test_mass_pointwise g p U i ψ V hV W hz]
  simp_rw [tracefreeChartFrameDerivative_reconstruct g p W _ hz,
    frame_test_derivative g p U i ψ V hV _ hz]
  simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    map_sum, map_add, map_smul, smul_eq_mul, tracefreeChartFrameMatrix_trace_comp g p _ _ hz]
  dsimp only [framePreEnergy]
  rw [principal_gradient_expansion]
  simp only [tracefreeChartFlux, tracefreeChartTestDrift, sum_inner, real_inner_smul_left,
    single_inner_planeGradient]
  simp only [inner_planeGradient]
  unfold tracefreeChartPotential tracefreeChartPrincipalEntry
  fin_cases i <;> simp [Fin.sum_univ_two] <;> ring

private theorem trace_smulRight (d : Plane →L[ℝ] ℝ) (v : Plane) :
    tracefreeChartTrace (d.smulRight v) = d v :=
  LinearMap.trace_smulRight d.toLinearMap v

private theorem local_flux_divergence (U : TopologicalSpace.Opens Plane)
    (H : Plane → Plane) (hH : ContDiffOn ℝ ∞ H U) (ψ : TestFunction U ℝ ⊤) :
    Integrable (fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z (H z) +
      ψ z * tracefreeChartTrace (fderiv ℝ H z)) ∧
    (∫ z, fderiv ℝ (ψ : Plane → ℝ) z (H z) +
      ψ z * tracefreeChartTrace (fderiv ℝ H z)) = 0 := by
  let Y : Plane → Plane := fun z ↦ ψ z • H z
  have hzero {z : Plane} (hz : z ∉ U) : Y =ᶠ[𝓝 z] fun _ ↦ 0 := by
    have hs : z ∉ tsupport (ψ : Plane → ℝ) := fun h ↦ hz (ψ.tsupport_subset h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
    simp only [Y, hy, Pi.zero_apply, zero_smul]
  have hY : ContDiff ℝ ∞ Y := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact ψ.contDiff.contDiffAt.smul ((hH z hz).contDiffAt (U.isOpen.mem_nhds hz))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero hz)
  have hYs : HasCompactSupport Y := ψ.hasCompactSupport.smul_right
  have heq : (fun z ↦ LinearMap.trace ℝ Plane (fderiv ℝ Y z).toLinearMap) =
      fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z (H z) +
        ψ z * tracefreeChartTrace (fderiv ℝ H z) := by
    funext z
    change tracefreeChartTrace (fderiv ℝ Y z) = _
    by_cases hz : z ∈ U
    · rw [show Y = fun y ↦ ψ y • H y from rfl,
        fderiv_fun_smul (ψ.contDiff.differentiable (by simp) z)
          (((hH z hz).contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp))]
      rw [map_add, map_smul, trace_smulRight, smul_eq_mul, add_comm]
    · rw [(hzero hz).fderiv_eq]
      have hs : z ∉ tsupport (ψ : Plane → ℝ) := fun h ↦ hz (ψ.tsupport_subset h)
      simp only [fderiv_const_apply, fderiv_of_notMem_tsupport ℝ hs, zero_apply, ψ.zero_on_compl hz,
        Pi.zero_apply, map_zero, zero_mul, add_zero]
  simpa only [heq] using integral_trace_fderiv_eq_zero_of_hasCompactSupport Y
    (hY.of_le (by simp)) hYs

private def framePostEnergy (g : SmoothMetric M) (p : M) (W : TracefreeSmooth g)
    (i : Fin 2) (ψ : Plane → ℝ) (z : Plane) : ℝ :=
  let u := fun j ↦ tracefreeChartComponent g p j (endomorphismCoordinate p W.1)
  inner ℝ (tracefreeChartPrincipal g p z (planeGradient (u i) z)) (planeGradient ψ z) -
    ((∑ j, ∑ k, tracefreeChartFirstOrder g p i j k z *
      inner ℝ (planeGradient (u j) z) (stdOrthonormalBasis ℝ Plane k)) +
      ∑ j, tracefreeChartZerothOrder g p i j z * u j z) * ψ z

private def frameFluxField (g : SmoothMetric M) (p : M) (W : TracefreeSmooth g)
    (i : Fin 2) (z : Plane) : Plane :=
  ∑ j, tracefreeChartComponent g p j (endomorphismCoordinate p W.1) z •
    tracefreeChartFlux g p i j z

private theorem frameFluxField_smooth (g : SmoothMetric M) (p : M) (W : TracefreeSmooth g)
    (i : Fin 2) : ContDiffOn ℝ ∞ (frameFluxField g p W i) (extChartAt model p).target :=
  ContDiffOn.sum fun j _ ↦ (tracefreeChartComponent_contDiffOn g p W j).smul (flux_smooth g p i j)

private theorem fderiv_eq_inner (f : Plane → ℝ) (z v : Plane) :
    fderiv ℝ f z v = inner ℝ v (planeGradient f z) := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply.symm

private theorem frameFluxField_trace (g : SmoothMetric M) (p : M) (W : TracefreeSmooth g)
    (i : Fin 2) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    tracefreeChartTrace (fderiv ℝ (frameFluxField g p W i) z) =
      ∑ j, (tracefreeChartComponent g p j (endomorphismCoordinate p W.1) z *
        tracefreeChartTrace (fderiv ℝ (tracefreeChartFlux g p i j) z) +
        inner ℝ (tracefreeChartFlux g p i j z)
          (planeGradient (tracefreeChartComponent g p j (endomorphismCoordinate p W.1)) z)) := by
  have hu j := ((tracefreeChartComponent_contDiffOn g p W j).contDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
  have hF j := ((flux_smooth g p i j).contDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
  unfold frameFluxField
  rw [fderiv_fun_sum (u := Finset.univ)
    (A := fun j y ↦ tracefreeChartComponent g p j (endomorphismCoordinate p W.1) y •
      tracefreeChartFlux g p i j y) (fun j _ ↦ (hu j).smul (hF j))]
  simp only [fderiv_fun_smul (hu _) (hF _), map_sum, map_add, map_smul,
    smul_eq_mul, trace_smulRight, fderiv_eq_inner]

private theorem first_order_sum (g : SmoothMetric M) (p : M) (i j : Fin 2)
    (z v : Plane) :
    (∑ k, tracefreeChartFirstOrder g p i j k z * inner ℝ v (stdOrthonormalBasis ℝ Plane k)) =
      inner ℝ (tracefreeChartFlux g p i j z - tracefreeChartTestDrift g p i j z) v := by
  unfold tracefreeChartFirstOrder
  calc
    _ = ∑ k, inner ℝ (tracefreeChartFlux g p i j z - tracefreeChartTestDrift g p i j z)
        (stdOrthonormalBasis ℝ Plane k) * inner ℝ (stdOrthonormalBasis ℝ Plane k) v := by
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (fun t : ℝ ↦ inner ℝ
        (tracefreeChartFlux g p i j z - tracefreeChartTestDrift g p i j z)
          (stdOrthonormalBasis ℝ Plane k) * t)
        (real_inner_comm v (stdOrthonormalBasis ℝ Plane k)).symm
    _ = _ := (stdOrthonormalBasis ℝ Plane).sum_inner_mul_inner
      (tracefreeChartFlux g p i j z - tracefreeChartTestDrift g p i j z) v

private theorem pre_sub_post_energy (g : SmoothMetric M) (p : M) (W : TracefreeSmooth g)
    (i : Fin 2) (ψ : Plane → ℝ) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    framePreEnergy g p W i ψ z - framePostEnergy g p W i ψ z =
      fderiv ℝ ψ z (frameFluxField g p W i z) +
        ψ z * tracefreeChartTrace (fderiv ℝ (frameFluxField g p W i) z) := by
  rw [frameFluxField_trace g p W i hz]
  simp only [framePreEnergy, framePostEnergy, first_order_sum, inner_sub_left,
    tracefreeChartZerothOrder, frameFluxField, fderiv_eq_inner, Fin.sum_univ_two,
    inner_add_left, real_inner_smul_left]
  ring

private theorem smooth_derivative_zero (g : SmoothMetric M) (V : TracefreeSmooth g)
    {x : M} (hz : ∀ᶠ y in 𝓝 x, V.1 y = 0) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    endomorphismDerivative V.1 x = 0 := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  let W : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane w
  have hW : MDifferentiableAt model model.tangent (fun y ↦ (W y : TangentBundle model M)) x :=
    FiberBundle.mdifferentiableAt_extend model Plane w
  have hWx : W x = w := FiberBundle.extend_apply_self Plane w
  have hQ := V.1.contMDiff.mdifferentiableAt (x := x) (by simp)
  have h0 : MDifferentiableAt model model.tangent
      (fun y ↦ ((0 : TangentSpace model y) : TangentBundle model M)) x :=
    mdifferentiableAt_zeroSection ℝ (TangentSpace model : M → Type _)
  have he : (fun y ↦ V.1 y (W y)) =ᶠ[𝓝 x] (0 : ∀ y : M, TangentSpace model y) := by
    filter_upwards [hz] with y hy
    simp only [hy, zero_apply, Pi.zero_apply]
    rfl
  have hcov := (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hQ.clm_bundle_apply hW) h0 (by simp) he
  have hzeroField : (fun y : M ↦ (0 : TangentSpace model y)) =
      (0 : ∀ y : M, TangentSpace model y) := rfl
  rw [hzeroField, (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.zero] at hcov
  have h := endomorphismDerivative_apply V.1 hQ W hW v
  rw [hWx, hcov, hz.self_of_nhds] at h
  simpa only [zero_apply, sub_zero] using h

private theorem pre_energy_zero_off_test (g : SmoothMetric M) (p : M)
    (U : TopologicalSpace.Opens Plane) (i : Fin 2) (ψ : TestFunction U ℝ ⊤)
    (W : TracefreeSmooth g) {z : Plane} (hz : z ∉ U) :
    framePreEnergy g p W i ψ z = 0 := by
  have hs : z ∉ tsupport (ψ : Plane → ℝ) := fun h ↦ hz (ψ.tsupport_subset h)
  simp only [framePreEnergy, planeGradient, fderiv_of_notMem_tsupport ℝ hs,
    ψ.zero_on_compl hz, Pi.zero_apply, map_zero, inner_zero_right, mul_zero,
    add_zero, Finset.sum_const_zero]

section IntegralForm
variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

private theorem frame_test_pre_energy_integral (g : SmoothMetric M) (p : M)
    (U : TopologicalSpace.Opens Plane) (hU : (U : Set Plane) ⊆ (extChartAt model p).target)
    (i : Fin 2) (ψ : TestFunction U ℝ ⊤) (V : TracefreeSmooth g)
    (hV : ∀ x, V.1 x = chartScalarExtension p ψ x • tracefreeChartFrame g p i x)
    (W : TracefreeSmooth g) :
    IntegrableOn (framePreEnergy g p W i ψ) U ∧
    tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 W)
      (tracefreeSmoothToCompletion g .h1 V) = ∫ z in U, framePreEnergy g p W i ψ z := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let F : M → ℝ := fun x ↦ (1 / 2 : ℝ) * tracefreeDerivativeIntegrand g W V x +
    (gaussianCurvature x + 1) * tracefreeMassIntegrand g W V x
  have hDc := tracefreeIntegrand_continuous g .derivative W V
  have hMc := tracefreeIntegrand_continuous g .mass W V
  have hKc := gaussianCurvature_contMDiff (M := M) |>.continuous
  have hFc : Continuous F := (hDc.const_mul _).add ((hKc.add continuous_const).mul hMc)
  have hFi : Integrable F (riemannianVolume g) :=
    hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have henergy : tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 W)
      (tracefreeSmoothToCompletion g .h1 V) = ∫ x, F x ∂riemannianVolume g := by
    have hDi := tracefreeIntegrand_integrable g .derivative W V
    have hMi := tracefreeIntegrand_integrable g .mass W V
    change Integrable (tracefreeDerivativeIntegrand g W V) (riemannianVolume g) at hDi
    change Integrable (tracefreeMassIntegrand g W V) (riemannianVolume g) at hMi
    have hKi := (hKc.mul hMc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := riemannianVolume g)
    change Integrable (fun x ↦ gaussianCurvature x * tracefreeMassIntegrand g W V x)
      (riemannianVolume g) at hKi
    have hpolar := integral_tracefree_divergence_pairing g W V
    dsimp only at hpolar
    rw [tracefreeH1DivergenceForm_smooth]
    simp only [F, add_mul, one_mul]
    have hsplit := integral_add (hDi.const_mul (1 / 2 : ℝ)) (hKi.add hMi)
    simp only [Pi.add_apply] at hsplit
    rw [hsplit, integral_add hKi hMi, integral_const_mul]
    linarith
  obtain ⟨_, _, hχs⟩ := contMDiff_hasCompactSupport_chartScalarExtension p ψ
    (by simpa using ψ.contDiff) ψ.hasCompactSupport (ψ.tsupport_subset.trans hU)
  have hzero (x : M) (hx : x ∉ (extChartAt model p).source) : F x = 0 := by
    have hxs : x ∉ tsupport (chartScalarExtension p ψ) := fun h ↦ hx (hχs h)
    have hz : ∀ᶠ y in 𝓝 x, V.1 y = 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxs] with y hy
      simp only [hV, hy, Pi.zero_apply, zero_smul]
    simp only [F, tracefreeDerivativeIntegrand, smooth_derivative_zero g V hz,
      tracefreeMassIntegrand, hz.self_of_nhds, zero_apply, inner_zero_right,
      Finset.sum_const_zero, mul_zero, add_zero]
  have hloc : (riemannianVolume g).restrict (extChartAt model p).source = metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hci : Integrable F (metricChartVolume g p) := by rw [← hloc]; exact hFi.restrict
  obtain ⟨hpi, htr⟩ := integral_metricChartVolume g p F hFc.measurable hci
  have hpe : (fun z ↦ metricDensity g p z * F ((extChartAt model p).symm z)) =ᵐ[
      volume.restrict (extChartAt model p).target] framePreEnergy g p W i ψ := by
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_target p).measurableSet] with z hz
    exact frame_test_energy_pointwise g p U i ψ V hV W hz
  have hp : IntegrableOn (framePreEnergy g p W i ψ) (extChartAt model p).target := hpi.congr hpe
  refine ⟨hp.mono_set hU, ?_⟩
  rw [henergy]
  rw [← hloc, setIntegral_eq_integral_of_forall_compl_eq_zero hzero] at htr
  rw [htr, integral_congr_ae hpe]
  calc
    _ = ∫ z, framePreEnergy g p W i ψ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
        pre_energy_zero_off_test g p U i ψ W (fun h ↦ hz (hU h))
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
      pre_energy_zero_off_test g p U i ψ W hz).symm

private theorem frame_test_energy_integral (g : SmoothMetric M) (p : M)
    (U : TopologicalSpace.Opens Plane) (hU : (U : Set Plane) ⊆ (extChartAt model p).target)
    (i : Fin 2) (ψ : TestFunction U ℝ ⊤) (V : TracefreeSmooth g)
    (hV : ∀ x, V.1 x = chartScalarExtension p ψ x • tracefreeChartFrame g p i x)
    (W : TracefreeSmooth g) :
    IntegrableOn (framePostEnergy g p W i ψ) U ∧
    tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 W)
      (tracefreeSmoothToCompletion g .h1 V) = ∫ z in U, framePostEnergy g p W i ψ z := by
  obtain ⟨hpre, hE⟩ := frame_test_pre_energy_integral g p U hU i ψ V hV W
  let H := frameFluxField g p W i
  let Q : Plane → ℝ := fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z (H z) +
    ψ z * tracefreeChartTrace (fderiv ℝ H z)
  obtain ⟨hQi, hQ0⟩ := local_flux_divergence U H ((frameFluxField_smooth g p W i).mono hU) ψ
  change Integrable Q at hQi
  change (∫ z, Q z) = 0 at hQ0
  have hQoff (z : Plane) (hz : z ∉ U) : Q z = 0 := by
    have hs : z ∉ tsupport (ψ : Plane → ℝ) := fun h ↦ hz (ψ.tsupport_subset h)
    simp only [Q, fderiv_of_notMem_tsupport ℝ hs, zero_apply, ψ.zero_on_compl hz,
      Pi.zero_apply, zero_mul, add_zero]
  have hQU : (∫ z in U, Q z) = 0 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hQoff).trans hQ0
  have hpost : framePostEnergy g p W i ψ =ᵐ[volume.restrict U]
      fun z ↦ framePreEnergy g p W i ψ z - Q z := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
    have h := pre_sub_post_energy g p W i ψ (hU hz)
    change framePreEnergy g p W i ψ z - framePostEnergy g p W i ψ z = Q z at h
    linarith
  refine ⟨(hpre.sub hQi.restrict).congr hpost.symm, ?_⟩
  calc
    _ = ∫ z in U, framePreEnergy g p W i ψ z := hE
    _ = (∫ z in U, framePreEnergy g p W i ψ z) - ∫ z in U, Q z := by rw [hQU, sub_zero]
    _ = ∫ z in U, framePreEnergy g p W i ψ z - Q z := (integral_sub hpre hQi.restrict).symm
    _ = _ := integral_congr_ae hpost.symm

private theorem frame_test_mass_integral (g : SmoothMetric M) (p : M)
    (U : TopologicalSpace.Opens Plane) (hU : (U : Set Plane) ⊆ (extChartAt model p).target)
    (i : Fin 2) (ψ : TestFunction U ℝ ⊤) (V : TracefreeSmooth g)
    (hV : ∀ x, V.1 x = chartScalarExtension p ψ x • tracefreeChartFrame g p i x)
    (W : TracefreeSmooth g) :
    (∫ x, tracefreeMassIntegrand g W V x ∂riemannianVolume g) =
      ∫ z in U, tracefreeChartForcing g p W i z * ψ z := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let F := tracefreeMassIntegrand g W V
  have hFc : Continuous F := tracefreeIntegrand_continuous g .mass W V
  have hFi : Integrable F (riemannianVolume g) := tracefreeIntegrand_integrable g .mass W V
  have hzero (x : M) (hx : x ∉ (extChartAt model p).source) : F x = 0 := by
    change tracefreeMassIntegrand g W V x = 0
    simp only [tracefreeMassIntegrand, hV, chartScalarExtension, indicator_of_notMem hx,
      zero_smul, zero_apply, inner_zero_right, Finset.sum_const_zero]
  have hloc : (riemannianVolume g).restrict (extChartAt model p).source = metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hci : Integrable F (metricChartVolume g p) := by
    rw [← hloc]
    exact hFi.restrict
  have htr := (integral_metricChartVolume g p F hFc.measurable hci).2
  rw [← hloc, setIntegral_eq_integral_of_forall_compl_eq_zero hzero] at htr
  rw [htr]
  calc
    _ = ∫ z in (extChartAt model p).target, tracefreeChartForcing g p W i z * ψ z := by
      apply setIntegral_congr_fun (isOpen_extChartAt_target p).measurableSet
      intro z hz
      dsimp only [F]
      rw [frame_test_mass_pointwise g p U i ψ V hV W hz]
      exact (mul_assoc _ _ _).symm
    _ = ∫ z, tracefreeChartForcing g p W i z * ψ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp only [ψ.zero_on_compl (fun h ↦ hz (hU h)), Pi.zero_apply, mul_zero]
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp only [ψ.zero_on_compl hz, Pi.zero_apply, mul_zero]).symm

end IntegralForm


namespace TracefreeDualChartContract

local instance : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

abbrev smoothComponent (g : SmoothMetric M) (p : M) (W : TracefreeSmooth g) (i : Fin 2) :=
  tracefreeChartComponent g p i (endomorphismCoordinate p W.1)

abbrev smoothGradient (g : SmoothMetric M) (p : M) (W : TracefreeSmooth g)
    (i : Fin 2) (z : Plane) :=
  (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (smoothComponent g p W i) z)

/-- The smooth local energy and mass formulas, with the actual frame tests.
The scalar principal, drift and potential coefficients are fixed by the metric. -/
def SmoothFrameLocalForm (g : SmoothMetric M) (p : M) : Prop :=
  ∀ (U : TopologicalSpace.Opens Plane), (U : Set Plane) ⊆ (extChartAt model p).target →
    ∀ (i : Fin 2) (ψ : TestFunction U ℝ ⊤), ∃ V : TracefreeSmooth g,
      (∀ x, V.1 x = chartScalarExtension p ψ x • tracefreeChartFrame g p i x) ∧
      (∀ W : TracefreeSmooth g,
        tracefreeH1DivergenceForm g (tracefreeSmoothToCompletion g .h1 W)
          (tracefreeSmoothToCompletion g .h1 V) =
        ∫ z in U,
          inner ℝ (tracefreeChartPrincipal g p z (smoothGradient g p W i z))
            ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (ψ : Plane → ℝ) z)) -
          ((∑ j, ∑ k, tracefreeChartFirstOrder g p i j k z *
              inner ℝ (smoothGradient g p W j z) (stdOrthonormalBasis ℝ Plane k)) +
            ∑ j, tracefreeChartZerothOrder g p i j z * smoothComponent g p W j z) * ψ z) ∧
      ∀ φ : TracefreeSmooth g,
        (∫ x, tracefreeMassIntegrand g φ V x ∂riemannianVolume g) =
          ∫ z in U, tracefreeChartForcing g p φ i z * ψ z

end TracefreeDualChartContract

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Every compactly supported scalar chart test gives an actual global smooth
STF frame test. Its divergence-plus-mass energy against every smooth tensor is
the scalar-principal chart energy with the displayed first- and zeroth-order
terms; its forcing pairing is transported by the genuine volume density. -/
theorem tracefreeSmooth_frame_local_form (g : SmoothMetric M) (p : M) :
    TracefreeDualChartContract.SmoothFrameLocalForm g p := by
  intro U hU i ψ
  obtain ⟨V, hV⟩ := exists_tracefreeSmooth_frame_test g p U hU i ψ
  refine ⟨V, hV, ?_, ?_⟩
  · intro W
    exact (frame_test_energy_integral g p U hU i ψ V hV W).2
  · intro φ
    exact frame_test_mass_integral g p U hU i ψ V hV φ

end CriticalPoint
