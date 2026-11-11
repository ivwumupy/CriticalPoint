module

public import CriticalPoint.Geometry.ChartAngularFlux
public import CriticalPoint.Geometry.LocalOrthonormalFrame
public import CriticalPoint.Geometry.MetricChristoffel
import CriticalPoint.Geometry.ConnectionSmoothness
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local controls for a smooth chart orthonormal frame

The determinant relating a smooth metric orthonormal frame to the actual
coordinate frame is continuous and nonzero at the chart center. Its sign is
therefore constant on a small chart neighborhood. The two coordinate
coefficients of the frame connection one-form are continuous there, yielding
a uniform bound by the coordinate tangent norm.

The final theorem supplies one true chart ball where the determinant sign is
fixed and the connection bound holds. No orientation choice, coordinate
isometry, or supplied connection estimate is assumed.
-/

@[expose] public section

open Bundle Filter Set InnerProductSpace
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance controlsMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- The oriented determinant of the genuine coordinate frame in a metric
orthonormal frame. -/
def chartFrameDet (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) (x : M) : ℝ :=
  inner ℝ (b x 0) (coordinateFrame p 0 x) * inner ℝ (b x 1) (coordinateFrame p 1 x) -
    inner ℝ (b x 1) (coordinateFrame p 0 x) * inner ℝ (b x 0) (coordinateFrame p 1 x)

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
theorem chartFrameDet_eq_chartTangentEquiv_det (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (z : Plane) (hz : z ∈ (extChartAt model p).target) :
    chartFrameDet p b ((extChartAt model p).symm z) =
      (orthonormalCoordinateMatrix (b ((extChartAt model p).symm z))
        (EuclideanSpace.basisFun (Fin 2) ℝ) (chartTangentEquiv p z hz)).det := by
  simp only [chartFrameDet, orthonormalCoordinateMatrix, Matrix.det_fin_two, Matrix.of_apply,
    EuclideanSpace.basisFun_apply, ContinuousLinearEquiv.coe_coe, chartTangentEquiv_apply, coordinateFrame]
  ring

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
theorem chartFrameDet_ne_zero (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x)) :
    chartFrameDet p b p ≠ 0 := by
  have hp : (extChartAt model p).symm (extChartAt model p p) = p :=
    (extChartAt model p).left_inv (mem_extChartAt_source p)
  have h := orthonormalCoordinateMatrix_det_ne_zero
    (b ((extChartAt model p).symm (extChartAt model p p)))
    (EuclideanSpace.basisFun (Fin 2) ℝ)
    (chartTangentEquiv p (extChartAt model p p) (mem_extChartAt_target p))
  rw [← chartFrameDet_eq_chartTangentEquiv_det, hp] at h
  exact h

theorem chartFrameDet_continuousAt (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (h0 : ContMDiffAt model model.tangent ∞ (fun x ↦ (b x 0 : TangentBundle model M)) p)
    (h1 : ContMDiffAt model model.tangent ∞ (fun x ↦ (b x 1 : TangentBundle model M)) p) :
    ContinuousAt (chartFrameDet p b) p := by
  have hc0 := coordinateFrame_contMDiffAt p 0 (mem_extChartAt_source p)
  have hc1 := coordinateFrame_contMDiffAt p 1 (mem_extChartAt_source p)
  exact (((h0.inner_bundle hc0).continuousAt.mul (h1.inner_bundle hc1).continuousAt).sub
    ((h1.inner_bundle hc0).continuousAt.mul (h0.inner_bundle hc1).continuousAt))

/-- The actual coordinate-frame orientation has constant sign near the center. -/
theorem eventually_chartFrameDet_sign (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (h0 : ContMDiffAt model model.tangent ∞ (fun x ↦ (b x 0 : TangentBundle model M)) p)
    (h1 : ContMDiffAt model model.tangent ∞ (fun x ↦ (b x 1 : TangentBundle model M)) p) :
    ∃ s : ℝ, |s| = 1 ∧ ∀ᶠ x in 𝓝 p,
      chartFrameDet p b x ≠ 0 ∧ |chartFrameDet p b x| / chartFrameDet p b x = s := by
  have hc := chartFrameDet_continuousAt p b h0 h1
  have hn := chartFrameDet_ne_zero p b
  rcases lt_or_gt_of_ne hn with hn | hp
  · refine ⟨-1, by norm_num, ?_⟩
    filter_upwards [hc.eventually_lt_const hn] with x hx
    exact ⟨hx.ne, by rw [abs_of_neg hx, neg_div, div_self hx.ne]⟩
  · refine ⟨1, by norm_num, ?_⟩
    filter_upwards [hc.eventually_const_lt hp] with x hx
    exact ⟨hx.ne', by rw [abs_of_pos hx, div_self hx.ne']⟩

/-- A coordinate coefficient of the actual orthonormal-frame connection. -/
def chartFrameConnectionCoeff (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (i : Fin 2) (x : M) : ℝ :=
  inner ℝ (∇ (fun y ↦ b y 0) x (coordinateFrame p i x)) (b x 1)

theorem chartFrameConnectionCoeff_continuousAt (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (h0 : ContMDiffAt model model.tangent ∞ (fun x ↦ (b x 0 : TangentBundle model M)) p)
    (h1 : ContMDiffAt model model.tangent ∞ (fun x ↦ (b x 1 : TangentBundle model M)) p)
    (i : Fin 2) : ContinuousAt (chartFrameConnectionCoeff p b i) p := by
  exact ((leviCivita_contMDiffAt (coordinateFrame p i) (fun y ↦ b y 0)
    (coordinateFrame_contMDiffAt p i (mem_extChartAt_source p)) h0).inner_bundle h1).continuousAt

theorem chartFrameConnection_eq_sum (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (x : M) (v : Plane) :
    inner ℝ (∇ (fun y ↦ b y 0) x
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ x v)) (b x 1) =
      v 0 * chartFrameConnectionCoeff p b 0 x + v 1 * chartFrameConnectionCoeff p b 1 x := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, inner_add_left, real_inner_smul_left,
    chartFrameConnectionCoeff, coordinateFrame]

/-- The smooth frame connection is locally bounded by coordinate tangent norm. -/
theorem eventually_chartFrameConnection_bound (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (h0 : ContMDiffAt model model.tangent ∞ (fun x ↦ (b x 0 : TangentBundle model M)) p)
    (h1 : ContMDiffAt model model.tangent ∞ (fun x ↦ (b x 1 : TangentBundle model M)) p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 p, ∀ v : Plane,
      |inner ℝ (∇ (fun y ↦ b y 0) x
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ x v))
        (b x 1)| ≤ C * ‖v‖ := by
  let c0 := chartFrameConnectionCoeff p b 0
  let c1 := chartFrameConnectionCoeff p b 1
  refine ⟨|c0 p| + 1 + (|c1 p| + 1), by positivity, ?_⟩
  have h0c := (chartFrameConnectionCoeff_continuousAt p b h0 h1 0).abs
  have h1c := (chartFrameConnectionCoeff_continuousAt p b h0 h1 1).abs
  filter_upwards [h0c.eventually_lt_const (by dsimp only [c0]; linarith : |c0 p| < |c0 p| + 1),
    h1c.eventually_lt_const (by dsimp only [c1]; linarith : |c1 p| < |c1 p| + 1)] with x hx0 hx1
  intro v
  rw [chartFrameConnection_eq_sum]
  have hv0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := PiLp.norm_apply_le v 1
  calc
    _ ≤ |v 0 * c0 x| + |v 1 * c1 x| := abs_add_le _ _
    _ = |v 0| * |c0 x| + |v 1| * |c1 x| := by rw [abs_mul, abs_mul]
    _ ≤ ‖v‖ * (|c0 p| + 1) + ‖v‖ * (|c1 p| + 1) :=
      add_le_add (mul_le_mul hv0 hx0.le (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hv1 hx1.le (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- One genuine chart ball has constant frame orientation and a uniform
bound for the actual connection one-form. -/
theorem exists_chartFrame_controls (p : M)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
    (h0 : ContMDiffAt model model.tangent ∞ (fun x ↦ (b x 0 : TangentBundle model M)) p)
    (h1 : ContMDiffAt model model.tangent ∞ (fun x ↦ (b x 1 : TangentBundle model M)) p) :
    ∃ s C δ : ℝ, |s| = 1 ∧ 0 ≤ C ∧ 0 < δ ∧ ∀ z : Plane,
      ‖z - extChartAt model p p‖ < δ →
      z ∈ (extChartAt model p).target ∧
      chartFrameDet p b ((extChartAt model p).symm z) ≠ 0 ∧
      |chartFrameDet p b ((extChartAt model p).symm z)| /
          chartFrameDet p b ((extChartAt model p).symm z) = s ∧
      ∀ v : Plane,
        |inner ℝ (∇ (fun y ↦ b y 0) ((extChartAt model p).symm z)
          ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
            ((extChartAt model p).symm z) v)) (b ((extChartAt model p).symm z) 1)| ≤
          C * ‖v‖ := by
  obtain ⟨s, hs, hsign⟩ := eventually_chartFrameDet_sign p b h0 h1
  obtain ⟨C, hC, hbound⟩ := eventually_chartFrameConnection_bound p b h0 h1
  have htarget := (isOpen_extChartAt_target (I := model) p).mem_nhds
    (mem_extChartAt_target p)
  have hi := ((contMDiffOn_extChartAt_symm (I := model) (n := ∞) p).contMDiffAt
    htarget).continuousAt
  have hp : (extChartAt model p).symm (extChartAt model p p) = p :=
    (extChartAt model p).left_inv (mem_extChartAt_source p)
  change Tendsto (extChartAt model p).symm (𝓝 (extChartAt model p p))
    (𝓝 ((extChartAt model p).symm (extChartAt model p p))) at hi
  rw [hp] at hi
  have hall : ∀ᶠ z in 𝓝 (extChartAt model p p),
      z ∈ (extChartAt model p).target ∧
      chartFrameDet p b ((extChartAt model p).symm z) ≠ 0 ∧
      |chartFrameDet p b ((extChartAt model p).symm z)| /
          chartFrameDet p b ((extChartAt model p).symm z) = s ∧
      ∀ v : Plane,
        |inner ℝ (∇ (fun y ↦ b y 0) ((extChartAt model p).symm z)
          ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
            ((extChartAt model p).symm z) v)) (b ((extChartAt model p).symm z) 1)| ≤
          C * ‖v‖ := by
    filter_upwards [htarget, hi.eventually hsign, hi.eventually hbound] with z hz hzs hzb
    exact ⟨hz, hzs.1, hzs.2, hzb⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hall
  exact ⟨s, C, δ, hs, hC, hδ, fun z hz ↦ hball (by simpa only [dist_eq_norm] using hz)⟩

end CriticalPoint
