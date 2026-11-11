module

public import CriticalPoint.Geometry.ChartScalarCurve
public import CriticalPoint.Algebra.PlanarIsometryRotation
public import CriticalPoint.Analysis.RadialCutoffFlux
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Ring

/-!
# Energy flux along a canonical chart circle

The literal radial flux density is the signed angular derivative of the two
gradient components, plus the true smooth frame connection coefficient.
Both chart density and the arbitrary isometric coordinate orientation are
retained. The scalar chain rule is proved for the actual circle curve.
-/

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section
public section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- Pointwise actual circle-flux density in terms of the gradient angle and
the smooth frame connection. -/
theorem circle_energyFlux_pairing (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (p : M) (J : Plane ≃ₗᵢ[ℝ] ℂ) (r t s : ℝ)
    (hs : ∀ v : ℂ, frameRotation (EuclideanSpace.basisFun (Fin 2) ℝ) (J.symm v) =
      s • J.symm (Complex.I * v)) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ b : ∀ y : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace model y),
      (∀ i, ContMDiffOn model model.tangent ∞
        (fun y ↦ (b y i : TangentBundle model M)) (extChartAt model p).source) →
    let z : Plane := J.symm (r • Complex.exp (t * Complex.I)) + extChartAt model p p
    ∀ hz : z ∈ (extChartAt model p).target,
    let x := (extChartAt model p).symm z
    x ∉ criticalSet u →
    let f : Fin 2 → ℝ → ℝ := fun i θ ↦ chartScalarLocalization p
      (fun y ↦ inner ℝ (b y i) (gradient u y))
        (J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p)
    let v : Plane := r • J.symm (Complex.I * Complex.exp (t * Complex.I))
    let D := (orthonormalCoordinateMatrix (b x)
      (EuclideanSpace.basisFun (Fin 2) ℝ) (chartTangentEquiv p z hz)).det
    let omega := inner ℝ
      (CovariantDerivative.leviCivitaConnection model M (fun y ↦ b y 0) x
        (chartTangentEquiv p z hz v)) (b x 1)
    r * inner ℝ (J (densitizedChartField g p (energyFlux u lam) z))
        (Complex.exp (t * Complex.I)) =
      -2 * (|D| / D) * s *
        ((f 0 t * deriv (f 1) t - f 1 t * deriv (f 0) t) /
          (f 0 t ^ 2 + f 1 t ^ 2) + omega) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro b hb z hz x hx f v D omega
  have hxs : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have hbAt (i : Fin 2) : ContMDiffAt model model.tangent ∞
      (fun y ↦ (b y i : TangentBundle model M)) x :=
    (hb i).contMDiffAt ((isOpen_extChartAt_source (I := model) p).mem_nhds hxs)
  have hfAt (i : Fin 2) : ContMDiffAt model 𝓘(ℝ, ℝ) ∞
      (fun y ↦ inner ℝ (b y i) (gradient u y)) x :=
    (hbAt i).inner_bundle (gradient_contMDiff u hu.1 x)
  have hfval (i : Fin 2) : f i t = inner ℝ (b x i) (gradient u x) := by
    change chartScalarLocalization p (fun y ↦ inner ℝ (b y i) (gradient u y)) z = _
    unfold chartScalarLocalization
    exact Subtype.val_injective.extend_apply _ _ ⟨z,hz⟩
  have hfder (i : Fin 2) : deriv (f i) t =
      mvfderiv model (fun y ↦ inner ℝ (b y i) (gradient u y)) x
        (chartTangentEquiv p z hz v) := by
    exact (hasDerivAt_chartScalarLocalization_comp p
      (fun y ↦ inner ℝ (b y i) (gradient u y))
      (fun θ ↦ J.symm (r • Complex.exp (θ * Complex.I)) + extChartAt model p p)
      t v hz ((hfAt i).mdifferentiableAt (by simp))
      (hasDerivAt_isometry_circle J r t (extChartAt model p p))).deriv
  have hnorm : f 0 t ^ 2 + f 1 t ^ 2 = ‖gradient u x‖ ^ 2 := by
    rw [hfval 0,hfval 1]
    have h := (b x).sum_inner_mul_inner (gradient u x) (gradient u x)
    simpa only [Fin.sum_univ_two,real_inner_comm (gradient u x),
      ← pow_two,real_inner_self_eq_norm_sq] using h
  have hpair := densitizedChartField_pairing_eq_frameRotation g p (energyFlux u lam)
    z hz (r • J.symm (Complex.exp (t * Complex.I))) (b x)
  dsimp only at hpair
  have hrot : frameRotation (EuclideanSpace.basisFun (Fin 2) ℝ)
      (r • J.symm (Complex.exp (t * Complex.I))) = s • v := by
    rw [map_smul,hs,smul_smul,smul_smul,mul_comm r s]
  rw [hrot,map_smul,map_smul,real_inner_smul_right] at hpair
  rw [real_inner_smul_right] at hpair
  have hang := energyFlux_pairing_eq_frame_derivatives u lam hu b x hx
    ((hbAt 0).mdifferentiableAt (by simp)) ((hbAt 1).mdifferentiableAt (by simp))
    (chartTangentEquiv p z hz v)
  rw [hang] at hpair
  rw [hnorm,hfval 0,hfval 1,hfder 0,hfder 1]
  have hinner : inner ℝ (J (densitizedChartField g p (energyFlux u lam) z))
      (Complex.exp (t * Complex.I)) =
      inner ℝ (densitizedChartField g p (energyFlux u lam) z)
        (J.symm (Complex.exp (t * Complex.I))) := by
    rw [← J.inner_map_map, J.apply_symm_apply]
  rw [hinner]
  dsimp only [D,omega]
  nlinarith only [hpair]

end CriticalPoint
