module

public import CriticalPoint.Geometry.CurvatureAdditivity
import CriticalPoint.Geometry.SmoothTensoriality
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The actual continuous trilinear curvature tensor

At each point, `curvatureTensor` is a curried continuous trilinear map on the
actual Riemannian tangent fiber. Its evaluation on the values of three fields
C∞ at that point agrees with their actual standard-sign Levi-Civita curvature.
The fields need not be globally smooth, and the ambient metric, fiber norms,
and tangent-bundle structures are unchanged.

The canonical bundle extension takes a prescribed tangent value and is C∞ at
its center. The proved smooth-only tensorial descent, applied separately to all
three actual curvature slots, identifies curvature on these extensions with
curvature on any locally smooth triple. In particular, sums and constant scalar
multiples of extensions give the six fiberwise linearity laws from the actual
field laws. Convert the three nested linear maps to continuous ones using the
finite-dimensionality of the input tangent fiber, with its existing topology
and Riemannian norm. No alternate norm, merely differentiable test-field
interface, assumed value dependence, or substituted curvature is used.

This is the genuine pointwise tensor needed for the Gaussian-curvature and
Bochner calculus underlying Gu–Yau, `critical-points.pdf`, §2. The module does
not assume a curvature classification formula or assert the later Bochner
identity; it packages the previously proved local-smooth curvature laws.
-/

@[expose] public section

open Bundle FiberBundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private lemma curvature_on_extensions
    (X Y Z : ∀ y : M, TangentSpace model y) {x : M}
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x) :
    curvature (FiberBundle.extend Plane (X x)) (FiberBundle.extend Plane (Y x))
      (FiberBundle.extend Plane (Z x)) x = curvature X Y Z x := by
  let e : TangentSpace model x → ∀ y : M, TangentSpace model y := FiberBundle.extend Plane
  have he (v : TangentSpace model x) : ContMDiffAt model model.tangent ∞
      (fun y ↦ (e v y : TangentBundle model M)) x :=
    FiberBundle.contMDiffAt_extend model Plane v
  calc
    curvature (e (X x)) (e (Y x)) (e (Z x)) x = curvature X (e (Y x)) (e (Z x)) x := by
      apply smooth_tensorial_pointwise (Φ := fun V ↦ curvature V (e (Y x)) (e (Z x)) x)
        (fun {V W} hV hW ↦ curvature_add_left V W (e (Y x)) (e (Z x)) hV hW (he _) (he _))
        (fun {f V} hf hV ↦ curvature_smul_left V (e (Y x)) (e (Z x)) f hf hV (he _) (he _))
        (he _) hX
      exact FiberBundle.extend_apply_self Plane (X x)
    _ = curvature X Y (e (Z x)) x := by
      apply smooth_tensorial_pointwise (Φ := fun V ↦ curvature X V (e (Z x)) x)
        (fun {V W} hV hW ↦ curvature_add_middle X V W (e (Z x)) hX hV hW (he _))
        (fun {f V} hf hV ↦ curvature_smul_middle X V (e (Z x)) f hf hX hV (he _))
        (he _) hY
      exact FiberBundle.extend_apply_self Plane (Y x)
    _ = curvature X Y Z x := by
      apply smooth_tensorial_pointwise (Φ := fun V ↦ curvature X Y V x)
        (fun {V W} hV hW ↦ curvature_add_right X Y V W hX hY hV hW)
        (fun {f V} hf hV ↦ curvature_smul_right X Y V f hf hX hY hV)
        (he _) hZ
      exact FiberBundle.extend_apply_self Plane (Z x)

/-- The actual standard-sign curvature, bundled as a continuous trilinear map
on the tangent fiber with its unchanged ambient Riemannian structures. -/
@[no_expose] def curvatureTensor (x : M) :
    TangentSpace model x →L[ℝ] TangentSpace model x →L[ℝ]
      TangentSpace model x →L[ℝ] TangentSpace model x := by
  let e : TangentSpace model x → ∀ y : M, TangentSpace model y := FiberBundle.extend Plane
  have he (v : TangentSpace model x) : ContMDiffAt model model.tangent ∞
      (fun y ↦ (e v y : TangentBundle model M)) x :=
    FiberBundle.contMDiffAt_extend model Plane v
  let R (v w z : TangentSpace model x) := curvature (e v) (e w) (e z) x
  have hadd₁ (v v' w z : TangentSpace model x) :
      R (v + v') w z = R v w z + R v' w z := by
    simpa only [R, e, Pi.add_apply, FiberBundle.extend_apply_self] using
      (curvature_on_extensions (e v + e v') (e w) (e z)
        ((he v).add_section (he v')) (he w) (he z)).trans
        (curvature_add_left (e v) (e v') (e w) (e z) (he v) (he v') (he w) (he z))
  have hsmul₁ (r : ℝ) (v w z : TangentSpace model x) :
      R (r • v) w z = r • R v w z := by
    simpa only [R, e, FiberBundle.extend_apply_self] using
      (curvature_on_extensions (fun y ↦ r • e v y) (e w) (e z)
        (contMDiffAt_const.smul_section (he v)) (he w) (he z)).trans
        (curvature_smul_left (e v) (e w) (e z) (fun _ ↦ r)
          contMDiffAt_const (he v) (he w) (he z))
  have hadd₂ (v w w' z : TangentSpace model x) :
      R v (w + w') z = R v w z + R v w' z := by
    simpa only [R, e, Pi.add_apply, FiberBundle.extend_apply_self] using
      (curvature_on_extensions (e v) (e w + e w') (e z)
        (he v) ((he w).add_section (he w')) (he z)).trans
        (curvature_add_middle (e v) (e w) (e w') (e z) (he v) (he w) (he w') (he z))
  have hsmul₂ (r : ℝ) (v w z : TangentSpace model x) :
      R v (r • w) z = r • R v w z := by
    simpa only [R, e, FiberBundle.extend_apply_self] using
      (curvature_on_extensions (e v) (fun y ↦ r • e w y) (e z)
        (he v) (contMDiffAt_const.smul_section (he w)) (he z)).trans
        (curvature_smul_middle (e v) (e w) (e z) (fun _ ↦ r)
          contMDiffAt_const (he v) (he w) (he z))
  have hadd₃ (v w z z' : TangentSpace model x) :
      R v w (z + z') = R v w z + R v w z' := by
    simpa only [R, e, Pi.add_apply, FiberBundle.extend_apply_self] using
      (curvature_on_extensions (e v) (e w) (e z + e z')
        (he v) (he w) ((he z).add_section (he z'))).trans
        (curvature_add_right (e v) (e w) (e z) (e z') (he v) (he w) (he z) (he z'))
  have hsmul₃ (r : ℝ) (v w z : TangentSpace model x) :
      R v w (r • z) = r • R v w z := by
    simpa only [R, e, FiberBundle.extend_apply_self] using
      (curvature_on_extensions (e v) (e w) (fun y ↦ r • e z y)
        (he v) (he w) (contMDiffAt_const.smul_section (he z))).trans
        (curvature_smul_right (e v) (e w) (e z) (fun _ ↦ r)
          contMDiffAt_const (he v) (he w) (he z))
  exact LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ LinearMap.toContinuousLinearMap
            { toFun := R v w
              map_add' := hadd₃ v w
              map_smul' := fun r z ↦ hsmul₃ r v w z }
          map_add' := by
            intro w w'
            ext z
            exact hadd₂ v w w' z
          map_smul' := by
            intro r w
            ext z
            exact hsmul₂ r v w z }
      map_add' := by
        intro v v'
        ext w z
        exact hadd₁ v v' w z
      map_smul' := by
        intro r v
        ext w z
        exact hsmul₁ r v w z }

/-- The actual curvature tensor evaluates to curvature of any three fields
that are C∞ at the point; no global regularity of those fields is required. -/
theorem curvatureTensor_apply
    (X Y Z : ∀ y : M, TangentSpace model y) {x : M}
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x) :
    curvatureTensor x (X x) (Y x) (Z x) = curvature X Y Z x := by
  change curvature (FiberBundle.extend Plane (X x)) (FiberBundle.extend Plane (Y x))
    (FiberBundle.extend Plane (Z x)) x = curvature X Y Z x
  exact curvature_on_extensions X Y Z hX hY hZ

end CriticalPoint
