module

public import CriticalPoint.Geometry.FlatCoverPeriods
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! A constant vector descends through a translation cover in §5.4. -/

public section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint

/-- A constant vector of the Euclidean covering pushes forward to a single
smooth vector field on the image. The cover may omit the logarithmic ends. -/
theorem exists_smooth_field_on_translation_image {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] [IsManifold model ∞ M]
    (p : Plane → M) (hp : IsLocalDiffeomorph model model ∞ p)
    (hperiod : ∀ z w, p z = p w → z - w ∈ coverPeriods p) (e : Plane) :
    ∃ X : ∀ x : M, TangentSpace model x,
      ContMDiffOn model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) (range p) ∧
      ∀ z, X (p z) = mfderiv model model p z ((NormedSpace.fromTangentSpace z).symm e) := by
  classical
  let E (z : Plane) : TangentBundle model Plane := ⟨z, (NormedSpace.fromTangentSpace z).symm e⟩
  let Y := tangentMap model model p ∘ E
  have hE : ContMDiff model model.tangent ∞ E := by
    change ContMDiff model model.tangent ∞
      ((tangentBundleModelSpaceHomeomorph model).symm ∘ (fun z : Plane ↦ (z, e)))
    apply (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := model)).comp
    apply contMDiff_iff.mpr
    refine ⟨continuous_id.prodMk continuous_const, fun x y ↦ ?_⟩
    simp only [mfld_simps]
    exact (contDiff_id.prodMk contDiff_const).contDiffOn
  have hY : ContMDiff model model.tangent ∞ Y :=
    (hp.contMDiff.contMDiff_tangentMap (by simp)).comp hE
  have hinv (z w : Plane) (h : p z = p w) : Y z = Y w := by
    let b := z - w
    let t := fun x : Plane ↦ x + b
    have ht (x : Plane) : HasFDerivAt t (ContinuousLinearMap.id ℝ Plane) x :=
      (hasFDerivAt_id x).add_const b
    have hcomp : p ∘ t = p := funext (hperiod z w h)
    have hpush := tangentMap_comp_at (I := model) (I' := model) (I'' := model)
      (E w) (f := t) (g := p) ((hp.mdifferentiable (by simp)) (t w))
      ((ht w).differentiableAt.mdifferentiableAt)
    have hw : tangentMap model model t (E w) = E z := by
      have hbase : t w = z := by dsimp [t, b]; abel
      simp only [tangentMap, E, mfderiv_eq_fderiv, (ht w).fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.id_apply]
      exact congrArg E hbase
    rw [hcomp, hw] at hpush
    exact hpush.symm
  let X (x : M) : TangentSpace model x := if h : x ∈ range p then
    h.choose_spec ▸ (Y h.choose).2 else 0
  have hX (z : Plane) : (X (p z) : TangentBundle model M) = Y z := by
    have hz : p z ∈ range p := ⟨z, rfl⟩
    have heq := hinv hz.choose z hz.choose_spec
    change (⟨p z, X (p z)⟩ : TangentBundle model M) = Y z
    rw [← heq]
    simp only [X, dite_eq_left hz]
    have transport (u : Plane) (x : M) (h : p u = x) :
        (⟨x, h ▸ (Y u).2⟩ : TangentBundle model M) = Y u := by cases h; rfl
    exact transport _ _ hz.choose_spec
  refine ⟨X, ?_, fun z ↦ TotalSpace.mk_inj.mp (hX z)⟩
  rintro _ ⟨z, rfl⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply ((hY _).comp _ (hp z).contMDiffAt_localInverse).congr_of_eventuallyEq
  filter_upwards [(hp z).localInverse_eventuallyEq_right] with y hy
  change p ((hp z).localInverse y) = y at hy
  exact (congrArg (fun x ↦ (X x : TangentBundle model M)) hy).symm.trans (hX _)

end CriticalPoint
