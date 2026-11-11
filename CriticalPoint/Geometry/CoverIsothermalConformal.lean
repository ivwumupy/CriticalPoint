module

public import CriticalPoint.RevisedStatements
public import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
import Mathlib.Tactic

/-! Conformality of local developing coordinates in a surface isothermal chart. -/

public section
open Bundle Filter
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- In a conformal parametrization `q`, a branch of the inverse Euclidean cover is
conformal. The square of its similarity ratio is the ratio of the metric factors. -/
theorem conformalAt_coverLocalInverse (g : SmoothMetric M)
    {p : Plane → M} {q : ℂ → M} {z : Plane} {w : ℂ}
    (hp : IsLocalDiffeomorphAt model model ∞ p z) (hw : q w = p z)
    (hq : ContMDiffAt 𝓘(ℝ, ℂ) model ∞ q w) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hgm : ∀ a b : Plane,
      let D := mfderiv model model p z
      let ι := (NormedSpace.fromTangentSpace z).symm
      g.inner (p z) (D (ι a)) (D (ι b)) = A * inner ℝ a b)
    (hgq : ∀ a b : ℂ,
      let D := mfderiv 𝓘(ℝ, ℂ) model q w
      let ι := (NormedSpace.fromTangentSpace w).symm
      g.inner (q w) (D (ι a)) (D (ι b)) = B * inner ℝ a b) :
    let J := Complex.orthonormalBasisOneI.repr.symm
    ContDiffAt ℝ ∞ (J ∘ hp.localInverse ∘ q) w ∧
      ConformalAt (J ∘ hp.localInverse ∘ q) w := by
  let F : ℂ → Plane := hp.localInverse ∘ q
  let J := Complex.orthonormalBasisOneI.repr.symm
  have hinv := hp.contMDiffAt_localInverse
  rw [← hw] at hinv
  have hs : ContDiffAt ℝ ∞ F w := (hinv.comp w hq).contDiffAt
  have hf := hs.differentiableAt (by simp)
  have hent : p ∘ F =ᶠ[𝓝 w] q := by
    have h := hp.localInverse_eventuallyEq_right
    rw [← hw] at h
    exact h.comp_tendsto hq.continuousAt.tendsto
  have hFw : F w = z := by
    change hp.localInverse (q w) = z
    rw [hw]
    exact hp.localInverse_eventuallyEq_left.self_of_nhds
  have hdp : MDifferentiableAt model model p (F w) := hFw.symm ▸ hp.mdifferentiableAt (by simp)
  have hD := hent.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := model)
  rw [mfderiv_comp w hdp hf.mdifferentiableAt, mfderiv_eq_fderiv] at hD
  let L := fderiv ℝ F w
  have hmetric (a b : ℂ) :
      g.inner (p (F w))
        (mfderiv model model p (F w) ((NormedSpace.fromTangentSpace (F w)).symm (L a)))
        (mfderiv model model p (F w) ((NormedSpace.fromTangentSpace (F w)).symm (L b))) =
      A * inner ℝ (L a) (L b) := by
    rw [hFw]
    exact hgm _ _
  have he (a : ℂ) :
      mfderiv model model p (F w) ((NormedSpace.fromTangentSpace (F w)).symm (L a)) =
        mfderiv 𝓘(ℝ, ℂ) model q w ((NormedSpace.fromTangentSpace w).symm a) :=
    DFunLike.congr_fun hD ((NormedSpace.fromTangentSpace w).symm a)
  have hconf : IsConformalMap L := by
    refine (isConformalMap_iff L).mpr ⟨B / A, div_pos hB hA, fun a b ↦ ?_⟩
    have h := hmetric a b
    have hval : p (F w) = q w := hent.self_of_nhds
    rw [he, he, hval, hgq] at h
    field_simp
    linarith
  have hJ : ContDiff ℝ ∞ J := J.toContinuousLinearEquiv.contDiff
  refine ⟨hJ.contDiffAt.comp w hs, ?_⟩
  have hJF := J.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp w hf.hasFDerivAt
  exact ⟨_, hJF, J.toLinearIsometry.isConformalMap.comp hconf⟩

end CriticalPoint
