module

public import CriticalPoint.Spectral.GeometricResolvent
public import CriticalPoint.Geometry.MetricVolumeRatio
public import CriticalPoint.Geometry.MetricTopology
import CriticalPoint.Spectral.MetricH1Equivalence
import CriticalPoint.Spectral.MetricDirichletTopology
import CriticalPoint.Geometry.MetricVolumeTopology
import CriticalPoint.Analysis.ContinuousL2Multiplier
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operator-norm continuity of actual geometric resolvents

For arbitrary smooth metrics `g,h` on the original compact Hausdorff smooth
Borel surface, `conjugatedGeometricResolvent g h` transports the actual shifted
Laplacian resolvent of `h` to native L2(g). The transport is the proved real
linear isometry whose representative multiplier is the square root of the
actual volume ratio `metricVolumeRatio g h`. Thus this definition retains the
original manifold, metrics, Riemannian volumes, and H1 Riesz resolvents.

`continuousAt_conjugated_geometricResolvent` proves operator-norm continuity at
every base metric in exactly `smoothMetricTopology`. The base-value theorem
identifies the operator there with the original `geometricResolvent g`.
No connectedness, conformal relation, or analytic comparison premise is needed.

Let `E : H1 h ≃L H1 g` be the proved identity equivalence, `C = E⁻¹`,
`A = C†C`, `J = h1ToL2 g`, and `S` the native L2(g) multiplier by the square
root of the volume ratio. Smooth density and the actual representative laws
give the exact identity `U R_h U⁻¹ = S J A⁻¹ J† S`. The uniform relative
Dirichlet-form estimate from `MetricDirichletTopology` extends by density to
H1(g); the self-adjoint Rayleigh norm formula then proves `A → 1` in operator
norm. `MetricVolumeTopology` gives supremum-norm continuity of the volume ratio,
and `ContinuousL2Multiplier` gives norm continuity of `S`. Continuity of
Banach-algebra inversion at the identity and operator composition finish the
proof. All intermediate operator and comparison facts are private.

This supplies the common-space operator continuity needed by spectral-window
and eigenfunction stability under arbitrary smooth metric perturbations.
Source: the C-infinity topology and Uhlenbeck genericity input to Gu–Yau,
`critical-points.pdf`, p. 2, Theorem 1.2.
-/

public section

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The actual resolvent for `h` transported to native L2(g) by the actual
square-root-volume-ratio isometry. -/
@[expose] def conjugatedGeometricResolvent (g h : SmoothMetric M) :
    Lp ℝ 2 (riemannianVolume g) →L[ℝ] Lp ℝ 2 (riemannianVolume g) :=
  let U := (exists_metricL2LinearIsometryEquiv g h).choose
  (U : _ →L[ℝ] _).comp ((geometricResolvent h).comp (U.symm : _ →L[ℝ] _))

/-- At the base metric the actual volume-isometric conjugation is the native
geometric resolvent. -/
theorem conjugatedGeometricResolvent_self (g : SmoothMetric M) :
    conjugatedGeometricResolvent g g = geometricResolvent g := by
  let U := (exists_metricL2LinearIsometryEquiv g g).choose
  have hU (f : Lp ℝ 2 (riemannianVolume g)) : U f = f := by
    apply Lp.ext
    filter_upwards [(exists_metricL2LinearIsometryEquiv g g).choose_spec.1 f] with x hx
    have hr : metricVolumeRatio g g x = 1 := by
      exact div_self ((metricDensity_pos_and_contDiffOn g x).1 _
        (mem_extChartAt_target x)).ne'
    simpa only [hr, Real.sqrt_one, one_mul] using hx
  have hUinv (f : Lp ℝ 2 (riemannianVolume g)) : U.symm f = f := by
    rw [← hU (U.symm f), U.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro f
  change U (geometricResolvent g (U.symm f)) = geometricResolvent g f
  rw [hUinv, hU]

section HilbertAlgebra
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

private lemma inverse_gram (e : K ≃L[ℝ] H) :
    Ring.inverse (e.symm.toContinuousLinearMap.adjoint.comp e.symm.toContinuousLinearMap) =
      e.toContinuousLinearMap.comp e.toContinuousLinearMap.adjoint := by
  let C := e.symm.toContinuousLinearMap
  let E := e.toContinuousLinearMap
  have hEC : E.comp C = ContinuousLinearMap.id ℝ H := by
    ext x
    exact e.apply_symm_apply x
  have hCE : C.comp E = ContinuousLinearMap.id ℝ K := by
    ext x
    exact e.symm_apply_apply x
  have hL : (C.adjoint.comp C).comp (E.comp E.adjoint) = ContinuousLinearMap.id ℝ H := by
    calc
      _ = C.adjoint.comp ((C.comp E).comp E.adjoint) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = C.adjoint.comp E.adjoint := by rw [hCE, ContinuousLinearMap.id_comp]
      _ = (E.comp C).adjoint := (ContinuousLinearMap.adjoint_comp E C).symm
      _ = ContinuousLinearMap.id ℝ H := by rw [hEC, ContinuousLinearMap.adjoint_id]
  have hR : (E.comp E.adjoint).comp (C.adjoint.comp C) = ContinuousLinearMap.id ℝ H := by
    calc
      _ = E.comp ((E.adjoint.comp C.adjoint).comp C) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = E.comp ((C.comp E).adjoint.comp C) := by rw [ContinuousLinearMap.adjoint_comp]
      _ = E.comp C := by rw [hCE, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp]
      _ = ContinuousLinearMap.id ℝ H := hEC
  have hunit : IsUnit (C.adjoint.comp C) := isUnit_iff_exists.mpr ⟨E.comp E.adjoint, hL, hR⟩
  calc
    Ring.inverse (C.adjoint.comp C) =
        Ring.inverse (C.adjoint.comp C) * ((C.adjoint.comp C) * (E.comp E.adjoint)) := by
      rw [show (C.adjoint.comp C) * (E.comp E.adjoint) = 1 from hL, mul_one]
    _ = E.comp E.adjoint := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hunit, one_mul]

variable {L N : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [CompleteSpace N]

private lemma conjugated_resolvent (e : K ≃L[ℝ] H) (U : N ≃ₗᵢ[ℝ] L)
    (J : K →L[ℝ] N) :
    (U : N →L[ℝ] L).comp ((J.comp J.adjoint).comp (U.symm : L →L[ℝ] N)) =
      let Q := (U : N →L[ℝ] L).comp (J.comp e.symm.toContinuousLinearMap)
      Q.comp ((Ring.inverse (e.symm.toContinuousLinearMap.adjoint.comp
        e.symm.toContinuousLinearMap)).comp Q.adjoint) := by
  dsimp only
  rw [inverse_gram]
  simp only [ContinuousLinearMap.adjoint_comp, U.adjoint_eq_symm,
    ContinuousLinearMap.comp_assoc]
  have hCE : e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ K := by ext x; exact e.symm_apply_apply x
  have hAdj : e.toContinuousLinearMap.adjoint.comp e.symm.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ K := by
    rw [← ContinuousLinearMap.adjoint_comp, hCE, ContinuousLinearMap.adjoint_id]
  simp only [← ContinuousLinearMap.comp_assoc, hCE, hAdj,
    ContinuousLinearMap.id_comp]

end HilbertAlgebra

private def metricL2Equiv (g h : SmoothMetric M) :
    Lp ℝ 2 (riemannianVolume h) ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume g) :=
  (exists_metricL2LinearIsometryEquiv g h).choose

private lemma metricL2Equiv_ae (g h : SmoothMetric M) (f : Lp ℝ 2 (riemannianVolume h)) :
    (metricL2Equiv g h f : M → ℝ) =ᵐ[riemannianVolume g]
      fun x ↦ Real.sqrt (metricVolumeRatio g h x) * f x :=
  (exists_metricL2LinearIsometryEquiv g h).choose_spec.1 f

private def metricH1Equiv (g h : SmoothMetric M) : H1 h ≃L[ℝ] H1 g :=
  (exists_metricH1_identity_equiv g h).choose

private lemma metricH1Equiv_smooth (g h : SmoothMetric M) (u : C^∞⟮model, M; ℝ⟯) :
    metricH1Equiv g h (smoothToH1 h u) = smoothToH1 g u :=
  (exists_metricH1_identity_equiv g h).choose_spec u

private lemma metricH1Equiv_symm_smooth (g h : SmoothMetric M) (u : C^∞⟮model, M; ℝ⟯) :
    (metricH1Equiv g h).symm (smoothToH1 g u) = smoothToH1 h u := by
  apply (metricH1Equiv g h).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, metricH1Equiv_smooth]

private lemma metricVolume_ac (g h : SmoothMetric M) :
    riemannianVolume g ≪ riemannianVolume h := by
  rw [riemannianVolume_eq_withDensity_metricVolumeRatio g h]
  exact withDensity_absolutelyContinuous'
    (contMDiff_metricVolumeRatio g h).continuous.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (metricVolumeRatio_pos g h x)).ne')

private def metricGram (g h : SmoothMetric M) : H1 g →L[ℝ] H1 g :=
  let C := (metricH1Equiv g h).symm.toContinuousLinearMap
  C.adjoint.comp C

private def metricSqrtMultiplier (g h : SmoothMetric M) :
    Lp ℝ 2 (riemannianVolume g) →L[ℝ] Lp ℝ 2 (riemannianVolume g) :=
  continuousL2Multiplier (riemannianVolume g)
    ⟨fun x ↦ Real.sqrt (metricVolumeRatio g h x),
      (contMDiff_metricVolumeRatio g h).continuous.sqrt⟩

private lemma metricGram_smooth (g h : SmoothMetric M) (u v : C^∞⟮model, M; ℝ⟯) :
    inner ℝ (metricGram g h (smoothToH1 g u)) (smoothToH1 g v) = dirichletForm h u v := by
  change inner ℝ ((metricH1Equiv g h).symm.toContinuousLinearMap.adjoint
    ((metricH1Equiv g h).symm (smoothToH1 g u))) (smoothToH1 g v) = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ ((metricH1Equiv g h).symm (smoothToH1 g u))
    ((metricH1Equiv g h).symm (smoothToH1 g v)) = _
  rw [metricH1Equiv_symm_smooth, metricH1Equiv_symm_smooth, smoothToH1_inner]

private lemma metricGram_self (g : SmoothMetric M) : metricGram g g = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  refine (smoothToH1_denseRange g).induction_on z ?_ ?_
  · exact isClosed_eq (metricGram g g).continuous continuous_id
  · intro u
    apply (smoothToH1_denseRange g).eq_of_inner_left ℝ
    intro v
    change inner ℝ (metricGram g g (smoothToH1 g u)) (smoothToH1 g v) =
      inner ℝ (smoothToH1 g u) (smoothToH1 g v)
    rw [metricGram_smooth, smoothToH1_inner]

private lemma metricSqrtMultiplier_adjoint (g h : SmoothMetric M) :
    (metricSqrtMultiplier g h).adjoint = metricSqrtMultiplier g h := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℝ
  intro k
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [continuousL2Multiplier_ae (riemannianVolume g) _ f,
    continuousL2Multiplier_ae (riemannianVolume g) _ k] with x hf hk
  change (metricSqrtMultiplier g h f) x = _ at hf
  change (metricSqrtMultiplier g h k) x = _ at hk
  simp only [hf, hk, Real.inner_apply]
  ring

private lemma metric_Q (g h : SmoothMetric M) :
    (metricL2Equiv g h : _ →L[ℝ] _).comp
      ((h1ToL2 h).comp (metricH1Equiv g h).symm.toContinuousLinearMap) =
      (metricSqrtMultiplier g h).comp (h1ToL2 g) := by
  apply ContinuousLinearMap.ext
  intro z
  let U := metricL2Equiv g h
  let C := (metricH1Equiv g h).symm.toContinuousLinearMap
  let S := metricSqrtMultiplier g h
  refine (smoothToH1_denseRange g).induction_on z ?_ ?_
  · exact isClosed_eq (U.continuous.comp ((h1ToL2 h).continuous.comp C.continuous))
      (S.continuous.comp (h1ToL2 g).continuous)
  · intro u
    change U (h1ToL2 h ((metricH1Equiv g h).symm (smoothToH1 g u))) = _
    rw [metricH1Equiv_symm_smooth]
    change U (h1ToL2 h (smoothToH1 h u)) =
      continuousL2Multiplier (riemannianVolume g)
        ⟨fun x ↦ Real.sqrt (metricVolumeRatio g h x),
          (contMDiff_metricVolumeRatio g h).continuous.sqrt⟩ (h1ToL2 g (smoothToH1 g u))
    apply Lp.ext
    filter_upwards [metricL2Equiv_ae g h (h1ToL2 h (smoothToH1 h u)),
      (metricVolume_ac g h).ae_eq (h1ToL2_coeFn h u),
      continuousL2Multiplier_ae (riemannianVolume g)
        ⟨fun x ↦ Real.sqrt (metricVolumeRatio g h x),
          (contMDiff_metricVolumeRatio g h).continuous.sqrt⟩ (h1ToL2 g (smoothToH1 g u)),
      h1ToL2_coeFn g u] with x h₁ h₂ h₃ h₄
    exact h₁.trans (by rw [h₂, h₃, h₄]; rfl)

private lemma metric_resolvent_representation (g h : SmoothMetric M) :
    conjugatedGeometricResolvent g h =
      (metricSqrtMultiplier g h).comp ((h1ToL2 g).comp ((Ring.inverse (metricGram g h)).comp
        ((h1ToL2 g).adjoint.comp (metricSqrtMultiplier g h)))) := by
  have hr := conjugated_resolvent (metricH1Equiv g h) (metricL2Equiv g h) (h1ToL2 h)
  rw [metric_Q] at hr
  simpa only [conjugatedGeometricResolvent, metricL2Equiv, geometricResolvent,
    h1RieszSolution, metricGram, ContinuousLinearMap.adjoint_comp, metricSqrtMultiplier_adjoint,
    ContinuousLinearMap.comp_assoc] using hr

private lemma metricGram_norm_sub_le (g h : SmoothMetric M) {ε : ℝ} (hε : 0 ≤ ε)
    (hform : ∀ u : C^∞⟮model, M; ℝ⟯,
      |dirichletForm h u u - dirichletForm g u u| ≤ ε * dirichletForm g u u) :
    ‖metricGram g h - 1‖ ≤ ε := by
  let T := metricGram g h - 1
  have hbound (z : H1 g) : |inner ℝ (T z) z| ≤ ε * ‖z‖ ^ 2 := by
    refine (smoothToH1_denseRange g).induction_on z ?_ ?_
    · exact isClosed_le ((T.continuous.inner continuous_id).abs)
        (continuous_const.mul (continuous_norm.pow 2))
    · intro u
      change |inner ℝ (metricGram g h (smoothToH1 g u) - smoothToH1 g u)
        (smoothToH1 g u)| ≤ _
      rw [inner_sub_left, metricGram_smooth, smoothToH1_inner, smoothToH1_norm_sq]
      exact hform u
  have hsym : T.IsSymmetric := by
    intro x y
    let C := (metricH1Equiv g h).symm.toContinuousLinearMap
    change inner ℝ (C.adjoint (C x) - x) y = inner ℝ x (C.adjoint (C y) - y)
    rw [inner_sub_left, inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
  change ‖T‖ ≤ ε
  rw [T.norm_eq_iSup_rayleighQuotient hsym]
  apply ciSup_le
  intro z
  by_cases hz : z = 0
  · simpa [hz, ContinuousLinearMap.rayleighQuotient] using hε
  · change |inner ℝ (T z) z / ‖z‖ ^ 2| ≤ ε
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖z‖),
      div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]
    exact hbound z

private lemma continuousAt_metricGram (g : SmoothMetric M) :
    ContinuousAt (metricGram g) g := by
  change Tendsto (metricGram g) (𝓝 g) (𝓝 (metricGram g g))
  rw [metricGram_self]
  apply (Metric.tendsto_nhds (α := H1 g →L[ℝ] H1 g)).mpr
  intro ε hε
  filter_upwards [eventually_dirichletForm_sub_le g (ε / 2) (by positivity)] with h hh
  rw [dist_eq_norm (metricGram g h) (1 : H1 g →L[ℝ] H1 g)]
  exact (metricGram_norm_sub_le g h (by positivity) hh).trans_lt (by linarith)

private lemma continuousAt_metricSqrtMultiplier (g : SmoothMetric M) :
    ContinuousAt (metricSqrtMultiplier g) g := by
  have hsqrt : Continuous (ContinuousMap.comp (⟨Real.sqrt, Real.continuous_sqrt⟩ : C(ℝ, ℝ)) :
      C(M, ℝ) → C(M, ℝ)) := ContinuousMap.continuous_postcomp _
  exact (continuousL2MultiplierCLM (riemannianVolume g)).continuous.continuousAt.comp
    (hsqrt.continuousAt.comp (continuous_metricVolumeRatio g).continuousAt)

/-- The actual geometric resolvent, conjugated by the square-root volume
isometry onto native L2(g), is operator-norm continuous at every smooth metric
in the original C-infinity metric topology. -/
theorem continuousAt_conjugated_geometricResolvent (g : SmoothMetric M) :
    ContinuousAt (conjugatedGeometricResolvent g) g := by
  have hA := continuousAt_metricGram g
  have hS := continuousAt_metricSqrtMultiplier g
  have hInv : ContinuousAt (fun h ↦ Ring.inverse (metricGram g h)) g := by
    have hI := NormedRing.inverse_continuousAt (R := H1 g →L[ℝ] H1 g)
      (1 : (H1 g →L[ℝ] H1 g)ˣ)
    rw [Units.val_one, ← metricGram_self g] at hI
    exact hI.comp hA
  have hr : (fun h ↦ conjugatedGeometricResolvent g h) = fun h ↦
      (metricSqrtMultiplier g h).comp ((h1ToL2 g).comp ((Ring.inverse (metricGram g h)).comp
        ((h1ToL2 g).adjoint.comp (metricSqrtMultiplier g h)))) :=
    funext (metric_resolvent_representation g)
  rw [show conjugatedGeometricResolvent g = _ from hr]
  exact hS.clm_comp (continuousAt_const.clm_comp
    (hInv.clm_comp (continuousAt_const.clm_comp hS)))
end CriticalPoint
