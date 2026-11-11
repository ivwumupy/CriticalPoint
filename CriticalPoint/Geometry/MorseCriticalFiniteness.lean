module

public import CriticalPoint.Geometry.Surface
import CriticalPoint.Geometry.Energy
import CriticalPoint.Geometry.Gradient
import CriticalPoint.Geometry.SectionChartDerivative
import CriticalPoint.Analysis.InverseFiberIsolation
import Mathlib.Topology.DiscreteSubset

/-!
# Finitely many Morse critical points on a compact surface

A smooth Morse function on a compact Hausdorff Riemannian surface has a finite
critical set. The function, its manifold differential, gradient, Hessian, and
all tangent norms are the caller's actual data. No isolation, closedness,
countability, eigenfunction equation, or coordinate isometry is assumed.

The actual gradient norm squared is continuous, so its zero locus is closed.
At a critical point, the genuine recentered coordinate gradient has derivative
given by conjugating the actual Hessian through the canonical tangent-chart
continuous linear equivalence. Morse nondegeneracy makes this derivative an
actual equivalence. First-order own-fiber separation then isolates the zero;
the genuine inverse-chart identity pulls this back to the critical set. This
uses neither local injectivity of the coordinate gradient nor strict/C1
regularity beyond the actual derivative supplied by the chart theorem.

The resulting critical subspace has its inherited discrete topology and is
compact because it is closed. Native compact-discrete finiteness concludes.
Source: the Morse-zero isolation and finite-critical-set step used around
Gu–Yau, Proposition 2.2. No weighted boundary-flux or final surface theorem is
asserted here.
-/

@[expose] public section

open Bundle FiberBundle Module Filter Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance morseCriticalFinitenessMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private theorem morseCritical_isClosed (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) : IsClosed (criticalSet u) := by
  have hnorm : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun x ↦ ‖gradient u x‖ ^ 2) := by
    intro x
    have hG := gradient_contMDiff u hu x
    simpa only [real_inner_self_eq_norm_sq] using hG.inner_bundle (IB := model) hG
  have hclosed : IsClosed {x : M | ‖gradient u x‖ ^ 2 = (0 : ℝ)} :=
    isClosed_eq hnorm.continuous continuous_const
  simpa only [sq_eq_zero_iff, norm_eq_zero, gradient_eq_zero_iff, criticalSet] using hclosed

private theorem morseCritical_isolated (u : M → ℝ) (hu : IsMorse u)
    {x : M} (hcrit : x ∈ criticalSet u) :
    ∀ᶠ y in 𝓝 x, y ∈ criticalSet u → y = x := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) x
  let z0 := extChartAt model x x
  let C : M → Plane := fun y ↦ (τ (TotalSpace.mk' Plane y (gradient u y))).2
  let V : Plane → Plane := fun z ↦ C ((extChartAt model x).symm (z + z0))
  have hxτ : x ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
  let e := τ.continuousLinearEquivAt ℝ x hxτ
  let H := ContinuousLinearEquiv.ofBijective (hessian u x)
    (LinearMap.ker_eq_bot.mpr (hu.2 x hcrit).1)
    (LinearMap.range_eq_top.mpr (hu.2 x hcrit).2)
  let A : Plane ≃L[ℝ] Plane := e.symm.trans (H.trans e)
  have hV : HasFDerivAt V (A : Plane →L[ℝ] Plane) 0 := by
    have h := hasFDerivAt_recentered_section_of_eq_zero (gradient u)
      ((gradient_contMDiff u hu.1).mdifferentiableAt (by simp))
      ((gradient_eq_zero_iff u x).mpr hcrit)
    dsimp only at h
    apply h.congr_fderiv
    ext v
    rfl
  have hC (y : M) (hy : y ∈ (extChartAt model x).source)
      (hcy : y ∈ criticalSet u) : C y = 0 := by
    have hyτ : y ∈ τ.baseSet := by
      simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
    have hv : τ.linearMapAt ℝ y (gradient u y) = 0 := by
      rw [(gradient_eq_zero_iff u y).mpr hcy, map_zero]
    simpa only [C, τ.linearMapAt_apply, ite_eq_left hyτ] using hv
  have hV0 : V 0 = 0 := by
    simpa only [V, zero_add, z0] using
      (congrArg C (extChartAt_to_inv (I := model) x)).trans
        (hC x (mem_extChartAt_source (I := model) x) hcrit)
  have hlim : Tendsto (fun y : M ↦ extChartAt model x y - z0) (𝓝 x) (𝓝 (0 : Plane)) := by
    simpa only [z0, sub_self] using
      (continuousAt_extChartAt (I := model) x).sub_const z0
  filter_upwards [hlim.eventually (eventually_eq_of_hasFDerivAt_equiv A hV),
    extChartAt_source_mem_nhds (I := model) x] with y hy hyS
  intro hycrit
  have hVy : V (extChartAt model x y - z0) = V 0 := by
    calc
      V (extChartAt model x y - z0) = C y := by
        change C ((extChartAt model x).symm ((extChartAt model x y - z0) + z0)) = C y
        rw [sub_add_cancel]
        exact congrArg C ((extChartAt model x).left_inv hyS)
      _ = 0 := hC y hyS hycrit
      _ = V 0 := hV0.symm
  have hycoord : extChartAt model x y = extChartAt model x x := sub_eq_zero.mp (hy hVy)
  exact (extChartAt model x).injOn hyS (mem_extChartAt_source (I := model) x) hycoord

/-- The actual critical set of a Morse function on a compact Hausdorff smooth
Riemannian surface is finite. -/
theorem criticalSet_finite_of_isMorse [CompactSpace M] [T2Space M]
    (u : M → ℝ) (hu : IsMorse u) : (criticalSet u).Finite := by
  have hclosed := morseCritical_isClosed u hu.1
  have hdiscrete : IsDiscrete (criticalSet u) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp (morseCritical_isolated u hu hx)
    refine ⟨U, hUopen, ?_⟩
    ext y
    constructor
    · intro hy
      exact mem_singleton_iff.mpr (hUsub hy.1 hy.2)
    · intro hy
      have hyx : y = x := mem_singleton_iff.mp hy
      subst y
      exact ⟨hxU, hx⟩
  let : CompactSpace (criticalSet u) := isCompact_iff_compactSpace.mp hclosed.isCompact
  let : DiscreteTopology (criticalSet u) := isDiscrete_iff_discreteTopology.mp hdiscrete
  let : Finite (criticalSet u) := finite_of_compact_of_discrete
  exact Set.toFinite (criticalSet u)

end CriticalPoint
