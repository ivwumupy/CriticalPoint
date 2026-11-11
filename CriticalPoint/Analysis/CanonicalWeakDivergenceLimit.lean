module

public import CriticalPoint.Analysis.CanonicalWeakDivergence
public import CriticalPoint.Analysis.L3TestWeakLimit
import CriticalPoint.Geometry.MetricDensityDerivative
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-!
# Local weak convergence of the actual canonical divergence

On a relatively compact open subset of a genuine canonical chart, a bounded
measurable tensor field `P` with a genuine L3/2 weak operator jet has an actual
canonical divergence in L3/2. If uniformly bounded tensor fields converge
weak-star to `c P` against scalar-functional L1 tests and their original
canonical divergences have a uniform L3/2 bound, those divergences converge to
`c` times the actual divergence of `P` against every compact smooth cutoff
and local L3 test. The real constant `c` is arbitrary, including zero.

The proof bounds the actual inverse metric and Christoffel coefficients on the
compact patch closure. Applying the tensor weak derivative to density times a
compact smooth test, the actual Riemannian density derivative cancels the
output-connection trace. Weak-star convergence then passes the original
canonical tests to this density-weighted covariant trace. Multiplying tests by
the inverse metric divided by the positive density recovers arbitrary scalar
functionals of the original divergence. Finally, compact cutoff localization
allows the whole-plane compact-test density theorem to upgrade convergence to
local L3 tests. Only Lp functions are extended by zero; no derivative of an
extension across the patch boundary is asserted.

All geometric quantities retain the original smooth metric, tangent
trivialization, Levi-Civita connection and density. Endomorphisms and their
jets use their operator norms. The conclusion assumes neither a divergence
limit nor a projection, product identity or balance equation. It provides the
divergence limit needed by the complementary-product passage in Proposition 4.5.

Source: Gu--Yau, `critical-points.pdf`, Proposition 4.5, p. 15, the paragraph
following the uniform divergence estimate (4.6). Density/trace calculations
follow the proved coordinate identification in `CanonicalWeakDivergence`;
scalar coefficient expansions also reuse the parent product-limit analysis.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Bundle Filter MeasureTheory Set ContinuousLinearMap Matrix
open scoped Manifold ContDiff Topology ENNReal BigOperators
noncomputable section
namespace CriticalPoint

local instance canonicalDivergenceLimitEndNorm : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance canonicalDivergenceLimitEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance canonicalDivergenceLimitJetNorm :
    NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance canonicalDivergenceLimitJetSpace :
    NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance canonicalDivergenceLimitThreeHalves : Fact ((1 : ℝ≥0∞) ≤ 3/2) := ⟨by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem trace_actual_coordinates (p : M) {x : M}
    (hx : x ∈ (extChartAt model p).source)
    (L : TangentSpace model x →L[ℝ] TangentSpace model x) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    LinearMap.trace ℝ (TangentSpace model x) L.toLinearMap =
      ∑ i : Fin 2, (τ.continuousLinearMapAt ℝ x
        (L (τ.symmL ℝ x (EuclideanSpace.single i 1)))) i := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  let e := τ.continuousLinearEquivAt ℝ x hτ
  calc
    LinearMap.trace ℝ (TangentSpace model x) L.toLinearMap =
        LinearMap.trace ℝ Plane (e.toLinearEquiv.conj L.toLinearMap) :=
      (LinearMap.trace_conj' L.toLinearMap e.toLinearEquiv).symm
    _ = ∑ i : Fin 2, inner ℝ (EuclideanSpace.single i 1)
        (e (L (e.symm (EuclideanSpace.single i 1)))) := by
      simpa only [EuclideanSpace.basisFun_apply, LinearEquiv.conj_apply_apply,
        ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearMap.coe_coe,
        ContinuousLinearEquiv.coe_symm_toLinearEquiv] using
        LinearMap.trace_eq_sum_inner (e.toLinearEquiv.conj L.toLinearMap)
          (EuclideanSpace.basisFun (Fin 2) ℝ)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [EuclideanSpace.inner_single_left]
      simp only [map_one, one_mul]
      rw [show (e : TangentSpace model x → Plane) = τ.continuousLinearMapAt ℝ x from
        τ.coe_continuousLinearEquivAt_eq hτ]
      rw [show (e.symm : Plane → TangentSpace model x) = τ.symmL ℝ x from
        τ.symm_continuousLinearEquivAt_eq hτ]

private theorem connection_apply_component (g : SmoothMetric M) (p : M)
    (z v : Plane) (i k : Fin 2) :
    (endomorphismConnectionCoordinate g p z (EuclideanSpace.single i 1) v) k =
      ∑ j : Fin 2, coordinateChristoffel g p z k i j * v j := by
  rw [endomorphismConnectionCoordinate_apply]
  fin_cases i <;> fin_cases k <;> simp [PiLp.smul_apply, mul_comm]

private theorem density_derivative_trace (g : SmoothMetric M) (p : M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) (j : Fin 2) :
    fderiv ℝ (metricDensity g p) z (EuclideanSpace.single j 1) = metricDensity g p z *
      ∑ i : Fin 2, (endomorphismConnectionCoordinate g p z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) i := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [fderiv_metricDensity g p hz (EuclideanSpace.single j 1)]
  congr 1
  rw [trace_actual_coordinates p ((extChartAt model p).map_target hz)]
  apply Finset.sum_congr rfl
  intro i _
  have hc := covariantDerivative_coordinateChristoffel g p hz i i j
  dsimp only at hc
  rw [connection_apply_component]
  calc
    _ = coordinateChristoffel g p z i i j := by
      change ((trivializationAt Plane (TangentSpace model : M → Type _) p).linearMapAt ℝ
        ((extChartAt model p).symm z)
        (CovariantDerivative.leviCivitaConnection model M (coordinateFrame p j)
          ((extChartAt model p).symm z)
          (coordinateFrame p i ((extChartAt model p).symm z)))) i = _
      exact hc
    _ = _ := by fin_cases j <;> simp

private theorem inverse_contDiffOn (g : SmoothMetric M) (p : M) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z ↦ coordinateMetricInverse g p z i j) (extChartAt model p).target := by
  let D : Plane → ℝ := fun z ↦ Matrix.det (fun i j : Fin 2 ↦ metricComponent g p i j z)
  have hD : ContDiffOn ℝ ∞ D (extChartAt model p).target := by
    have hDeq : D = fun z ↦ metricComponent g p 0 0 z * metricComponent g p 1 1 z -
        metricComponent g p 0 1 z * metricComponent g p 1 0 z := by
      funext z
      exact Matrix.det_fin_two _
    rw [hDeq]
    exact ((metricComponent_contDiffOn g p 0 0).mul (metricComponent_contDiffOn g p 1 1)).sub
      ((metricComponent_contDiffOn g p 0 1).mul (metricComponent_contDiffOn g p 1 0))
  have hDi := hD.inv (fun z hz ↦ (metricComponent_posDef g p hz).det_pos.ne')
  fin_cases i <;> fin_cases j
  · simpa [coordinateMetricInverse, D] using hDi.mul (metricComponent_contDiffOn g p 1 1)
  · simpa [coordinateMetricInverse, D] using hDi.mul (metricComponent_contDiffOn g p 0 1).neg
  · simpa [coordinateMetricInverse, D] using hDi.mul (metricComponent_contDiffOn g p 1 0).neg
  · simpa [coordinateMetricInverse, D] using hDi.mul (metricComponent_contDiffOn g p 0 0)

private theorem christoffel_continuousOn (g : SmoothMetric M) (p : M) (k i j : Fin 2) :
    ContinuousOn (fun z ↦ coordinateChristoffel g p z k i j)
      (extChartAt model p).target := by
  have hinv (a b : Fin 2) := (inverse_contDiffOn g p a b).continuousOn
  have hpartial (a b c : Fin 2) : ContinuousOn
      (fun z ↦ coordinatePartial (metricComponent g p a b) z c)
      (extChartAt model p).target :=
    ((metricComponent_contDiffOn g p a b).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target (I := model) p) (by simp)).clm_apply continuousOn_const
  exact continuousOn_const.mul (continuousOn_finsetSum _ (fun l _ ↦
    (hinv k l).mul (((hpartial j l i).add (hpartial i l j)).sub (hpartial i j l))))

private theorem coefficient_memLp_top {Ω : TopologicalSpace.Opens Plane}
    (hΩ : IsCompact (closure (Ω : Set Plane))) {f : Plane → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set Plane))) :
    MemLp f ⊤ (volume.restrict (Ω : Set Plane)) := by
  obtain ⟨A, hA⟩ := hΩ.exists_bound_of_continuousOn hf
  apply memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable
    Ω.isOpen.measurableSet) A
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
  exact hA z (subset_closure hz)

private def entry (i j : Fin 2) : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Plane (EuclideanSpace.single j 1))

private theorem apply_component (A : Plane →L[ℝ] Plane) (v : Plane) (i : Fin 2) :
    (A v) i = ∑ j : Fin 2, entry i j A * v j := by
  have hv := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hv
  conv_lhs => rw [← hv, map_sum]
  simp only [Fin.sum_univ_two, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [entry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    EuclideanSpace.coe_proj]
  ring

private theorem connection_column (g : SmoothMetric M) (p : M) (z : Plane) (i j l : Fin 2) :
    (endomorphismConnectionCoordinate g p z (EuclideanSpace.single i 1)
      (EuclideanSpace.single l 1)) j = coordinateChristoffel g p z j i l := by
  rw [endomorphismConnectionCoordinate_apply]
  fin_cases i <;> fin_cases l <;> fin_cases j <;> simp [PiLp.smul_apply]

private theorem connection_trace_expand (g : SmoothMetric M) (p : M)
    (z : Plane) (C : Plane →L[ℝ] Plane) (l : Fin 2) :
    (∑ i : Fin 2,
      (endomorphismConnectionCoordinate g p z (EuclideanSpace.single i 1)
        (C (EuclideanSpace.single l 1)) -
        C (endomorphismConnectionCoordinate g p z (EuclideanSpace.single i 1)
          (EuclideanSpace.single l 1))) i) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (coordinateChristoffel g p z i i j * (C (EuclideanSpace.single l 1)) j -
          (C (EuclideanSpace.single j 1)) i * coordinateChristoffel g p z j i l) := by
  apply Finset.sum_congr rfl
  intro i _
  have hrepr := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr
    (endomorphismConnectionCoordinate g p z (EuclideanSpace.single i 1)
      (EuclideanSpace.single l 1))
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hrepr
  rw [PiLp.sub_apply, connection_apply_component, ← hrepr, map_sum]
  simp only [Fin.sum_univ_two, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    connection_apply_component]
  fin_cases l <;> simp <;> ring

private theorem connection_trace_locallyIntegrable
    (g : SmoothMetric M) (p : M) {Ω : TopologicalSpace.Opens Plane}
    (hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    {C : Plane → Plane →L[ℝ] Plane}
    (hC : LocallyIntegrableOn C (Ω : Set Plane) volume) (l : Fin 2) :
    LocallyIntegrableOn (fun z ↦ ∑ i : Fin 2,
      (endomorphismConnectionCoordinate g p z (EuclideanSpace.single i 1)
        (C z (EuclideanSpace.single l 1)) -
        C z (endomorphismConnectionCoordinate g p z (EuclideanSpace.single i 1)
          (EuclideanSpace.single l 1))) i) (Ω : Set Plane) volume := by
  simp_rw [connection_trace_expand]
  have hcomp (a b : Fin 2) : LocallyIntegrableOn
      (fun z ↦ (C z (EuclideanSpace.single a 1)) b) (Ω : Set Plane) volume := by
    exact ((EuclideanSpace.proj b).comp (ContinuousLinearMap.apply ℝ Plane
      (EuclideanSpace.single a 1))).locallyIntegrableOn_comp hC
  have hterm (i j : Fin 2) :=
    ((hcomp l j).continuousOn_mul ((christoffel_continuousOn g p i i j).mono hΩ)
      Ω.isOpen.isLocallyClosed).sub
    ((hcomp j i).mul_continuousOn ((christoffel_continuousOn g p j i l).mono hΩ)
      Ω.isOpen.isLocallyClosed)
  simpa only [Fin.sum_univ_two, Pi.add_def, Pi.sub_def] using ((hterm 0 0).add (hterm 0 1)).add
    ((hterm 1 0).add (hterm 1 1))

private def coefficient_test {Ω : TopologicalSpace.Opens Plane} (f : Plane → ℝ)
    (hf : ContDiffOn ℝ ∞ f (Ω : Set Plane)) (ψ : TestFunction Ω ℝ ⊤) :
    TestFunction Ω ℝ ⊤ :=
  ⟨fun z ↦ f z * ψ z, by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ (Ω : Set Plane)
    · exact ((hf z hz).contDiffAt (Ω.isOpen.mem_nhds hz)).mul ψ.contDiff.contDiffAt
    · have hzs : z ∉ tsupport (ψ : Plane → ℝ) := fun hs ↦ hz (ψ.tsupport_subset hs)
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (ψ : Plane → ℝ)).isOpen_compl.mem_nhds hzs] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero],
    ψ.hasCompactSupport.mul_left,
    tsupport_mul_subset_right.trans ψ.tsupport_subset⟩

private def covtrace (g : SmoothMetric M) (p : M)
    (C : Plane → Plane →L[ℝ] Plane) (H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane)
    (l : Fin 2) (z : Plane) : ℝ :=
  ∑ i : Fin 2, (H z (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) +
    endomorphismConnectionCoordinate g p z (EuclideanSpace.single i 1)
      (C z (EuclideanSpace.single l 1)) -
    C z (endomorphismConnectionCoordinate g p z (EuclideanSpace.single i 1)
      (EuclideanSpace.single l 1))) i

private theorem covtrace_expand (g : SmoothMetric M) (p : M)
    (C : Plane → Plane →L[ℝ] Plane) (H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane)
    (l : Fin 2) (z : Plane) :
    covtrace g p C H l z = ∑ i : Fin 2,
      ((H z (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) i +
        ∑ j : Fin 2, coordinateChristoffel g p z i i j * entry j l (C z)) -
          ∑ i : Fin 2, ∑ j : Fin 2, entry i j (C z) * coordinateChristoffel g p z j i l := by
  simp only [covtrace, PiLp.sub_apply, PiLp.add_apply, connection_apply_component]
  simp_rw [apply_component (C z) (endomorphismConnectionCoordinate g p z _ _), connection_column]
  simp only [entry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    EuclideanSpace.coe_proj, Fin.sum_univ_two]
  ring

private theorem covtrace_memLp (g : SmoothMetric M) (p : M)
    {Ω : TopologicalSpace.Opens Plane}
    (hΩ : IsCompact (closure (Ω : Set Plane)))
    (hΩt : closure (Ω : Set Plane) ⊆ (extChartAt model p).target)
    {C : Plane → Plane →L[ℝ] Plane} {H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane}
    (hC : MemLp C (3/2) (volume.restrict (Ω : Set Plane)))
    (hH : MemLp H (3/2) (volume.restrict (Ω : Set Plane))) (l : Fin 2) :
    MemLp (covtrace g p C H l) (3/2) (volume.restrict (Ω : Set Plane)) := by
  have hΓ (j i k : Fin 2) : MemLp (fun z ↦ coordinateChristoffel g p z j i k) ⊤
      (volume.restrict (Ω : Set Plane)) :=
    coefficient_memLp_top hΩ ((christoffel_continuousOn g p j i k).mono hΩt)
  have hHc (i : Fin 2) := ((entry i l).comp
    (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) (EuclideanSpace.single i 1))).comp_memLp' hH
  change MemLp (fun z ↦ covtrace g p C H l z) _ _
  simp_rw [covtrace_expand]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ (hHc i).add
    (memLp_finsetSum Finset.univ fun j _ ↦ (hΓ i i j).mul ((entry j l).comp_memLp' hC))).sub
      (memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦
        ((entry i j).comp_memLp' hC).mul (hΓ j i l))

private theorem divergence_memLp (g : SmoothMetric M) (p : M)
    {Ω : TopologicalSpace.Opens Plane}
    (hΩ : IsCompact (closure (Ω : Set Plane)))
    (hΩt : closure (Ω : Set Plane) ⊆ (extChartAt model p).target)
    {C : Plane → Plane →L[ℝ] Plane} {H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane}
    (hC : MemLp C (3/2) (volume.restrict (Ω : Set Plane)))
    (hH : MemLp H (3/2) (volume.restrict (Ω : Set Plane))) :
    MemLp (fun z ↦ canonicalEndomorphismDivergence g p z (C z) (H z)) (3/2)
      (volume.restrict (Ω : Set Plane)) := by
  have hi (k l : Fin 2) : MemLp (fun z ↦ coordinateMetricInverse g p z k l) ⊤
      (volume.restrict (Ω : Set Plane)) :=
    coefficient_memLp_top hΩ ((inverse_contDiffOn g p k l).continuousOn.mono hΩt)
  change MemLp (fun z ↦ ∑ k : Fin 2, (∑ l : Fin 2,
    coordinateMetricInverse g p z k l * covtrace g p C H l z) •
      EuclideanSpace.single k 1) _ _
  exact memLp_finsetSum Finset.univ fun k _ ↦
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single k 1)).comp_memLp'
      (memLp_finsetSum Finset.univ fun l _ ↦ (hi k l).mul (covtrace_memLp g p hΩ hΩt hC hH l))

private theorem covtrace_integral (g : SmoothMetric M) (p : M)
    {Ω : TopologicalSpace.Opens Plane}
    (hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    {C : Plane → Plane →L[ℝ] Plane} {H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane}
    (hC : LocallyIntegrableOn C (Ω : Set Plane) volume)
    (hH : LocallyIntegrableOn H (Ω : Set Plane) volume)
    (hweak : ∀ (ℓ : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (v : Plane)
        (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ℓ (C z) * fderiv ℝ (ψ : Plane → ℝ) z v) =
        -(∫ z in (Ω : Set Plane), ℓ (H z v) * ψ z))
    (l : Fin 2) (ψ : TestFunction Ω ℝ ⊤)
    (hraw : IntegrableOn (fun z ↦ metricDensity g p z * ∑ i : Fin 2,
      (C z (EuclideanSpace.single l 1)) i *
        fderiv ℝ (ψ : Plane → ℝ) z (EuclideanSpace.single i 1)) (Ω : Set Plane) volume)
    (hconn : IntegrableOn (fun z ↦ metricDensity g p z *
      (∑ i : Fin 2, (C z (endomorphismConnectionCoordinate g p z
        (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))) i) * ψ z)
      (Ω : Set Plane) volume) :
    (∫ z in (Ω : Set Plane), metricDensity g p z * covtrace g p C H l z * ψ z) =
      -(∫ z in (Ω : Set Plane), metricDensity g p z * ∑ i : Fin 2,
        (C z (EuclideanSpace.single l 1)) i *
          fderiv ℝ (ψ : Plane → ℝ) z (EuclideanSpace.single i 1)) -
      ∫ z in (Ω : Set Plane), metricDensity g p z *
        (∑ i : Fin 2, (C z (endomorphismConnectionCoordinate g p z
          (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))) i) * ψ z := by
  let e (i : Fin 2) : Plane := EuclideanSpace.single i 1
  let ρ := metricDensity g p
  let T (l : Fin 2) (z : Plane) : ℝ := ∑ i : Fin 2, (H z (e i) (e l)) i
  let K (l : Fin 2) (z : Plane) : ℝ := ∑ i : Fin 2,
    (endomorphismConnectionCoordinate g p z (e i) (C z (e l)) -
      C z (endomorphismConnectionCoordinate g p z (e i) (e l))) i
  have hρ : ContinuousOn ρ (Ω : Set Plane) :=
    (metricDensity_pos_and_contDiffOn g p).2.continuousOn.mono hΩ
  have hHc (i l : Fin 2) : LocallyIntegrableOn (fun z ↦ (H z (e i) (e l)) i)
      (Ω : Set Plane) volume :=
    ((EuclideanSpace.proj i).comp ((ContinuousLinearMap.apply ℝ Plane (e l)).comp
      (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) (e i)))).locallyIntegrableOn_comp hH
  have hT (l : Fin 2) : LocallyIntegrableOn (T l) (Ω : Set Plane) volume := by
    simpa only [T, Fin.sum_univ_two, Pi.add_def] using (hHc 0 l).add (hHc 1 l)
  have hK (l : Fin 2) : LocallyIntegrableOn (K l) (Ω : Set Plane) volume :=
    connection_trace_locallyIntegrable g p hΩ hC l
  let φ := coefficient_test (metricDensity g p)
    ((metricDensity_pos_and_contDiffOn g p).2.mono hΩ) ψ
  let ℓ (i : Fin 2) : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Plane (e l))
  have hw (i : Fin 2) :
      (∫ z in (Ω : Set Plane), (C z (e l)) i * fderiv ℝ (φ : Plane → ℝ) z (e i)) =
        -(∫ z in (Ω : Set Plane), (H z (e i) (e l)) i * φ z) := hweak (ℓ i) (e i) φ
  have hLi (i : Fin 2) : IntegrableOn
      (fun z ↦ (C z (e l)) i * fderiv ℝ (φ : Plane → ℝ) z (e i))
      (Ω : Set Plane) volume := by
    let dφ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ (e i) φ
    have hi := dφ.integrable_smul ((ℓ i).locallyIntegrableOn_comp hC)
    change Integrable (fun z ↦ dφ z * (C z (e l)) i) volume at hi
    have hdφ (z : Plane) : dφ z = fderiv ℝ (φ : Plane → ℝ) z (e i) := by
      simp only [dφ, TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply, le_top, ite_true]
    simpa only [hdφ, mul_comm] using hi.integrableOn (s := (Ω : Set Plane))
  have hRi (i : Fin 2) : IntegrableOn
      (fun z ↦ (H z (e i) (e l)) i * φ z) (Ω : Set Plane) volume := by
    simpa only [smul_eq_mul, mul_comm] using (φ.integrable_smul (hHc i l)).integrableOn
  have htrace :
      -(∫ z in (Ω : Set Plane), ∑ i : Fin 2,
        (C z (e l)) i * fderiv ℝ (φ : Plane → ℝ) z (e i)) =
      ∫ z in (Ω : Set Plane), ρ z * T l z * ψ z := by
    rw [integral_finsetSum _ (fun i _ ↦ hLi i)]
    simp_rw [hw, Finset.sum_neg_distrib, neg_neg]
    rw [← integral_finsetSum _ (fun i _ ↦ hRi i)]
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [φ, coefficient_test, TestFunction.coe_mk, T, Fin.sum_univ_two]
    dsimp only [ρ]
    ring
  have hiT : IntegrableOn (fun z ↦ ρ z * T l z * ψ z) (Ω : Set Plane) volume := by
    simpa only [smul_eq_mul, mul_comm (ψ _)] using
      (ψ.integrable_smul ((hT l).continuousOn_mul hρ Ω.isOpen.isLocallyClosed)).integrableOn
  have hiK : IntegrableOn (fun z ↦ ρ z * K l z * ψ z) (Ω : Set Plane) volume := by
    simpa only [smul_eq_mul, mul_comm (ψ _)] using
      (ψ.integrable_smul ((hK l).continuousOn_mul hρ Ω.isOpen.isLocallyClosed)).integrableOn
  have hproduct (z : Plane) (hz : z ∈ (Ω : Set Plane)) :
      (∑ i : Fin 2, (C z (e l)) i * fderiv ℝ (φ : Plane → ℝ) z (e i)) =
      ρ z * (∑ i : Fin 2, (C z (e l)) i * fderiv ℝ (ψ : Plane → ℝ) z (e i)) +
      ρ z * (∑ i : Fin 2,
        (endomorphismConnectionCoordinate g p z (e i) (C z (e l))) i) * ψ z := by
    have hdρ : DifferentiableAt ℝ ρ z :=
      (((metricDensity_pos_and_contDiffOn g p).2 z (hΩ hz)).contDiffAt
        ((isOpen_extChartAt_target (I := model) p).mem_nhds (hΩ hz))).differentiableAt
        (by simp)
    have hdψ : DifferentiableAt ℝ (ψ : Plane → ℝ) z :=
      ψ.contDiff.differentiable (by simp) z
    have hdφ : fderiv ℝ (φ : Plane → ℝ) z =
        ρ z • fderiv ℝ (ψ : Plane → ℝ) z + ψ z • fderiv ℝ ρ z :=
      (hdρ.hasFDerivAt.mul hdψ.hasFDerivAt).fderiv
    simp only [hdφ, _root_.add_apply, _root_.smul_apply, smul_eq_mul, ρ, e,
      density_derivative_trace g p (hΩ hz)]
    simp only [connection_apply_component, Fin.sum_univ_two]
    simp
    ring
  have hcombine :
      (∫ z in (Ω : Set Plane), ∑ i : Fin 2,
        (C z (e l)) i * fderiv ℝ (φ : Plane → ℝ) z (e i)) -
        (∫ z in (Ω : Set Plane), ρ z * K l z * ψ z) =
      (∫ z in (Ω : Set Plane), ρ z * ∑ i : Fin 2,
        (C z (e l)) i * fderiv ℝ (ψ : Plane → ℝ) z (e i)) +
        ∫ z in (Ω : Set Plane), ρ z *
          (∑ i : Fin 2, (C z (endomorphismConnectionCoordinate g p z
            (e i) (e l))) i) * ψ z := by
    rw [← integral_sub (integrable_finsetSum _ (fun i _ ↦ hLi i)) hiK,
      ← integral_add hraw hconn]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    rw [hproduct z hz]
    simp only [K, Fin.sum_univ_two, PiLp.sub_apply]
    ring
  have hcov (z : Plane) : covtrace g p C H l z = T l z + K l z := by
    simp only [covtrace, T, K, e, PiLp.sub_apply, PiLp.add_apply, Fin.sum_univ_two]
    ring
  have hsum : (∫ z in (Ω : Set Plane), metricDensity g p z * covtrace g p C H l z * ψ z) =
      (∫ z in (Ω : Set Plane), ρ z * T l z * ψ z) +
        ∫ z in (Ω : Set Plane), ρ z * K l z * ψ z := by
    rw [← integral_add hiT hiK]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by dsimp only; rw [hcov]; dsimp only [ρ]; ring
  rw [hsum]
  linarith [htrace, hcombine]
private theorem lowered_tendsto (g : SmoothMetric M) (p : M)
    {Ω : TopologicalSpace.Opens Plane}
    (hΩ : IsCompact (closure (Ω : Set Plane)))
    (hΩt : closure (Ω : Set Plane) ⊆ (extChartAt model p).target)
    {C : Plane → Plane →L[ℝ] Plane} {H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane}
    (hC : Integrable C (volume.restrict (Ω : Set Plane)))
    (hH : Integrable H (volume.restrict (Ω : Set Plane)))
    (hweak : ∀ (ℓ : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (v : Plane)
        (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ℓ (C z) * fderiv ℝ (ψ : Plane → ℝ) z v) =
        -(∫ z in (Ω : Set Plane), ℓ (H z v) * ψ z))
    {Wseq : ℕ → Plane → Plane →L[ℝ] Plane} {Dseq : ℕ → Plane → Plane} {c : ℝ}
    (hW : ∀ n, Integrable (Wseq n) (volume.restrict (Ω : Set Plane)))
    (htest : ∀ n, CanonicalWeakDivergenceTests g p Ω (Wseq n) (Dseq n))
    (hlim : ∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (φ : Plane → ℝ),
      Integrable φ (volume.restrict (Ω : Set Plane)) →
      Tendsto (fun n ↦ ∫ z in (Ω : Set Plane), ell (Wseq n z) * φ z) atTop
        (𝓝 (c * ∫ z in (Ω : Set Plane), ell (C z) * φ z)))
    (l : Fin 2) (ψ : TestFunction Ω ℝ ⊤) :
    Tendsto (fun n ↦ ∫ z in (Ω : Set Plane), metricDensity g p z *
      (∑ k : Fin 2, metricComponent g p l k z * Dseq n z k) * ψ z) atTop
      (𝓝 (c * ∫ z in (Ω : Set Plane), metricDensity g p z * covtrace g p C H l z * ψ z)) := by
  let μ := volume.restrict (Ω : Set Plane)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono (subset_closure (s := (Ω : Set Plane)))).trans_lt hΩ.measure_lt_top).ne
  have hρ : MemLp (metricDensity g p) ⊤ μ := coefficient_memLp_top hΩ
    ((metricDensity_pos_and_contDiffOn g p).2.continuousOn.mono hΩt)
  have hΓ (j i l : Fin 2) : MemLp (fun z ↦ coordinateChristoffel g p z j i l) ⊤ μ :=
    coefficient_memLp_top hΩ ((christoffel_continuousOn g p j i l).mono hΩt)
  let b i z := metricDensity g p z * fderiv ℝ (ψ : Plane → ℝ) z (EuclideanSpace.single i 1)
  let d i j z := metricDensity g p z * coordinateChristoffel g p z j i l * ψ z
  have hb i : MemLp (b i) ⊤ μ := by
    let δ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) ψ
    have hd : (δ : Plane → ℝ) = fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z
        (EuclideanSpace.single i 1) := by
      ext z
      simp only [δ, TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply, le_top, ite_true]
    exact hρ.mul (hd ▸ δ.memLp_top)
  have hd i j : MemLp (d i j) ⊤ μ := (hρ.mul (r := ⊤) (hΓ j i l)).mul ψ.memLp_top
  let T (A : Plane → Plane →L[ℝ] Plane) z := metricDensity g p z * ∑ i : Fin 2,
    (A z (EuclideanSpace.single l 1)) i * fderiv ℝ (ψ : Plane → ℝ) z (EuclideanSpace.single i 1)
  let S (A : Plane → Plane →L[ℝ] Plane) z := metricDensity g p z *
    (∑ i : Fin 2, (A z (endomorphismConnectionCoordinate g p z
      (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))) i) * ψ z
  have hT (A : Plane → Plane →L[ℝ] Plane) :
      T A = fun z ↦ ∑ i : Fin 2, entry i l (A z) * b i z := by
    funext z
    simp only [T, b, entry, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, EuclideanSpace.coe_proj, Fin.sum_univ_two]
    ring
  have hS (A : Plane → Plane →L[ℝ] Plane) :
      S A = fun z ↦ ∑ i : Fin 2, ∑ j : Fin 2, entry i j (A z) * d i j z := by
    funext z
    simp only [S]
    simp_rw [apply_component (A z), connection_column]
    simp only [d, Fin.sum_univ_two]
    ring
  have hiT (A : Plane → Plane →L[ℝ] Plane) (hA : Integrable A μ) i :
      Integrable (fun z ↦ entry i l (A z) * b i z) μ :=
    ((entry i l).integrable_comp hA).mul_of_top_left (hb i)
  have hiS (A : Plane → Plane →L[ℝ] Plane) (hA : Integrable A μ) i j :
      Integrable (fun z ↦ entry i j (A z) * d i j z) μ :=
    ((entry i j).integrable_comp hA).mul_of_top_left (hd i j)
  have hTint (A : Plane → Plane →L[ℝ] Plane) (hA : Integrable A μ) :
      (∫ z, T A z ∂μ) = ∑ i : Fin 2, ∫ z, entry i l (A z) * b i z ∂μ := by
    rw [hT]
    exact integral_finsetSum _ (fun i _ ↦ hiT A hA i)
  have hSint (A : Plane → Plane →L[ℝ] Plane) (hA : Integrable A μ) :
      (∫ z, S A z ∂μ) = ∑ i : Fin 2, ∑ j : Fin 2,
        ∫ z, entry i j (A z) * d i j z ∂μ := by
    rw [hS, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hiS A hA i j))]
    congr 1
    ext i
    exact integral_finsetSum _ (fun j _ ↦ hiS A hA i j)
  have hTl : Tendsto (fun n ↦ ∫ z, T (Wseq n) z ∂μ) atTop (𝓝 (c * ∫ z, T C z ∂μ)) := by
    simp only [hTint _ (hW _), hTint C hC, Fin.sum_univ_two, mul_add]
    exact (hlim (entry 0 l) (b 0) ((hb 0).integrable le_top)).add
      (hlim (entry 1 l) (b 1) ((hb 1).integrable le_top))
  have hSl : Tendsto (fun n ↦ ∫ z, S (Wseq n) z ∂μ) atTop (𝓝 (c * ∫ z, S C z ∂μ)) := by
    simp only [hSint _ (hW _), hSint C hC, Fin.sum_univ_two, mul_add]
    exact ((hlim (entry 0 0) (d 0 0) ((hd 0 0).integrable le_top)).add
      (hlim (entry 0 1) (d 0 1) ((hd 0 1).integrable le_top))).add
      ((hlim (entry 1 0) (d 1 0) ((hd 1 0).integrable le_top)).add
        (hlim (entry 1 1) (d 1 1) ((hd 1 1).integrable le_top)))
  have hTi : Integrable (T C) μ := by
    rw [hT]
    exact integrable_finsetSum _ (fun i _ ↦ hiT C hC i)
  have hSi : Integrable (S C) μ := by
    rw [hS]
    exact integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hiS C hC i j))
  have hid := covtrace_integral g p (subset_closure.trans hΩt)
    (IntegrableOn.locallyIntegrableOn hC) (IntegrableOn.locallyIntegrableOn hH) hweak l ψ hTi hSi
  convert hTl.neg.sub hSl using 1
  · funext n
    exact (htest n l ψ).2.2.2
  · congr 1
    rw [hid]
    dsimp only [T, S, μ]
    ring
private theorem raised_tendsto (g : SmoothMetric M) (p : M)
    {Ω : TopologicalSpace.Opens Plane}
    (hΩ : IsCompact (closure (Ω : Set Plane)))
    (hΩt : closure (Ω : Set Plane) ⊆ (extChartAt model p).target)
    {C : Plane → Plane →L[ℝ] Plane} {H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane}
    {Wseq : ℕ → Plane → Plane →L[ℝ] Plane} {Dseq : ℕ → Plane → Plane} {c : ℝ}
    (hct : ∀ l, Integrable (covtrace g p C H l) (volume.restrict (Ω : Set Plane)))
    (htest : ∀ n, CanonicalWeakDivergenceTests g p Ω (Wseq n) (Dseq n))
    (hlow : ∀ (l : Fin 2) (ψ : TestFunction Ω ℝ ⊤),
      Tendsto (fun n ↦ ∫ z in (Ω : Set Plane), metricDensity g p z *
        (∑ k : Fin 2, metricComponent g p l k z * Dseq n z k) * ψ z) atTop
        (𝓝 (c * ∫ z in (Ω : Set Plane), metricDensity g p z * covtrace g p C H l z * ψ z)))
    (ell : Plane →L[ℝ] ℝ) (ψ : TestFunction Ω ℝ ⊤) :
    Tendsto (fun n ↦ ∫ z in (Ω : Set Plane), ell (Dseq n z) * ψ z) atTop
      (𝓝 (c * ∫ z in (Ω : Set Plane),
        ell (canonicalEndomorphismDivergence g p z (C z) (H z)) * ψ z)) := by
  let μ := volume.restrict (Ω : Set Plane)
  let e (k : Fin 2) : Plane := EuclideanSpace.single k 1
  let a (l : Fin 2) (z : Plane) := (metricDensity g p z)⁻¹ *
    ∑ k : Fin 2, ell (e k) * coordinateMetricInverse g p z k l
  have ha l : ContDiffOn ℝ ∞ (a l) (Ω : Set Plane) := by
    have hρ := (metricDensity_pos_and_contDiffOn g p).2.mono (subset_closure.trans hΩt)
    have hρn : ∀ z ∈ (Ω : Set Plane), metricDensity g p z ≠ 0 :=
      fun z hz ↦ ((metricDensity_pos_and_contDiffOn g p).1 z (hΩt (subset_closure hz))).ne'
    have hi k := (contDiffOn_const (c := ell (e k))).mul
      ((inverse_contDiffOn g p k l).mono (subset_closure.trans hΩt))
    simpa [a] using (hρ.inv hρn).mul ((hi 0).add (hi 1))
  let Ψ (l : Fin 2) : TestFunction Ω ℝ ⊤ := coefficient_test (a l) (ha l) ψ
  have hsum (z : Plane) (hz : z ∈ (Ω : Set Plane)) (b : Fin 2 → ℝ) :
      (∑ l : Fin 2, metricDensity g p z * b l * Ψ l z) =
      ell (∑ k : Fin 2, (∑ l : Fin 2, coordinateMetricInverse g p z k l * b l) • e k) * ψ z := by
    have hρn := ((metricDensity_pos_and_contDiffOn g p).1 z (hΩt (subset_closure hz))).ne'
    simp only [Ψ, coefficient_test, TestFunction.coe_mk, a, Fin.sum_univ_two,
      map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  have hraise (z : Plane) (hz : z ∈ (Ω : Set Plane)) (v : Plane) :
      (∑ k : Fin 2, (∑ l : Fin 2, coordinateMetricInverse g p z k l *
        (∑ j : Fin 2, metricComponent g p l j z * v j)) • e k) = v := by
    have hinv : coordinateMetricInverse g p z *ᵥ
        ((Matrix.of (fun l j : Fin 2 ↦ metricComponent g p l j z)) *ᵥ (fun j ↦ v j)) =
          fun k ↦ v k := by
      rw [Matrix.mulVec_mulVec, coordinateMetricInverse_mul_metric g p (hΩt (subset_closure hz)),
        Matrix.one_mulVec]
    change (∑ k : Fin 2, (coordinateMetricInverse g p z *ᵥ
      ((Matrix.of (fun l j : Fin 2 ↦ metricComponent g p l j z)) *ᵥ (fun j ↦ v j))) k • e k) = v
    rw [hinv]
    simpa only [e, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  have hL (n : ℕ) : (∑ l : Fin 2, ∫ z in (Ω : Set Plane), metricDensity g p z *
      (∑ k : Fin 2, metricComponent g p l k z * Dseq n z k) * Ψ l z) =
      ∫ z in (Ω : Set Plane), ell (Dseq n z) * ψ z := by
    rw [← integral_finsetSum _ (fun l _ ↦ (htest n l (Ψ l)).1)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    rw [hsum z hz, hraise z hz]
  have hρ : MemLp (metricDensity g p) ⊤ μ := coefficient_memLp_top hΩ
    ((metricDensity_pos_and_contDiffOn g p).2.continuousOn.mono hΩt)
  have hiR (l : Fin 2) : Integrable
      (fun z ↦ metricDensity g p z * covtrace g p C H l z * Ψ l z) μ := by
    exact (((hct l).mul_of_top_left hρ).mul_of_top_left (Ψ l).memLp_top).congr
      (ae_of_all _ fun z ↦ by dsimp only [Pi.mul_apply]; ring)
  have hR : (∑ l : Fin 2, ∫ z in (Ω : Set Plane), metricDensity g p z *
      covtrace g p C H l z * Ψ l z) =
      ∫ z in (Ω : Set Plane), ell (canonicalEndomorphismDivergence g p z (C z) (H z)) * ψ z := by
    rw [← integral_finsetSum _ (fun l _ ↦ hiR l)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact hsum z hz (fun l ↦ covtrace g p C H l z)
  have ht : Tendsto (fun n ↦ ∑ l : Fin 2, ∫ z in (Ω : Set Plane), metricDensity g p z *
      (∑ k : Fin 2, metricComponent g p l k z * Dseq n z k) * Ψ l z) atTop
      (𝓝 (c * ∑ l : Fin 2, ∫ z in (Ω : Set Plane), metricDensity g p z *
        covtrace g p C H l z * Ψ l z)) := by
    simpa only [Fin.sum_univ_two, mul_add] using (hlow 0 (Ψ 0)).add (hlow 1 (Ψ 1))
  simpa only [hL, hR] using ht
private theorem localized_tendsto {Ω : TopologicalSpace.Opens Plane}
    {Dseq : ℕ → Plane → Plane} {D : Plane → Plane} {B c : ℝ}
    (hDseq : ∀ n, MemLp (Dseq n) (3/2) (volume.restrict (Ω : Set Plane)))
    (hD : MemLp D (3/2) (volume.restrict (Ω : Set Plane)))
    (hbound : ∀ n, eLpNorm (Dseq n) (3/2) (volume.restrict (Ω : Set Plane)) ≤ ENNReal.ofReal B)
    (htest : ∀ (ell : Plane →L[ℝ] ℝ) (ψ : TestFunction Ω ℝ ⊤),
      Tendsto (fun n ↦ ∫ z in (Ω : Set Plane), ell (Dseq n z) * ψ z) atTop
        (𝓝 (c * ∫ z in (Ω : Set Plane), ell (D z) * ψ z)))
    (χ : TestFunction Ω ℝ ⊤) (ell : Plane →L[ℝ] ℝ) {φ : Plane → ℝ}
    (hφ : MemLp φ 3 (volume.restrict (Ω : Set Plane))) :
    Tendsto (fun n ↦ ∫ z in (Ω : Set Plane), χ z * ell (Dseq n z) * φ z) atTop
      (𝓝 (c * ∫ z in (Ω : Set Plane), χ z * ell (D z) * φ z)) := by
  let μ := volume.restrict (Ω : Set Plane)
  let fSeq (n : ℕ) := (Ω : Set Plane).indicator (fun z ↦ χ z * ell (Dseq n z))
  let f := (Ω : Set Plane).indicator (fun z ↦ c * (χ z * ell (D z)))
  have hχ : MemLp (χ : Plane → ℝ) ⊤ μ := χ.memLp_top
  have hmSeq n : MemLp (fun z ↦ χ z * ell (Dseq n z)) (3/2) μ :=
    hχ.mul (ell.comp_memLp' (hDseq n))
  have hm : MemLp (fun z ↦ c * (χ z * ell (D z))) (3/2) μ :=
    (hχ.mul (ell.comp_memLp' hD)).const_mul c
  have hfSeq n : MemLp (fSeq n) (3/2) volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr (hmSeq n)
  have hf : MemLp f (3/2) volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hm
  let A := lpNorm (χ : Plane → ℝ) ⊤ μ
  have hAb : ∀ᵐ z ∂μ, ‖χ z‖ ≤ A := ae_le_lpNorm_exponent_top hχ
  have hfbound n : eLpNorm (fSeq n) (3/2) volume ≤ ENNReal.ofReal (A * ‖ell‖ * B) := by
    simp only [fSeq, eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
    calc
      _ ≤ ENNReal.ofReal (A * ‖ell‖) * eLpNorm (Dseq n) (3/2) μ := by
        apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hmSeq n).aestronglyMeasurable
        filter_upwards [hAb] with z hz
        rw [norm_mul]
        calc
          _ ≤ A * (‖ell‖ * ‖Dseq n z‖) :=
            mul_le_mul hz (ell.le_opNorm _) (norm_nonneg _) ((norm_nonneg _).trans hz)
          _ = _ := (mul_assoc _ _ _).symm
      _ ≤ ENNReal.ofReal (A * ‖ell‖) * ENNReal.ofReal B := mul_le_mul' le_rfl (hbound n)
      _ = _ := (ENNReal.ofReal_mul (mul_nonneg lpNorm_nonneg (norm_nonneg _))).symm
  have hsingle (F G : Plane → ℝ) :
      (∫ z, (Ω : Set Plane).indicator F z * G z) = ∫ z in (Ω : Set Plane), F z * G z := by
    simp_rw [← Set.indicator_mul_left]
    exact integral_indicator Ω.isOpen.measurableSet
  have hdouble (F G : Plane → ℝ) :
      (∫ z, (Ω : Set Plane).indicator F z * (Ω : Set Plane).indicator G z) =
        ∫ z in (Ω : Set Plane), F z * G z := by
    simp_rw [← Set.indicator_mul]
    exact integral_indicator Ω.isOpen.measurableSet
  have hsmooth : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤,
      Tendsto (fun n ↦ ∫ z, fSeq n z * ψ z) atTop (𝓝 (∫ z, f z * ψ z)) := by
    intro ψ
    let Ψ : TestFunction Ω ℝ ⊤ := coefficient_test (ψ : Plane → ℝ) ψ.contDiff.contDiffOn χ
    have hi n : (∫ z, fSeq n z * ψ z) =
        ∫ z in (Ω : Set Plane), ell (Dseq n z) * Ψ z := by
      rw [hsingle]
      apply integral_congr_ae
      exact ae_of_all _ fun z ↦ by dsimp only [Ψ, coefficient_test, TestFunction.coe_mk]; ring
    have hi₀ : (∫ z, f z * ψ z) = c * ∫ z in (Ω : Set Plane), ell (D z) * Ψ z := by
      rw [hsingle, ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun z ↦ by dsimp only [Ψ, coefficient_test, TestFunction.coe_mk]; ring
    simpa only [hi, hi₀] using htest ell Ψ
  have hφext : MemLp ((Ω : Set Plane).indicator φ) 3 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hφ
  have ht := tendsto_integral_mul_of_compact_test_limit hfSeq hf hfbound hsmooth hφext
  have hi n : (∫ z, fSeq n z * (Ω : Set Plane).indicator φ z) =
      ∫ z in (Ω : Set Plane), χ z * ell (Dseq n z) * φ z := hdouble _ _
  have hi₀ : (∫ z, f z * (Ω : Set Plane).indicator φ z) =
      c * ∫ z in (Ω : Set Plane), χ z * ell (D z) * φ z := by
    rw [hdouble, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by ring
  simpa only [hi, hi₀] using ht

/-- On a relatively compact genuine canonical patch, weak-star convergence of
bounded tensor fields and a uniform L3/2 divergence bound imply local weak L3/2
convergence to the actual canonical divergence of the genuine weak tensor jet.
The scaling constant is arbitrary, including zero. -/
theorem canonical_divergence_tendsto_of_weakStar (g : SmoothMetric M) :
  ∀ (p : M) (Ω : TopologicalSpace.Opens Plane),
    IsCompact (closure (Ω : Set Plane)) →
    closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
  ∀ (P : Plane → Plane →L[ℝ] Plane) (K : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane),
    AEStronglyMeasurable P (volume.restrict (Ω : Set Plane)) →
    MemLp K (3 / 2) (volume.restrict (Ω : Set Plane)) →
    (∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (P z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (K z a) * ψ z)) →
  ∀ (Wseq : ℕ → Plane → Plane →L[ℝ] Plane) (Dseq : ℕ → Plane → Plane)
    (B c : ℝ), 0 < B →
    (∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖P z‖ ≤ B) →
    (∀ n, AEStronglyMeasurable (Wseq n) (volume.restrict (Ω : Set Plane))) →
    (∀ n, ∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖Wseq n z‖ ≤ B) →
    (∀ n, MemLp (Dseq n) (3 / 2) (volume.restrict (Ω : Set Plane))) →
    (∀ n, eLpNorm (Dseq n) (3 / 2) (volume.restrict (Ω : Set Plane)) ≤ ENNReal.ofReal B) →
    (∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (φ : Plane → ℝ),
      Integrable φ (volume.restrict (Ω : Set Plane)) →
      Tendsto (fun n ↦ ∫ z in (Ω : Set Plane), ell (Wseq n z) * φ z) atTop
        (𝓝 (c * ∫ z in (Ω : Set Plane), ell (P z) * φ z))) →
    (∀ n, CanonicalWeakDivergenceTests g p Ω (Wseq n) (Dseq n)) →
    let D := fun z ↦ canonicalEndomorphismDivergence g p z (P z) (K z)
    MemLp D (3 / 2) (volume.restrict (Ω : Set Plane)) ∧
    ∀ (χ : TestFunction Ω ℝ ⊤) (ell : Plane →L[ℝ] ℝ) (φ : Plane → ℝ),
      MemLp φ 3 (volume.restrict (Ω : Set Plane)) →
      Tendsto (fun n ↦ ∫ z in (Ω : Set Plane), χ z * ell (Dseq n z) * φ z) atTop
        (𝓝 (c * ∫ z in (Ω : Set Plane), χ z * ell (D z) * φ z)) := by
  intro p Ω hΩ hΩt P K hP hK hweak Wseq Dseq B c _hB hPb hW hWb hDs hDb hlim htest
  let μ := volume.restrict (Ω : Set Plane)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono (subset_closure (s := (Ω : Set Plane)))).trans_lt hΩ.measure_lt_top).ne
  have hPtop : MemLp P ⊤ μ := memLp_top_of_bound hP B hPb
  have hP32 : MemLp P (3/2) μ := hPtop.mono_exponent le_top
  have hWtop n : MemLp (Wseq n) ⊤ μ := memLp_top_of_bound (hW n) B (hWb n)
  have hD := divergence_memLp g p hΩ hΩt hP32 hK
  refine ⟨hD, ?_⟩
  intro χ ell φ hφ
  have hlow := lowered_tendsto g p hΩ hΩt (hPtop.integrable le_top)
    (hK.integrable (by exact Fact.out)) hweak
    (fun n ↦ (hWtop n).integrable le_top) htest hlim
  have hct l := (covtrace_memLp g p hΩ hΩt hP32 hK l).integrable (by exact Fact.out)
  exact localized_tendsto hDs hD hDb (raised_tendsto g p hΩ hΩt hct htest hlow) χ ell hφ

end CriticalPoint
