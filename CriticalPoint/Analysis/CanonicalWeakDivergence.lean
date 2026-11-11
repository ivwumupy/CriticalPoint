module

public import CriticalPoint.Geometry.EndomorphismDivergenceCoordinates
public import CriticalPoint.Geometry.MetricDensity
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import CriticalPoint.Geometry.MetricDensityDerivative
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Weak coordinate tests identify the actual canonical divergence

On any open subset of a true canonical chart target, let `C` be a locally
integrable endomorphism field with genuine locally integrable weak derivative
`H`. If the original locally integrable vector field `D` satisfies the
coordinate covariant divergence test equation for `C`, then it equals
`canonicalEndomorphismDivergence g p z (C z) (H z)` almost everywhere.
No smoothness or symmetry of `C`, chart isometry, or global Lp bound is needed.

`CanonicalWeakDivergenceTests` retains the original smooth metric, its actual
positive volume density, and its Levi-Civita connection. Writing `rho` for
that density, the column-l test, with all three integrands integrable, is
`integral rho * (g D)_l * psi = -integral rho * sum_i C^i_l * D_i psi
  - integral rho * sum_i (C (Gamma_i e_l))^i * psi`.
This hypothesis contains `C` and `D`, not `H` or a pointwise divergence balance.
Surface localization supplies these direct tests from the native surface weak
equation and the actual Riemannian volume law.

The proof first establishes local L1 of all contractions using the smooth
metric and Christoffel coefficients. Multiplication by the actual density
preserves compact smooth tests, so the weak derivative equation applies to
`rho * psi`. The proved actual density derivative and LC coordinate law give
`D_j rho = rho * sum_i Gamma^i_ij`. This cancels the density derivative against
the output-connection trace, leaving the exact covariant jet `H + [Gamma, C]`.
The open-domain fundamental lemma identifies the density-weighted lowered
divergence. Positivity of the density and the proved inverse-metric identity
then recover the original vector field `D`.
The contraction throughout is derivative/output, as in the production native
divergence; it is not transposed for general endomorphisms.

Source: Gu--Yau, `critical-points.pdf`, Proposition 4.4, p. 14, identifying a
locally integrable distributional divergence almost everywhere; Proposition
5.1, p. 16, uses the resulting actual coordinate divergence. This module is
the analytic identification step, independent of the projection sequence.
-/

@[expose] public section

open Bundle MeasureTheory Set Filter ContinuousLinearMap Matrix
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

local instance canonicalWeakDivergenceEndNormedAddCommGroup :
    NormedAddCommGroup (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance canonicalWeakDivergenceEndNormedSpace :
    NormedSpace ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace
local instance canonicalWeakDivergenceJetNormedAddCommGroup :
    NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance canonicalWeakDivergenceJetNormedSpace :
    NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- The density-weighted scalar tests obtained from the native surface weak
identity `∫ inner D X = -∫ trace (C ∘ ∇X)`, with each integrand integrable.
Only the original fields `C`, `D` and the actual metric/connection occur here;
no weak jet or pointwise divergence is part of the predicate. -/
def CanonicalWeakDivergenceTests (g : SmoothMetric M) (p : M)
    (Ω : TopologicalSpace.Opens Plane)
    (C : Plane → Plane →L[ℝ] Plane) (D : Plane → Plane) : Prop :=
  ∀ (l : Fin 2) (ψ : TestFunction Ω ℝ ⊤),
    IntegrableOn (fun z ↦ metricDensity g p z *
      (∑ k : Fin 2, metricComponent g p l k z * (D z) k) * ψ z)
      (Ω : Set Plane) volume ∧
    IntegrableOn (fun z ↦ metricDensity g p z * ∑ i : Fin 2,
      (C z (EuclideanSpace.single l 1)) i *
        fderiv ℝ (ψ : Plane → ℝ) z (EuclideanSpace.single i 1))
      (Ω : Set Plane) volume ∧
    IntegrableOn (fun z ↦ metricDensity g p z *
      (∑ i : Fin 2, (C z (endomorphismConnectionCoordinate g p z
        (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))) i) * ψ z)
      (Ω : Set Plane) volume ∧
    (∫ z in (Ω : Set Plane), metricDensity g p z *
      (∑ k : Fin 2, metricComponent g p l k z * (D z) k) * ψ z) =
    -(∫ z in (Ω : Set Plane), metricDensity g p z * ∑ i : Fin 2,
      (C z (EuclideanSpace.single l 1)) i *
        fderiv ℝ (ψ : Plane → ℝ) z (EuclideanSpace.single i 1)) -
    ∫ z in (Ω : Set Plane), metricDensity g p z *
      (∑ i : Fin 2, (C z (endomorphismConnectionCoordinate g p z
        (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))) i) * ψ z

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

private theorem christoffel_continuousOn (g : SmoothMetric M) (p : M) (k i j : Fin 2) :
    ContinuousOn (fun z ↦ coordinateChristoffel g p z k i j)
      (extChartAt model p).target := by
  have hG (a b : Fin 2) := (metricComponent_contDiffOn g p a b).continuousOn
  have hdet : ContinuousOn
      (fun z ↦ Matrix.det (fun a b : Fin 2 ↦ metricComponent g p a b z))
      (extChartAt model p).target := by
    change ContinuousOn (fun z ↦ (Matrix.of (fun a b : Fin 2 ↦
      metricComponent g p a b z)).det) (extChartAt model p).target
    simp only [Matrix.det_fin_two, Matrix.of_apply]
    exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  have hinv (a b : Fin 2) : ContinuousOn (fun z ↦ coordinateMetricInverse g p z a b)
      (extChartAt model p).target := by
    have hdi := hdet.inv₀ (fun z hz ↦ (metricComponent_posDef g p hz).det_pos.ne')
    fin_cases a <;> fin_cases b
    · simpa [coordinateMetricInverse, Pi.mul_def, Pi.inv_def] using hdi.mul (hG 1 1)
    · simpa [coordinateMetricInverse, Pi.mul_def, Pi.inv_def, Pi.neg_def] using hdi.mul (hG 0 1).neg
    · simpa [coordinateMetricInverse, Pi.mul_def, Pi.inv_def, Pi.neg_def] using hdi.mul (hG 1 0).neg
    · simpa [coordinateMetricInverse, Pi.mul_def, Pi.inv_def] using hdi.mul (hG 0 0)
  have hpartial (a b c : Fin 2) : ContinuousOn
      (fun z ↦ coordinatePartial (metricComponent g p a b) z c)
      (extChartAt model p).target :=
    ((metricComponent_contDiffOn g p a b).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target (I := model) p) (by simp)).clm_apply continuousOn_const
  exact continuousOn_const.mul (continuousOn_finsetSum _ (fun l _ ↦
    (hinv k l).mul (((hpartial j l i).add (hpartial i l j)).sub (hpartial i j l))))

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

private def density_test (g : SmoothMetric M) (p : M) {Ω : TopologicalSpace.Opens Plane}
    (hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target) (ψ : TestFunction Ω ℝ ⊤) :
    TestFunction Ω ℝ ⊤ :=
  ⟨fun z ↦ metricDensity g p z * ψ z, by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ (Ω : Set Plane)
    · exact (((metricDensity_pos_and_contDiffOn g p).2 z (hΩ hz)).contDiffAt
        ((isOpen_extChartAt_target (I := model) p).mem_nhds (hΩ hz))).mul ψ.contDiff.contDiffAt
    · have hzs : z ∉ tsupport (ψ : Plane → ℝ) := fun hs ↦ hz (ψ.tsupport_subset hs)
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (ψ : Plane → ℝ)).isOpen_compl.mem_nhds hzs] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero],
    ψ.hasCompactSupport.mul_left,
    tsupport_mul_subset_right.trans ψ.tsupport_subset⟩

private theorem eq_ae_of_test_integrals {Ω : TopologicalSpace.Opens Plane}
    {f h : Plane → ℝ} (hf : LocallyIntegrableOn f (Ω : Set Plane) volume)
    (hh : LocallyIntegrableOn h (Ω : Set Plane) volume)
    (heq : ∀ ψ : TestFunction Ω ℝ ⊤,
      (∫ z in (Ω : Set Plane), f z * ψ z) = ∫ z in (Ω : Set Plane), h z * ψ z) :
    f =ᵐ[volume.restrict (Ω : Set Plane)] h := by
  have hzero := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hh)
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
  have hz : ∀ᵐ z ∂volume, z ∈ (Ω : Set Plane) → (f - h) z = 0 := by
    apply hzero
    intro κ hκ hκc hκΩ
    let ψ : TestFunction Ω ℝ ⊤ := ⟨κ, hκ, hκc, hκΩ⟩
    have hif : Integrable (fun z ↦ f z * ψ z) volume := by
      simpa only [smul_eq_mul, mul_comm] using ψ.integrable_smul hf
    have hih : Integrable (fun z ↦ h z * ψ z) volume := by
      simpa only [smul_eq_mul, mul_comm] using ψ.integrable_smul hh
    have hs (F : Plane → ℝ) : (∫ z in (Ω : Set Plane), F z * ψ z) =
        ∫ z, F z * ψ z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      simp only [ψ.zero_on_compl hz, Pi.zero_apply, mul_zero]
    have hi := heq ψ
    rw [hs f, hs h] at hi
    change (∫ z, ψ z * (f z - h z)) = 0
    simp_rw [mul_comm (ψ _), sub_mul]
    rw [integral_sub hif hih, hi, sub_self]
  filter_upwards [hz] with z hz hzΩ
  exact sub_eq_zero.mp (hz hzΩ)

/-- A genuine weak tensor jet and the native density-weighted coordinate tests
identify the original divergence field almost everywhere. The density derivative
and LC correction are proved from the original smooth metric. -/
theorem canonicalEndomorphismDivergence_eq_of_weak_tests
    (g : SmoothMetric M) (p : M) {Ω : TopologicalSpace.Opens Plane}
    (hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    {C : Plane → Plane →L[ℝ] Plane}
    {H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane} {D : Plane → Plane}
    (hC : LocallyIntegrableOn C (Ω : Set Plane) volume)
    (hH : LocallyIntegrableOn H (Ω : Set Plane) volume)
    (hD : LocallyIntegrableOn D (Ω : Set Plane) volume)
    (hweak : ∀ (ℓ : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (v : Plane)
        (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ℓ (C z) * fderiv ℝ (ψ : Plane → ℝ) z v) =
        -(∫ z in (Ω : Set Plane), ℓ (H z v) * ψ z))
    (hdiv : CanonicalWeakDivergenceTests g p Ω C D) :
    ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      canonicalEndomorphismDivergence g p z (C z) (H z) = D z := by
  let e (i : Fin 2) : Plane := EuclideanSpace.single i 1
  let ρ := metricDensity g p
  let T (l : Fin 2) (z : Plane) : ℝ := ∑ i : Fin 2, (H z (e i) (e l)) i
  let K (l : Fin 2) (z : Plane) : ℝ := ∑ i : Fin 2,
    (endomorphismConnectionCoordinate g p z (e i) (C z (e l)) -
      C z (endomorphismConnectionCoordinate g p z (e i) (e l))) i
  let B (l : Fin 2) (z : Plane) : ℝ := ∑ k : Fin 2, metricComponent g p l k z * (D z) k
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
  have hB (l : Fin 2) : LocallyIntegrableOn (B l) (Ω : Set Plane) volume := by
    have hc (k : Fin 2) :=
      ((EuclideanSpace.proj k : Plane →L[ℝ] ℝ).locallyIntegrableOn_comp hD).continuousOn_mul
      ((metricComponent_contDiffOn g p l k).continuousOn.mono hΩ) Ω.isOpen.isLocallyClosed
    simpa only [B, Fin.sum_univ_two, Pi.add_def, Function.comp_def,
      EuclideanSpace.coe_proj] using (hc 0).add (hc 1)
  have hcov (l : Fin 2) : ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      T l z + K l z = B l z := by
    have hρB := (hB l).continuousOn_mul hρ Ω.isOpen.isLocallyClosed
    have hρTK := ((hT l).add (hK l)).continuousOn_mul hρ Ω.isOpen.isLocallyClosed
    have heq : (fun z ↦ ρ z * B l z) =ᵐ[volume.restrict (Ω : Set Plane)]
        (fun z ↦ ρ z * (T l z + K l z)) := by
      apply eq_ae_of_test_integrals hρB hρTK
      intro ψ
      let φ := density_test g p hΩ ψ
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
        simp only [φ, density_test, TestFunction.coe_mk, T, Fin.sum_univ_two]
        dsimp only [ρ]
        ring
      have hiT : IntegrableOn (fun z ↦ ρ z * T l z * ψ z) (Ω : Set Plane) volume := by
        simpa only [smul_eq_mul, mul_comm (ψ _)] using
          (ψ.integrable_smul ((hT l).continuousOn_mul hρ Ω.isOpen.isLocallyClosed)).integrableOn
      have hiK : IntegrableOn (fun z ↦ ρ z * K l z * ψ z) (Ω : Set Plane) volume := by
        simpa only [smul_eq_mul, mul_comm (ψ _)] using
          (ψ.integrable_smul ((hK l).continuousOn_mul hρ Ω.isOpen.isLocallyClosed)).integrableOn
      obtain ⟨_, hraw, hconn, hdivTest⟩ := hdiv l ψ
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
      calc
        _ = -(∫ z in (Ω : Set Plane), ρ z * ∑ i : Fin 2,
              (C z (e l)) i * fderiv ℝ (ψ : Plane → ℝ) z (e i)) -
            ∫ z in (Ω : Set Plane), ρ z *
              (∑ i : Fin 2, (C z (endomorphismConnectionCoordinate g p z
                (e i) (e l))) i) * ψ z := hdivTest
        _ = -(∫ z in (Ω : Set Plane), ∑ i : Fin 2,
              (C z (e l)) i * fderiv ℝ (φ : Plane → ℝ) z (e i)) +
            ∫ z in (Ω : Set Plane), ρ z * K l z * ψ z := by linarith [hcombine]
        _ = (∫ z in (Ω : Set Plane), ρ z * T l z * ψ z) +
            ∫ z in (Ω : Set Plane), ρ z * K l z * ψ z := by rw [htrace]
        _ = _ := by
          rw [← integral_add hiT hiK]
          apply integral_congr_ae
          exact ae_of_all _ fun z ↦ by simp only [Pi.add_apply]; ring
    filter_upwards [heq, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
    exact (mul_left_cancel₀ ((metricDensity_pos_and_contDiffOn g p).1 z (hΩ hzΩ)).ne' hz).symm
  filter_upwards [ae_all_iff.mpr hcov, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
  have htrace (l : Fin 2) :
      (∑ i : Fin 2,
        (H z (e i) (e l) + endomorphismConnectionCoordinate g p z (e i) (C z (e l)) -
          C z (endomorphismConnectionCoordinate g p z (e i) (e l))) i) = B l z := by
    rw [← hz l]
    simp only [T, K, PiLp.sub_apply, PiLp.add_apply, Fin.sum_univ_two]
    ring
  have hraise : coordinateMetricInverse g p z *ᵥ (fun l ↦ B l z) = fun k ↦ (D z) k := by
    change coordinateMetricInverse g p z *ᵥ
      ((Matrix.of (fun l k : Fin 2 ↦ metricComponent g p l k z)) *ᵥ (fun k ↦ (D z) k)) = _
    rw [Matrix.mulVec_mulVec, coordinateMetricInverse_mul_metric g p (hΩ hzΩ), Matrix.one_mulVec]
  rw [canonicalEndomorphismDivergence]
  change (∑ k : Fin 2, (∑ l : Fin 2, coordinateMetricInverse g p z k l *
    (∑ i : Fin 2, (H z (e i) (e l) +
      endomorphismConnectionCoordinate g p z (e i) (C z (e l)) -
      C z (endomorphismConnectionCoordinate g p z (e i) (e l))) i)) • e k) = D z
  simp_rw [htrace]
  change (∑ k : Fin 2, (coordinateMetricInverse g p z *ᵥ (fun l ↦ B l z)) k • e k) = D z
  rw [hraise]
  simpa only [e, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (D z)

end CriticalPoint
