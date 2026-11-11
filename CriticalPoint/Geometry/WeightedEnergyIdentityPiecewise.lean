module

public import CriticalPoint.Geometry.WeightedEnergyIdentity
import CriticalPoint.Analysis.PiecewiseC1Approximation
import CriticalPoint.Geometry.WeightedEnergyIntegrability
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The weighted energy identity for continuous piecewise C1 weights

For a Morse eigenfunction on a compact Hausdorff smooth Borel surface, the
weighted critical-point identity holds for every signed weight admitting finitely
many nondegenerate closed C1 interval pieces whose union contains a neighborhood
of the energy range. This is the continuous piecewise C1 hypothesis near the
compact range; no global regularity of the weight is needed. The conclusion also
proves integrability of both weighted terms. The smooth metric, Levi-Civita
operators, determinant-sign index, Riemannian volume and the factor `4π` are the
same as in `integral_weighted_energy_identity`.

Apply `exists_contDiff_approximation_piecewiseC1` on the compact energy range.
Its globally smooth weights and derivatives are uniformly bounded there and
converge at every energy value, including the partition endpoints, to the weight
and its totalized derivative. The integrable energy-gradient quotient and the
absolute curvature dominate the two integral sequences. Dominated convergence
passes the smooth identity to the limit, while finiteness of the Morse critical
set and `E(p) = lam * u(p)^2` give convergence of the critical-value sum. This
argument needs no transport of scalar almost-everywhere derivative convergence
through the energy map.

Source: Gu–Yau, `critical-points.pdf`, Proposition 2.2, Eq. (2.6), pp. 3–4.
As with the smooth identity, the spectral parameter may be any real number;
in particular the result includes the source's positive-eigenvalue case without
requiring a regular zero value, orientation or connectedness.
-/

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- Gu–Yau's weighted energy identity for continuous piecewise C1 weights near
the compact energy range, together with integrability of both weighted terms.
The interval witness permits corners; `deriv F` is the totalized derivative. -/
public theorem integral_weighted_energy_identity_piecewise
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI _piecewiseMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsEigenfunction u lam)
    (hm : letI _piecewiseMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsMorse u)
    (F : ℝ → ℝ)
    (hF : letI _piecewiseMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∃ P : Finset (ℝ × ℝ),
        (∀ p ∈ P, p.1 < p.2 ∧ ContDiffOn ℝ 1 F (Icc p.1 p.2)) ∧
        Set.range (fun x : M ↦ energy lam (u x) (gradient u x)) ⊆
          interior (⋃ p ∈ P, Icc p.1 p.2)) :
    letI _piecewiseMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    let S : Finset M := (criticalSet_finite_of_isMorse u hm).toFinset
    Integrable (fun x ↦ deriv F (E x) *
      (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2)) (riemannianVolume g) ∧
    Integrable (fun x ↦ gaussianCurvature x * F (E x)) (riemannianVolume g) ∧
    (∫ x, deriv F (E x) * (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2)
        ∂riemannianVolume g) =
      4 * Real.pi * (∑ p ∈ S,
        (LinearMap.det (hessian u p).toLinearMap / |LinearMap.det (hessian u p).toLinearMap|) *
          F (lam * (u p) ^ 2)) -
      2 * ∫ x, gaussianCurvature x * F (E x) ∂riemannianVolume g := by
  classical
  let _piecewiseMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let Q : M → ℝ := fun x ↦ ‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2
  let S : Finset M := (criticalSet_finite_of_isMorse u hm).toFinset
  have hE : Continuous E := (energy_contMDiff u hu.1 lam).continuous
  obtain ⟨P, hP, hcover⟩ := hF
  obtain ⟨f, B, _hB, hf, hb, hv, hd⟩ :=
    exists_contDiff_approximation_piecewiseC1 F (Set.range E) (isCompact_range hE) P hP hcover
  have hQ : Integrable Q (riemannianVolume g) := by
    simpa only [one_mul] using integrable_weighted_energyGradient_quotient
      g u hu.1 lam (fun _ ↦ 1) continuous_const
  have hKc : Continuous (fun x : M ↦ gaussianCurvature x) :=
    gaussianCurvature_contMDiff.continuous
  have hK : Integrable (fun x : M ↦ gaussianCurvature x) (riemannianVolume g) :=
    hKc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfc (n : ℕ) : Continuous (fun x : M ↦ f n (E x)) :=
    (hf n).continuous.comp hE
  have hdc (n : ℕ) : Continuous (fun x : M ↦ deriv (f n) (E x)) :=
    ((hf n).continuous_deriv (by simp)).comp hE
  have hQmeas (n : ℕ) : AEStronglyMeasurable
      (fun x ↦ deriv (f n) (E x) * Q x) (riemannianVolume g) :=
    (hdc n).measurable.aestronglyMeasurable.mul hQ.aestronglyMeasurable
  have hQbound (n : ℕ) (x : M) :
      ‖deriv (f n) (E x) * Q x‖ ≤ B * ‖Q x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb n (E x) (mem_range_self x)).2 (norm_nonneg _)
  have hQlim (x : M) : Tendsto (fun n ↦ deriv (f n) (E x) * Q x)
      atTop (𝓝 (deriv F (E x) * Q x)) :=
    (hd (E x) (mem_range_self x)).mul_const (Q x)
  have hQi : Integrable (fun x ↦ deriv F (E x) * Q x) (riemannianVolume g) := by
    apply (hQ.norm.const_mul B).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop hQmeas (Eventually.of_forall hQlim))
    exact Eventually.of_forall fun x ↦ le_of_tendsto (hQlim x).norm
      (Eventually.of_forall fun n ↦ hQbound n x)
  have hQint : Tendsto (fun n ↦ ∫ x, deriv (f n) (E x) * Q x ∂riemannianVolume g)
      atTop (𝓝 (∫ x, deriv F (E x) * Q x ∂riemannianVolume g)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ B * ‖Q x‖) hQmeas
      (hQ.norm.const_mul B) (fun n ↦ Eventually.of_forall (hQbound n))
      (Eventually.of_forall hQlim)
  have hKmeas (n : ℕ) : AEStronglyMeasurable
      (fun x : M ↦ gaussianCurvature x * f n (E x)) (riemannianVolume g) :=
    (hKc.mul (hfc n)).measurable.aestronglyMeasurable
  have hKbound (n : ℕ) (x : M) :
      ‖gaussianCurvature x * f n (E x)‖ ≤ ‖gaussianCurvature x‖ * B := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb n (E x) (mem_range_self x)).1 (norm_nonneg _)
  have hKlim (x : M) : Tendsto (fun n ↦ gaussianCurvature x * f n (E x))
      atTop (𝓝 (gaussianCurvature x * F (E x))) :=
    (hv (E x) (mem_range_self x)).const_mul (gaussianCurvature x)
  have hKi : Integrable (fun x : M ↦ gaussianCurvature x * F (E x))
      (riemannianVolume g) := by
    apply (hK.norm.mul_const B).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop hKmeas (Eventually.of_forall hKlim))
    exact Eventually.of_forall fun x ↦ le_of_tendsto (hKlim x).norm
      (Eventually.of_forall fun n ↦ hKbound n x)
  have hKint : Tendsto
      (fun n ↦ ∫ x, gaussianCurvature x * f n (E x) ∂riemannianVolume g)
      atTop (𝓝 (∫ x, gaussianCurvature x * F (E x) ∂riemannianVolume g)) :=
    tendsto_integral_of_dominated_convergence (fun x : M ↦ ‖gaussianCurvature x‖ * B)
      hKmeas (hK.norm.mul_const B) (fun n ↦ Eventually.of_forall (hKbound n))
      (Eventually.of_forall hKlim)
  have hcritical (p : M) (hp : p ∈ S) : lam * (u p) ^ 2 = E p := by
    have hp' : p ∈ criticalSet u := (Set.Finite.mem_toFinset _).mp hp
    have hg := (gradient_eq_zero_iff u p).mpr hp'
    simp only [E, energy, hg, norm_zero, zero_pow two_ne_zero, zero_add]
  have hsum : Tendsto (fun n ↦ ∑ p ∈ S,
      (LinearMap.det (hessian u p).toLinearMap / |LinearMap.det (hessian u p).toLinearMap|) *
        f n (lam * (u p) ^ 2)) atTop
      (𝓝 (∑ p ∈ S,
        (LinearMap.det (hessian u p).toLinearMap / |LinearMap.det (hessian u p).toLinearMap|) *
          F (lam * (u p) ^ 2))) := by
    apply tendsto_finsetSum
    intro p hp
    rw [hcritical p hp]
    exact (hv (E p) (mem_range_self p)).const_mul _
  refine ⟨hQi, hKi, ?_⟩
  have hid (n : ℕ) := integral_weighted_energy_identity g u lam hu hm (f n)
    (fun x ↦ (hf n).contDiffAt)
  exact tendsto_nhds_unique hQint
    (((hsum.const_mul (4 * Real.pi)).sub (hKint.const_mul 2)).congr (fun n ↦ (hid n).symm))

end CriticalPoint
