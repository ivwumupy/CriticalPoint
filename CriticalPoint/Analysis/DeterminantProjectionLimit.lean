module

public import CriticalPoint.Algebra.SurfaceHessian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Matrix and integral steps in Proposition 4.3 and Appendix A.3. -/

public section
open Matrix MeasureTheory Set Filter
open scoped Topology
namespace CriticalPoint

/-- Trace one and the vanishing determinant of the weighted complement
recover the projection equation in any local frame. -/
theorem projection_of_weighted_complement_det {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {c : ℝ} (hc : c ≠ 0) (ht : Q.trace = 1) (hd : (c • (1 - Q)).det = 0) :
    Q * Q = Q := by
  have hd' : (1 - Q).det = 0 := by
    simpa [Matrix.det_smul, hc] using hd
  have hdQ : Q.det = 0 := by
    simp [Matrix.det_fin_two] at hd' ⊢
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at ht
    linarith [show (1 - Q 0 0) * (1 - Q 1 1) =
      1 - Q 0 0 - Q 1 1 + Q 0 0 * Q 1 1 by ring]
  simpa [ht, hdQ, sub_eq_zero] using cayley_hamilton_fin_two Q

/-- For orthogonal projections of trace one, the squared Frobenius distance
is the linear test of the complementary projection used in (4.2). -/
theorem frobeniusSq_sub_projections (P Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hp : P.IsSymm) (hq : Q.IsSymm) (hP : P * P = P) (hQ : Q * Q = Q)
    (htP : P.trace = 1) (htQ : Q.trace = 1) :
    frobeniusSq (P - Q) = 2 * ((1 - P) * Q).trace := by
  have hsq (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) :
      frobeniusSq A = (A * A).trace := by
    simp only [frobeniusSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show A 1 0 = A 0 1 from congrFun (congrFun hA 0) 1]
    ring
  rw [hsq _ (hp.sub hq), Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    hP, hQ, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.trace_sub, htP, htQ, Matrix.trace_mul_comm Q P]
  ring

/-- Decomposition in the proof of A.13, with H the Hessian of the Dirichlet
potential and R the trace-free remainder. -/
theorem determinant_of_tracefree_remainder
    (R H : Matrix (Fin 2) (Fin 2) ℝ) (hR : R.IsSymm) (hH : H.IsSymm) (ht : R.trace = 0) :
    2 * (R - H + H.trace • 1).det =
      2 * H.det + 2 * (R * H).trace - frobeniusSq R := by
  have hr := congrFun (congrFun hR 0) 1
  have hh := congrFun (congrFun hH 0) 1
  change R 1 0 = R 0 1 at hr
  change H 1 0 = H 0 1 at hh
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at ht
  simp [frobeniusSq, Matrix.det_fin_two, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, hr, hh, show R 1 1 = -R 0 0 by linarith]
  ring

/-- Removing the weight in the squared projection error. For every tolerance
the small-weight set must eventually have small volume at some fixed cutoff. -/
theorem integral_tendsto_zero_of_weighted_error
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (w d : ℕ → α → ℝ) (B : ℝ) (hB : 0 < B)
    (hw : ∀ j, Measurable (w j)) (hw0 : ∀ j, 0 ≤ᵐ[μ] w j)
    (hd : ∀ j, Integrable (d j) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, 0 ≤ d j x ∧ d j x ≤ B)
    (hwd : ∀ j, Integrable (fun x ↦ w j x * d j x) μ)
    (hlim : Tendsto (fun j ↦ ∫ x, w j x * d j x ∂μ) atTop (𝓝 0))
    (hsmall : ∀ η > 0, ∃ δ > 0, ∀ᶠ j in atTop, μ.real {x | w j x < δ} < η) :
    Tendsto (fun j ↦ ∫ x, d j x ∂μ) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := hsmall (ε / (2 * B)) (by positivity)
  filter_upwards [hs, hlim.eventually (gt_mem_nhds (show 0 < δ * ε / 2 by positivity))]
    with j hvol havg
  let S := {x | w j x < δ}
  have hS : MeasurableSet S := measurableSet_lt (hw j) measurable_const
  have hpoint : d j ≤ᵐ[μ] (fun x ↦ δ⁻¹ * (w j x * d j x) + S.indicator (fun _ ↦ B) x) := by
    filter_upwards [hb j, hw0 j] with x hx hwx
    have hd0 := hx.1
    change 0 ≤ w j x at hwx
    by_cases h : x ∈ S
    · simp only [indicator_of_mem h]
      exact hx.2.trans (le_add_of_nonneg_left (by positivity))
    · simp only [indicator_of_notMem h, add_zero]
      have hge : δ ≤ w j x := le_of_not_gt h
      calc d j x = δ⁻¹ * (δ * d j x) := by field_simp
           _ ≤ _ := by gcongr
  have hi := integral_mono_ae (hd j)
    (((hwd j).const_mul δ⁻¹).add ((integrable_const B).indicator hS)) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add ((hwd j).const_mul _) ((integrable_const B).indicator hS),
    integral_const_mul, integral_indicator hS, setIntegral_const, smul_eq_mul] at hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg_of_ae ((hb j).mono fun _ h ↦ h.1))]
  have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * B)).mp hvol
  change (∫ x, w j x * d j x ∂μ) < δ * ε / 2 at havg
  have h2 : δ⁻¹ * (∫ x, w j x * d j x ∂μ) < ε / 2 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hδ]
    linarith
  change μ.real S * (2 * B) < ε at h1
  linarith

end CriticalPoint
