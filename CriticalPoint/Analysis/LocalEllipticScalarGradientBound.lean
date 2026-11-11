module

public import CriticalPoint.Analysis.LocalEllipticScalarW13Bound
public import CriticalPoint.Analysis.LocalEllipticScalarHessianBound
public import CriticalPoint.Analysis.LocalEllipticGradientFromHessian
import Mathlib.Tactic

/-!
Interior pointwise gradient control for a smooth scalar solution of a coercive
divergence-form equation on nested balls in a real Hilbert plane. The estimate
uses the supplied Hilbert and measurable structures, their native volume, and
the actual Riesz gradient. For a fixed smooth coefficient, a positive constant
is chosen before the solution and forcing. Its right-hand side is the outer L3
norm of the forcing plus the outer L2 norms of the solution and gradient.

Choose an intermediate ball. Finite outer volume controls the L2 forcing norm
by its L3 norm. The quantitative scalar W1,3 and actual-Hessian estimates then
supply the intermediate L3 solution and gradient bounds and the L2 Hessian bound.
Restrict the original compact-test weak equation to that ball and apply
`local_elliptic_gradient_bound_of_hessian`. That result supplies the cutoff,
weak-to-pointwise conversion, original coefficient derivative term, and native
volume-preserving transfer of the frozen estimate for nonsymmetric coefficients.
Combining the three fixed constants eliminates all intermediate norms.

This is the local p′ = 3 scalar input for the elliptic and Sobolev steps in
Gu–Yau, `critical-points.pdf`, Theorem 3.6, p. 11. It is used by the planar system
estimate; the broader tensor and all-exponent conclusions require their own
assemblies.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

@[expose] public noncomputable section
namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private abbrev normp {V : Type*} [NormedAddCommGroup V]
    (f : E → V) (p : ℝ≥0∞) (μ : Measure E) : ℝ := (eLpNorm f p μ).toReal

private theorem restrict_weak_equation {U V : TopologicalSpace.Opens E}
    {X : E → E} {f : E → ℝ} (hVU : (V : Set E) ⊆ (U : Set E))
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, inner ℝ (X x)
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x in U, f x * ψ x) :
    ∀ ψ : TestFunction V ℝ ⊤,
      (∫ x in V, inner ℝ (X x)
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x in V, f x * ψ x := by
  intro ψ
  let ψ₀ : TestFunction U ℝ ⊤ :=
    ⟨(ψ : E → ℝ), ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hVU⟩
  have ht := hweak ψ₀
  have hz (x : E) (hx : x ∉ (V : Set E)) : ψ x = 0 ∧ fderiv ℝ (ψ : E → ℝ) x = 0 := by
    have hs : x ∉ tsupport (ψ : E → ℝ) := fun hm ↦ hx (ψ.tsupport_subset hm)
    exact ⟨image_eq_zero_of_notMem_tsupport hs, fderiv_of_notMem_tsupport ℝ hs⟩
  have hp (W : Set E) (hVW : (V : Set E) ⊆ W) :
      (∫ x in W, inner ℝ (X x)
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
      ∫ x, inner ℝ (X x) ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x)) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hz x (fun hm ↦ hx (hVW hm))).2, map_zero, inner_zero_right]
  have hq (W : Set E) (hVW : (V : Set E) ⊆ W) :
      (∫ x in W, f x * ψ x) = ∫ x, f x * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hz x (fun hm ↦ hx (hVW hm))).1, mul_zero]
  change (∫ x in U, inner ℝ (X x)
    ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) = ∫ x in U, f x * ψ x at ht
  rw [hp U hVU, hq U hVU] at ht
  rw [hp V Subset.rfl, hq V Subset.rfl]
  exact ht


omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem normp_mono_measure {V : Type*} [NormedAddCommGroup V]
    {μ ν : Measure E} {p : ℝ≥0∞} {f : E → V}
    (hf : MemLp f p μ) (hm : ν ≤ μ) : normp f p ν ≤ normp f p μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hm)

private theorem normp_two_le_three {a : E} {R : ℝ} {f : E → ℝ}
    (hf : MemLp f 3 (volume.restrict (Metric.ball a R))) :
    normp f 2 (volume.restrict (Metric.ball a R)) ≤
      ((volume (Metric.ball a R)) ^ (1 / 6 : ℝ)).toReal *
        normp f 3 (volume.restrict (Metric.ball a R)) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 3)
    (by norm_num) hf.aestronglyMeasurable
  have he : 1 / (2 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal = (1 / 6 : ℝ) := by norm_num
  rw [Measure.restrict_apply_univ, he] at h
  have hn : eLpNorm f 3 (volume.restrict (Metric.ball a R)) *
      (volume (Metric.ball a R)) ^ (1 / 6 : ℝ) ≠ (∞ : ℝ≥0∞) := by
    apply ENNReal.mul_ne_top hf.eLpNorm_ne_top
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_ball_lt_top.ne).ne
  exact (ENNReal.toReal_mono hn h).trans_eq (by rw [ENNReal.toReal_mul, mul_comm])

/-- The original weak scalar equation gives a uniform interior pointwise bound
for the actual gradient from outer L3 forcing and L2 solution and gradient data. -/
theorem local_elliptic_scalar_gradient_bound
    (hdim : Module.finrank ℝ E = 2)
    {a : E} {r R c : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    {A : E → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A (Metric.ball a R))
    (hAc : ∀ x ∈ Metric.ball a R, ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u f : E → ℝ}, ContDiffOn ℝ ∞ u (Metric.ball a R) →
        ContDiffOn ℝ ∞ f (Metric.ball a R) →
        MemLp u 2 (volume.restrict (Metric.ball a R)) →
        MemLp (_root_.gradient u) 2 (volume.restrict (Metric.ball a R)) →
        MemLp f 3 (volume.restrict (Metric.ball a R)) →
        (∀ ψ : TestFunction ⟨Metric.ball a R, Metric.isOpen_ball⟩ ℝ ⊤,
          (∫ x in Metric.ball a R, inner ℝ (A x (_root_.gradient u x))
            (_root_.gradient (ψ : E → ℝ) x)) = ∫ x in Metric.ball a R, f x * ψ x) →
        ∀ x ∈ Metric.ball a r, ‖_root_.gradient u x‖ ≤
          C * ((eLpNorm f 3 (volume.restrict (Metric.ball a R))).toReal +
            (eLpNorm u 2 (volume.restrict (Metric.ball a R))).toReal +
            (eLpNorm (_root_.gradient u) 2 (volume.restrict (Metric.ball a R))).toReal) := by
  let s := (r + R) / 2
  have hrs : r < s := by dsimp only [s]; linarith
  have hsR : s < R := by dsimp only [s]; linarith
  have hs : 0 < s := hr.trans hrs
  have hsU : Metric.ball a s ⊆ Metric.ball a R := Metric.ball_subset_ball hsR.le
  have hm : volume.restrict (Metric.ball a s) ≤ volume.restrict (Metric.ball a R) :=
    Measure.restrict_mono hsU le_rfl
  obtain ⟨CW, hCW, hW⟩ := local_elliptic_scalar_W13_bound hdim hs hsR hc hA hAc
  obtain ⟨CH, hCH, hH⟩ := local_elliptic_scalar_hessian_bound hs hsR hc hA hAc
  obtain ⟨CL, hCL, hL⟩ := local_elliptic_gradient_bound_of_hessian hdim hr hrs hc (hA.mono hsU)
    (fun x hx ↦ hAc x (hsU hx))
  let Q := ((volume (Metric.ball a R)) ^ (1 / 6 : ℝ)).toReal
  let B := Q + 1
  let T := 1 + (CW + CH) * B
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  have hB : 0 < B := by dsimp only [B]; positivity
  have hT : 0 < T := by dsimp only [T]; positivity
  refine ⟨CL * T, mul_pos hCL hT, ?_⟩
  intro u f hus hfs hu hG hf hweak
  let μ := volume.restrict (Metric.ball a R)
  let ν := volume.restrict (Metric.ball a s)
  let N := normp f 3 μ + normp u 2 μ + normp (_root_.gradient u) 2 μ
  have hN : 0 ≤ N := by dsimp only [N, normp]; positivity
  let scalarGradientFiniteMeasure : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hf₂ : MemLp f 2 μ := hf.mono_exponent (by norm_num)
  have hfN : normp f 3 μ ≤ N := by
    dsimp only [N, normp]
    linarith [ENNReal.toReal_nonneg (a := eLpNorm u 2 μ),
      ENNReal.toReal_nonneg (a := eLpNorm (_root_.gradient u) 2 μ)]
  have hbase : normp u 2 μ + normp (_root_.gradient u) 2 μ ≤ N := by
    dsimp only [N, normp]
    linarith [ENNReal.toReal_nonneg (a := eLpNorm f 3 μ)]
  have hdata : normp f 2 μ + normp u 2 μ + normp (_root_.gradient u) 2 μ ≤ B * N := by
    have hcompare : normp f 2 μ ≤ Q * normp f 3 μ := normp_two_le_three hf
    have hf2N := hcompare.trans (mul_le_mul_of_nonneg_left hfN hQ)
    dsimp only [B]
    nlinarith
  obtain ⟨hu₃, hG₃, hWnorm⟩ := hW hus hfs hu hG hf₂ hweak
  obtain ⟨hDG, hHnorm⟩ := hH hus hu hG hf₂ hweak
  have hWbound : normp u 3 ν + normp (_root_.gradient u) 3 ν ≤ CW * B * N :=
    hWnorm.trans ((mul_le_mul_of_nonneg_left hdata hCW.le).trans_eq (by ring))
  have hHbound : normp (fderiv ℝ (_root_.gradient u)) 2 ν ≤ CH * B * N :=
    hHnorm.trans ((mul_le_mul_of_nonneg_left hdata hCH.le).trans_eq (by ring))
  have hfν : normp f 3 ν ≤ N := (normp_mono_measure hf hm).trans hfN
  have hweakν := restrict_weak_equation (U := ⟨Metric.ball a R, Metric.isOpen_ball⟩)
    (V := ⟨Metric.ball a s, Metric.isOpen_ball⟩) hsU hweak
  have hinner := hL (hus.mono hsU) (hfs.mono hsU) hu₃ hG₃ (hf.mono_measure hm) hDG hweakν
  intro x hx
  apply (hinner x hx).trans
  change CL * (normp f 3 ν + normp u 3 ν + normp (_root_.gradient u) 3 ν +
    normp (fderiv ℝ (_root_.gradient u)) 2 ν) ≤ CL * T * N
  calc
    _ ≤ CL * (N + CW * B * N + CH * B * N) := by
      apply mul_le_mul_of_nonneg_left _ hCL.le
      linarith
    _ = _ := by dsimp only [T]; ring

end CriticalPoint
