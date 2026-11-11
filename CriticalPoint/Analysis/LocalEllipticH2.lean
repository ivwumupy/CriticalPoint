module

public import CriticalPoint.Analysis.EllipticDifferenceEstimate
public import CriticalPoint.Analysis.WeakGradientCutoffBounds
public import CriticalPoint.Analysis.L2VectorDifferenceDerivative
public import CriticalPoint.Analysis.SmoothBallCutoff
import Mathlib.Tactic

/-!
# Genuine quantitative interior H2 gain for elliptic weak equations

Original local L2 scalar, weak-gradient, and source data satisfying native weak
identities for a uniformly elliptic divergence equation yield an actual local
L2 Hessian. The conclusion is a measurable field of continuous linear operators
whose pairings give every directional weak derivative of the original gradient.
Its explicit bound retains the original scalar/gradient/source L2 norms, the
ellipticity and coefficient operator/first-derivative bounds, and the cutoff
bounds and geometric shift margin. No H2 regularity, quotient estimate, smooth
approximation, test-admissibility, or limit premise is assumed.

An outer smooth compact cutoff produces a genuine global compact L1/L2 weak
pair, with bounds from the original restricted-domain data and equality on the
inner open set. The original weak PDE restricts to that set. The actual elliptic
difference estimate constructs and tests the squared-cutoff quotient, yielding
uniform genuine L2 gradient quotients. Actual vector L2 derivative extraction
produces the Hessian field; equality of the localized and original gradients
identifies the final directional integration-by-parts identities.

The ball endpoint chooses both cutoffs internally using the actual universal
smooth ball cutoff theorem. A positive constant K is chosen before every center,
radius, coefficient, and original datum. For inner/outer radii 0 < r < R, both
cutoff derivatives are bounded by B = 4 K / (R - r), and the actual translation
margin is (R - r) / 8. Its Hessian bound uses only c, L, D, this explicit B, and
the original L2 norms through g = ‖G‖₂ + B ‖u‖₂ and z = ‖f‖₂. No cutoff,
shift geometry, or finite-difference estimate is supplied by the consumer.

This is the standard local difference-quotient proof of elliptic H2 regularity,
used for the genuine surface elliptic regularity and local isothermal-coordinate
construction behind Gu–Yau, `critical-points.pdf`, Theorem 1.2. The quantitative
cutoff interface makes all coefficient and geometric dependencies explicit.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CriticalPoint


private theorem restrict_elliptic_weak_equation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U₀ U : TopologicalSpace.Opens E}
    {G G₁ : E → E} {f f₁ : E → ℝ} {A : E → (E →L[ℝ] E)}
    (hUU₀ : (U : Set E) ⊆ (U₀ : Set E))
    (hG : ∀ x ∈ (U : Set E), G₁ x = G x)
    (hf : ∀ x ∈ (U : Set E), f₁ x = f x)
    (hweak : ∀ ψ : TestFunction U₀ ℝ ⊤,
      (∫ x in U₀, inner ℝ (A x (G x))
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x in U₀, f x * ψ x) :
    ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, inner ℝ (A x (G₁ x))
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x in U, f₁ x * ψ x := by
  intro ψ
  let ψ₀ : TestFunction U₀ ℝ ⊤ :=
    ⟨(ψ : E → ℝ), ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hUU₀⟩
  have htest := hweak ψ₀
  have hz (x : E) (hx : x ∉ (U : Set E)) : ψ x = 0 ∧ fderiv ℝ (ψ : E → ℝ) x = 0 := by
    have hs : x ∉ tsupport (ψ : E → ℝ) := fun hm ↦ hx (ψ.tsupport_subset hm)
    exact ⟨image_eq_zero_of_notMem_tsupport hs, fderiv_of_notMem_tsupport ℝ hs⟩
  have he₁ : (∫ x in U₀, inner ℝ (A x (G x))
      ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
      ∫ x, inner ℝ (A x (G x))
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x)) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hd := (hz x (fun hm ↦ hx (hUU₀ hm))).2
    rw [hd, map_zero, inner_zero_right]
  have he₂ : (∫ x in U₀, f x * ψ x) = ∫ x, f x * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hz x (fun hm ↦ hx (hUU₀ hm))).1, mul_zero]
  change (∫ x in U₀, inner ℝ (A x (G x))
      ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
        ∫ x in U₀, f x * ψ x at htest
  rw [he₁, he₂] at htest
  have he₃ : (∫ x in U, inner ℝ (A x (G₁ x))
      ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
      ∫ x, inner ℝ (A x (G x))
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x)) := by
    have heq : (∫ x in U, inner ℝ (A x (G₁ x))
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
        ∫ x in U, inner ℝ (A x (G x))
          ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
      rw [hG x hx]
    rw [heq]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hz x hx).2, map_zero, inner_zero_right]
  have he₄ : (∫ x in U, f₁ x * ψ x) = ∫ x, f x * ψ x := by
    have heq : (∫ x in U, f₁ x * ψ x) = ∫ x in U, f x * ψ x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
      rw [hf x hx]
    rw [heq]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hz x hx).1, mul_zero]
  rw [he₃, he₄]
  exact htest

private theorem elliptic_constant_mono
    {c L D B g g' z : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hg : 0 ≤ g) (hz : 0 ≤ z) (hgg' : g ≤ g') :
    Real.sqrt ((L * (2 * B * g) + D * g + z) ^ 2 / c ^ 2 +
      2 * ((D * g + z) * (2 * B * g)) / c) ≤
    Real.sqrt ((L * (2 * B * g') + D * g' + z) ^ 2 / c ^ 2 +
      2 * ((D * g' + z) * (2 * B * g')) / c) := by
  have hg' : 0 ≤ g' := hg.trans hgg'
  apply Real.sqrt_le_sqrt
  gcongr

/-- Genuine quantitative interior H2 gain from original local weak elliptic data. -/
theorem local_elliptic_H2_gain
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U₀ U V Ω : TopologicalSpace.Opens E}
    {u f : E → ℝ} {G : E → E} {A : E → (E →L[ℝ] E)}
    (hu : MemLp u 2 (volume.restrict U₀)) (hG : MemLp G 2 (volume.restrict U₀))
    (hf : MemLp f 2 (volume.restrict U₀))
    (hgrad : ∀ (v : E) (ψ : TestFunction U₀ ℝ ⊤),
      (∫ x in U₀, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U₀, inner ℝ (G x) v * ψ x))
    (hweak : ∀ ψ : TestFunction U₀ ℝ ⊤,
      (∫ x in U₀, inner ℝ (A x (G x))
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x in U₀, f x * ψ x)
    (hA : ContDiffOn ℝ 1 A U) (hU : Convex ℝ (U : Set E))
    (η : E → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηU₀ : tsupport η ⊆ (U₀ : Set E)) (hηU : ∀ x ∈ (U : Set E), η x = 1)
    {Cη Cd : ℝ} (hηnorm : ∀ x, ‖η x‖ ≤ Cη) (hηD : ∀ x, ‖fderiv ℝ η x‖ ≤ Cd)
    (χ : E → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχV : tsupport χ ⊆ (V : Set E)) (hχ1 : ∀ x, |χ x| ≤ 1)
    (hχΩ : ∀ x ∈ (Ω : Set E), χ x = 1)
    {c L D B ε : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hD : 0 ≤ D) (hB : 0 ≤ B) (hε : 0 < ε)
    (hχD : ∀ x, ‖fderiv ℝ χ x‖ ≤ B)
    (hVU : (V : Set E) ⊆ (U : Set E))
    (hshift : ∀ (v : E), ‖v‖ = 1 → ∀ t : ℝ, 0 < t → t < ε →
      ∀ x ∈ (V : Set E), x + t • v ∈ (U : Set E))
    (hAop : ∀ x ∈ (U : Set E), ‖A x‖ ≤ L)
    (hAc : ∀ x ∈ (U : Set E), ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v)
    (hAD : ∀ x ∈ (U : Set E), ‖fderiv ℝ A x‖ ≤ D) :
    let g := Cη * ‖hG.toLp G‖ + Cd * ‖hu.toLp u‖
    let z := ‖hf.toLp f‖
    let C := Real.sqrt ((L * (2 * B * g) + D * g + z) ^ 2 / c ^ 2 +
      2 * ((D * g + z) * (2 * B * g)) / c)
    ∃ H : E → (E →L[ℝ] E), MemLp H 2 (volume.restrict Ω) ∧
      eLpNorm H 2 (volume.restrict Ω) ≤ ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ 2 * C) ∧
      ∀ (v w : E) (ψ : TestFunction Ω ℝ ⊤),
        (∫ x in Ω, inner ℝ (G x) w * fderiv ℝ (ψ : E → ℝ) x v) =
          -(∫ x in Ω, inner ℝ (H x v) w * ψ x) := by
  dsimp only
  let u₁ : E → ℝ := fun x ↦ η x * u x
  let G₁ : E → E := fun x ↦ η x • G x + u x •
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ η x)
  obtain ⟨hu₁, hG₁, _hIu₁, hIG₁, hus₁, hGs₁, _hunorm₁, hGnorm₁, heq₁, hgrad₁⟩ :=
    compact_cutoff_weak_gradient_bounds hu hG hgrad η hη hηc hηU₀ hηU hηnorm hηD
  have hCη : 0 ≤ Cη := (norm_nonneg (η (0 : E))).trans (hηnorm 0)
  have hCd : 0 ≤ Cd := (norm_nonneg (fderiv ℝ η (0 : E))).trans (hηD 0)
  have hGnorm : ‖hG₁.toLp G₁‖ ≤ Cη * ‖hG.toLp G‖ + Cd * ‖hu.toLp u‖ := by
    have hcG : ENNReal.ofReal Cη * eLpNorm G 2 (volume.restrict U₀) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top
    have hcu : ENNReal.ofReal Cd * eLpNorm u 2 (volume.restrict U₀) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_ne_top
    have hb := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hcG, hcu⟩) hGnorm₁
    simpa only [Lp.norm_toLp, ENNReal.toReal_add hcG hcu, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hCη, ENNReal.toReal_ofReal hCd] using hb
  have hUU₀ : (U : Set E) ⊆ (U₀ : Set E) := by
    intro x hx
    apply hηU₀
    apply subset_tsupport η
    change η x ≠ 0
    rw [hηU x hx]
    norm_num
  let f₁ : E → ℝ := (U₀ : Set E).indicator f
  have hf₁ : MemLp f₁ 2 volume :=
    (memLp_indicator_iff_restrict U₀.isOpen.measurableSet.nullMeasurableSet).mpr hf
  have hfnorm : ‖hf₁.toLp f₁‖ = ‖hf.toLp f‖ := by
    simp only [Lp.norm_toLp, f₁,
      eLpNorm_indicator_eq_eLpNorm_restrict U₀.isOpen.measurableSet.nullMeasurableSet]
  have hweak₁ := restrict_elliptic_weak_equation (G₁ := G₁) (f₁ := f₁) hUU₀ (fun x hx ↦ (heq₁ x hx).2)
    (fun x hx ↦ by simp only [f₁, Set.indicator_of_mem (hUU₀ hx)]) hweak
  have hquot := eLpNorm_gradient_difference_le_of_elliptic_weak_equation hηc hu₁ hG₁ hf₁
    hus₁ hGs₁ hgrad₁ hweak₁ hA hU χ hχ hχc hχV hχ1 hχΩ hc hL hD hB hχD
    hVU hshift hAop hAc hAD
  let g := Cη * ‖hG.toLp G‖ + Cd * ‖hu.toLp u‖
  let z := ‖hf.toLp f‖
  let C := Real.sqrt ((L * (2 * B * g) + D * g + z) ^ 2 / c ^ 2 +
    2 * ((D * g + z) * (2 * B * g)) / c)
  have hquot' : ∀ (v : E), ‖v‖ = 1 → ∀ t : ℝ, 0 < t → t < ε →
      eLpNorm (fun x ↦ t⁻¹ • (G₁ (x + t • v) - G₁ x)) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal C := by
    intro v hv t ht htε
    apply (hquot v hv t ht htε).trans
    apply ENNReal.ofReal_le_ofReal
    rw [hfnorm]
    exact elliptic_constant_mono hc hL hD hB (norm_nonneg _) (norm_nonneg _) hGnorm
  obtain ⟨H, hH, hHnorm, hHid⟩ :=
    exists_L2_weak_derivative_operator_of_difference_bound hIG₁ hG₁ hε (Real.sqrt_nonneg _) hquot'
  refine ⟨H, hH, hHnorm, ?_⟩
  intro v w ψ
  have heq : (∫ x in Ω, inner ℝ (G x) w * fderiv ℝ (ψ : E → ℝ) x v) =
      ∫ x in Ω, inner ℝ (G₁ x) w * fderiv ℝ (ψ : E → ℝ) x v := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hxU : x ∈ (U : Set E) := by
      apply hVU
      apply hχV
      apply subset_tsupport χ
      change χ x ≠ 0
      rw [hχΩ x hx]
      norm_num
    have hid : G₁ x = G x := (heq₁ x hxU).2
    rw [hid]
  rw [heq]
  exact hHid v w ψ



/-- Actual quantitative interior H2 gain on smaller balls, with cutoffs selected internally. -/
theorem local_elliptic_H2_gain_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ K : ℝ, 0 < K ∧
    ∀ (a : E) (r R : ℝ), 0 < r → r < R →
      let U₀ : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
      let Ω : TopologicalSpace.Opens E := ⟨Metric.ball a r, Metric.isOpen_ball⟩
      ∀ {u f : E → ℝ} {G : E → E} {A : E → (E →L[ℝ] E)}
        (hu : MemLp u 2 (volume.restrict U₀)) (hG : MemLp G 2 (volume.restrict U₀))
        (hf : MemLp f 2 (volume.restrict U₀)),
        (∀ (v : E) (ψ : TestFunction U₀ ℝ ⊤),
          (∫ x in U₀, u x * fderiv ℝ (ψ : E → ℝ) x v) =
            -(∫ x in U₀, inner ℝ (G x) v * ψ x)) →
        (∀ ψ : TestFunction U₀ ℝ ⊤,
          (∫ x in U₀, inner ℝ (A x (G x))
            ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
              ∫ x in U₀, f x * ψ x) →
        ContDiffOn ℝ 1 A (U₀ : Set E) →
        ∀ {c L D : ℝ}, 0 < c → 0 ≤ L → 0 ≤ D →
          (∀ x ∈ (U₀ : Set E), ‖A x‖ ≤ L) →
          (∀ x ∈ (U₀ : Set E), ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) →
          (∀ x ∈ (U₀ : Set E), ‖fderiv ℝ A x‖ ≤ D) →
          let B := 4 * K / (R - r)
          let g := ‖hG.toLp G‖ + B * ‖hu.toLp u‖
          let z := ‖hf.toLp f‖
          let C := Real.sqrt ((L * (2 * B * g) + D * g + z) ^ 2 / c ^ 2 +
            2 * ((D * g + z) * (2 * B * g)) / c)
          ∃ H : E → (E →L[ℝ] E), MemLp H 2 (volume.restrict Ω) ∧
            eLpNorm H 2 (volume.restrict Ω) ≤ ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ 2 * C) ∧
            ∀ (v w : E) (ψ : TestFunction Ω ℝ ⊤),
              (∫ x in Ω, inner ℝ (G x) w * fderiv ℝ (ψ : E → ℝ) x v) =
                -(∫ x in Ω, inner ℝ (H x v) w * ψ x) := by
  obtain ⟨K, hK, hcutoff⟩ := exists_smooth_ball_cutoff (E := E)
  refine ⟨K, hK, ?_⟩
  intro a r R hr hrR
  dsimp only
  intro u f G A hu hG hf hgrad hweak hA c L D hc hL hD hAop hAc hAD
  let δ := R - r
  have hδ : 0 < δ := sub_pos.mpr hrR
  let U₀ : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
  let U : TopologicalSpace.Opens E := ⟨Metric.ball a (r + δ / 2), Metric.isOpen_ball⟩
  let V : TopologicalSpace.Opens E := ⟨Metric.ball a (r + 3 * δ / 8), Metric.isOpen_ball⟩
  let Ω : TopologicalSpace.Opens E := ⟨Metric.ball a r, Metric.isOpen_ball⟩
  obtain ⟨η, hη, hηc, hηs, hηone, hηrange, hηderiv⟩ :=
    hcutoff a (r + δ / 2) (r + 3 * δ / 4) (by positivity) (by linarith)
  obtain ⟨χ, hχ, hχc, hχs, hχone, hχrange, hχderiv⟩ :=
    hcutoff a r (r + δ / 4) hr (by linarith)
  let B := 4 * K / δ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hηU₀ : tsupport η ⊆ (U₀ : Set E) :=
    hηs.trans (Metric.closedBall_subset_ball (by dsimp [δ]; linarith))
  have hηU : ∀ x ∈ (U : Set E), η x = 1 := fun x hx ↦
    hηone x (Metric.ball_subset_closedBall hx)
  have hηnorm : ∀ x, ‖η x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hηrange x).1]
    exact (hηrange x).2
  have hηD : ∀ x, ‖fderiv ℝ η x‖ ≤ B := by
    intro x
    have he : K / ((r + 3 * δ / 4) - (r + δ / 2)) = B := by
      rw [show (r + 3 * δ / 4) - (r + δ / 2) = δ / 4 by ring,
        div_div_eq_mul_div, mul_comm K]
    simpa only [he] using hηderiv x
  have hχV : tsupport χ ⊆ (V : Set E) :=
    hχs.trans (Metric.closedBall_subset_ball (by linarith))
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hχrange x).1]
    exact (hχrange x).2
  have hχΩ : ∀ x ∈ (Ω : Set E), χ x = 1 := fun x hx ↦
    hχone x (Metric.ball_subset_closedBall hx)
  have hχD : ∀ x, ‖fderiv ℝ χ x‖ ≤ B := by
    intro x
    have he : K / ((r + δ / 4) - r) = B := by
      rw [show (r + δ / 4) - r = δ / 4 by ring,
        div_div_eq_mul_div, mul_comm K]
    simpa only [he] using hχderiv x
  have hVU : (V : Set E) ⊆ (U : Set E) := Metric.ball_subset_ball (by linarith)
  have hUU₀ : (U : Set E) ⊆ (U₀ : Set E) := Metric.ball_subset_ball (by dsimp [δ]; linarith)
  have hshift : ∀ (v : E), ‖v‖ = 1 → ∀ t : ℝ, 0 < t → t < δ / 8 →
      ∀ x ∈ (V : Set E), x + t • v ∈ (U : Set E) := by
    intro v hv t ht htδ x hx
    change dist (x + t • v) a < r + δ / 2
    change dist x a < r + 3 * δ / 8 at hx
    have hb : dist (x + t • v) a ≤ ‖t • v‖ + dist x a := by
      have he : dist (x + t • v) x = ‖t • v‖ := by rw [dist_eq_norm, add_sub_cancel_left]
      simpa only [he] using dist_triangle (x + t • v) x a
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hv, mul_one] at hb
    linarith
  have hres := local_elliptic_H2_gain hu hG hf hgrad hweak (hA.mono hUU₀)
    (convex_ball a (r + δ / 2)) η hη hηc hηU₀ hηU hηnorm hηD
    χ hχ hχc hχV hχ1 hχΩ hc hL hD hB (by positivity : 0 < δ / 8)
    hχD hVU hshift (fun x hx ↦ hAop x (hUU₀ hx))
    (fun x hx ↦ hAc x (hUU₀ hx)) (fun x hx ↦ hAD x (hUU₀ hx))
  simpa only [one_mul, B, δ] using hres



end CriticalPoint
