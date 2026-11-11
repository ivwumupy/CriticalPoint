module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import CriticalPoint.Analysis.SmoothProjectionDisk
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic

/-! Euclidean charts of the conformal metric on regular disks in Proposition 5.5. -/

public section
open Complex Metric Set InnerProductSpace
open scoped Topology ContDiff ComplexConjugate
namespace CriticalPoint

/-- A harmonic conformal logarithm admits flat coordinates around each
point of its disk, with the metric pullback recorded on the whole chart source. -/
theorem exists_flat_chart_of_harmonic_logarithm {w : ℂ → ℝ} {c p : ℂ} {r : ℝ}
    (hw : HarmonicOnNhd w (ball c r)) (hp : p ∈ ball c r) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e.source ⊆ ball c r ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      ∀ z ∈ e.source, ∀ u v : ℂ, inner ℝ (fderiv ℝ e z u) (fderiv ℝ e z v) =
        Real.exp (2 * w z) * inner ℝ u v := by
  obtain ⟨F, hF, hRe⟩ := hw.exists_analyticOnNhd_ball_re_eq
  have hexp : DifferentiableOn ℂ (fun z ↦ exp (F z)) (ball c r) :=
    fun z hz ↦ ((hF z hz).differentiableAt.cexp).differentiableWithinAt
  obtain ⟨f, _, hf⟩ := hexp.isExactOn_ball.with_val_at p 0
  have haf : AnalyticOnNhd ℂ f (ball c r) :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt)
      isOpen_ball
  have hder (z : ℂ) (hz : z ∈ ball c r) : deriv f z ≠ 0 := (hf z hz).deriv ▸ exp_ne_zero _
  let h := (haf p hp).hasStrictDerivAt.hasStrictFDerivAt_equiv (hder p hp)
  let e₀ := h.toOpenPartialHomeomorph f
  let e := e₀.restrOpen (ball c r) isOpen_ball
  have he : (e : ℂ → ℂ) = f := rfl
  have hdom : e.source ⊆ ball c r := inter_subset_right
  refine ⟨e, ⟨h.mem_toOpenPartialHomeomorph_source, hp⟩, hdom,
    he ▸ haf.mono hdom, ?_, ?_⟩
  · intro y hy
    let z := e.symm y
    have hz := e.map_target hy
    have hlocal := (haf z (hdom hz)).analyticAt_localInverse (hder z (hdom hz))
    have h₁ := (haf z (hdom hz)).hasStrictDerivAt.eventually_left_inverse (hder z (hdom hz))
    have h₂ := (e.continuousAt_symm hy).tendsto
    have h₃ := h₂.eventually h₁
    have hfy : f z = y := e.right_inv hy
    rw [hfy] at hlocal
    apply hlocal.congr
    filter_upwards [h₃, e.open_target.mem_nhds hy] with t ht hty
    change _ = e.symm t
    have hft : f (e.symm t) = t := e.right_inv hty
    simpa only [hft] using ht
  · intro z hz u v
    rw [he, (hf z (hdom hz)).differentiableAt.fderiv_restrictScalars (𝕜 := ℝ)]
    simp only [ContinuousLinearMap.coe_restrictScalars', (hf z (hdom hz)).hasFDerivAt.fderiv]
    change inner ℝ (u * exp (F z)) (v * exp (F z)) = _
    rw [Complex.inner, Complex.inner, map_mul, show v * exp (F z) * (conj u * conj (exp (F z))) =
      (v * conj u) * (exp (F z) * conj (exp (F z))) by ring, Complex.mul_conj']
    have hreal : (F z).re = w z := hRe (hdom hz)
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.norm_exp, hreal, two_mul, Real.exp_add]
    ring

/-- Local flatness at a regular center of the weak projection system. The
smooth logarithm defining the pullback equals the original weak logarithm a.e. -/
theorem IsRegularProjectionCenter.exists_flat_chart {U : Set ℂ} {w a b : ℂ → ℝ} {p : ℂ}
    (hp : IsRegularProjectionCenter U w a b p) :
    ∃ (W : ℂ → ℝ) (e : OpenPartialHomeomorph ℂ ℂ), p ∈ e.source ∧ e.source ⊆ U ∧
      W =ᵐ[MeasureTheory.volume.restrict e.source] w ∧ AnalyticOnNhd ℂ e e.source ∧
      AnalyticOnNhd ℂ e.symm e.target ∧ ∀ z ∈ e.source, ∀ u v : ℂ,
        inner ℝ (fderiv ℝ e z u) (fderiv ℝ e z v) = Real.exp (2 * W z) * inner ℝ u v := by
  obtain ⟨r, hr, hU, W, _, _, hhar, _, _, _, hWeq, _, _⟩ := hp
  obtain ⟨e, hpe, hsub, he, hi, hmetric⟩ := exists_flat_chart_of_harmonic_logarithm hhar (mem_ball_self hr)
  exact ⟨W, e, hpe, hsub.trans (ball_subset_closedBall.trans hU),
    MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub hWeq, he, hi, hmetric⟩

end CriticalPoint
