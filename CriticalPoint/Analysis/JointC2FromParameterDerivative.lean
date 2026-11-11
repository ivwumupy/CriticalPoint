module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Joint C² regularity from a C¹ parameter derivative

On an open product `Ω × S` of real finite-dimensional normed spaces, a scalar
family `f(t,x)` is jointly C² if its genuine parameter derivative `A(t,x)` is
jointly C¹, its spatial slices are C², and their spatial jets through order two
are jointly continuous. No mixed derivative identity is assumed. This supplies
the pointwise calculus step in the native L² parameter-jet transfer used for
jointly regular eigenfunction branches.

Write `B = Dₓf` and `C = DₓA`. The key step proves `DₜB = C.flip` by a double
mean-value estimate. Near `(t,x)`, continuity of `C` bounds its difference from
`C(t,x)` by an arbitrary `ε`. Applying the mean-value inequality first in space
and then in the parameter bounds the rectangular increment of `f`, after its
bilinear correction, by `ε * ‖s-t‖ * ‖y-x‖`. Differentiating this bound in space
using the already known spatial derivative yields the operator-norm remainder
bound for `B`, hence its parameter derivative. This argument uses no compactness
or nonzero-dimensional assumption.

The true spatial Hessian is continuous by the second-jet hypothesis and the
multilinear curry isometries. Mathlib's partial-derivative theorem then shows
that `B` is jointly C¹. The full derivative is `A.coprod B`, which is C¹;
`contDiffOn_succ_iff_fderiv_of_isOpen` gives the conclusion. The same partial
derivative criterion also supplies the initial joint C¹ regularity of `f`.

Source: standard mixed Fréchet calculus supporting the parameter Sobolev
evaluation in Uhlenbeck, *Generic Properties of Eigenfunctions*, pp. 1063–1064
and 1075–1076, as invoked for generic metrics in `critical-points.pdf`, p. 2.
The public hypotheses retain the entire spatial-jet contract, although continuity
of the positive-order jets is sufficient for this proof.
-/

public section
open Set Filter Asymptotics
open scoped Topology ContDiff

namespace CriticalPoint

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The missing mixed derivative follows from a rectangular increment estimate. -/
private theorem mixedDerivative
    {Ω : Set P} {S : Set E} (hΩ : IsOpen Ω) (hS : IsOpen S)
    (f : P → E → ℝ) (A : P → E → P →L[ℝ] ℝ) (B : P → E → E →L[ℝ] ℝ)
    (C : P → E → E →L[ℝ] P →L[ℝ] ℝ)
    (hA : ∀ t ∈ Ω, ∀ x ∈ S, HasFDerivAt (fun s ↦ f s x) (A t x) t)
    (hB : ∀ t ∈ Ω, ∀ x ∈ S, HasFDerivAt (f t) (B t x) x)
    (hC : ∀ t ∈ Ω, ∀ x ∈ S, HasFDerivAt (A t) (C t x) x)
    {t : P} (ht : t ∈ Ω) {x : E} (hx : x ∈ S)
    (cC : ContinuousAt (Function.uncurry C) (t, x)) :
    HasFDerivAt (fun s ↦ B s x) (C t x).flip t := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have hn : {q : P × E | q ∈ Ω ×ˢ S ∧ dist (C q.1 q.2) (C t x) < ε} ∈
      𝓝 (t, x) := inter_mem ((hΩ.prod hS).mem_nhds ⟨ht, hx⟩)
        ((Metric.tendsto_nhds.mp cC.tendsto) ε hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  have hrect (s : P) (hs : s ∈ Metric.ball t r) (y : E) (hy : y ∈ Metric.ball x r) :=
    hball (show (s, y) ∈ Metric.ball (t, x) r by
      simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hs hy)
  have htball : t ∈ Metric.ball t r := Metric.mem_ball_self hr
  have hxball : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hfirst (s : P) (hs : s ∈ Metric.ball t r) (y : E)
      (hy : y ∈ Metric.ball x r) :
      ‖A s y - A s x - C t x (y - x)‖ ≤ ε * ‖y - x‖ := by
    apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := A s) (f' := C s) (s := Metric.ball x r)
      (fun z hz ↦ (hC s (hrect s hs x hxball).1.1 z (hrect s hs z hz).1.2).hasFDerivWithinAt)
      (fun z hz ↦ ?_) (convex_ball x r) hxball hy
    calc
      ‖C s z - C t x‖ = dist (C s z) (C t x) := (dist_eq_norm (C s z) (C t x)).symm
      _ ≤ ε := (hrect s hs z hz).2.le
  filter_upwards [Metric.ball_mem_nhds t hr] with s hs
  have hsecond (y : E) (hy : y ∈ Metric.ball x r) :
      ‖(f s y - f s x) - (f t y - f t x) - C t x (y - x) (s - t)‖ ≤
        (ε * ‖y - x‖) * ‖s - t‖ := by
    apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun q ↦ f q y - f q x) (f' := fun q ↦ A q y - A q x)
      (s := Metric.ball t r)
      (fun q hq ↦ ((hA q (hrect q hq x hxball).1.1 y (hrect q hq y hy).1.2).sub
        (hA q (hrect q hq x hxball).1.1 x hx)).hasFDerivWithinAt)
      (fun q hq ↦ hfirst q hq y hy) (convex_ball t r) htball hs
  have hd : HasFDerivAt
      (fun y ↦ f s y - f t y - (C t x).flip (s - t) y)
      (B s x - B t x - (C t x).flip (s - t)) x :=
    ((hB s (hrect s hs x hxball).1.1 x hx).sub (hB t ht x hx)).sub
      ((C t x).flip (s - t)).hasFDerivAt
  apply hd.le_of_lip' (mul_nonneg hε.le (norm_nonneg _))
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  calc
    ‖(f s y - f t y - (C t x).flip (s - t) y) -
        (f s x - f t x - (C t x).flip (s - t) x)‖ =
        ‖(f s y - f s x) - (f t y - f t x) - C t x (y - x) (s - t)‖ := by
      congr 1
      simp only [ContinuousLinearMap.flip_apply, map_sub, sub_apply]
      ring
    _ ≤ (ε * ‖y - x‖) * ‖s - t‖ := hsecond y hy
    _ = (ε * ‖s - t‖) * ‖y - x‖ := by ring

/-- Continuous genuine partial derivatives give joint C¹ regularity. -/
private theorem jointC1 {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set P} {S : Set E} (hΩ : IsOpen Ω) (hS : IsOpen S)
    (f : P → E → F) (A : P → E → P →L[ℝ] F) (B : P → E → E →L[ℝ] F)
    (hA : ∀ t ∈ Ω, ∀ x ∈ S, HasFDerivAt (fun s ↦ f s x) (A t x) t)
    (hB : ∀ t ∈ Ω, ∀ x ∈ S, HasFDerivAt (f t) (B t x) x)
    (cA : ContinuousOn (Function.uncurry A) (Ω ×ˢ S))
    (cB : ContinuousOn (Function.uncurry B) (Ω ×ˢ S)) :
    ContDiffOn ℝ 1 (Function.uncurry f) (Ω ×ˢ S) := by
  have hopen := hΩ.prod hS
  have hd (q : P × E) (hq : q ∈ Ω ×ˢ S) :
      HasFDerivAt (Function.uncurry f) ((A q.1 q.2).coprod (B q.1 q.2)) q := by
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod (f := f) (f₁ := A) (f₂ := B)
    · filter_upwards [hopen.mem_nhds hq] with z hz
      exact hA z.1 hz.1 z.2 hz.2
    · filter_upwards [hopen.mem_nhds hq] with z hz
      exact hB z.1 hz.1 z.2 hz.2
    · exact cA.continuousAt (hopen.mem_nhds hq)
    · exact cB.continuousAt (hopen.mem_nhds hq)
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hopen.uniqueDiffOn]
  exact ⟨by simp, _, contDiffOn_zero.mpr (cA.continuousLinearMapCoprod cB),
    fun q hq ↦ (hd q hq).hasFDerivWithinAt⟩

/-- A jointly C¹ parameter derivative and continuous spatial jets through order
two give joint C² regularity on an open product, without a mixed-derivative
hypothesis. -/
theorem contDiffOn_two_of_parameter_derivative
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (Ω : Set P) (S : Set E) (f : P → E → ℝ) (A : P → E → P →L[ℝ] ℝ)
    (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hA : ∀ t ∈ Ω, ∀ x ∈ S, HasFDerivAt (fun s ↦ f s x) (A t x) t)
    (hf : ∀ t ∈ Ω, ContDiffOn ℝ 2 (f t) S)
    (cJets : ∀ k ≤ 2, ContinuousOn
      (fun q : P × E ↦ iteratedFDeriv ℝ k (f q.1) q.2) (Ω ×ˢ S))
    (hCA : ContDiffOn ℝ 1 (Function.uncurry A) (Ω ×ˢ S)) :
    ContDiffOn ℝ 2 (Function.uncurry f) (Ω ×ˢ S) := by
  let B : P → E → E →L[ℝ] ℝ := fun t x ↦ fderiv ℝ (f t) x
  let C : P → E → E →L[ℝ] P →L[ℝ] ℝ := fun t x ↦
    (fderiv ℝ (Function.uncurry A) (t, x)).comp (ContinuousLinearMap.inr ℝ P E)
  let D : P → E → E →L[ℝ] E →L[ℝ] ℝ := fun t x ↦ fderiv ℝ (B t) x
  have hopen := hΩ.prod hS
  have hB (t : P) (ht : t ∈ Ω) (x : E) (hx : x ∈ S) :
      HasFDerivAt (f t) (B t x) x :=
    ((hf t ht).contDiffAt (hS.mem_nhds hx)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hC (t : P) (ht : t ∈ Ω) (x : E) (hx : x ∈ S) :
      HasFDerivAt (A t) (C t x) x := by
    have ha := (hCA.contDiffAt (x := (t, x)) (hopen.mem_nhds ⟨ht, hx⟩)).differentiableAt (by norm_num)
    exact ha.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have cC : ContinuousOn (Function.uncurry C) (Ω ×ˢ S) :=
    (hCA.continuousOn_fderiv_of_isOpen hopen (by norm_num)).clm_comp continuousOn_const
  have hD (t : P) (ht : t ∈ Ω) (x : E) (hx : x ∈ S) :
      HasFDerivAt (B t) (D t x) x :=
    (((hf t ht).fderiv_of_isOpen hS (m := 1) (by norm_num)).contDiffAt
      (hS.mem_nhds hx)).differentiableAt (by norm_num) |>.hasFDerivAt
  have cB : ContinuousOn (Function.uncurry B) (Ω ×ˢ S) := by
    apply ((continuousMultilinearCurryFin1 ℝ E ℝ).continuous.comp_continuousOn
      (cJets 1 (by omega))).congr
    intro q _
    ext v
    simp [B, Function.uncurry]
  have cD : ContinuousOn (Function.uncurry D) (Ω ×ˢ S) := by
    apply ((continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ)).continuous.comp_continuousOn
      ((continuousMultilinearCurryRightEquiv' ℝ 1 E ℝ).continuous.comp_continuousOn
        (cJets 2 (by omega)))).congr
    intro q _
    ext v w
    simp [B, D, Function.uncurry, iteratedFDeriv_two_apply]
  have hMixed (t : P) (ht : t ∈ Ω) (x : E) (hx : x ∈ S) :
      HasFDerivAt (fun s ↦ B s x) (C t x).flip t :=
    mixedDerivative hΩ hS f A B C hA hB hC ht hx
      (cC.continuousAt (hopen.mem_nhds ⟨ht, hx⟩))
  have hCB : ContDiffOn ℝ 1 (Function.uncurry B) (Ω ×ˢ S) :=
    jointC1 hΩ hS B (fun t x ↦ (C t x).flip) D hMixed hD
      ((ContinuousLinearMap.flipₗᵢ ℝ E P ℝ).continuous.comp_continuousOn cC) cD
  have hCF : ContDiffOn ℝ 1 (Function.uncurry f) (Ω ×ˢ S) :=
    jointC1 hΩ hS f A B hA hB hCA.continuousOn cB
  have hFull : ContDiffOn ℝ 1
      (fun q : P × E ↦ (A q.1 q.2).coprod (B q.1 q.2)) (Ω ×ˢ S) := by
    simp only [← ContinuousLinearMap.comp_fst_add_comp_snd]
    exact (hCA.clm_comp contDiffOn_const).add (hCB.clm_comp contDiffOn_const)
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨hCF.differentiableOn (by norm_num), by simp, hFull.congr ?_⟩
  intro q hq
  apply HasFDerivAt.fderiv
  apply HasStrictFDerivAt.hasFDerivAt
  apply hasStrictFDerivAt_uncurry_coprod (f := f) (f₁ := A) (f₂ := B)
  · filter_upwards [hopen.mem_nhds hq] with z hz
    exact hA z.1 hz.1 z.2 hz.2
  · filter_upwards [hopen.mem_nhds hq] with z hz
    exact hB z.1 hz.1 z.2 hz.2
  · exact hCA.continuousOn.continuousAt (hopen.mem_nhds hq)
  · exact cB.continuousAt (hopen.mem_nhds hq)

end CriticalPoint
