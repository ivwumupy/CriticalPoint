module

public import CriticalPoint.Spectral.H1Completion
public import CriticalPoint.Analysis.ContinuousL2Multiplier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Parameter derivatives of the native H1 weak equation

Fix a smooth metric `g` on a compact Hausdorff smooth Borel surface. Let `z`
be a C2 family in its actual H1 completion and `b` a C2 family in `C(M, ℝ)`,
on an open finite-dimensional real parameter set. If every smooth test satisfies
`⟪z, v⟫ = ⟪M_(1+b) Jz, Jv⟫`, the actual first and second Fréchet derivatives
satisfy the differentiated weak equations. Here `J = h1ToL2 g` and the
multipliers act on native L2 for the original `riemannianVolume g`.

The proof uses the bounded linear coefficient map `continuousL2MultiplierCLM`
and the bounded inclusion `J`. Differentiate their evaluation product and then
the fixed-test Hilbert pairings; uniqueness identifies the derivatives because
the original equation holds on a neighborhood. The C2 hypotheses make the
first directional derivatives C1. Repeating this argument gives exactly
`M_(1+b) J z_ed + M_(b_d) J z_e + M_(b_e) J z_d + M_(b_ed) J z`.
No spatial representatives or pointwise parameter derivatives are assumed.

This is the weak parameter system used before the elliptic upgrade to joint
regularity for finite conformal eigenfamilies. Source: the parameter variation
arguments in Uhlenbeck, pp. 1064, 1068, 1072–1073, underlying the genericity
input cited in Gu–Yau, `critical-points.pdf`, p. 2.
-/

public section
open Bundle MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

private theorem fixed_pairing_derivative
    {P H L : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    {f : P → H} {r : P → L} {f' : P →L[ℝ] H} {r' : P →L[ℝ] L}
    {t : P} (v : H) (w : L) (hf : HasFDerivAt f f' t) (hr : HasFDerivAt r r' t)
    (heq : ∀ᶠ s in 𝓝 t, inner ℝ (f s) v = inner ℝ (r s) w) (d : P) :
    inner ℝ (f' d) v = inner ℝ (r' d) w := by
  have hleft := hf.inner ℝ (hasFDerivAt_const v t)
  have hright := hr.inner ℝ (hasFDerivAt_const w t)
  have hd := congrArg (fun K : P →L[ℝ] ℝ ↦ K d)
    ((hleft.congr_of_eventuallyEq (Filter.EventuallyEq.symm heq)).unique hright)
  simpa only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, zero_apply, inner_zero_right,
    zero_add] using hd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- Differentiate the actual smooth-test weak equation twice in the parameter,
using the native H1 and original-volume L2 Fréchet derivatives. -/
theorem h1_weak_parameter_derivative_equations (g : SmoothMetric M)
    (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (O : Set P) (z : P → H1 g) (b : P → C(M, ℝ))
    (hO : IsOpen O) (hz : ContDiffOn ℝ 2 z O) (hb : ContDiffOn ℝ 2 b O)
    (hweak : ∀ t ∈ O, ∀ v : C^∞⟮model, M; ℝ⟯,
      inner ℝ (z t) (smoothToH1 g v) =
        inner ℝ (continuousL2Multiplier (riemannianVolume g) (1 + b t)
          (h1ToL2 g (z t))) (h1ToL2 g (smoothToH1 g v))) :
    ∀ t ∈ O, ∀ d e : P, ∀ v : C^∞⟮model, M; ℝ⟯,
      (inner ℝ (fderiv ℝ z t e) (smoothToH1 g v) =
        inner ℝ (continuousL2Multiplier (riemannianVolume g) (1 + b t)
            (h1ToL2 g (fderiv ℝ z t e)) +
          continuousL2Multiplier (riemannianVolume g) (fderiv ℝ b t e)
            (h1ToL2 g (z t))) (h1ToL2 g (smoothToH1 g v))) ∧
      (inner ℝ (fderiv ℝ (fun s ↦ fderiv ℝ z s e) t d) (smoothToH1 g v) =
        inner ℝ (continuousL2Multiplier (riemannianVolume g) (1 + b t)
            (h1ToL2 g (fderiv ℝ (fun s ↦ fderiv ℝ z s e) t d)) +
          continuousL2Multiplier (riemannianVolume g) (fderiv ℝ b t d)
            (h1ToL2 g (fderiv ℝ z t e)) +
          continuousL2Multiplier (riemannianVolume g) (fderiv ℝ b t e)
            (h1ToL2 g (fderiv ℝ z t d)) +
          continuousL2Multiplier (riemannianVolume g)
            (fderiv ℝ (fun s ↦ fderiv ℝ b s e) t d) (h1ToL2 g (z t)))
          (h1ToL2 g (smoothToH1 g v))) := by
  let J := h1ToL2 g
  let T := continuousL2MultiplierCLM (riemannianVolume g)
  have hz' (s : P) (hs : s ∈ O) :=
    ((hz.contDiffAt (hO.mem_nhds hs)).differentiableAt (by norm_num)).hasFDerivAt
  have hb' (s : P) (hs : s ∈ O) :=
    ((hb.contDiffAt (hO.mem_nhds hs)).differentiableAt (by norm_num)).hasFDerivAt
  have hfirst (s : P) (hs : s ∈ O) (e : P) (v : C^∞⟮model, M; ℝ⟯) :
      inner ℝ (fderiv ℝ z s e) (smoothToH1 g v) =
        inner ℝ (T (1 + b s) (J (fderiv ℝ z s e)) +
          T (fderiv ℝ b s e) (J (z s))) (J (smoothToH1 g v)) := by
    have hm := T.hasFDerivAt.comp s
      ((hasFDerivAt_const (1 : C(M, ℝ)) s).add (hb' s hs))
    have hj := J.hasFDerivAt.comp s (hz' s hs)
    have heq : ∀ᶠ q in 𝓝 s, inner ℝ (z q) (smoothToH1 g v) =
        inner ℝ (T (1 + b q) (J (z q))) (J (smoothToH1 g v)) := by
      filter_upwards [hO.mem_nhds hs] with q hq
      exact hweak q hq v
    have hd := fixed_pairing_derivative (smoothToH1 g v) (J (smoothToH1 g v))
      (hz' s hs) (hm.clm_apply hj) heq e
    simpa only [ContinuousLinearMap.comp_apply, add_apply, Function.comp_apply, Pi.add_apply,
      ContinuousLinearMap.flip_apply, zero_apply, zero_add] using hd
  intro t ht d e v
  refine ⟨hfirst t ht e v, ?_⟩
  have hze : ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ z s e) t :=
    ((hz.contDiffAt (hO.mem_nhds ht)).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hbe : ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ b s e) t :=
    ((hb.contDiffAt (hO.mem_nhds ht)).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hze' := (hze.differentiableAt (by norm_num)).hasFDerivAt
  have hbe' := (hbe.differentiableAt (by norm_num)).hasFDerivAt
  have hm := T.hasFDerivAt.comp t
    ((hasFDerivAt_const (1 : C(M, ℝ)) t).add (hb' t ht))
  have hj := J.hasFDerivAt.comp t (hz' t ht)
  have hme := T.hasFDerivAt.comp t hbe'
  have hje := J.hasFDerivAt.comp t hze'
  have heq : ∀ᶠ s in 𝓝 t, inner ℝ (fderiv ℝ z s e) (smoothToH1 g v) =
      inner ℝ (T (1 + b s) (J (fderiv ℝ z s e)) +
        T (fderiv ℝ b s e) (J (z s))) (J (smoothToH1 g v)) := by
    filter_upwards [hO.mem_nhds ht] with s hs
    exact hfirst s hs e v
  have hd := fixed_pairing_derivative (smoothToH1 g v) (J (smoothToH1 g v))
    hze' ((hm.clm_apply hje).add (hme.clm_apply hj)) heq d
  simpa only [ContinuousLinearMap.comp_apply, add_apply, Function.comp_apply, Pi.add_apply,
    ContinuousLinearMap.flip_apply, zero_apply, zero_add, T, J,
    continuousL2MultiplierCLM_apply, add_assoc] using hd

end CriticalPoint
