module

public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Joint smoothness of parameterized spatial jets

If `f(p,x)` is jointly C-infinity on `P × U`, where `P`, `E`, and `F` are real
normed spaces and `U` is open in `E`, every finite spatial jet
`(p,x) ↦ iteratedFDeriv n (f p) x` is jointly C-infinity on the same product.
This is smoothness in the normed space of continuous multilinear maps, not
merely continuity after evaluation on individual vectors. No compactness,
completeness, or finite-dimensionality is required.

For the first spatial derivative, fix `(p,x)` in the open product and apply
Mathlib's local parameterized derivative theorem `ContDiffAt.fderiv` to
`((p,x),y) ↦ f(p,y)`, evaluated at `y = x`. Induction gives all spatial jets,
using the continuous linear curry isometries at orders zero and successor.
Openness is essential to this argument: it lets the joint `ContDiffOn`
hypothesis supply ambient derivatives in a neighborhood of every input point.

Source: standard parametric Fréchet calculus. This reusable analytic ingredient
supplies the spatial-jet control needed for continuity of actual conformal
metric families in the coordinate-jet C-infinity topology. It assumes no
regularity of the partial jets themselves and no geometric or spectral proxy.
-/

public section

open Set
open scoped ContDiff Topology

namespace CriticalPoint
variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma contDiffOn_fderiv_parameter {U : Set E} (hU : IsOpen U)
    {f : P → E → F}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z : P × E ↦ fderiv ℝ (f z.1) z.2) (univ ×ˢ U) := by
  intro z hz
  have hF : ContDiffAt ℝ ∞ (Function.uncurry f) z :=
    hf.contDiffAt ((isOpen_univ.prod hU).mem_nhds hz)
  have hG : ContDiffAt ℝ ∞
      (fun q : (P × E) × E ↦ f q.1.1 q.2) (z, z.2) :=
    hF.comp (z, z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hpartial : ContDiffAt ℝ ∞
      (fun q : P × E ↦ fderiv ℝ (f q.1) q.2) z :=
    hG.fderiv contDiffAt_snd (by simp)
  exact hpartial.contDiffWithinAt

/-- Every spatial jet of a jointly smooth function on `P × U` is jointly smooth. -/
theorem contDiffOn_iteratedFDeriv_parameter {U : Set E} (hU : IsOpen U)
    {f : P → E → F}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ U)) (n : ℕ) :
    ContDiffOn ℝ ∞
      (fun z : P × E ↦ iteratedFDeriv ℝ n (f z.1) z.2) (univ ×ˢ U) := by
  induction n with
  | zero =>
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.coe_coe'', Function.uncurry_def] using
      hf.continuousLinearMap_comp
        ((continuousMultilinearCurryFin0 ℝ E F).symm : F →L[ℝ] E [×0]→L[ℝ] F)
  | succ n ih =>
    have hD := contDiffOn_fderiv_parameter (f := fun p ↦ iteratedFDeriv ℝ n (f p)) hU ih
    simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def,
      LinearIsometryEquiv.coe_coe''] using
      hD.continuousLinearMap_comp
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) F).symm :
          (E →L[ℝ] E [×n]→L[ℝ] F) →L[ℝ] E [×(n + 1)]→L[ℝ] F)

end CriticalPoint
