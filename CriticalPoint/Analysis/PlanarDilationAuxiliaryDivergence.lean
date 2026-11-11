module

public import CriticalPoint.Analysis.HelmholtzEnergyDilation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! The flat auxiliary divergence balance of §3.2 on the dilations of §6.2. -/

@[expose] public noncomputable section
open MeasureTheory Laplacian
open scoped ContDiff
namespace CriticalPoint

private abbrev planarDir (v : ℂ) (u : ℂ → ℝ) := fun x : ℂ ↦ fderiv ℝ u x v

private theorem smooth_dir {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (v : ℂ) :
    ContDiff ℝ ∞ (planarDir v u) := (hu.fderiv_right (by simp)).clm_apply contDiff_const

private theorem dir_add {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v x : ℂ) : planarDir v (fun z ↦ f z + g z) x = planarDir v f x + planarDir v g x := by
  simp [planarDir, fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]

private theorem dir_mul {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v x : ℂ) : planarDir v (fun z ↦ f z * g z) x = f x * planarDir v g x + g x * planarDir v f x := by
  simp [planarDir, fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]

private theorem dir_swap {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (v w : ℂ) :
    planarDir v (planarDir w u) = planarDir w (planarDir v u) := by
  funext x
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold planarDir
  rw [fderiv_clm_apply hd (differentiableAt_const v), fderiv_clm_apply hd (differentiableAt_const w)]
  simpa using (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

private theorem laplace_dir_sum {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) :
    Δ u = fun x ↦ planarDir 1 (planarDir 1 u) x + planarDir Complex.I (planarDir Complex.I u) x := by
  funext x
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [planarDir, iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const (1 : ℂ)),
    fderiv_clm_apply hd (differentiableAt_const Complex.I)]

private theorem laplace_commutes {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (v : ℂ) (x : ℂ) :
    Δ (planarDir v u) x = planarDir v (Δ u) x := by
  rw [laplace_dir_sum (smooth_dir hu v), laplace_dir_sum hu]
  rw [dir_add (smooth_dir (smooth_dir hu _) _) (smooth_dir (smooth_dir hu _) _)]
  change planarDir 1 (planarDir 1 (planarDir v u)) x + planarDir Complex.I (planarDir Complex.I (planarDir v u)) x = _
  rw [dir_swap hu 1 v, dir_swap hu Complex.I v, dir_swap (smooth_dir hu 1) 1 v,
    dir_swap (smooth_dir hu Complex.I) Complex.I v]

/-- A row of the smooth numerator of the auxiliary tensor, contracted against
the constant directions `v` and `w`. -/
def planarAuxiliaryNumerator (u : ℂ → ℝ) (v w : ℂ) (x : ℂ) : ℝ :=
  fderiv ℝ u x v * fderiv ℝ u x w - u x * fderiv ℝ (fun z ↦ fderiv ℝ u z v) x w

private theorem smooth_num {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (v w : ℂ) :
    ContDiff ℝ ∞ (planarAuxiliaryNumerator u v w) :=
  ((smooth_dir hu v).mul (smooth_dir hu w)).sub (hu.mul (smooth_dir (smooth_dir hu v) w))

private theorem dir_num {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (v w x : ℂ) :
    planarDir w (planarAuxiliaryNumerator u v w) x =
      planarDir v u x * planarDir w (planarDir w u) x - u x * planarDir w (planarDir w (planarDir v u)) x := by
  have hf := (smooth_dir hu v).mul (smooth_dir hu w)
  have hg := hu.mul (smooth_dir (smooth_dir hu v) w)
  unfold planarAuxiliaryNumerator
  change fderiv ℝ (fun z ↦ _ - _) x w = _
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  change planarDir w (fun z ↦ planarDir v u z * planarDir w u z) x - planarDir w (fun z ↦ u z * planarDir w (planarDir v u) z) x = _
  rw [dir_mul (smooth_dir hu v) (smooth_dir hu w), dir_mul hu (smooth_dir (smooth_dir hu v) w)]
  ring

/-- The curvature term of Proposition 3.3 vanishes for every Euclidean
Helmholtz solution, even at points of zero energy. -/
theorem planarAuxiliaryNumerator_divergence {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) {lam : ℝ}
    (he : ∀ x, -Δ u x = lam * u x) (v x : ℂ) :
    fderiv ℝ (planarAuxiliaryNumerator u v 1) x 1 +
      fderiv ℝ (planarAuxiliaryNumerator u v Complex.I) x Complex.I = 0 := by
  change planarDir 1 _ x + planarDir Complex.I _ x = _
  rw [dir_num hu, dir_num hu]
  have hd : Δ u = fun z ↦ -lam * u z := funext (fun z ↦ by linarith [he z])
  have h := laplace_commutes hu v x
  rw [hd] at h
  change Δ (planarDir v u) x = fderiv ℝ (fun z ↦ -lam * u z) x v at h
  rw [fderiv_const_mul (hu.differentiable (by simp) x)] at h
  change Δ (planarDir v u) x = -lam * planarDir v u x at h
  rw [laplace_dir_sum (smooth_dir hu v)] at h
  have h₀ := he x
  rw [laplace_dir_sum hu] at h₀
  linear_combination -(planarDir v u x) * h₀ - u x * h

private theorem ibp {f ψ : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (v : ℂ) :
    (∫ x, f x * planarDir v ψ x) = -(∫ x, planarDir v f x * ψ x) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (((smooth_dir hf v).continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.continuous.mul (smooth_dir hψ v).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).mul_left)
    ((hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ ↦ hf.differentiable (by simp) x) (fun x _ ↦ hψ.differentiable (by simp) x)

/-- The weak divergence identity with any smooth scalar weight on the
auxiliary numerator. In particular the weight may regularize the energy at zero. -/
theorem planarAuxiliaryNumerator_weighted_test {u a ψ : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    {lam : ℝ} (he : ∀ x, -Δ u x = lam * u x) (ha : ContDiff ℝ ∞ a)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : ℂ) :
    (∫ x, a x * planarAuxiliaryNumerator u v 1 x * fderiv ℝ ψ x 1 +
      a x * planarAuxiliaryNumerator u v Complex.I x * fderiv ℝ ψ x Complex.I) =
      -(∫ x, ψ x * (fderiv ℝ a x 1 * planarAuxiliaryNumerator u v 1 x +
        fderiv ℝ a x Complex.I * planarAuxiliaryNumerator u v Complex.I x)) := by
  let F (w : ℂ) (x : ℂ) := a x * planarAuxiliaryNumerator u v w x
  have hF (w : ℂ) : ContDiff ℝ ∞ (F w) := ha.mul (smooth_num hu v w)
  have hL (w : ℂ) : Integrable (fun x ↦ F w x * planarDir w ψ x) :=
    ((hF w).continuous.mul (smooth_dir hψ w).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ w).mul_left
  have hR (w : ℂ) : Integrable (fun x ↦ planarDir w (F w) x * ψ x) :=
    ((smooth_dir (hF w) w).continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  change (∫ x, F 1 x * planarDir 1 ψ x + F Complex.I x * planarDir Complex.I ψ x) = _
  rw [integral_add (hL 1) (hL Complex.I), ibp (hF _) hψ hc, ibp (hF _) hψ hc, ← neg_add,
    ← integral_add (hR _) (hR _)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [F, dir_mul ha (smooth_num hu v _)]
  have hn := planarAuxiliaryNumerator_divergence hu he v x
  unfold planarDir
  linear_combination a x * ψ x * hn

/-- The regularized flat auxiliary tensor, with no exceptional set even
when the Helmholtz energy vanishes. -/
def planarRegularizedAuxiliaryEntry (u : ℂ → ℝ) (R δ : ℝ) (v w x : ℂ) : ℝ :=
  (δ + (R^2 * u x^2 + ‖fderiv ℝ u x‖^2))⁻¹ * planarAuxiliaryNumerator u v w x

/-- Exact distributional balance for the regularized auxiliary tensor of
the normalized dilations. The curvature error vanishes at every scale. -/
theorem helmholtzDilation_regularized_auxiliary_test {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Δ U z = U z) (R : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : ℂ) :
    let u := helmholtzDilation U R
    let A := planarRegularizedAuxiliaryEntry u R δ v
    let V := fun z : ℂ ↦ Real.log (δ + (R^2 * u z^2 + ‖fderiv ℝ u z‖^2))
    (∫ x, A 1 x * fderiv ℝ ψ x 1 + A Complex.I x * fderiv ℝ ψ x Complex.I) =
      ∫ x, ψ x * (A 1 x * fderiv ℝ V x 1 + A Complex.I x * fderiv ℝ V x Complex.I) := by
  intro u A V
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul (hU.comp (contDiff_id.const_smul R))
  let E := fun z : ℂ ↦ δ + (R^2 * u z^2 + ‖fderiv ℝ u z‖^2)
  have hpos (z : ℂ) : 0 < E z := by dsimp [E]; positivity
  have hE : ContDiff ℝ ∞ E := by
    let G := fun z : ℂ ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ u z)
    have hG : ContDiff ℝ ∞ G := (InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff.comp
      (hu.fderiv_right (by simp))
    have hn : (fun z ↦ ‖fderiv ℝ u z‖^2) = fun z ↦ inner ℝ (G z) (G z) := by
      funext z
      simp [G]
    exact contDiff_const.add ((contDiff_const.mul (hu.pow 2)).add (hn ▸ hG.inner ℝ hG))
  let a := fun z ↦ (E z)⁻¹
  have ha : ContDiff ℝ ∞ a := hE.inv (fun z ↦ (hpos z).ne')
  have hder (x w : ℂ) : fderiv ℝ a x w = -(a x * fderiv ℝ V x w) := by
    have hd := (hE.differentiable (by simp) x).hasFDerivAt
    have hl := (Real.hasDerivAt_log (hpos x).ne').comp_hasFDerivAt x hd
    have hi := (hasDerivAt_inv (hpos x).ne').comp_hasFDerivAt x hd
    change fderiv ℝ ((fun t : ℝ ↦ t⁻¹) ∘ E) x w = -((E x)⁻¹ * fderiv ℝ (Real.log ∘ E) x w)
    rw [hi.fderiv, hl.fderiv]
    simp [smul_eq_mul, pow_two]
    ring
  have eq := planarAuxiliaryNumerator_weighted_test hu (helmholtzDilation_equation U hU he R) ha hψ hc v
  change (∫ x, a x * planarAuxiliaryNumerator u v 1 x * _ +
    a x * planarAuxiliaryNumerator u v Complex.I x * _) = _
  rw [eq, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [hder, hder]
  change _ = ψ x * (a x * planarAuxiliaryNumerator u v 1 x * _ +
    a x * planarAuxiliaryNumerator u v Complex.I x * _)
  ring

end CriticalPoint
