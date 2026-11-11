module

public import CriticalPoint.Analysis.NativeFrozenGradientLp
public import CriticalPoint.Analysis.SmoothBallCutoff
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic

/-! Local gradient control from Lq data and the actual Hessian.

For every real `q > 2`, a smooth coercive coefficient on a native real Hilbert
plane admits an interior pointwise gradient bound from the outer Lq norms of
the scalar, its actual gradient and the forcing, together with the outer L2
norm of the actual derivative of the gradient. The positive constant depends
on the fixed coefficient, exponent and nested balls, and precedes the scalar
and forcing. No symmetry of the coefficient is assumed.

Integration by parts converts the compact-test weak equation to a pointwise
nondivergence equation, retaining the original coefficient derivative. A
smooth cutoff localizes the scalar, while a fixed smooth convex interpolation
with c times the identity extends the coefficient coercively. Apply the native
frozen Lq estimate to this compact smooth problem. The cutoff product rule
controls the source in Lq and the Hessian in L2; finite-volume comparison with
factor `volume(ball a R)^(1/2 - 1/q)` controls the lower-order L2 errors.

This is the local elliptic input for every `p′ > 2` in Gu–Yau,
`critical-points.pdf`, Theorem 3.6, p. 11. The system assembly constructs the
required Lq and actual-Hessian data from its original hypotheses. The cutoff
and weak-equation arguments extend `LocalEllipticGradientFromHessian` while
preserving the supplied Hilbert, measurable and native volume instances.
-/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
@[expose] public noncomputable section
namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_mul_compact_local {U : TopologicalSpace.Opens E}
    {f : E → ℝ} (hf : ContinuousOn f U) {g : E → ℝ} (hg : Continuous g)
    (hgs : tsupport g ⊆ U) : Continuous (fun z ↦ f z * g z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport g
  · exact ((hf z (hgs hz)).continuousAt (U.isOpen.mem_nhds (hgs hz))).mul hg.continuousAt
  · have hgz : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    have heq : (fun y ↦ f y * g y) =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) :=
      hgz.mono fun y hy ↦ by simp only [hy, Pi.zero_apply, mul_zero]
    exact continuousAt_const.congr_of_eventuallyEq heq

private theorem local_test_ibp {U : TopologicalSpace.Opens E}
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (ψ : TestFunction U ℝ ⊤) (v : E) :
    (∫ z : E, f z * fderiv ℝ (ψ : E → ℝ) z v) =
      -(∫ z : E, fderiv ℝ f z v * ψ z) := by
  let dψ : E → ℝ := fun z ↦ fderiv ℝ (ψ : E → ℝ) z v
  have hψd : ContDiff ℝ ∞ (fderiv ℝ (ψ : E → ℝ)) := ψ.contDiff.fderiv_right (by simp)
  have hdψ : Continuous dψ := hψd.continuous.clm_apply continuous_const
  have hdψs : tsupport dψ ⊆ tsupport (ψ : E → ℝ) :=
    (tsupport_comp_subset (g := fun L : E →L[ℝ] ℝ ↦ L v) (by simp)
      (fderiv ℝ (ψ : E → ℝ))).trans (tsupport_fderiv_subset ℝ)
  have hdψc : HasCompactSupport dψ := ψ.hasCompactSupport.mono'
    ((subset_tsupport dψ).trans hdψs)
  have hdf : ContinuousOn (fun z ↦ fderiv ℝ f z v) U := by
    intro z hz
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
      ((hf z hz).contDiffAt (U.isOpen.mem_nhds hz)).fderiv_right (by simp)
    exact (hfd.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (continuous_mul_compact_local hdf ψ.continuous ψ.tsupport_subset).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_left
  · exact (continuous_mul_compact_local hf.continuousOn hdψ (hdψs.trans ψ.tsupport_subset)).integrable_of_hasCompactSupport
      hdψc.mul_left
  · exact (continuous_mul_compact_local hf.continuousOn ψ.continuous ψ.tsupport_subset).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_left
  · intro z hz
    exact ((hf z (ψ.tsupport_subset hz)).contDiffAt (U.isOpen.mem_nhds (ψ.tsupport_subset hz))).differentiableAt (by simp)
  · intro z _
    exact ψ.contDiff.differentiable (by simp) z

private theorem weak_flux_divergence {U : TopologicalSpace.Opens E} {X : E → E} {f : E → ℝ}
    (hX : ContDiffOn ℝ ∞ X U) (hf : ContinuousOn f U)
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, inner ℝ (X x) (_root_.gradient (ψ : E → ℝ) x)) =
        ∫ x in U, f x * ψ x) :
    ∀ x ∈ (U : Set E),
      (∑ i, inner ℝ (fderiv ℝ X x (stdOrthonormalBasis ℝ E i))
        (stdOrthonormalBasis ℝ E i)) = -f x := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let d : Fin (Module.finrank ℝ E) → E → ℝ := fun i x ↦
    fderiv ℝ (fun y ↦ inner ℝ (X y) (b i)) x (b i)
  let D : E → ℝ := fun x ↦ ∑ i, d i x
  have hd (i : Fin (Module.finrank ℝ E)) : ContinuousOn (d i) U :=
    (((hX.inner ℝ contDiffOn_const).fderiv_of_isOpen (m := ∞) U.isOpen (by simp)).clm_apply
      contDiffOn_const).continuousOn
  have hD : ContinuousOn D U := continuousOn_finsetSum _ (fun i _ ↦ hd i)
  have htest (ψ : TestFunction U ℝ ⊤) : (∫ x, (D x + f x) * ψ x) = 0 := by
    have hmul (q : E → ℝ) (hq : ContinuousOn q U) :
        Integrable (fun x ↦ q x * ψ x) :=
      (continuous_mul_compact_local hq ψ.continuous ψ.tsupport_subset).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_left
    have hdir (i : Fin (Module.finrank ℝ E)) :
        Integrable (fun x ↦ inner ℝ (X x) (b i) * fderiv ℝ (ψ : E → ℝ) x (b i)) := by
      have hdψ := (ψ.contDiff.continuous_fderiv (by simp)).clm_apply
        (continuous_const : Continuous (fun _ : E ↦ b i))
      have hs : tsupport (fun x ↦ fderiv ℝ (ψ : E → ℝ) x (b i)) ⊆
          tsupport (ψ : E → ℝ) := tsupport_fderiv_apply_subset ℝ _
      have hkc : HasCompactSupport (fun x ↦ fderiv ℝ (ψ : E → ℝ) x (b i)) :=
        ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs
      exact (continuous_mul_compact_local (hX.continuousOn.inner continuousOn_const)
        hdψ (hs.trans ψ.tsupport_subset)).integrable_of_hasCompactSupport
        hkc.mul_left
    have hflux (x : E) : inner ℝ (X x) (_root_.gradient (ψ : E → ℝ) x) =
        ∑ i, inner ℝ (X x) (b i) * fderiv ℝ (ψ : E → ℝ) x (b i) := by
      rw [← b.sum_inner_mul_inner (X x) (_root_.gradient (ψ : E → ℝ) x)]
      apply Finset.sum_congr rfl
      intro i _
      simp only [inner_gradient_right, RCLike.conj_to_real]
    have hIBP : (∫ x, inner ℝ (X x) (_root_.gradient (ψ : E → ℝ) x)) =
        -(∫ x, D x * ψ x) := by
      simp_rw [hflux]
      rw [integral_finsetSum _ (fun i _ ↦ hdir i)]
      simp_rw [local_test_ibp (hX.inner ℝ contDiffOn_const) ψ]
      rw [Finset.sum_neg_distrib]
      congr 1
      simp only [D, Finset.sum_mul]
      exact (integral_finsetSum _ (fun i _ ↦ hmul (d i) (hd i))).symm
    have hL : (∫ x in U, inner ℝ (X x) (_root_.gradient (ψ : E → ℝ) x)) =
        ∫ x, inner ℝ (X x) (_root_.gradient (ψ : E → ℝ) x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp only [_root_.gradient, fderiv_of_notMem_tsupport ℝ
        (fun hm ↦ hx (ψ.tsupport_subset hm)), map_zero, inner_zero_right]
    have hR : (∫ x in U, f x * ψ x) = ∫ x, f x * ψ x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
    have he := hweak ψ
    rw [hL, hR, hIBP] at he
    simp_rw [add_mul]
    rw [integral_add (hmul D hD) (hmul f hf)]
    linarith
  have hae : ∀ᵐ x ∂volume, x ∈ U → (D x + f x) = 0 := by
    apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hD.add hf).locallyIntegrableOn U.isOpen.measurableSet)
    intro φ hφ hφc hφU
    have h := htest (⟨φ, hφ, hφc, hφU⟩ : TestFunction U ℝ ⊤)
    change (∫ x, (D x + f x) * φ x) = 0 at h
    simpa only [Pi.add_apply, smul_eq_mul, mul_comm] using h
  have hzero : EqOn (fun x ↦ D x + f x) (fun _ ↦ (0 : ℝ)) (U : Set E) :=
    volume.eqOn_open_of_ae_eq ((ae_restrict_iff' U.isOpen.measurableSet).mpr hae)
      U.isOpen (hD.add hf) continuousOn_const
  intro x hx
  have hxD := hzero hx
  have hXx : DifferentiableAt ℝ X x :=
    ((hX x hx).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have he (i : Fin (Module.finrank ℝ E)) : d i x =
      inner ℝ (fderiv ℝ X x (b i)) (b i) := by
    dsimp only [d]
    simp only [fderiv_inner_apply ℝ hXx (differentiableAt_const (b i)),
      fderiv_const_apply, zero_apply, inner_zero_right, zero_add]
  have heD : D x = ∑ i, inner ℝ (fderiv ℝ X x (b i)) (b i) := by
    simp only [D, he]
  change D x + f x = 0 at hxD
  rw [heD] at hxD
  exact eq_neg_of_add_eq_zero_left hxD

/-- The original coefficient contributes its own first-derivative term. -/
private theorem weak_scalar_nondivergence {U : TopologicalSpace.Opens E}
    {A : E → E →L[ℝ] E} {u f : E → ℝ}
    (hA : ContDiffOn ℝ ∞ A U) (hu : ContDiffOn ℝ ∞ u U) (hf : ContinuousOn f U)
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, inner ℝ (A x (_root_.gradient u x)) (_root_.gradient (ψ : E → ℝ) x)) =
        ∫ x in U, f x * ψ x) :
    ∀ x ∈ (U : Set E),
      (∑ i, inner ℝ (A x (fderiv ℝ (_root_.gradient u) x (stdOrthonormalBasis ℝ E i)))
        (stdOrthonormalBasis ℝ E i)) = -f x -
      ∑ i, inner ℝ (fderiv ℝ A x (stdOrthonormalBasis ℝ E i) (_root_.gradient u x))
        (stdOrthonormalBasis ℝ E i) := by
  have hG : ContDiffOn ℝ ∞ (_root_.gradient u) U :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen U.isOpen (by simp))
  have hdiv := weak_flux_divergence (hA.clm_apply hG) hf hweak
  intro x hx
  have hAx := ((hA x hx).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hGx := ((hG x hx).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have h := hdiv x hx
  simp only [fderiv_clm_apply hAx hGx, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, inner_add_left,
    Finset.sum_add_distrib] at h
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private theorem smooth_gradient {U : Set E} (hU : IsOpen U) {u : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (_root_.gradient u) U :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen hU (by simp))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_mul {χ u : E → ℝ} {x : E}
    (hχ : DifferentiableAt ℝ χ x) (hu : DifferentiableAt ℝ u x) :
    _root_.gradient (fun y ↦ χ y * u y) x =
      χ x • _root_.gradient u x + u x • _root_.gradient χ x := by
  simp only [_root_.gradient, fderiv_fun_mul hχ hu, map_add, map_smul]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem cutoff_gradient_fderiv {U : Set E} (hU : IsOpen U)
    {χ u : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hu : ContDiffOn ℝ ∞ u U)
    {x : E} (hx : x ∈ U) :
    fderiv ℝ (_root_.gradient (fun y ↦ χ y * u y)) x =
      (χ x • fderiv ℝ (_root_.gradient u) x +
        (fderiv ℝ χ x).smulRight (_root_.gradient u x)) +
      (u x • fderiv ℝ (_root_.gradient χ) x +
        (fderiv ℝ u x).smulRight (_root_.gradient χ x)) := by
  have hχx := hχ.differentiable (by simp) x
  have hux := ((hu x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hGu := smooth_gradient hU hu
  have hGχ := smooth_gradient hU hχ.contDiffOn
  have hGux := ((hGu x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hGχx := ((hGχ x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have heq : _root_.gradient (fun y ↦ χ y * u y) =ᶠ[𝓝 x]
      (fun y ↦ χ y • _root_.gradient u y + u y • _root_.gradient χ y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact gradient_mul (hχ.differentiable (by simp) y)
      (((hu y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
  rw [heq.fderiv_eq]
  rw [fderiv_fun_add (f := fun y ↦ χ y • _root_.gradient u y)
      (g := fun y ↦ u y • _root_.gradient χ y) (hχx.smul hGux) (hux.smul hGχx),
    fderiv_fun_smul hχx hGux, fderiv_fun_smul hux hGχx]

private abbrev traceProduct (A H : E →L[ℝ] E) : ℝ :=
  ∑ i, inner ℝ (A (H (stdOrthonormalBasis ℝ E i))) (stdOrthonormalBasis ℝ E i)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem traceProduct_add (A H J : E →L[ℝ] E) :
    traceProduct A (H + J) = traceProduct A H + traceProduct A J := by
  simp only [traceProduct, add_apply, map_add, inner_add_left,
    Finset.sum_add_distrib]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem traceProduct_smul (A H : E →L[ℝ] E) (c : ℝ) :
    traceProduct A (c • H) = c * traceProduct A H := by
  simp only [traceProduct, smul_apply, map_smul, real_inner_smul_left,
    Finset.mul_sum]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_traceProduct_le (A H : E →L[ℝ] E) :
    ‖traceProduct A H‖ ≤ (Module.finrank ℝ E : ℝ) * ‖A‖ * ‖H‖ := by
  apply (norm_sum_le _ _).trans
  calc
    ∑ i, ‖inner ℝ (A (H (stdOrthonormalBasis ℝ E i))) (stdOrthonormalBasis ℝ E i)‖ ≤
        ∑ _i : Fin (Module.finrank ℝ E), ‖A‖ * ‖H‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hb := (stdOrthonormalBasis ℝ E).norm_eq_one i
      calc
        _ ≤ ‖A (H (stdOrthonormalBasis ℝ E i))‖ * ‖stdOrthonormalBasis ℝ E i‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖A‖ * (‖H‖ * ‖stdOrthonormalBasis ℝ E i‖) * ‖stdOrthonormalBasis ℝ E i‖ :=
          mul_le_mul_of_nonneg_right
            ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (H.le_opNorm _) (norm_nonneg _)))
            (norm_nonneg _)
        _ = _ := by rw [hb]; ring
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem cutoff_hessian_norm {U : Set E} (hU : IsOpen U)
    {χ u : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hu : ContDiffOn ℝ ∞ u U)
    {x : E} (hx : x ∈ U) {M : ℝ} (hM : 0 ≤ M)
    (hχn : ‖χ x‖ ≤ 1) (hDχ : ‖fderiv ℝ χ x‖ ≤ M)
    (hHχ : ‖fderiv ℝ (_root_.gradient χ) x‖ ≤ M) :
    ‖fderiv ℝ (_root_.gradient (fun y ↦ χ y * u y)) x‖ ≤
      (1 + 2 * M) * (‖fderiv ℝ (_root_.gradient u) x‖ +
        ‖_root_.gradient u x‖ + ‖u x‖) := by
  rw [cutoff_gradient_fderiv hU hχ hu hx]
  have hnorm (v : E → ℝ) : ‖_root_.gradient v x‖ = ‖fderiv ℝ v x‖ :=
    (InnerProductSpace.toDual ℝ E).symm.norm_map _
  have he := (norm_add_le
    (χ x • fderiv ℝ (_root_.gradient u) x + (fderiv ℝ χ x).smulRight (_root_.gradient u x))
    (u x • fderiv ℝ (_root_.gradient χ) x + (fderiv ℝ u x).smulRight (_root_.gradient χ x))).trans
      (add_le_add (norm_add_le _ _) (norm_add_le _ _))
  simp only [norm_smul, ContinuousLinearMap.norm_smulRight_apply, ← hnorm u,
    hnorm χ] at he
  have he' : ‖χ x‖ * ‖fderiv ℝ (_root_.gradient u) x‖ +
      ‖fderiv ℝ χ x‖ * ‖_root_.gradient u x‖ +
      (‖u x‖ * ‖fderiv ℝ (_root_.gradient χ) x‖ +
        ‖_root_.gradient u x‖ * ‖fderiv ℝ χ x‖) ≤
      1 * ‖fderiv ℝ (_root_.gradient u) x‖ + M * ‖_root_.gradient u x‖ +
        (‖u x‖ * M + ‖_root_.gradient u x‖ * M) := by gcongr
  apply he.trans (he'.trans _)
  nlinarith [norm_nonneg (fderiv ℝ (_root_.gradient u) x), norm_nonneg (_root_.gradient u x),
    norm_nonneg (u x), mul_nonneg hM (norm_nonneg (fderiv ℝ (_root_.gradient u) x)),
    mul_nonneg hM (norm_nonneg (u x))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem smooth_cutoff_product {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ U) {v : E → F} (hv : ContDiffOn ℝ ∞ v U) :
    ContDiff ℝ ∞ (fun x ↦ χ x • v x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul ((hv x (hs hx)).contDiffAt (hU.mem_nhds (hs hx)))
  · have hzero : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have heq : (fun y ↦ χ y • v y) =ᶠ[𝓝 x] (fun _ ↦ (0 : F)) :=
      hzero.mono fun y hy ↦ by simp only [hy, Pi.zero_apply, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq heq

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_global_coercive_extension
    {a : E} {r R c : ℝ} (hr : 0 < r) (hrR : r < R)
    {A : E → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A (Metric.ball a R))
    (hAc : ∀ x ∈ Metric.ball a R, ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) :
    ∃ B : E → E →L[ℝ] E, ContDiff ℝ ∞ B ∧ EqOn B A (Metric.closedBall a r) ∧
      ∀ x v, c * ‖v‖ ^ 2 ≤ inner ℝ (B x v) v := by
  let s := (r + R) / 2
  have hrs : r < s := by dsimp only [s]; linarith
  have hsR : s < R := by dsimp only [s]; linarith
  obtain ⟨K, _hK, hcut⟩ := exists_smooth_ball_cutoff (E := E)
  obtain ⟨χ, hχ, _hχc, hχs, hχone, hχrange, _hχder⟩ := hcut a r s hr hrs
  have hχU : tsupport χ ⊆ Metric.ball a R := hχs.trans (Metric.closedBall_subset_ball hsR)
  let I : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  let B : E → E →L[ℝ] E := fun x ↦ χ x • A x + (1 - χ x) • I
  have hBs : ContDiff ℝ ∞ B :=
    (smooth_cutoff_product Metric.isOpen_ball hχ hχU hA).add
      ((contDiff_const.sub hχ).smul contDiff_const)
  refine ⟨B, hBs, ?_, ?_⟩
  · intro x hx
    simp only [B, hχone x hx, one_smul, sub_self, zero_smul, add_zero]
  · intro x v
    have hIv : inner ℝ (I v) v = c * ‖v‖ ^ 2 := by
      simp only [I, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    by_cases hx : x ∈ Metric.ball a R
    · change c * ‖v‖ ^ 2 ≤ inner ℝ ((χ x • A x + (1 - χ x) • I) v) v
      simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left, hIv]
      have h := mul_le_mul_of_nonneg_left (hAc x hx v) (hχrange x).1
      nlinarith
    · have hzero : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun hz ↦ hx (hχU hz))
      simp only [B, hzero, zero_smul, sub_zero, one_smul, zero_add, hIv, le_refl]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_coefficient_drift_le (DA : E →L[ℝ] E →L[ℝ] E) (G : E) :
    ‖∑ i, inner ℝ (DA (stdOrthonormalBasis ℝ E i) G) (stdOrthonormalBasis ℝ E i)‖ ≤
      (Module.finrank ℝ E : ℝ) * ‖DA‖ * ‖G‖ := by
  apply (norm_sum_le _ _).trans
  calc
    ∑ i, ‖inner ℝ (DA (stdOrthonormalBasis ℝ E i) G) (stdOrthonormalBasis ℝ E i)‖ ≤
        ∑ _i : Fin (Module.finrank ℝ E), ‖DA‖ * ‖G‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hb := (stdOrthonormalBasis ℝ E).norm_eq_one i
      calc
        _ ≤ ‖DA (stdOrthonormalBasis ℝ E i) G‖ * ‖stdOrthonormalBasis ℝ E i‖ := norm_inner_le_norm _ _
        _ ≤ (‖DA‖ * ‖stdOrthonormalBasis ℝ E i‖ * ‖G‖) * ‖stdOrthonormalBasis ℝ E i‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm₂ DA _ G
        _ = _ := by rw [hb]; ring
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring


private theorem cutoff_lp_bound
    {F G H J : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedAddCommGroup H] [NormedAddCommGroup J]
    {U : Set E} (hU : MeasurableSet U) {Φ : E → F}
    (hΦ : AEStronglyMeasurable Φ volume) (hs : Function.support Φ ⊆ U)
    {g : E → G} {h : E → H} {j : E → J} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hg : MemLp g p (volume.restrict U)) (hh : MemLp h p (volume.restrict U))
    (hj : MemLp j p (volume.restrict U)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x ∈ U, ‖Φ x‖ ≤ K * (‖g x‖ + ‖h x‖ + ‖j x‖)) :
    (eLpNorm Φ p volume).toReal ≤ K *
      ((eLpNorm g p (volume.restrict U)).toReal +
        (eLpNorm h p (volume.restrict U)).toReal +
        (eLpNorm j p (volume.restrict U)).toReal) := by
  let μ := volume.restrict U
  let q : E → ℝ := fun x ↦ ‖g x‖ + ‖h x‖ + ‖j x‖
  have hq : MemLp q p μ := (hg.norm.add hh.norm).add hj.norm
  have hb' : ∀ᵐ x ∂μ, ‖Φ x‖ ≤ K * ‖q x‖ := by
    filter_upwards [ae_restrict_mem hU] with x hx
    simpa only [q, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖g x‖ + ‖h x‖ + ‖j x‖)] using hb x hx
  have hbound := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hΦ.restrict hb' p
  have hsum : eLpNorm q p μ ≤ eLpNorm g p μ + eLpNorm h p μ + eLpNorm j p μ := by
    calc
      _ ≤ eLpNorm (fun x ↦ ‖g x‖ + ‖h x‖) p μ + eLpNorm (fun x ↦ ‖j x‖) p μ :=
        eLpNorm_add_le hp
      _ ≤ (eLpNorm (fun x ↦ ‖g x‖) p μ + eLpNorm (fun x ↦ ‖h x‖) p μ) +
          eLpNorm (fun x ↦ ‖j x‖) p μ := add_le_add (eLpNorm_add_le (f := fun x ↦ ‖g x‖) (g := fun x ↦ ‖h x‖) hp) le_rfl
      _ = _ := by rw [eLpNorm_norm _ hg.aestronglyMeasurable,
          eLpNorm_norm _ hh.aestronglyMeasurable, eLpNorm_norm _ hj.aestronglyMeasurable]
  have hsumR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hg.eLpNorm_ne_top, hh.eLpNorm_ne_top⟩,
      hj.eLpNorm_ne_top⟩) hsum
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hg.eLpNorm_ne_top, hh.eLpNorm_ne_top⟩)
      hj.eLpNorm_ne_top, ENNReal.toReal_add hg.eLpNorm_ne_top hh.eLpNorm_ne_top] at hsumR
  rw [← eLpNorm_restrict_eq_of_support_subset hΦ hs (p := p)]
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq.eLpNorm_ne_top) hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_left hsumR hK)

private theorem norm_two_le_lp {F : Type*} [NormedAddCommGroup F]
    {a : E} {R q : ℝ} {f : E → F} (hq : 2 < q)
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict (Metric.ball a R))) :
    (eLpNorm f 2 (volume.restrict (Metric.ball a R))).toReal ≤
      ((volume (Metric.ball a R)) ^ (1 / 2 - 1 / q : ℝ)).toReal *
        (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Metric.ball a R))).toReal := by
  have hqpos : 0 < q := lt_trans (by norm_num) hq
  have he : 0 ≤ 1 / (2 : ℝ) - 1 / q :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hq.le)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (ENNReal.ofReal_le_ofReal hq.le) hf.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.toReal_ofReal hqpos.le] at h
  have hn : eLpNorm f (ENNReal.ofReal q) (volume.restrict (Metric.ball a R)) *
      (volume (Metric.ball a R)) ^ (1 / 2 - 1 / q : ℝ) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg he measure_ball_lt_top.ne)
  simpa only [ENNReal.ofReal_ofNat] using
    (ENNReal.toReal_mono hn h).trans_eq (by rw [ENNReal.toReal_mul, mul_comm])

omit [MeasurableSpace E] [BorelSpace E] in
private theorem cutoff_operator_norm {U : Set E} (hU : IsOpen U)
    (hdim : Module.finrank ℝ E = 2)
    {χ u f : E → ℝ} {A : E → E →L[ℝ] E}
    (hχ : ContDiff ℝ ∞ χ) (hu : ContDiffOn ℝ ∞ u U)
    {x : E} (hx : x ∈ U) {M : ℝ} (hM : 0 ≤ M)
    (hχn : ‖χ x‖ ≤ 1) (hDχ : ‖fderiv ℝ χ x‖ ≤ M)
    (hHχ : ‖fderiv ℝ (_root_.gradient χ) x‖ ≤ M)
    (hA : ‖A x‖ ≤ M) (hDA : ‖fderiv ℝ A x‖ ≤ M)
    (heq : traceProduct (A x) (fderiv ℝ (_root_.gradient u) x) = -f x -
      ∑ i, inner ℝ (fderiv ℝ A x (stdOrthonormalBasis ℝ E i) (_root_.gradient u x))
        (stdOrthonormalBasis ℝ E i)) :
    ‖traceProduct (A x) (fderiv ℝ (_root_.gradient (fun y ↦ χ y * u y)) x)‖ ≤
      (1 + 2 * M + 6 * M ^ 2) * (‖f x‖ + ‖_root_.gradient u x‖ + ‖u x‖) := by
  have htrace : ‖traceProduct (A x) (fderiv ℝ (_root_.gradient u) x)‖ ≤
      ‖f x‖ + 2 * M * ‖_root_.gradient u x‖ := by
    rw [heq]
    apply (norm_sub_le _ _).trans
    rw [norm_neg]
    apply add_le_add le_rfl
    have hd := norm_coefficient_drift_le (fderiv ℝ A x) (_root_.gradient u x)
    conv at hd => rhs; rw [hdim]
    norm_num only [Nat.cast_ofNat] at hd
    exact hd.trans (by gcongr)
  have hnorm (v : E → ℝ) : ‖_root_.gradient v x‖ = ‖fderiv ℝ v x‖ :=
    (InnerProductSpace.toDual ℝ E).symm.norm_map _
  have hcross (v : E → ℝ) (w : E) :
      ‖traceProduct (A x) ((fderiv ℝ v x).smulRight w)‖ ≤ 2 * M * (‖fderiv ℝ v x‖ * ‖w‖) := by
    have ht := norm_traceProduct_le (A x) ((fderiv ℝ v x).smulRight w)
    rw [hdim, ContinuousLinearMap.norm_smulRight_apply] at ht
    norm_num only [Nat.cast_ofNat] at ht
    exact ht.trans (by gcongr)
  have hcut : ‖traceProduct (A x) (fderiv ℝ (_root_.gradient χ) x)‖ ≤ 2 * M * M := by
    have ht := norm_traceProduct_le (A x) (fderiv ℝ (_root_.gradient χ) x)
    rw [hdim] at ht
    norm_num only [Nat.cast_ofNat] at ht
    exact ht.trans (by gcongr)
  rw [cutoff_gradient_fderiv hU hχ hu hx]
  simp only [traceProduct_add, traceProduct_smul]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  rw [norm_mul, norm_mul]
  have hc₁ := hcross χ (_root_.gradient u x)
  have hc₂ := hcross u (_root_.gradient χ x)
  rw [← hnorm u, hnorm χ] at hc₂
  calc
    _ ≤ 1 * (‖f x‖ + 2 * M * ‖_root_.gradient u x‖) +
        2 * M * (M * ‖_root_.gradient u x‖) +
        (‖u x‖ * (2 * M * M) + 2 * M * (‖_root_.gradient u x‖ * M)) := by
      gcongr
      · exact hc₁.trans (by gcongr)
      · exact hc₂.trans (by gcongr)
    _ ≤ _ := by
      nlinarith [norm_nonneg (f x), norm_nonneg (_root_.gradient u x), norm_nonneg (u x),
        mul_nonneg hM (norm_nonneg (f x)), mul_nonneg hM (norm_nonneg (u x)),
        mul_nonneg (sq_nonneg M) (norm_nonneg (f x)),
        mul_nonneg (sq_nonneg M) (norm_nonneg (_root_.gradient u x)),
        mul_nonneg (sq_nonneg M) (norm_nonneg (u x))]

/-- Interior gradient control for every real `q > 2` from the genuine weak equation,
outer Lq data, and the outer L2 norm of the actual derivative of the gradient. -/
theorem local_elliptic_gradient_lp_bound_of_hessian (q : ℝ) (hq : 2 < q)
    (hdim : Module.finrank ℝ E = 2)
    {a : E} {r R c : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    {A : E → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A (Metric.ball a R))
    (hAc : ∀ x ∈ Metric.ball a R, ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u f : E → ℝ}, ContDiffOn ℝ ∞ u (Metric.ball a R) →
        ContDiffOn ℝ ∞ f (Metric.ball a R) →
        MemLp u (ENNReal.ofReal q) (volume.restrict (Metric.ball a R)) →
        MemLp (_root_.gradient u) (ENNReal.ofReal q) (volume.restrict (Metric.ball a R)) →
        MemLp f (ENNReal.ofReal q) (volume.restrict (Metric.ball a R)) →
        MemLp (fderiv ℝ (_root_.gradient u)) 2 (volume.restrict (Metric.ball a R)) →
        (∀ ψ : TestFunction ⟨Metric.ball a R, Metric.isOpen_ball⟩ ℝ ⊤,
          (∫ x in Metric.ball a R, inner ℝ (A x (_root_.gradient u x))
            (_root_.gradient (ψ : E → ℝ) x)) = ∫ x in Metric.ball a R, f x * ψ x) →
        ∀ x ∈ Metric.ball a r, ‖_root_.gradient u x‖ ≤
          C * ((eLpNorm f (ENNReal.ofReal q) (volume.restrict (Metric.ball a R))).toReal +
            (eLpNorm u (ENNReal.ofReal q) (volume.restrict (Metric.ball a R))).toReal +
            (eLpNorm (_root_.gradient u) (ENNReal.ofReal q) (volume.restrict (Metric.ball a R))).toReal +
            (eLpNorm (fderiv ℝ (_root_.gradient u)) 2 (volume.restrict (Metric.ball a R))).toReal) := by
  classical
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    exact_mod_cast ENNReal.ofReal_le_ofReal hq.le
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq2
  let s := (r + R) / 2
  have hrs : r < s := by dsimp only [s]; linarith
  have hsR : s < R := by dsimp only [s]; linarith
  have hs : 0 < s := hr.trans hrs
  have hSU : Metric.closedBall a s ⊆ Metric.ball a R := Metric.closedBall_subset_ball hsR
  obtain ⟨_, _, hcut⟩ := exists_smooth_ball_cutoff (E := E)
  obtain ⟨χ, hχ, hχc, hχs, hχone, hχrange, _⟩ := hcut a r s hr hrs
  have hχU := hχs.trans hSU
  obtain ⟨B, hB, hBA, hBc⟩ := exists_global_coercive_extension hs hsR hA hAc
  have hDA := hA.fderiv_of_isOpen (m := ∞) Metric.isOpen_ball (by simp)
  have hDχ := hχ.fderiv_right (m := ∞) (by simp)
  have hGχ : ContDiff ℝ ∞ (_root_.gradient χ) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp hDχ
  have hHχ := hGχ.fderiv_right (m := ∞) (by simp)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall a s).exists_bound_of_continuousOn
    (f := fun x ↦ ‖A x‖ + ‖fderiv ℝ A x‖ + ‖fderiv ℝ χ x‖ +
      ‖fderiv ℝ (_root_.gradient χ) x‖)
    ((((hA.continuousOn.mono hSU).norm.add (hDA.continuousOn.mono hSU).norm).add
      hDχ.continuous.continuousOn.norm).add hHχ.continuous.continuousOn.norm)
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  have hb (x : E) (hx : x ∈ Metric.closedBall a s) :
      ‖A x‖ ≤ M ∧ ‖fderiv ℝ A x‖ ≤ M ∧ ‖fderiv ℝ χ x‖ ≤ M ∧
        ‖fderiv ℝ (_root_.gradient χ) x‖ ≤ M := by
    have h := (hM₀ x hx).trans (le_max_right 0 M₀)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    have h₁ := norm_nonneg (A x)
    have h₂ := norm_nonneg (fderiv ℝ A x)
    have h₃ := norm_nonneg (fderiv ℝ χ x)
    have h₄ := norm_nonneg (fderiv ℝ (_root_.gradient χ) x)
    change _ ≤ M at h
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall a s).exists_bound_of_continuousOn hB.continuous.continuousOn
  obtain ⟨D₀, hD₀⟩ := (isCompact_closedBall a s).exists_bound_of_continuousOn
    (hB.continuous_fderiv (by simp)).continuousOn
  let L := max 0 L₀ + 1
  let D := max 0 D₀
  have hL : 0 < L := by dsimp only [L]; positivity
  have hD : 0 ≤ D := le_max_left _ _
  have hBL (x : E) (hx : x ∈ Metric.closedBall a s) : ‖B x‖ ≤ L :=
    (hL₀ x hx).trans (by dsimp only [L]; linarith [le_max_right 0 L₀])
  have hBD (x : E) (hx : x ∈ Metric.closedBall a s) : ‖fderiv ℝ B x‖ ≤ D :=
    (hD₀ x hx).trans (le_max_right _ _)
  obtain ⟨C₀, hC₀, hnative⟩ := exists_uniform_native_gradient_lp_bound q hq hdim c L D s hc hL hD hs
  let K := 1 + 2 * M + 6 * M ^ 2
  let J := 1 + 2 * M
  let Q := ((volume (Metric.ball a R)) ^ (1 / 2 - 1 / q : ℝ)).toReal
  let T := K + J * (1 + Q)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  have hT : 0 < T := by dsimp only [T]; positivity
  refine ⟨C₀ * T, mul_pos hC₀ hT, ?_⟩
  intro u f hus hfs hu hG hf hH hweak
  let μ := volume.restrict (Metric.ball a R)
  let w : E → ℝ := fun y ↦ χ y * u y
  have hw : ContDiff ℝ ∞ w := smooth_cutoff_product Metric.isOpen_ball hχ hχU hus
  have hwc : HasCompactSupport w := hχc.mul_right
  have hws : tsupport w ⊆ Metric.closedBall a s := tsupport_mul_subset_left.trans hχs
  have hGw : ContDiff ℝ ∞ (_root_.gradient w) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (hw.fderiv_right (by simp))
  have hHw : Continuous (fderiv ℝ (_root_.gradient w)) := hGw.continuous_fderiv (by simp)
  have hGws : tsupport (_root_.gradient w) ⊆ tsupport w :=
    (tsupport_comp_subset (g := (InnerProductSpace.toDual ℝ E).symm) (map_zero _)
      (fderiv ℝ w)).trans (tsupport_fderiv_subset ℝ)
  have hHws : tsupport (fderiv ℝ (_root_.gradient w)) ⊆ Metric.closedBall a s :=
    (tsupport_fderiv_subset ℝ).trans (hGws.trans hws)
  have hHzero (x : E) (hx : x ∉ Metric.closedBall a s) :
      fderiv ℝ (_root_.gradient w) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz ↦ hx (hHws hz))
  let F : E → ℝ := fun x ↦ traceProduct (B x) (fderiv ℝ (_root_.gradient w) x)
  have hFc : Continuous F := by
    dsimp only [F, traceProduct]
    exact continuous_finsetSum _ fun i _ ↦
      (hB.continuous.clm_apply (hHw.clm_apply continuous_const)).inner continuous_const
  have hFzero (x : E) (hx : x ∉ Metric.closedBall a s) : F x = 0 := by
    simp only [F, traceProduct, hHzero x hx, zero_apply, map_zero, inner_zero_left,
      Finset.sum_const_zero]
  have hFs : Function.support F ⊆ Metric.ball a R := by
    intro x hx
    by_contra h
    exact hx (hFzero x (fun hxS ↦ h (hSU hxS)))
  have hnondiv := weak_scalar_nondivergence hA hus hfs.continuousOn hweak
  have hFnorm : (eLpNorm F (ENNReal.ofReal q) volume).toReal ≤ K *
      ((eLpNorm f (ENNReal.ofReal q) μ).toReal + (eLpNorm (_root_.gradient u) (ENNReal.ofReal q) μ).toReal +
        (eLpNorm u (ENNReal.ofReal q) μ).toReal) := by
    apply cutoff_lp_bound Metric.isOpen_ball.measurableSet hFc.aestronglyMeasurable hFs
      hq1 hf hG hu hK.le
    intro x hx
    by_cases hxS : x ∈ Metric.closedBall a s
    · dsimp only [F]
      rw [hBA hxS]
      exact cutoff_operator_norm Metric.isOpen_ball hdim hχ hus hx hM
        (by rw [Real.norm_eq_abs, abs_of_nonneg (hχrange x).1]; exact (hχrange x).2)
        (hb x hxS).2.2.1 (hb x hxS).2.2.2 (hb x hxS).1 (hb x hxS).2.1 (hnondiv x hx)
    · rw [hFzero x hxS, norm_zero]
      positivity
  let : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hu₂ : MemLp u 2 μ := hu.mono_exponent hq2
  have hG₂ : MemLp (_root_.gradient u) 2 μ := hG.mono_exponent hq2
  have hHnorm : (eLpNorm (fderiv ℝ (_root_.gradient w)) 2 volume).toReal ≤ J *
      ((eLpNorm (fderiv ℝ (_root_.gradient u)) 2 μ).toReal +
        (eLpNorm (_root_.gradient u) 2 μ).toReal + (eLpNorm u 2 μ).toReal) := by
    apply cutoff_lp_bound Metric.isOpen_ball.measurableSet hHw.aestronglyMeasurable
      ((subset_tsupport _).trans (hHws.trans hSU)) (by norm_num) hH hG₂ hu₂ hJ.le
    intro x hx
    by_cases hxS : x ∈ Metric.closedBall a s
    · exact cutoff_hessian_norm Metric.isOpen_ball hχ hus hx hM
        (by rw [Real.norm_eq_abs, abs_of_nonneg (hχrange x).1]; exact (hχrange x).2)
        (hb x hxS).2.2.1 (hb x hxS).2.2.2
    · rw [hHzero x hxS, norm_zero]
      positivity
  let N := (eLpNorm f (ENNReal.ofReal q) μ).toReal + (eLpNorm u (ENNReal.ofReal q) μ).toReal +
    (eLpNorm (_root_.gradient u) (ENNReal.ofReal q) μ).toReal +
    (eLpNorm (fderiv ℝ (_root_.gradient u)) 2 μ).toReal
  have hfn := ENNReal.toReal_nonneg (a := eLpNorm f (ENNReal.ofReal q) μ)
  have hun := ENNReal.toReal_nonneg (a := eLpNorm u (ENNReal.ofReal q) μ)
  have hgn := ENNReal.toReal_nonneg (a := eLpNorm (_root_.gradient u) (ENNReal.ofReal q) μ)
  have hhn := ENNReal.toReal_nonneg (a := eLpNorm (fderiv ℝ (_root_.gradient u)) 2 μ)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hFbound : (eLpNorm F (ENNReal.ofReal q) volume).toReal ≤ K * N := by
    apply hFnorm.trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    dsimp only [N]
    linarith
  have hHbound : (eLpNorm (fderiv ℝ (_root_.gradient w)) 2 volume).toReal ≤
      J * (1 + Q) * N := by
    have hucomp : (eLpNorm u 2 μ).toReal ≤ Q * (eLpNorm u (ENNReal.ofReal q) μ).toReal :=
      norm_two_le_lp hq hu
    have hGcomp : (eLpNorm (_root_.gradient u) 2 μ).toReal ≤
        Q * (eLpNorm (_root_.gradient u) (ENNReal.ofReal q) μ).toReal := norm_two_le_lp hq hG
    have hbase : (eLpNorm (_root_.gradient u) (ENNReal.ofReal q) μ).toReal +
        (eLpNorm u (ENNReal.ofReal q) μ).toReal ≤ N := by
      dsimp only [N]; linarith
    have hhead : (eLpNorm (fderiv ℝ (_root_.gradient u)) 2 μ).toReal ≤ N := by
      dsimp only [N]; linarith
    apply hHnorm.trans
    calc
      _ ≤ J * ((1 + Q) * N) := by
        apply mul_le_mul_of_nonneg_left _ hJ.le
        nlinarith [mul_le_mul_of_nonneg_left hbase hQ]
      _ = _ := by ring
  intro x hx
  have hxS : x ∈ Metric.closedBall a s :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball hrs.le hx)
  have hnative' := hnative a B (hB.of_le (by simp)) (fun z _ v ↦ hBc z v)
    hBL hBD w hw hwc hws x hxS
  have heq : w =ᶠ[𝓝 x] u := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    simp only [w, hχone y (Metric.ball_subset_closedBall hy), one_mul]
  rw [heq.gradient_eq] at hnative'
  change ‖_root_.gradient u x‖ ≤ C₀ *
    ((eLpNorm F (ENNReal.ofReal q) volume).toReal +
      (eLpNorm (fderiv ℝ (_root_.gradient w)) 2 volume).toReal) at hnative'
  apply hnative'.trans
  change C₀ * _ ≤ C₀ * T * N
  calc
    _ ≤ C₀ * (K * N + J * (1 + Q) * N) :=
      mul_le_mul_of_nonneg_left (add_le_add hFbound hHbound) hC₀.le
    _ = _ := by dsimp only [T]; ring

end CriticalPoint
