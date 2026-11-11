module

public import CriticalPoint.Analysis.PlanarFourierFirstJet
public import CriticalPoint.Analysis.WeakL2JetDerivative
public import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Genuine planar weak jets control an actual first derivative

One universal positive constant bounds the actual first derivative at every
point of a real Schwartz function by its genuine native order-four weak-jet
bound on any open set containing its support. The jet is the original native
compact-test recursive L² jet; no pointwise estimate or smooth derivative
identification is assumed.

This is the quantitative Sobolev point-evaluation step for the coefficient-
freezing noncritical harmonic-coordinate construction used in Section 5 of the
source paper. A fixed smooth cutoff of the actual correction, after genuine
elliptic weak-jet estimates and same-domain smoothing, has exactly this input.

Native uniqueness of weak derivatives identifies each actual Schwartz basis
derivative with the corresponding jet child without changing the bound.
Support containment turns restricted L² bounds into global ones. Consequently
the real Laplacian and bilaplacian have L² norms at most twice and four times
the original bound. Actual complexification commutes with the Schwartz
Laplacian and preserves the L² norm. Plancherel and the native Laplacian Fourier
multiplier identify the weighted Fourier norm with the L² norm of
(1-aΔ)²φ, where a=(2π)⁻². Its triangle bound, together with the actual planar
Fourier first-jet theorem, gives the universal pointwise estimate. No claimed
operator norm equals a Hilbert–Schmidt norm and no elliptic estimate is hidden
in these Fourier or derivative-identification steps.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open MeasureTheory FourierTransform
open scoped SchwartzMap Laplacian Real LineDeriv

namespace CriticalPoint

private def planarBesselTwo (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun z : ℂ ↦ ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) f

private theorem planarBesselTwo_eq (f : 𝓢(ℂ, ℂ)) :
    planarBesselTwo f = f - ((2 * π : ℝ) ^ 2)⁻¹ • Δ f := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, smul_smul]
  have hc : ((2 * π : ℝ) ^ 2)⁻¹ * -(2 * π) ^ 2 = -1 := by
    field_simp [Real.pi_ne_zero]
  rw [hc, neg_one_smul, sub_neg_eq_add]
  dsimp only [planarBesselTwo]
  have hs : (fun z : ℂ ↦ ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) =
      (fun _ ↦ (1 : ℂ)) + (fun z ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
    ext z
    simp only [Pi.add_apply, Complex.ofReal_add, Complex.ofReal_one]
  rw [hs, SchwartzMap.fourierMultiplierCLM_apply,
    SchwartzMap.smulLeftCLM_add (by fun_prop) (by fun_prop),
    add_apply, fourierInv_add]
  simp only [SchwartzMap.smulLeftCLM_const, one_smul, ContinuousLinearMap.id_apply,
    fourierInv_fourier_eq, SchwartzMap.fourierMultiplierCLM_apply]
  congr 2
  exact SchwartzMap.smulLeftCLM_ofReal ℂ
    (g := fun z : ℂ ↦ (‖z‖ ^ 2 : ℝ)) (by fun_prop) (𝓕 f)

private theorem planarBesselTwo_two_eq (f : 𝓢(ℂ, ℂ)) :
    planarBesselTwo (planarBesselTwo f) =
      f - (2 * ((2 * π : ℝ) ^ 2)⁻¹) • Δ f + (((2 * π : ℝ) ^ 2)⁻¹ ^ 2) • Δ (Δ f) := by
  rw [planarBesselTwo_eq, planarBesselTwo_eq]
  have hlin : Δ (f - ((2 * π : ℝ) ^ 2)⁻¹ • Δ f) =
      Δ f - ((2 * π : ℝ) ^ 2)⁻¹ • Δ (Δ f) := by
    change (LineDeriv.laplacianCLM ℝ ℂ 𝓢(ℂ, ℂ))
      (f - ((2 * π : ℝ) ^ 2)⁻¹ • Δ f) = _
    rw [map_sub, map_smul]
    rfl
  rw [hlin]
  module

private theorem weighted_fourier_norm_eq (f : 𝓢(ℂ, ℂ)) :
    ‖(SchwartzMap.smulLeftCLM ℂ
      (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ)) (𝓕 f)).toLp 2 (volume : Measure ℂ)‖ =
      ‖(planarBesselTwo (planarBesselTwo f)).toLp 2 (volume : Measure ℂ)‖ := by
  have heq : planarBesselTwo (planarBesselTwo f) =
      SchwartzMap.fourierMultiplierCLM ℂ
        (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ)) f := by
    dsimp only [planarBesselTwo]
    rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
    have hs : ((fun z : ℂ ↦ ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) *
        (fun z : ℂ ↦ ((1 + ‖z‖ ^ 2 : ℝ) : ℂ))) =
          (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ)) := by
      ext z
      simp only [Pi.mul_apply, sq, Complex.ofReal_mul]
    rw [hs]
  rw [heq, SchwartzMap.fourierMultiplierCLM_apply]
  have hn := SchwartzMap.norm_fourier_toL2_eq
    (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ
      (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ)) (𝓕 f)))
  simpa only [fourier_fourierInv_eq] using hn

private theorem norm_triple_linear_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u v w : X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖u - a • v + b • w‖ ≤ ‖u‖ + a * ‖v‖ + b * ‖w‖ := by
  calc
    _ ≤ ‖u - a • v‖ + ‖b • w‖ := norm_add_le _ _
    _ ≤ (‖u‖ + ‖a • v‖) + ‖b • w‖ := add_le_add (norm_sub_le u (a • v)) le_rfl
    _ = _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private theorem weighted_fourier_norm_le (f : 𝓢(ℂ, ℂ)) :
    ‖(SchwartzMap.smulLeftCLM ℂ
      (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ)) (𝓕 f)).toLp 2 (volume : Measure ℂ)‖ ≤
      ‖f.toLp 2 (volume : Measure ℂ)‖ + (2 * ((2 * π : ℝ) ^ 2)⁻¹) * ‖(Δ f).toLp 2 (volume : Measure ℂ)‖ +
        (((2 * π : ℝ) ^ 2)⁻¹ ^ 2) * ‖(Δ (Δ f)).toLp 2 (volume : Measure ℂ)‖ := by
  rw [weighted_fourier_norm_eq, planarBesselTwo_two_eq]
  have hLp : (f - (2 * ((2 * π : ℝ) ^ 2)⁻¹) • Δ f +
      (((2 * π : ℝ) ^ 2)⁻¹ ^ 2) • Δ (Δ f)).toLp 2 (volume : Measure ℂ) =
        f.toLp 2 (volume : Measure ℂ) - (2 * ((2 * π : ℝ) ^ 2)⁻¹) • (Δ f).toLp 2 (volume : Measure ℂ) +
          (((2 * π : ℝ) ^ 2)⁻¹ ^ 2) • (Δ (Δ f)).toLp 2 (volume : Measure ℂ) := by
    exact (SchwartzMap.toLpCLM ℝ ℂ 2 volume).map_add _ _ |>.trans
      (congrArg₂ (· + ·) (by rw [map_sub, map_smul]; rfl) (by rw [map_smul]; rfl))
  have hn := norm_triple_linear_le (X := Lp ℂ 2 (volume : Measure ℂ))
    (a := 2 * ((2 * π : ℝ) ^ 2)⁻¹) (b := (((2 * π : ℝ) ^ 2)⁻¹ ^ 2))
    (f.toLp 2 volume) ((Δ f).toLp 2 volume)
    ((Δ (Δ f)).toLp 2 volume) (by positivity) (by positivity)
  exact (congrArg (fun u : Lp ℂ 2 (volume : Measure ℂ) ↦ ‖u‖) hLp).trans_le hn

/-- The actual physical-space Laplacian and bilaplacian L² norms bound a planar
first derivative uniformly over all centers. -/
private theorem exists_planar_laplacian_first_jet_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(ℂ, ℂ), ∀ x : ℂ,
      ‖fderiv ℝ (f : ℂ → ℂ) x‖ ≤ C *
        (‖f.toLp 2 (volume : Measure ℂ)‖ + (2 * ((2 * π : ℝ) ^ 2)⁻¹) * ‖(Δ f).toLp 2 (volume : Measure ℂ)‖ +
          (((2 * π : ℝ) ^ 2)⁻¹ ^ 2) * ‖(Δ (Δ f)).toLp 2 (volume : Measure ℂ)‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_planar_fourier_first_jet_bound
  exact ⟨C, hC, fun f x ↦ (hbound f x).trans
    (mul_le_mul_of_nonneg_left (weighted_fourier_norm_le f) hC.le)⟩

private theorem real_schwartz_directional_weak {U : TopologicalSpace.Opens ℂ}
    (φ : 𝓢(ℂ, ℝ)) (v : ℂ) (ψ : TestFunction U ℝ ⊤) :
    (∫ x in U, φ x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
      -(∫ x in U, (∂_{v} φ) x * ψ x) := by
  let ψs : 𝓢(ℂ, ℝ) := ψ.hasCompactSupport.toSchwartzMap ψ.contDiff
  have hfull := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := (volume : Measure ℂ)) φ ψs v
  have hL : (∫ x in U, φ x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
      ∫ x, φ x * fderiv ℝ (ψ : ℂ → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (ψ.tsupport_subset h))]
    simp only [zero_apply, mul_zero]
  have hR : (∫ x in U, (∂_{v} φ) x * ψ x) = ∫ x, (∂_{v} φ) x * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
  rw [hL, hR]
  have he : (ψs : ℂ → ℝ) = (ψ : ℂ → ℝ) := rfl
  simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, he] using hfull

private theorem real_schwartz_derivative_jet {U : TopologicalSpace.Opens ℂ}
    {φ : 𝓢(ℂ, ℝ)} {n : ℕ} {B : ℝ} (hj : HasL2WeakJet U (n + 1) φ B)
    (i : Fin (Module.finrank ℝ ℂ)) :
    HasL2WeakJet U n (∂_{stdOrthonormalBasis ℝ ℂ i} φ : 𝓢(ℂ, ℝ)) B := by
  apply hj.weak_derivative
    (((∂_{stdOrthonormalBasis ℝ ℂ i} φ : 𝓢(ℂ, ℝ)).memLp 2 volume).mono_measure
      Measure.restrict_le_self) i
  intro ψ
  exact real_schwartz_directional_weak φ (stdOrthonormalBasis ℝ ℂ i) ψ

private theorem real_schwartz_L2_norm_le {U : TopologicalSpace.Opens ℂ}
    {φ : 𝓢(ℂ, ℝ)} {n : ℕ} {B : ℝ} (hj : HasL2WeakJet U n φ B)
    (hs : tsupport (φ : ℂ → ℝ) ⊆ (U : Set ℂ)) :
    ‖φ.toLp 2 (volume : Measure ℂ)‖ ≤ B := by
  have hn := hj.norm_le
  rw [eLpNorm_restrict_eq_of_support_subset φ.continuous.aestronglyMeasurable
    ((subset_tsupport (φ : ℂ → ℝ)).trans hs)] at hn
  rw [SchwartzMap.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq (ENNReal.toReal_ofReal hj.nonneg)

private theorem complexify_directional (φ : 𝓢(ℂ, ℝ)) (v : ℂ) :
    ∂_{v} (φ.postcompCLM Complex.ofRealCLM) =
      (∂_{v} φ : 𝓢(ℂ, ℝ)).postcompCLM Complex.ofRealCLM := by
  ext x
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    ((φ.differentiable x).hasFDerivAt)
  have he : (φ.postcompCLM Complex.ofRealCLM : ℂ → ℂ) =
      fun y ↦ Complex.ofRealCLM (φ y) := funext fun _ ↦ SchwartzMap.postcompCLM_apply _ _ _
  simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.postcompCLM_apply, he,
    ContinuousLinearMap.comp_apply, Function.comp_def] using
      congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) hd.fderiv

private theorem complexify_L2_norm (φ : 𝓢(ℂ, ℝ)) :
    ‖(φ.postcompCLM Complex.ofRealCLM).toLp 2 (volume : Measure ℂ)‖ =
      ‖φ.toLp 2 (volume : Measure ℂ)‖ := by
  simp only [SchwartzMap.norm_toLp]
  congr 1
  apply eLpNorm_congr_norm_ae (φ.postcompCLM Complex.ofRealCLM).continuous.aestronglyMeasurable
    φ.continuous.aestronglyMeasurable
  filter_upwards with x
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]

private theorem complexify_laplacian (φ : 𝓢(ℂ, ℝ)) :
    Δ (φ.postcompCLM Complex.ofRealCLM) = (Δ φ).postcompCLM Complex.ofRealCLM := by
  rw [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ ℂ),
    SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ ℂ)]
  simp_rw [complexify_directional]
  exact (map_sum (SchwartzMap.postcompCLM Complex.ofRealCLM) _ _).symm

private theorem real_schwartz_sum_L2 {I : Type*} [Fintype I]
    (φ : I → 𝓢(ℂ, ℝ)) :
    ‖(∑ i, φ i).toLp 2 (volume : Measure ℂ)‖ ≤
      ∑ i, ‖(φ i).toLp 2 (volume : Measure ℂ)‖ := by
  have he : (∑ i, φ i).toLp 2 (volume : Measure ℂ) =
      ∑ i, (φ i).toLp 2 (volume : Measure ℂ) :=
    map_sum (SchwartzMap.toLpCLM ℝ ℝ 2 volume) φ Finset.univ
  rw [he]
  exact norm_sum_le _ _

private theorem real_schwartz_laplacian_norm {U : TopologicalSpace.Opens ℂ}
    {φ : 𝓢(ℂ, ℝ)} {n : ℕ} {B : ℝ} (hj : HasL2WeakJet U (n + 2) φ B)
    (hs : tsupport (φ : ℂ → ℝ) ⊆ (U : Set ℂ)) :
    ‖(Δ φ).toLp 2 (volume : Measure ℂ)‖ ≤ 2 * B := by
  let b := stdOrthonormalBasis ℝ ℂ
  have hi (i : Fin (Module.finrank ℝ ℂ)) :
      ‖(∂_{b i} (∂_{b i} φ : 𝓢(ℂ, ℝ)) : 𝓢(ℂ, ℝ)).toLp 2 (volume : Measure ℂ)‖ ≤ B := by
    apply real_schwartz_L2_norm_le (real_schwartz_derivative_jet (real_schwartz_derivative_jet hj i) i)
    exact (SchwartzMap.tsupport_lineDerivOp_subset _ _).trans
      ((SchwartzMap.tsupport_lineDerivOp_subset _ _).trans hs)
  rw [SchwartzMap.laplacian_eq_sum b]
  exact (real_schwartz_sum_L2 _).trans ((Finset.sum_le_sum fun i _ ↦ hi i).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Complex.finrank_real_complex,
      Nat.cast_ofNat, nsmul_eq_mul]))

private theorem real_schwartz_bilaplacian_norm {U : TopologicalSpace.Opens ℂ}
    {φ : 𝓢(ℂ, ℝ)} {B : ℝ} (hj : HasL2WeakJet U 4 φ B)
    (hs : tsupport (φ : ℂ → ℝ) ⊆ (U : Set ℂ)) :
    ‖(Δ (Δ φ)).toLp 2 (volume : Measure ℂ)‖ ≤ 4 * B := by
  let b := stdOrthonormalBasis ℝ ℂ
  have hi (i : Fin (Module.finrank ℝ ℂ)) :
      ‖(Δ (∂_{b i} (∂_{b i} φ : 𝓢(ℂ, ℝ)) : 𝓢(ℂ, ℝ))).toLp 2 (volume : Measure ℂ)‖ ≤ 2 * B := by
    apply real_schwartz_laplacian_norm
      (real_schwartz_derivative_jet (real_schwartz_derivative_jet hj i) i)
    exact (SchwartzMap.tsupport_lineDerivOp_subset _ _).trans
      ((SchwartzMap.tsupport_lineDerivOp_subset _ _).trans hs)
  have he : Δ (Δ φ) = ∑ i, Δ (∂_{b i} (∂_{b i} φ : 𝓢(ℂ, ℝ)) : 𝓢(ℂ, ℝ)) := by
    rw [SchwartzMap.laplacian_eq_sum b φ]
    exact map_sum (LineDeriv.laplacianCLM ℝ ℂ 𝓢(ℂ, ℝ)) _ _
  rw [he]
  apply (real_schwartz_sum_L2 _).trans
  calc
    _ ≤ ∑ _ : Fin (Module.finrank ℝ ℂ), (2 * B) := Finset.sum_le_sum fun i _ ↦ hi i
    _ = 4 * B := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Complex.finrank_real_complex,
        Nat.cast_ofNat, nsmul_eq_mul]
      ring

/-- An actual real Schwartz function with a genuine order-four weak jet bounded
by B on any open set containing its support has a pointwise first-jet bound CB. -/
theorem exists_planar_real_weak_jet_first_jet_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ U : TopologicalSpace.Opens ℂ,
      ∀ φ : 𝓢(ℂ, ℝ), ∀ B : ℝ, HasL2WeakJet U 4 φ B →
      tsupport (φ : ℂ → ℝ) ⊆ (U : Set ℂ) → ∀ x : ℂ,
        ‖fderiv ℝ (φ : ℂ → ℝ) x‖ ≤ C * B := by
  obtain ⟨C, hC, hbound⟩ := exists_planar_laplacian_first_jet_bound
  let a : ℝ := ((2 * π : ℝ) ^ 2)⁻¹
  let K : ℝ := 1 + 4 * a + 4 * a ^ 2
  have hK : 0 < K := by dsimp only [K, a]; positivity
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  intro U φ B hj hs x
  have hD : ‖fderiv ℝ (φ : ℂ → ℝ) x‖ ≤
      ‖fderiv ℝ (φ.postcompCLM Complex.ofRealCLM : ℂ → ℂ) x‖ := by
    have he : (φ : ℂ → ℝ) = Complex.reCLM ∘
        (φ.postcompCLM Complex.ofRealCLM : ℂ → ℂ) := by
      ext y
      simp only [Function.comp_apply, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
        Complex.reCLM_apply, Complex.ofReal_re]
    conv_lhs => rw [he]
    have hd := Complex.reCLM.hasFDerivAt.comp x
      ((φ.postcompCLM Complex.ofRealCLM).differentiable x).hasFDerivAt
    rw [hd.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq
      (by rw [Complex.reCLM_norm, one_mul])
  have hN : ‖(φ.postcompCLM Complex.ofRealCLM).toLp 2 (volume : Measure ℂ)‖ +
      (2 * a) * ‖(Δ (φ.postcompCLM Complex.ofRealCLM)).toLp 2 (volume : Measure ℂ)‖ +
      a ^ 2 * ‖(Δ (Δ (φ.postcompCLM Complex.ofRealCLM))).toLp 2 (volume : Measure ℂ)‖ ≤ K * B := by
    simp_rw [complexify_laplacian]
    simp_rw [complexify_L2_norm]
    have h0 := real_schwartz_L2_norm_le hj hs
    have h2 := real_schwartz_laplacian_norm (n := 2) hj hs
    have h4 := real_schwartz_bilaplacian_norm hj hs
    calc
      _ ≤ B + (2 * a) * (2 * B) + a ^ 2 * (4 * B) :=
        add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left h2 (by dsimp only [a]; positivity)))
          (mul_le_mul_of_nonneg_left h4 (sq_nonneg a))
      _ = K * B := by dsimp only [K]; ring
  have hmain := (hbound (φ.postcompCLM Complex.ofRealCLM) x).trans
    (mul_le_mul_of_nonneg_left hN hC.le)
  exact hD.trans (hmain.trans_eq (by ring))

end CriticalPoint
