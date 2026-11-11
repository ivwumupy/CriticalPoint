module

public import CriticalPoint.Analysis.PlanarAffineDirichlet
public import CriticalPoint.Analysis.PlanarAffineForcing
public import CriticalPoint.Analysis.CoefficientRescaling
public import CriticalPoint.Analysis.SmoothL2WeakJet
public import CriticalPoint.Analysis.LocalEllipticBootstrap
public import CriticalPoint.Analysis.PlanarWeakJetFirstJet
public import CriticalPoint.Analysis.SmoothWeakJetGluing
public import CriticalPoint.Analysis.WeakL2JetProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.OpenPos
public import CriticalPoint.Analysis.SmoothStreamFunction
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Genuine smooth local Beltrami solvability with nonzero differential

An actual smooth coefficient μ on an open planar domain, with |μ|<1, admits a
smooth solution near any chosen point of f_y=i(1−μ)/(1+μ) f_x, whose actual
first derivative f_x at the chosen point is nonzero. The domain may shrink;
no conformal atlas, elliptic existence, regularity, or noncriticality premise
is assumed. This is the analytic input to actual smooth isothermal coordinates
used in Section 5 of Gu–Yau, `critical-points.pdf`.

Set q=i(1−μ)/(1+μ), which has positive imaginary part. Its associated symmetric
real endomorphism A is genuinely coercive. Centered shrinking-ball rescaling
makes the positive-order coefficient jets and frozen oscillation small on one
fixed unit ball. An actual indicator extension, with no further radius choice,
feeds the native affine Dirichlet correction theorem. Its original scalar and
gradient lie in the native H¹₀ test-pair closure. Compact-test Sobolev/Poincaré
bounds the scalar by the small gradient energy. The literal source div(Aξ) is
smooth and has small finite native derivative L² norms.

The genuine variable-coefficient interior bootstrap yields order-four weak jets
with a uniform bound chosen before the correction and shrinking radius. The
same original correction also has all qualitative weak orders. Same-domain
smooth gluing supplies its actual smooth representative on the fixed half-unit
ball. A fixed compact cutoff and the genuine planar weak-jet point bound make
the actual correction derivative small at the center. Thus adding the affine
part gives a truly noncritical smooth scalar.

Local compact-test integration by parts and uniqueness identify the original
weak gradient almost everywhere with that scalar's classical gradient. The
actual original affine PDE then yields a smooth weak flux; native fundamental
lemma and full-support volume make its literal classical divergence zero
everywhere. The actual smooth stream function supplies the harmonic conjugate.
The exact algebraic coefficient identity proves the first-order system, and
the actual inverse affine rescaling retains the nonzero derivative at the
original point. Every stage uses the original functions, coefficients, native
tests and Lebesgue measure, rather than a replacement PDE or a supplied estimate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open MeasureTheory Set Metric Complex
open scoped ENNReal NNReal Distributions RealInnerProductSpace Topology SchwartzMap

namespace CriticalPoint

private theorem fixed_linfty_norm_le {B : Lp (ℂ →L[ℝ] ℂ) ∞ (volume : Measure ℂ)}
    {ε : ℝ} (hε : 0 ≤ ε) (hB : ∀ᵐ z ∂volume, ‖B z‖ ≤ ε) : ‖B‖ ≤ ε := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable B)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hB)).trans_eq (ENNReal.toReal_ofReal hε)

private theorem fixed_coercive_of_distance (A₀ B : ℂ →L[ℝ] ℂ) {c : ℝ}
    (hA : ∀ ξ : ℂ, c * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ)
    (hB : ‖B - A₀‖ ≤ c / 2) (ξ : ℂ) :
    (c / 2) * ‖ξ‖ ^ 2 ≤ inner ℝ (B ξ) ξ := by
  have hinner := abs_real_inner_le_norm ((B - A₀) ξ) ξ
  have hop := (B - A₀).le_opNorm ξ
  have hmul : ‖(B - A₀) ξ‖ * ‖ξ‖ ≤ (c / 2) * ‖ξ‖ * ‖ξ‖ := by
    exact mul_le_mul_of_nonneg_right
      (hop.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg ξ))) (norm_nonneg ξ)
  rw [sub_apply, inner_sub_left] at hinner
  nlinarith [hA ξ, (abs_le.mp (hinner.trans hmul)).1]

/-- The extension is made on the prescribed open test domain; no smaller radius
is selected, which preserves uniform constants in coefficient freezing. -/
private theorem exists_fixed_elliptic_coefficient_extension
    (Ω : TopologicalSpace.Opens ℂ) {A : ℂ → (ℂ →L[ℝ] ℂ)}
    (hA : ContinuousOn A Ω) (A₀ : ℂ →L[ℝ] ℂ)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hcoer : ∀ ξ : ℂ, c * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ)
    (hosc : ∀ z ∈ Ω, ‖A z - A₀‖ ≤ min ε (c / 2)) :
    ∃ B : Lp (ℂ →L[ℝ] ℂ) ∞ (volume : Measure ℂ),
      (∀ᵐ z ∂volume.restrict (Ω : Set ℂ), B z = A z) ∧
      (∀ᵐ z ∂volume, ∀ ξ : ℂ, (c / 2) * ‖ξ‖ ^ 2 ≤ inner ℝ (B z ξ) ξ) ∧
      ‖B - planarConstantCoefficientLp A₀‖ ≤ ε := by
  let D : ℂ → (ℂ →L[ℝ] ℂ) := (Ω : Set ℂ).indicator (fun z ↦ A z - A₀)
  have hDmeas : AEStronglyMeasurable D (volume : Measure ℂ) := by
    apply (aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).mpr
    exact (hA.sub continuousOn_const).aestronglyMeasurable Ω.isOpen.measurableSet
  have hDbound : ∀ z, ‖D z‖ ≤ min ε (c / 2) := by
    intro z
    by_cases hz : z ∈ Ω
    · simpa only [D, Set.indicator_of_mem hz] using hosc z hz
    · simp only [D, Set.indicator_of_notMem hz, norm_zero]
      exact (lt_min hε (half_pos hc)).le
  have hDlp : MemLp D ∞ (volume : Measure ℂ) :=
    memLp_top_of_bound hDmeas (min ε (c / 2)) (Filter.Eventually.of_forall hDbound)
  let B : Lp (ℂ →L[ℝ] ℂ) ∞ (volume : Measure ℂ) :=
    planarConstantCoefficientLp A₀ + hDlp.toLp D
  have hBae : B =ᵐ[volume] fun z ↦ A₀ + D z := by
    filter_upwards [Lp.coeFn_add (planarConstantCoefficientLp A₀) (hDlp.toLp D),
      MemLp.coeFn_toLp (memLp_top_const A₀), hDlp.coeFn_toLp] with z hadd hc₀ hd
    exact hadd.trans (congrArg₂ (· + ·) hc₀ hd)
  refine ⟨B, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hBae, self_mem_ae_restrict Ω.isOpen.measurableSet]
      with z hz hzin
    rw [hz]
    simp only [D, Set.indicator_of_mem hzin, add_sub_cancel]
  · filter_upwards [hBae] with z hz
    rw [hz]
    apply fixed_coercive_of_distance A₀ (A₀ + D z) hcoer
    simpa only [add_sub_cancel_left] using (hDbound z).trans (min_le_right _ _)
  · have hsub : B - planarConstantCoefficientLp A₀ = hDlp.toLp D := by
      simp only [B, add_sub_cancel_left]
    rw [hsub]
    apply fixed_linfty_norm_le hε.le
    filter_upwards [hDlp.coeFn_toLp] with z hz
    rw [hz]
    exact (hDbound z).trans (min_le_left _ _)

private theorem fixed_test_gradient_zero_off_domain (Ω : TopologicalSpace.Opens ℂ)
    (ψ : 𝓓(Ω, ℝ)) {z : ℂ} (hz : z ∉ Ω) : gradient ψ z = 0 := by
  apply (InnerProductSpace.toDual ℝ ℂ).injective
  rw [toDual_gradient, map_zero]
  exact image_eq_zero_of_notMem_tsupport fun h ↦ hz
    (ψ.tsupport_subset (tsupport_fderiv_subset ℝ h))

/-- Actual affine correction on the prescribed bounded test domain with a true
original-coefficient divergence equation and quantitative L² gradient norm. -/
private theorem exists_fixed_domain_affine_weak_correction
    (Ω : TopologicalSpace.Opens ℂ) {K : Set ℂ} (hK : IsCompact K) (hΩK : (Ω : Set ℂ) ⊆ K)
    {A : ℂ → (ℂ →L[ℝ] ℂ)} (hA : ContinuousOn A Ω) (A₀ : ℂ →L[ℝ] ℂ)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hcoer : ∀ ξ : ℂ, c * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ)
    (hosc : ∀ z ∈ Ω, ‖A z - A₀‖ ≤ min ε (c / 2)) (ξ : ℂ) :
    ∃ u : Lp ℝ 2 (volume : Measure ℂ), ∃ G : Lp ℂ 2 (volume : Measure ℂ),
      (u, G) ∈ closure (Set.range (planarTestL2Pair Ω)) ∧
      (∀ ψ : 𝓓(Ω, ℝ), ∀ v : ℂ,
        (∫ z, u z * fderiv ℝ ψ z v) = -∫ z, inner ℝ (G z) v * ψ z) ∧
      (∀ ψ : 𝓓(Ω, ℝ), ∫ z, inner ℝ (A z (ξ + G z)) (gradient ψ z) = 0) ∧
      ‖G‖ ≤ 2 * ε * ‖ξ‖ * (volume.real (Ω : Set ℂ)) ^ (1 / 2 : ℝ) / c := by
  obtain ⟨B, heq, hcoercive, hnorm⟩ :=
    exists_fixed_elliptic_coefficient_extension Ω hA A₀ hc hε hcoer hosc
  obtain ⟨u, G, hclosure, hweak, hpde, henergy⟩ :=
    exists_planar_affine_dirichlet_weak_correction Ω hK hΩK B A₀ ξ (half_pos hc) hcoercive
  refine ⟨u, G, hclosure, hweak, ?_, ?_⟩
  · intro ψ
    have hi : (∫ z, inner ℝ (A z (ξ + G z)) (gradient ψ z)) =
        ∫ z, inner ℝ (B z (ξ + G z)) (gradient ψ z) := by
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp heq] with z hz
      by_cases hzin : z ∈ Ω
      · rw [hz hzin]
      · rw [fixed_test_gradient_zero_off_domain Ω ψ hzin, inner_zero_right, inner_zero_right]
    exact hi.trans (hpde ψ)
  · calc
      ‖G‖ ≤ ‖B - planarConstantCoefficientLp A₀‖ * ‖ξ‖ *
          (volume.real (Ω : Set ℂ)) ^ (1 / 2 : ℝ) / (c / 2) := henergy
      _ ≤ ε * ‖ξ‖ * (volume.real (Ω : Set ℂ)) ^ (1 / 2 : ℝ) / (c / 2) := by gcongr
      _ = _ := by ring


private theorem test_pair_poincare {Ω : TopologicalSpace.Opens ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hΩK : (Ω : Set ℂ) ⊆ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓(Ω, ℝ),
      ‖(planarTestL2Pair Ω φ).1‖ ≤ C * ‖(planarTestL2Pair Ω φ).2‖ := by
  let Cₑ : ℝ≥0∞ := (eLpNormLESNormFDerivOneConst (volume : Measure ℂ) 2 : ℝ≥0∞) *
    (volume K) ^ (1 / 2 : ℝ)
  have hCₑ : Cₑ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne)
  refine ⟨Cₑ.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro φ
  have hu : ContDiff ℝ 1 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have hs : tsupport φ ⊆ K := φ.tsupport_subset.trans hΩK
  have hsob := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure ℂ) hu φ.hasCompactSupport
    (p := (2 : ℝ≥0)) (by simpa [Complex.finrank_real_complex] using (NNReal.HolderConjugate.two_two))
  have hd : Function.support (fderiv ℝ φ) ⊆ K :=
    (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans hs)
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K)
    (f := fderiv ℝ φ) (p := 1) (q := 2) (by norm_num)
    (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable.restrict
  rw [eLpNorm_restrict_eq_of_support_subset
      (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable hd,
    eLpNorm_restrict_eq_of_support_subset
      (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable hd,
    Measure.restrict_apply_univ] at hcmp
  have hineq : eLpNorm φ 2 volume ≤ Cₑ * eLpNorm (fderiv ℝ φ) 2 volume := by
    norm_num at hsob hcmp
    exact hsob.trans (by simpa only [Cₑ, mul_assoc, mul_comm, mul_left_comm] using
      (mul_le_mul_right hcmp (eLpNormLESNormFDerivOneConst (volume : Measure ℂ) 2 : ℝ≥0∞)))
  have hs_ae : (planarTestL2Pair Ω φ).1 =ᵐ[volume] (φ : ℂ → ℝ) := by
    exact MemLp.coeFn_toLp (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
  have hg_ae : (planarTestL2Pair Ω φ).2 =ᵐ[volume] gradient (φ : ℂ → ℝ) := by
    let dφ : 𝓓(Ω, ℂ) :=
      (TestFunction.postcompCLM
        (InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap)
          (TestFunction.fderivCLM ℝ ⊤ ⊤ φ)
    exact MemLp.coeFn_toLp (dφ.continuous.memLp_of_hasCompactSupport dφ.hasCompactSupport)
  have hgrad : eLpNorm (fderiv ℝ φ) 2 volume = eLpNorm (gradient φ) 2 volume := by
    apply eLpNorm_congr_norm_ae (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable
      ((Lp.aestronglyMeasurable (planarTestL2Pair Ω φ).2).congr hg_ae)
    exact Filter.Eventually.of_forall fun z ↦ by simp [gradient]
  have hscalar : eLpNorm (planarTestL2Pair Ω φ).1 2 volume = eLpNorm φ 2 volume :=
    eLpNorm_congr_ae hs_ae
  have hgradL2 : eLpNorm (planarTestL2Pair Ω φ).2 2 volume = eLpNorm (gradient φ) 2 volume :=
    eLpNorm_congr_ae hg_ae
  rw [Lp.norm_def, Lp.norm_def, hscalar, hgradL2]
  rw [hgrad] at hineq
  have ht : eLpNorm (gradient φ) 2 volume ≠ ⊤ := by
    rw [← hgradL2]
    exact (Lp.memLp _).ne
  simpa only [ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hCₑ ht) hineq

/-- One uniform scalar L² Poincaré constant controls the entire genuine native
scalar-gradient H¹₀ closure. -/
private theorem exists_planar_H10_poincare_bound
    (Ω : TopologicalSpace.Opens ℂ) {K : Set ℂ}
    (hK : IsCompact K) (hΩK : (Ω : Set ℂ) ⊆ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Lp ℝ 2 (volume : Measure ℂ),
      ∀ G : Lp ℂ 2 (volume : Measure ℂ),
        (u, G) ∈ closure (Set.range (planarTestL2Pair Ω)) → ‖u‖ ≤ C * ‖G‖ := by
  obtain ⟨C, hC, htest⟩ := test_pair_poincare hK hΩK
  refine ⟨C, hC, fun u G hmem ↦ ?_⟩
  have hclosed : IsClosed {x : Lp ℝ 2 (volume : Measure ℂ) × Lp ℂ 2 (volume : Measure ℂ) |
      ‖x.1‖ ≤ C * ‖x.2‖} :=
    isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
  exact (closure_minimal (fun x hx ↦ by
    obtain ⟨φ, rfl⟩ := hx
    exact htest φ) hclosed) hmem


/-- On the fixed unit ball the genuine affine correction has a uniform scalar
and gradient L² estimate and actual small finite-order smooth source. -/
private theorem exists_fixed_unit_ball_affine_small_data :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ A : ℂ → (ℂ →L[ℝ] ℂ), ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) A (ball (0 : ℂ) 1) →
      ∀ A₀ : ℂ →L[ℝ] ℂ, ∀ c ε : ℝ, 0 < c → 0 < ε →
      (∀ η : ℂ, c * ‖η‖ ^ 2 ≤ inner ℝ (A₀ η) η) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖A z - A₀‖ ≤ min ε (c / 2)) →
      ∀ ξ : ℂ, ∃ u : Lp ℝ 2 (volume : Measure ℂ), ∃ G : Lp ℂ 2 (volume : Measure ℂ),
        (u, G) ∈ closure (Set.range (planarTestL2Pair ⟨ball (0 : ℂ) 1, isOpen_ball⟩)) ∧
        (∀ ψ : 𝓓(⟨ball (0 : ℂ) 1, isOpen_ball⟩, ℝ), ∀ v : ℂ,
          (∫ z, u z * fderiv ℝ ψ z v) = -∫ z, inner ℝ (G z) v * ψ z) ∧
        (∀ ψ : 𝓓(⟨ball (0 : ℂ) 1, isOpen_ball⟩, ℝ),
          ∫ z, inner ℝ (A z (ξ + G z)) (gradient ψ z) = 0) ∧
        ‖G‖ ≤ 2 * ε * ‖ξ‖ * (volume.real (ball (0 : ℂ) 1)) ^ (1 / 2 : ℝ) / c ∧
        ‖u‖ ≤ C * (2 * ε * ‖ξ‖ * (volume.real (ball (0 : ℂ) 1)) ^ (1 / 2 : ℝ) / c) ∧
        let f : ℂ → ℝ := fun z ↦ (fderiv ℝ A z 1 ξ).re + (fderiv ℝ A z Complex.I ξ).im
        ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f (ball (0 : ℂ) 1) ∧
          (∀ ψ : 𝓓(⟨ball (0 : ℂ) 1, isOpen_ball⟩, ℝ),
            (∫ z in ball (0 : ℂ) 1, inner ℝ (A z (G z)) (gradient ψ z)) =
              ∫ z in ball (0 : ℂ) 1, f z * ψ z) ∧
          ∀ k : ℕ, ∀ D : ℝ,
            (∀ z ∈ ball (0 : ℂ) 1, ‖iteratedFDeriv ℝ (k + 1) A z‖ ≤ D) →
            MemLp (iteratedFDeriv ℝ k f) 2 (volume.restrict (ball (0 : ℂ) 1)) ∧
              eLpNorm (iteratedFDeriv ℝ k f) 2 (volume.restrict (ball (0 : ℂ) 1)) ≤
                ENNReal.ofReal (2 * ‖ξ‖ * D) * volume (ball (0 : ℂ) 1) ^ (1 / 2 : ℝ) := by
  let Ω : TopologicalSpace.Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  obtain ⟨C, hC, hCp⟩ := exists_planar_H10_poincare_bound Ω
    (isCompact_closedBall (0 : ℂ) 1) ball_subset_closedBall
  refine ⟨C, hC, ?_⟩
  intro A hA A₀ c ε hc hε hcoer hosc ξ
  obtain ⟨u, G, hclosure, hgrad, hpde, hnorm⟩ := exists_fixed_domain_affine_weak_correction Ω
    (isCompact_closedBall (0 : ℂ) 1) ball_subset_closedBall hA.continuousOn A₀ hc hε hcoer hosc ξ
  obtain ⟨hf, hfweak, hfjet⟩ := planar_affine_correction_scalar_forcing (U := Ω) hA ξ
    (Lp.memLp G) hpde (isBounded_ball.measure_lt_top.ne)
  exact ⟨u, G, hclosure, hgrad, hpde, hnorm,
    (hCp u G hclosure).trans (mul_le_mul_of_nonneg_left hnorm hC), hf, hfweak, hfjet⟩

/-- Actual shrinking-ball rescalings admit original affine corrections on the
same fixed unit ball, with uniformly small original scalar and gradient data
and finite-order source norms. -/
private theorem exists_rescaled_fixed_unit_ball_affine_small_data
    {U : Set ℂ} (hU : IsOpen U) {p : ℂ} (hp : p ∈ U)
    {A : ℂ → (ℂ →L[ℝ] ℂ)}
    (hA : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) A U)
    {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ η : ℂ, c * ‖η‖ ^ 2 ≤ inner ℝ (A p η) η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        let Ar : ℂ → (ℂ →L[ℝ] ℂ) := fun z ↦ A (p + r • z)
        (∀ z ∈ closedBall (0 : ℂ) 1, p + r • z ∈ U ∧ ‖Ar z - A p‖ ≤ min ε (c / 2)) ∧
        ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) Ar (ball (0 : ℂ) 1) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ z ∈ ball (0 : ℂ) 1,
          ‖iteratedFDeriv ℝ k Ar z‖ ≤ ε) ∧
        ∀ ξ : ℂ, ∃ u : Lp ℝ 2 (volume : Measure ℂ), ∃ G : Lp ℂ 2 (volume : Measure ℂ),
          (u, G) ∈ closure (Set.range (planarTestL2Pair ⟨ball (0 : ℂ) 1, isOpen_ball⟩)) ∧
          (∀ ψ : 𝓓(⟨ball (0 : ℂ) 1, isOpen_ball⟩, ℝ), ∀ v : ℂ,
            (∫ z, u z * fderiv ℝ ψ z v) = -∫ z, inner ℝ (G z) v * ψ z) ∧
          (∀ ψ : 𝓓(⟨ball (0 : ℂ) 1, isOpen_ball⟩, ℝ),
            ∫ z, inner ℝ (Ar z (ξ + G z)) (gradient ψ z) = 0) ∧
          ‖G‖ ≤ 2 * ε * ‖ξ‖ * (volume.real (ball (0 : ℂ) 1)) ^ (1 / 2 : ℝ) / c ∧
          ‖u‖ ≤ C * (2 * ε * ‖ξ‖ * (volume.real (ball (0 : ℂ) 1)) ^ (1 / 2 : ℝ) / c) ∧
          let f : ℂ → ℝ := fun z ↦ (fderiv ℝ Ar z 1 ξ).re + (fderiv ℝ Ar z Complex.I ξ).im
          ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f (ball (0 : ℂ) 1) ∧
            (∀ ψ : 𝓓(⟨ball (0 : ℂ) 1, isOpen_ball⟩, ℝ),
              (∫ z in ball (0 : ℂ) 1, inner ℝ (Ar z (G z)) (gradient ψ z)) =
                ∫ z in ball (0 : ℂ) 1, f z * ψ z) ∧
            ∀ k : ℕ, k + 1 ≤ N →
              MemLp (iteratedFDeriv ℝ k f) 2 (volume.restrict (ball (0 : ℂ) 1)) ∧
                eLpNorm (iteratedFDeriv ℝ k f) 2 (volume.restrict (ball (0 : ℂ) 1)) ≤
                  ENNReal.ofReal (2 * ‖ξ‖ * ε) * volume (ball (0 : ℂ) 1) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hsolver⟩ := exists_fixed_unit_ball_affine_small_data
  refine ⟨C, hC, ?_⟩
  intro N ε hε
  let δ : ℝ := min ε (c / 2)
  have hδ : 0 < δ := lt_min hε (half_pos hc)
  obtain ⟨r₀, hr₀, hrescale⟩ := exists_centered_rescale_small_finite_jet hU hp hA N hδ
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr hrr
  dsimp only
  obtain ⟨himage, hcoeff⟩ := hrescale r hr hrr
  have hAr : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : ℂ ↦ A (p + r • z)) (ball (0 : ℂ) 1) :=
    hA.comp (show ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : ℂ ↦ p + r • z) from contDiff_const.add (contDiff_id.const_smul r)).contDiffOn
      (fun z hz ↦ (himage z (ball_subset_closedBall hz)).1)
  have hjet (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      ‖iteratedFDeriv ℝ k (fun y : ℂ ↦ A (p + r • y)) z‖ ≤ ε :=
    (hcoeff k hk hkN z (ball_subset_closedBall hz)).trans (min_le_left _ _)
  refine ⟨himage, hAr, hjet, ?_⟩
  intro ξ
  obtain ⟨u, G, hcl, hg, hpde, hGn, hun, hf, hfw, hfj⟩ := hsolver _ hAr (A p) c ε hc hε hcoer
    (fun z hz ↦ (himage z (ball_subset_closedBall hz)).2) ξ
  exact ⟨u, G, hcl, hg, hpde, hGn, hun, hf, hfw,
    fun k hk ↦ hfj k ε (fun z hz ↦ hjet (k + 1) (by omega) hk z hz)⟩


private theorem affine_source_bound_eq_ofReal (ξ : ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal (2 * ‖ξ‖ * ε) * volume (ball (0 : ℂ) 1) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (2 * ‖ξ‖ * ε * (volume.real (ball (0 : ℂ) 1)) ^ (1 / 2 : ℝ)) := by
  have hp : ENNReal.ofReal ((volume.real (ball (0 : ℂ) 1)) ^ (1 / 2 : ℝ)) =
      volume (ball (0 : ℂ) 1) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Measure.real_def, ENNReal.ofReal_toReal isBounded_ball.measure_lt_top.ne]
  rw [← hp]
  exact (ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ‖ξ‖ * ε)).symm

section SmoothSource
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem restrict_weak_identity
    {U V : TopologicalSpace.Opens E} {u w : E → ℝ} (v : E)
    (hVU : (V : Set E) ⊆ (U : Set E))
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) = -(∫ x in U, w x * ψ x)) :
    ∀ ψ : TestFunction V ℝ ⊤,
      (∫ x in V, u x * fderiv ℝ (ψ : E → ℝ) x v) = -(∫ x in V, w x * ψ x) := by
  intro ψ
  let ψ₀ : TestFunction U ℝ ⊤ :=
    ⟨(ψ : E → ℝ), ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hVU⟩
  have ht := hweak ψ₀
  have hz (x : E) (hx : x ∉ (V : Set E)) : ψ x = 0 ∧ fderiv ℝ (ψ : E → ℝ) x = 0 := by
    have hs : x ∉ tsupport (ψ : E → ℝ) := fun hm ↦ hx (ψ.tsupport_subset hm)
    exact ⟨image_eq_zero_of_notMem_tsupport hs, fderiv_of_notMem_tsupport ℝ hs⟩
  have hp (W : Set E) (hVW : (V : Set E) ⊆ W) :
      (∫ x in W, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        ∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hz x (fun hm ↦ hx (hVW hm))).2, zero_apply, mul_zero]
  have hq (W : Set E) (hVW : (V : Set E) ⊆ W) :
      (∫ x in W, w x * ψ x) = ∫ x, w x * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hz x (fun hm ↦ hx (hVW hm))).1, mul_zero]
  change (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) = -(∫ x in U, w x * ψ x) at ht
  rw [hp U hVU, hq U hVU] at ht
  rw [hp V Subset.rfl, hq V Subset.rfl]
  exact ht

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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_compact_jet_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens E} {K : Set E} {f : E → F}
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f (U : Set E)) (hK : IsCompact K) (hKU : K ⊆ (U : Set E)) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ N, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
  classical
  have hb (k : Fin (N + 1)) : ∃ B : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ k.val f x‖ ≤ B := by
    apply hK.exists_bound_of_continuousOn
    have hh := hf.continuousOn_iteratedFDerivWithin (m := k.val) (by simp) U.isOpen.uniqueDiffOn
    apply (hh.congr ?_).mono hKU
    intro x hx
    exact (iteratedFDerivWithin_of_isOpen k.val U.isOpen hx).symm
  choose B hB using hb
  refine ⟨∑ k, |B k|, Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _), ?_⟩
  intro k hk x hx
  let i : Fin (N + 1) := ⟨k, by omega⟩
  exact (hB i x hx).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (B j)) (Finset.mem_univ i)))


private theorem smooth_source_jet_from_bound {V : TopologicalSpace.Opens E}
    {f : E → ℝ} {M : ℝ} (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f V) (hM : 0 ≤ M)
    (hμ : volume (V : Set E) ≠ ⊤) (n : ℕ)
    (hb : ∀ k ≤ n, ∀ x ∈ V, ‖iteratedFDeriv ℝ k f x‖ ≤ M) :
    HasL2WeakJet V n f (M * (volume.real (V : Set E)) ^ (1 / 2 : ℝ)) := by
  let : IsFiniteMeasure (volume.restrict (V : Set E)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hμ.lt_top⟩
  apply hasL2WeakJet_of_iteratedFDeriv hf (by positivity)
  intro k hk
  have hc : ContinuousOn (iteratedFDeriv ℝ k f) V := by
    intro x hx
    exact (((hf x hx).contDiffAt (V.isOpen.mem_nhds hx)).continuousAt_iteratedFDeriv
      (k := k) (by simp)).continuousWithinAt
  have hm : AEStronglyMeasurable (iteratedFDeriv ℝ k f) (volume.restrict V) :=
    hc.aestronglyMeasurable V.isOpen.measurableSet
  have haeb : ∀ᵐ x ∂volume.restrict (V : Set E), ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
    exact hb k hk x hx
  refine ⟨MemLp.of_bound hm M haeb, (eLpNorm_le_of_ae_bound (p := 2) hm haeb).trans_eq ?_⟩
  simp only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat]
  rw [ENNReal.ofReal_mul hM, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Measure.real_def, ENNReal.ofReal_toReal hμ, mul_comm]
  norm_num

/-- The actual smooth coefficient and smooth source with original weak scalar,
gradient and PDE data give all genuine jets on the fixed half-unit ball. -/
private theorem local_elliptic_smooth_source_all_weak_jets
    {u f : E → ℝ} {G : E → E} {A : E → E →L[ℝ] E} {c : ℝ}
    (hc : 0 < c)
    (hu : MemLp u 2 (volume.restrict (ball (0 : E) 1)))
    (hG : MemLp G 2 (volume.restrict (ball (0 : E) 1)))
    (hgrad : ∀ (v : E) (ψ : TestFunction ⟨ball (0 : E) 1, isOpen_ball⟩ ℝ ⊤),
      (∫ x in ball (0 : E) 1, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in ball (0 : E) 1, inner ℝ (G x) v * ψ x))
    (hpde : ∀ ψ : TestFunction ⟨ball (0 : E) 1, isOpen_ball⟩ ℝ ⊤,
      (∫ x in ball (0 : E) 1, inner ℝ (A x (G x))
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
          ∫ x in ball (0 : E) 1, f x * ψ x)
    (hA : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) A (ball (0 : E) 1))
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f (ball (0 : E) 1))
    (hAc : ∀ x ∈ ball (0 : E) 1, ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) :
    ∀ n : ℕ, ∃ C : ℝ, HasL2WeakJet ⟨ball (0 : E) (1 / 2), isOpen_ball⟩ n u C := by
  intro n
  let U : TopologicalSpace.Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
  let W : TopologicalSpace.Opens E := ⟨ball (0 : E) (3 / 4), isOpen_ball⟩
  have hWU : (W : Set E) ⊆ U := ball_subset_ball (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hKU : closedBall (0 : E) (3 / 4) ⊆ (U : Set E) :=
    closedBall_subset_ball (by norm_num : (3 / 4 : ℝ) < 1)
  obtain ⟨MA, hMA, hAb⟩ := exists_compact_jet_bound (U := U) hA
    (isCompact_closedBall (0 : E) (3 / 4)) hKU (n + 2)
  obtain ⟨Mf, hMf, hfb⟩ := exists_compact_jet_bound (U := U) hf
    (isCompact_closedBall (0 : E) (3 / 4)) hKU n
  have hfjet := smooth_source_jet_from_bound (V := W) (hf.mono hWU) hMf
    isBounded_ball.measure_lt_top.ne n (fun k hk x hx ↦ hfb k hk x (ball_subset_closedBall hx))
  obtain ⟨Q, _hQ, hgain⟩ := local_elliptic_source_weak_jet n (E := E) (a := 0)
    (r := 1 / 2) (R := 3 / 4) (by norm_num) (by norm_num) hc hMA
  have hm : volume.restrict (W : Set E) ≤ volume.restrict (U : Set E) :=
    Measure.restrict_mono hWU le_rfl
  have huW := hu.mono_measure hm
  have hGW := hG.mono_measure hm
  have hj := hgain huW hGW hfjet
    (fun v ↦ restrict_weak_identity v hWU (hgrad v)) (restrict_weak_equation hWU hpde)
    (hA.mono hWU) (fun k hk x hx ↦ hAb k hk x (ball_subset_closedBall hx))
    (fun x hx ↦ hAc x (hWU hx))
  exact ⟨_, hj.down (by omega)⟩


end SmoothSource

private theorem scalar_gradient_restrict {Ω : TopologicalSpace.Opens ℂ}
    {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hg : ∀ ψ : 𝓓(Ω, ℝ), ∀ v : ℂ,
      (∫ z, u z * fderiv ℝ ψ z v) = -∫ z, inner ℝ (G z) v * ψ z) :
    ∀ v : ℂ, ∀ ψ : 𝓓(Ω, ℝ),
      (∫ z in Ω, u z * fderiv ℝ ψ z v) = -∫ z in Ω, inner ℝ (G z) v * ψ z := by
  intro v ψ
  have hL : (∫ z in Ω, u z * fderiv ℝ ψ z v) = ∫ z, u z * fderiv ℝ ψ z v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (ψ.tsupport_subset h))]
    simp only [zero_apply, mul_zero]
  have hR : (∫ z in Ω, inner ℝ (G z) v * ψ z) = ∫ z, inner ℝ (G z) v * ψ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp only [ψ.zero_on_compl hz, Pi.zero_apply, mul_zero]
  rw [hL, hR]
  exact hg ψ v

private theorem restricted_toLp_norm_le {F : Type*} [NormedAddCommGroup F]
    (u : Lp F 2 (volume : Measure ℂ)) (Ω : TopologicalSpace.Opens ℂ)
    (hu : MemLp (u : ℂ → F) 2 (volume.restrict Ω)) :
    ‖hu.toLp (u : ℂ → F)‖ ≤ ‖u‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top
    (eLpNorm_mono_measure u Measure.restrict_le_self)

/-- Genuine rescaled original affine corrections have arbitrarily small native
finite weak jets on a prescribed fixed interior ball, uniformly before solving. -/
private theorem exists_rescaled_affine_small_weak_jet
    {U : Set ℂ} (hU : IsOpen U) {p : ℂ} (hp : p ∈ U)
    {A : ℂ → (ℂ →L[ℝ] ℂ)}
    (hA : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) A U)
    {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ η : ℂ, c * ‖η‖ ^ 2 ≤ inner ℝ (A p η) η)
    (ξ : ℂ) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ u : Lp ℝ 2 (volume : Measure ℂ), ∃ G : Lp ℂ 2 (volume : Measure ℂ),
          (∀ z ∈ closedBall (0 : ℂ) 1, p + r • z ∈ U) ∧
          (∀ ψ : 𝓓(⟨ball (0 : ℂ) 1, isOpen_ball⟩, ℝ), ∀ v : ℂ,
            (∫ z, u z * fderiv ℝ ψ z v) = -∫ z, inner ℝ (G z) v * ψ z) ∧
          (∀ ψ : 𝓓(⟨ball (0 : ℂ) 1, isOpen_ball⟩, ℝ),
            ∫ z, inner ℝ (A (p + r • z) (ξ + G z)) (gradient ψ z) = 0) ∧
          HasL2WeakJet ⟨ball (0 : ℂ) (1 / 2), isOpen_ball⟩ (n + 2)
            (u : ℂ → ℝ) (K * ε) ∧
          ∀ m : ℕ, ∃ D : ℝ,
            HasL2WeakJet ⟨ball (0 : ℂ) (1 / 2), isOpen_ball⟩ m (u : ℂ → ℝ) D := by
  let M : ℝ := ‖A p‖ + 1
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨Q, hQ, hgain⟩ := local_elliptic_source_weak_jet (E := ℂ) n
    (a := 0) (r := 1 / 2) (R := 1) (by norm_num) (by norm_num) (half_pos hc) hM
  obtain ⟨C, hC, hsolve⟩ := exists_rescaled_fixed_unit_ball_affine_small_data hU hp hA hc hcoer
  let B : ℝ := 2 * ‖ξ‖ * (volume.real (ball (0 : ℂ) 1)) ^ (1 / 2 : ℝ) / c
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let K : ℝ := 1 + Q * (C * B + B + 2 * ‖ξ‖ * (volume.real (ball (0 : ℂ) 1)) ^ (1 / 2 : ℝ))
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro ε hε hε1
  obtain ⟨r₀, hr₀, hdata⟩ := hsolve (n + 2) ε hε
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr hrr
  obtain ⟨himage, hAr, hAj, hcorr⟩ := hdata r hr hrr
  obtain ⟨u, G, _hcl, hg, hpde, hGn, hun, hf, hfw, hfj⟩ := hcorr ξ
  let Ω : TopologicalSpace.Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  let f : ℂ → ℝ := fun z ↦ (fderiv ℝ (fun y ↦ A (p + r • y)) z 1 ξ).re +
    (fderiv ℝ (fun y ↦ A (p + r • y)) z Complex.I ξ).im
  let F : ℝ := 2 * ‖ξ‖ * ε * (volume.real (ball (0 : ℂ) 1)) ^ (1 / 2 : ℝ)
  have hfjet : HasL2WeakJet Ω n f F := by
    apply hasL2WeakJet_of_iteratedFDeriv hf (by dsimp only [F]; positivity)
    intro k hk
    obtain ⟨hm, hn⟩ := hfj k (by omega)
    exact ⟨hm, hn.trans_eq (affine_source_bound_eq_ofReal ξ hε.le)⟩
  have hu : MemLp (u : ℂ → ℝ) 2 (volume.restrict Ω) :=
    (Lp.memLp u).mono_measure Measure.restrict_le_self
  have hG : MemLp (G : ℂ → ℂ) 2 (volume.restrict Ω) :=
    (Lp.memLp G).mono_measure Measure.restrict_le_self
  have hAb : ∀ k ≤ n + 2, ∀ x ∈ ball (0 : ℂ) 1,
      ‖iteratedFDeriv ℝ k (fun y ↦ A (p + r • y)) x‖ ≤ M := by
    intro k hk x hx
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have ho := (himage x (ball_subset_closedBall hx)).2
      exact (norm_le_norm_sub_add (A (p + r • x)) (A p)).trans (by
        dsimp only [M]
        linarith [(ho.trans (min_le_left _ _)).trans hε1])
    | succ k =>
      exact (hAj (k + 1) (by omega) hk x hx).trans
        (hε1.trans (by dsimp only [M]; linarith [norm_nonneg (A p)]))
  have hAc (x : ℂ) (hx : x ∈ ball (0 : ℂ) 1) (v : ℂ) :
      (c / 2) * ‖v‖ ^ 2 ≤ inner ℝ (A (p + r • x) v) v :=
    fixed_coercive_of_distance (A p) (A (p + r • x)) hcoer
      ((himage x (ball_subset_closedBall hx)).2.trans (min_le_right _ _)) v
  have hj := hgain hu hG hfjet (scalar_gradient_restrict hg) hfw hAr hAb hAc
  have hall := local_elliptic_smooth_source_all_weak_jets (half_pos hc) hu hG
    (scalar_gradient_restrict hg) hfw hAr hf hAc
  refine ⟨u, G, fun z hz ↦ (himage z hz).1, hg, hpde, hj.mono ?_, hall⟩
  have hUn := (restricted_toLp_norm_le u Ω hu).trans hun
  have hGn' := (restricted_toLp_norm_le G Ω hG).trans hGn
  have hU : ‖hu.toLp (u : ℂ → ℝ)‖ ≤ C * B * ε := by
    calc
      _ ≤ C * (2 * ε * ‖ξ‖ * (volume.real (ball (0 : ℂ) 1)) ^ (1 / 2 : ℝ) / c) := hUn
      _ = C * B * ε := by dsimp only [B]; ring
  have hG' : ‖hG.toLp (G : ℂ → ℂ)‖ ≤ B * ε := by
    calc
      _ ≤ 2 * ε * ‖ξ‖ * (volume.real (ball (0 : ℂ) 1)) ^ (1 / 2 : ℝ) / c := hGn'
      _ = B * ε := by dsimp only [B]; ring
  have he : Q * (‖hu.toLp (u : ℂ → ℝ)‖ + ‖hG.toLp (G : ℂ → ℂ)‖ + F) ≤
      Q * (C * B * ε + B * ε + F) :=
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add hU hG') le_rfl) hQ.le
  have hsum : Q * (C * B * ε + B * ε + F) ≤ K * ε := by
    dsimp only [K, F]
    nlinarith
  exact he.trans hsum

private theorem exists_fixed_cutoff_jet_bound (η : ContDiffBump (0 : ℂ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ k ≤ 4, ∀ x : ℂ, ‖iteratedFDeriv ℝ k (η : ℂ → ℝ) x‖ ≤ M := by
  classical
  have hb (k : Fin 5) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℂ,
      ‖iteratedFDeriv ℝ k.val (η : ℂ → ℝ) x‖ ≤ B := by
    have hc : Continuous (fun x : ℂ ↦ ‖iteratedFDeriv ℝ k.val (η : ℂ → ℝ) x‖) :=
      (show ContDiff ℝ (k.val : WithTop ℕ∞) (η : ℂ → ℝ) from η.contDiff).continuous_iteratedFDeriv'.norm
    have hs : HasCompactSupport (fun x : ℂ ↦ ‖iteratedFDeriv ℝ k.val (η : ℂ → ℝ) x‖) :=
      (η.hasCompactSupport.iteratedFDeriv k.val).norm
    obtain ⟨x, hx⟩ := hc.exists_forall_ge_of_hasCompactSupport hs
    exact ⟨‖iteratedFDeriv ℝ k.val (η : ℂ → ℝ) x‖, norm_nonneg _, hx⟩
  choose B hB hbound using hb
  have hsum : 0 ≤ ∑ k, B k := Finset.sum_nonneg fun k _ ↦ hB k
  refine ⟨1 + ∑ k, B k, by linarith, ?_⟩
  intro k hk x
  let i : Fin 5 := ⟨k, by omega⟩
  exact (hbound i x).trans ((Finset.single_le_sum (fun j _ ↦ hB j) (Finset.mem_univ i)).trans
    (by linarith))

/-- The genuine native order-four weak jet of an actual locally smooth scalar
controls its first derivative at the center of the prescribed half-unit ball. -/
private theorem exists_planar_local_weak_jet_first_jet_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℝ,
      ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f (ball (0 : ℂ) (1 / 2)) →
      ∀ B : ℝ, HasL2WeakJet ⟨ball (0 : ℂ) (1 / 2), isOpen_ball⟩ 4 f B →
        ‖fderiv ℝ f 0‖ ≤ C * B := by
  let η : ContDiffBump (0 : ℂ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hηU : tsupport (η : ℂ → ℝ) ⊆ ball (0 : ℂ) (1 / 2) := by
    rw [η.tsupport_eq]
    exact closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  obtain ⟨M, hM, hMb⟩ := exists_fixed_cutoff_jet_bound η
  obtain ⟨C, hC, hbound⟩ := exists_planar_real_weak_jet_first_jet_bound
  refine ⟨C * (16 * M), mul_pos hC (by positivity), ?_⟩
  intro f hf B hj
  let φ : ℂ → ℝ := fun x ↦ η x * f x
  have hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport (η : ℂ → ℝ)
    · exact η.contDiff.contDiffAt.mul ((hf x (hηU hx)).contDiffAt (isOpen_ball.mem_nhds (hηU hx)))
    · have hzero : φ =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
        (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy ↦ by
          simp only [φ, hy, Pi.zero_apply, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hφc : HasCompactSupport φ := η.hasCompactSupport.mul_right
  let φs : 𝓢(ℂ, ℝ) := hφc.toSchwartzMap hφ
  have hφj : HasL2WeakJet ⟨ball (0 : ℂ) (1 / 2), isOpen_ball⟩ 4 φs (16 * M * B) := by
    have hp := hj.smooth_mul_of_iteratedFDeriv (c := (η : ℂ → ℝ)) η.contDiff.contDiffOn hM.le
      (fun k hk x _ ↦ hMb k hk x)
    change HasL2WeakJet ⟨ball (0 : ℂ) (1 / 2), isOpen_ball⟩ 4 ((η : ℂ → ℝ) * f) _
    simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using hp
  have hφs : tsupport (φs : ℂ → ℝ) ⊆ ball (0 : ℂ) (1 / 2) := by
    exact (tsupport_mul_subset_left (f := (η : ℂ → ℝ)) (g := f)).trans hηU
  have hD := hbound _ φs (16 * M * B) hφj hφs 0
  have he : φ =ᶠ[𝓝 (0 : ℂ)] f := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8)] with x hx
    simp only [φ, η.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]
  have hfder : fderiv ℝ (φs : ℂ → ℝ) 0 = fderiv ℝ f 0 := he.fderiv_eq
  rw [hfder] at hD
  exact hD.trans_eq (by ring)


/-- A true rescaled affine correction has an actual same-domain smooth
representative whose actual first derivative at the center is arbitrarily small. -/
private theorem exists_rescaled_smooth_affine_small_first_jet
    {U : Set ℂ} (hU : IsOpen U) {p : ℂ} (hp : p ∈ U)
    {A : ℂ → (ℂ →L[ℝ] ℂ)}
    (hA : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) A U)
    {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ η : ℂ, c * ‖η‖ ^ 2 ≤ inner ℝ (A p η) η)
    (ξ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ (∀ z ∈ closedBall (0 : ℂ) 1, p + r • z ∈ U) ∧
      ∃ u : Lp ℝ 2 (volume : Measure ℂ), ∃ G : Lp ℂ 2 (volume : Measure ℂ),
        (∀ ψ : 𝓓(⟨ball (0 : ℂ) 1, isOpen_ball⟩, ℝ), ∀ v : ℂ,
          (∫ z, u z * fderiv ℝ ψ z v) = -∫ z, inner ℝ (G z) v * ψ z) ∧
        (∀ ψ : 𝓓(⟨ball (0 : ℂ) 1, isOpen_ball⟩, ℝ),
          ∫ z, inner ℝ (A (p + r • z) (ξ + G z)) (gradient ψ z) = 0) ∧
        ∃ s : ℂ → ℝ, ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) s (ball (0 : ℂ) (1 / 2)) ∧
          s =ᵐ[volume.restrict (ball (0 : ℂ) (1 / 2))] (u : ℂ → ℝ) ∧
          ‖fderiv ℝ s 0‖ ≤ δ := by
  obtain ⟨K, hK, hdata⟩ := exists_rescaled_affine_small_weak_jet hU hp hA hc hcoer ξ 2
  obtain ⟨C, hC, hpoint⟩ := exists_planar_local_weak_jet_first_jet_bound
  let ε : ℝ := min 1 (δ / (C * K))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ (mul_pos hC hK))
  obtain ⟨r, hr, hcorr⟩ := hdata ε hε (min_le_left _ _)
  obtain ⟨u, G, himage, hg, hpde, hj, hall⟩ := hcorr r hr le_rfl
  obtain ⟨s, hs, heq⟩ := exists_smoothOn_ae_eq_of_all_order_weak_jets hall
  refine ⟨r, hr, himage, u, G, hg, hpde, s, hs, heq, ?_⟩
  have hD := hpoint s hs (K * ε) (hj.congr heq.symm)
  have he : C * K * ε ≤ δ := by
    have hεb : ε ≤ δ / (C * K) := min_le_right _ _
    have hb := (le_div_iff₀ (mul_pos hC hK)).mp hεb
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hb
  exact hD.trans (by simpa only [mul_assoc] using he)


private theorem continuous_mul_compact_local {U : TopologicalSpace.Opens ℂ}
    {f : ℂ → ℝ} (hf : ContinuousOn f U) {g : ℂ → ℝ} (hg : Continuous g)
    (hgs : tsupport g ⊆ U) : Continuous (fun z ↦ f z * g z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport g
  · exact ((hf z (hgs hz)).continuousAt (U.isOpen.mem_nhds (hgs hz))).mul hg.continuousAt
  · have hgz : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    have heq : (fun y ↦ f y * g y) =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) :=
      hgz.mono fun y hy ↦ by simp only [hy, Pi.zero_apply, mul_zero]
    exact continuousAt_const.congr_of_eventuallyEq heq

private theorem local_test_ibp {U : TopologicalSpace.Opens ℂ}
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f U)
    (ψ : TestFunction U ℝ ⊤) (v : ℂ) :
    (∫ z : ℂ, f z * fderiv ℝ (ψ : ℂ → ℝ) z v) =
      -(∫ z : ℂ, fderiv ℝ f z v * ψ z) := by
  let dψ : ℂ → ℝ := fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z v
  have hψd : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (ψ : ℂ → ℝ)) := ψ.contDiff.fderiv_right (by simp)
  have hdψ : Continuous dψ := hψd.continuous.clm_apply continuous_const
  have hdψs : tsupport dψ ⊆ tsupport (ψ : ℂ → ℝ) :=
    (tsupport_comp_subset (g := fun L : ℂ →L[ℝ] ℝ ↦ L v) (by simp)
      (fderiv ℝ (ψ : ℂ → ℝ))).trans (tsupport_fderiv_subset ℝ)
  have hdψc : HasCompactSupport dψ := ψ.hasCompactSupport.mono'
    ((subset_tsupport dψ).trans hdψs)
  have hdf : ContinuousOn (fun z ↦ fderiv ℝ f z v) U := by
    intro z hz
    have hfd : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f) z :=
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


private theorem local_test_ibp_restrict {U : TopologicalSpace.Opens ℂ}
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f U)
    (ψ : TestFunction U ℝ ⊤) (v : ℂ) :
    (∫ x in U, f x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
      -(∫ x in U, fderiv ℝ f x v * ψ x) := by
  have hL : (∫ x in U, f x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
      ∫ x, f x * fderiv ℝ (ψ : ℂ → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun hm ↦ hx (ψ.tsupport_subset hm))]
    simp only [zero_apply, mul_zero]
  have hR : (∫ x in U, fderiv ℝ f x v * ψ x) = ∫ x, fderiv ℝ f x v * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
  rw [hL, hR]
  exact local_test_ibp hf ψ v

private theorem smooth_gradient_ae_of_weak {U : TopologicalSpace.Opens ℂ}
    {u s : ℂ → ℝ} {G : ℂ → ℂ}
    (hs : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) s U) (heq : s =ᵐ[volume.restrict U] u)
    (hG : MemLp G 2 (volume.restrict U))
    (hweak : ∀ (v : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, u x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in U, inner ℝ (G x) v * ψ x)) :
    (fun x ↦ gradient s x) =ᵐ[volume.restrict U] G := by
  let b := stdOrthonormalBasis ℝ ℂ
  have hi (i : Fin (Module.finrank ℝ ℂ)) :
      (fun x ↦ fderiv ℝ s x (b i)) =ᵐ[volume.restrict U] (fun x ↦ inner ℝ (G x) (b i)) := by
    have hdf : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ s) U := hs.fderiv_of_isOpen U.isOpen (by simp)
    have hd : ContinuousOn (fun x ↦ fderiv ℝ s x (b i)) U :=
      (hdf.clm_apply contDiffOn_const).continuousOn
    have hdl : LocallyIntegrableOn (fun x ↦ fderiv ℝ s x (b i)) (U : Set ℂ) volume :=
      hd.locallyIntegrableOn U.isOpen.measurableSet
    have hgl : LocallyIntegrableOn (fun x ↦ inner ℝ (G x) (b i)) (U : Set ℂ) volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hG.inner_const (b i)).locallyIntegrable (by norm_num))
    have hz : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ U →
        fderiv ℝ s x (b i) - inner ℝ (G x) (b i) = 0 := by
      apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hdl.sub hgl)
      intro κ hκ hκc hκU
      let ψ : TestFunction U ℝ ⊤ := ⟨κ, hκ, hκc, hκU⟩
      have hI₁ : Integrable (fun x ↦ ψ x * fderiv ℝ s x (b i)) volume := by
        simpa only [smul_eq_mul] using ψ.integrable_smul hdl
      have hI₂ : Integrable (fun x ↦ ψ x * inner ℝ (G x) (b i)) volume := by
        simpa only [smul_eq_mul] using ψ.integrable_smul hgl
      have he : (∫ x in U, u x * fderiv ℝ (ψ : ℂ → ℝ) x (b i)) =
          ∫ x in U, s x * fderiv ℝ (ψ : ℂ → ℝ) x (b i) := by
        apply integral_congr_ae
        filter_upwards [heq] with x hx
        rw [hx]
      have hpair : (∫ x in U, fderiv ℝ s x (b i) * ψ x) =
          ∫ x in U, inner ℝ (G x) (b i) * ψ x :=
        neg_inj.mp ((local_test_ibp_restrict hs ψ (b i)).symm.trans (he.symm.trans (hweak (b i) ψ)))
      have hD : (∫ x in U, fderiv ℝ s x (b i) * ψ x) =
          ∫ x, fderiv ℝ s x (b i) * ψ x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
      have hR : (∫ x in U, inner ℝ (G x) (b i) * ψ x) =
          ∫ x, inner ℝ (G x) (b i) * ψ x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
      rw [hD, hR] at hpair
      change (∫ x, ψ x * (fderiv ℝ s x (b i) - inner ℝ (G x) (b i))) = 0
      simp_rw [mul_sub]
      rw [integral_sub hI₁ hI₂, sub_eq_zero]
      simpa only [mul_comm] using hpair
    filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).mpr hz] with x hx
    exact sub_eq_zero.mp hx
  filter_upwards [ae_all_iff.mpr hi] with x hx
  apply InnerProductSpace.ext_inner_right_basis b.toBasis
  intro i
  exact (show inner ℝ (gradient s x) (b i) = fderiv ℝ s x (b i) from
    InnerProductSpace.toDual_symm_apply).trans (hx i)


/-- The actual correction gives a smooth noncritical scalar and the literal
original rescaled elliptic weak flux on the prescribed fixed half-unit ball. -/
private theorem exists_rescaled_noncritical_smooth_weak_harmonic
    {U : Set ℂ} (hU : IsOpen U) {p : ℂ} (hp : p ∈ U)
    {A : ℂ → (ℂ →L[ℝ] ℂ)}
    (hA : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) A U)
    {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ η : ℂ, c * ‖η‖ ^ 2 ≤ inner ℝ (A p η) η) :
    ∃ r : ℝ, 0 < r ∧ (∀ z ∈ closedBall (0 : ℂ) 1, p + r • z ∈ U) ∧
      ∃ w : ℂ → ℝ, ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) w (ball (0 : ℂ) (1 / 2)) ∧
        fderiv ℝ w 0 ≠ 0 ∧
        ∀ ψ : 𝓓(⟨ball (0 : ℂ) (1 / 2), isOpen_ball⟩, ℝ),
          ∫ z in ball (0 : ℂ) (1 / 2),
            inner ℝ (A (p + r • z) (gradient w z)) (gradient ψ z) = 0 := by
  obtain ⟨r, hr, himage, u, G, hg, hpde, s, hs, hae, hsmall⟩ :=
    exists_rescaled_smooth_affine_small_first_jet hU hp hA hc hcoer 1 (by norm_num : (0 : ℝ) < 1 / 2)
  let Ω : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (1 / 2), isOpen_ball⟩
  have hΩU : (Ω : Set ℂ) ⊆ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num)
  have hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in Ω, u x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in Ω, inner ℝ (G x) v * ψ x) :=
    fun v ↦ restrict_weak_identity v hΩU (scalar_gradient_restrict hg v)
  have hGae := smooth_gradient_ae_of_weak hs hae
    ((Lp.memLp G).mono_measure (Measure.restrict_le_self : volume.restrict (Ω : Set ℂ) ≤ volume)) hgrad
  let L : ℂ →L[ℝ] ℝ := InnerProductSpace.toDual ℝ ℂ (1 : ℂ)
  let w : ℂ → ℝ := fun z ↦ L z + s z
  have hw : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) w (Ω : Set ℂ) :=
    L.contDiff.contDiffOn.add hs
  have hDw (z : ℂ) (hz : z ∈ Ω) : fderiv ℝ w z = L + fderiv ℝ s z :=
    (L.hasFDerivAt.add (((hs z hz).contDiffAt (Ω.isOpen.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt).fderiv
  have hgw (z : ℂ) (hz : z ∈ Ω) : gradient w z = 1 + gradient s z := by
    change (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ w z) = _
    rw [hDw z hz, map_add]
    change (InnerProductSpace.toDual ℝ ℂ).symm
      (InnerProductSpace.toDual ℝ ℂ 1) + gradient s z = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hcrit : fderiv ℝ w 0 ≠ 0 := by
    intro hz
    have h0 : (0 : ℂ) ∈ Ω := mem_ball_self (by norm_num)
    rw [hDw 0 h0] at hz
    have he : L = -(fderiv ℝ s 0) := add_eq_zero_iff_eq_neg.mp hz
    have hn : 1 = ‖fderiv ℝ s 0‖ := by
      calc
        1 = ‖L‖ := by simp only [L, LinearIsometryEquiv.norm_map, norm_one]
        _ = _ := by rw [he, norm_neg]
    linarith
  refine ⟨r, hr, himage, w, hw, hcrit, ?_⟩
  intro ψ
  let ψ₀ : TestFunction ⟨ball (0 : ℂ) 1, isOpen_ball⟩ ℝ ⊤ :=
    ⟨(ψ : ℂ → ℝ), ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hΩU⟩
  have hfull := hpde ψ₀
  change (∫ z, inner ℝ (A (p + r • z) (1 + G z)) (gradient ψ z)) = 0 at hfull
  have hrestr : (∫ z in Ω, inner ℝ (A (p + r • z) (1 + G z)) (gradient ψ z)) =
      ∫ z, inner ℝ (A (p + r • z) (1 + G z)) (gradient ψ z) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [fixed_test_gradient_zero_off_domain Ω ψ hz, inner_zero_right]
  have heq : (∫ z in Ω, inner ℝ (A (p + r • z) (gradient w z)) (gradient ψ z)) =
      ∫ z in Ω, inner ℝ (A (p + r • z) (1 + G z)) (gradient ψ z) := by
    apply integral_congr_ae
    filter_upwards [hGae, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzin
    rw [hgw z hzin, hz]
  exact heq.trans (hrestr.trans hfull)



private def beltramiEllipticOperator (q : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (((q.re ^ 2 + q.im ^ 2) / q.im : ℝ) +
      ((-q.re / q.im : ℝ) : ℂ) * I) +
    imCLM.smulRight (((-q.re / q.im : ℝ) : ℂ) + ((1 / q.im : ℝ) : ℂ) * I)

private theorem beltramiEllipticOperator_apply (q ξ : ℂ) :
    beltramiEllipticOperator q ξ =
      (((q.re ^ 2 + q.im ^ 2) * ξ.re - q.re * ξ.im) / q.im : ℝ) +
        ((ξ.im - q.re * ξ.re) / q.im : ℝ) * I := by
  apply Complex.ext <;>
    simp only [beltramiEllipticOperator, add_apply, ContinuousLinearMap.smulRight_apply,
      reCLM_apply, imCLM_apply, real_smul, add_re, add_im, mul_re, mul_im,
      ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul, add_zero,
      zero_add, sub_zero]
  · ring
  · ring

private theorem beltramiEllipticOperator_quadratic (q ξ : ℂ) :
    inner ℝ (beltramiEllipticOperator q ξ) ξ =
      ((q.re * ξ.re - ξ.im) ^ 2 + q.im ^ 2 * ξ.re ^ 2) / q.im := by
  rw [beltramiEllipticOperator_apply]
  simp only [Complex.inner, mul_re, conj_re, conj_im, add_re, ofReal_re,
    I_re, ofReal_im, I_im, mul_zero, sub_zero, add_zero, add_im, mul_im, mul_one, zero_add]
  ring

private theorem beltramiEllipticOperator_coercive (q : ℂ) (hq : 0 < q.im) (ξ : ℂ) :
    (q.im / (1 + q.re ^ 2 + q.im ^ 2)) * ‖ξ‖ ^ 2 ≤
      inner ℝ (beltramiEllipticOperator q ξ) ξ := by
  rw [beltramiEllipticOperator_quadratic]
  have hn : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hn]
  have hT : 0 < 1 + q.re ^ 2 + q.im ^ 2 := by positivity
  apply (mul_le_mul_iff_of_pos_right hq).mp
  field_simp
  have hs := sq_nonneg (ξ.re - q.re * ξ.im)
  have ht := sq_nonneg (q.re * ξ.re - ξ.im)
  have hq2 := sq_nonneg q.im
  nlinarith [sq_nonneg ((q.re ^ 2 + q.im ^ 2) * ξ.re - q.re * ξ.im)]

private theorem beltramiEllipticOperator_contDiffOn {U : Set ℂ}
    {q : ℂ → ℂ} (hq : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) q U) (hpos : ∀ z ∈ U, 0 < (q z).im) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ beltramiEllipticOperator (q z)) U := by
  have ha := reCLM.contDiff.comp_contDiffOn hq
  have hb := imCLM.contDiff.comp_contDiffOn hq
  have hn : ∀ z ∈ U, (q z).im ≠ 0 := fun z hz ↦ (hpos z hz).ne'
  have hX := ofRealCLM.contDiff.comp_contDiffOn (((ha.pow 2).add (hb.pow 2)).div hb hn)
  have hY := ofRealCLM.contDiff.comp_contDiffOn (ha.neg.div hb hn)
  have hZ := ofRealCLM.contDiff.comp_contDiffOn
    ((contDiffOn_const (c := (1 : ℝ))).div hb hn)
  exact (contDiffOn_const.smulRight (hX.add (hY.mul contDiffOn_const))).add
    (contDiffOn_const.smulRight (hY.add (hZ.mul contDiffOn_const)))



private def ellipticFlux (q : ℂ) (du : ℂ →L[ℝ] ℝ) : ℂ :=
  (((q.re ^ 2 + q.im ^ 2) * du 1 - q.re * du I) / q.im : ℝ) +
    ((du I - q.re * du 1) / q.im : ℝ) * I

private theorem elliptic_conjugate_equation (q : ℂ) (hq : 0 < q.im)
    (du dv : ℂ →L[ℝ] ℝ)
    (hx : dv 1 = -(ellipticFlux q du).im) (hy : dv I = (ellipticFlux q du).re) :
    (du I : ℂ) + dv I * I = q * ((du 1 : ℂ) + dv 1 * I) := by
  have hq0 : q.im ≠ 0 := hq.ne'
  rw [hx, hy]
  apply Complex.ext <;> simp only [ellipticFlux, add_re, add_im, mul_re, mul_im,
    I_re, I_im, ofReal_re, ofReal_im, mul_zero, add_zero, zero_add,
    sub_zero, mul_one, mul_neg]
  · field_simp
    ring
  · field_simp
    ring

private theorem elliptic_conjugate_noncritical (q : ℂ) (hq : 0 < q.im)
    (du dv : ℂ →L[ℝ] ℝ) (hx : dv 1 = -(ellipticFlux q du).im) (hdu : du ≠ 0) :
    (du 1 : ℂ) + dv 1 * I ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    zero_mul, sub_zero, add_zero, zero_re] at hr
  simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    mul_one, zero_add, add_zero, zero_im] at hi
  rw [hx] at hi
  simp only [ellipticFlux, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re,
    mul_zero, mul_one, zero_add, add_zero, hr, mul_zero, sub_zero] at hi
  have hy : du I = 0 := (div_eq_zero_iff).mp (neg_eq_zero.mp hi) |>.resolve_right hq.ne'
  apply hdu
  ext z
  conv_lhs => rw [← Complex.re_add_im z]
  rw [map_add]
  have hz1 := du.map_smul z.re (1 : ℂ)
  have hz2 := du.map_smul z.im I
  simpa [Complex.real_smul, hr, hy] using congrArg₂ (· + ·) hz1 hz2

private theorem ellipticFlux_contDiffOn {U : Set ℂ} (hU : IsOpen U)
    {q : ℂ → ℂ} (hq : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) q U) (hpos : ∀ z ∈ U, 0 < (q z).im)
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) u U) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ ellipticFlux (q z) (fderiv ℝ u z)) U := by
  have hdu : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ u) U := by
    intro z hz
    exact (((hu z hz).contDiffAt (hU.mem_nhds hz)).fderiv_right (by simp)).contDiffWithinAt
  have hx := hdu.clm_apply (contDiffOn_const (c := (1 : ℂ)))
  have hy := hdu.clm_apply (contDiffOn_const (c := I))
  have ha := reCLM.contDiff.comp_contDiffOn hq
  have hb := imCLM.contDiff.comp_contDiffOn hq
  have hn : ∀ z ∈ U, (q z).im ≠ 0 := fun z hz ↦ (hpos z hz).ne'
  have hX := (((ha.pow 2).add (hb.pow 2)).mul hx |>.sub (ha.mul hy)).div hb hn
  have hY := (hy.sub (ha.mul hx)).div hb hn
  change ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦
    ((((q z).re ^ 2 + (q z).im ^ 2) * fderiv ℝ u z 1 - (q z).re * fderiv ℝ u z I) /
      (q z).im : ℝ) + ((fderiv ℝ u z I - (q z).re * fderiv ℝ u z 1) / (q z).im : ℝ) * I) U
  convert (ofRealCLM.contDiff.comp_contDiffOn hX).add
    ((ofRealCLM.contDiff.comp_contDiffOn hY).mul (contDiffOn_const (c := I))) using 1
  rfl

/-- An actual smooth noncritical scalar elliptic-harmonic function gives a
noncritical smooth solution of the corresponding first-order elliptic system. -/
private theorem exists_beltrami_solution_of_scalar_harmonic
    {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U) {p : ℂ} (hp : p ∈ U)
    {q : ℂ → ℂ} (hq : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) q U) (hpos : ∀ z ∈ U, 0 < (q z).im)
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) u U) (hdu : fderiv ℝ u p ≠ 0)
    (hdiv : ∀ z ∈ U,
      (fderiv ℝ (fun z ↦ ellipticFlux (q z) (fderiv ℝ u z)) z 1).re +
        (fderiv ℝ (fun z ↦ ellipticFlux (q z) (fderiv ℝ u z)) z I).im = 0) :
    ∃ f : ℂ → ℂ, ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f U ∧
      (∀ z ∈ U, fderiv ℝ f z I = q z * fderiv ℝ f z 1) ∧
        fderiv ℝ f p 1 ≠ 0 := by
  obtain ⟨v, hv, hderiv⟩ := exists_smooth_stream_function hU hconv
    (ellipticFlux_contDiffOn hU hq hpos hu) hdiv
  let f : ℂ → ℂ := fun z ↦ (u z : ℂ) + (v z : ℂ) * I
  have hf : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f U :=
    (ofRealCLM.contDiff.comp_contDiffOn hu).add
      ((ofRealCLM.contDiff.comp_contDiffOn hv).mul contDiffOn_const)
  have hdf (z : ℂ) (hz : z ∈ U) (a : ℂ) :
      fderiv ℝ f z a = (fderiv ℝ u z a : ℂ) + fderiv ℝ v z a * I := by
    have hudz := (hu z hz).contDiffAt (hU.mem_nhds hz) |>.differentiableAt (by simp)
    have hvdz := (hv z hz).contDiffAt (hU.mem_nhds hz) |>.differentiableAt (by simp)
    have hd := (ofRealCLM.hasFDerivAt.comp z hudz.hasFDerivAt).add
      ((ofRealCLM.hasFDerivAt.comp z hvdz.hasFDerivAt).mul_const I)
    have hd' : HasFDerivAt f
        (ofRealCLM.comp (fderiv ℝ u z) + I • ofRealCLM.comp (fderiv ℝ v z)) z := hd
    rw [hd'.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ofRealCLM_apply, smul_eq_mul, mul_comm]
  refine ⟨f, hf, ?_, ?_⟩
  · intro z hz
    rw [hdf z hz I, hdf z hz 1]
    exact elliptic_conjugate_equation (q z) (hpos z hz) _ _
      (hderiv z hz).1 (hderiv z hz).2
  · rw [hdf p hp 1]
    exact elliptic_conjugate_noncritical (q p) (hpos p hp) _ _ (hderiv p hp).1 hdu

private theorem ellipticFlux_quadratic (q : ℂ) (hq : 0 < q.im)
    (du : ℂ →L[ℝ] ℝ) :
    du 1 * (ellipticFlux q du).re + du I * (ellipticFlux q du).im =
      ((q.re * du 1 - du I) ^ 2 + q.im ^ 2 * du 1 ^ 2) / q.im := by
  simp only [ellipticFlux, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im,
    mul_zero, sub_zero, add_zero, add_im, mul_im, mul_one, zero_add]
  field_simp
  ring

private theorem ellipticFlux_strict_pos (q : ℂ) (hq : 0 < q.im)
    (du : ℂ →L[ℝ] ℝ) (hdu : du ≠ 0) :
    0 < du 1 * (ellipticFlux q du).re + du I * (ellipticFlux q du).im := by
  rw [ellipticFlux_quadratic q hq du]
  apply div_pos _ hq
  by_cases h1 : du 1 = 0
  · have hI : du I ≠ 0 := by
      intro hz
      apply hdu
      ext z
      conv_lhs => rw [← Complex.re_add_im z]
      rw [map_add]
      have hz1 := du.map_smul z.re (1 : ℂ)
      have hz2 := du.map_smul z.im I
      simpa [Complex.real_smul, h1, hz] using congrArg₂ (· + ·) hz1 hz2
    simpa [h1] using sq_pos_of_ne_zero hI
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos hq)
      (sq_pos_of_ne_zero h1))

private theorem ellipticFlux_lower_bound (q : ℂ) (hq : 0 < q.im)
    (du : ℂ →L[ℝ] ℝ) :
    (q.im / (1 + q.re ^ 2 + q.im ^ 2)) * (du 1 ^ 2 + du I ^ 2) ≤
      du 1 * (ellipticFlux q du).re + du I * (ellipticFlux q du).im := by
  rw [ellipticFlux_quadratic q hq du]
  have hT : 0 < 1 + q.re ^ 2 + q.im ^ 2 := by positivity
  apply (mul_le_mul_iff_of_pos_right hq).mp
  field_simp
  have hs := sq_nonneg (du 1 - q.re * du I)
  have ht := sq_nonneg (q.re * du 1 - du I)
  have hq2 := sq_nonneg q.im
  nlinarith [sq_nonneg ((q.re ^ 2 + q.im ^ 2) * du 1 - q.re * du I)]



private theorem disk_denominator_ne_zero {μ : ℂ} (hμ : ‖μ‖ < 1) : 1 + μ ≠ 0 := by
  intro h
  have he : μ = -1 := by linear_combination h
  simp only [he, norm_neg, norm_one, lt_self_iff_false] at hμ

private theorem disk_ratio_im_pos {μ : ℂ} (hμ : ‖μ‖ < 1) :
    0 < (I * ((1 - μ) / (1 + μ))).im := by
  have hd := disk_denominator_ne_zero hμ
  have hn : Complex.normSq μ < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg μ]
  have he : (I * ((1 - μ) / (1 + μ))).im =
      (1 - Complex.normSq μ) / Complex.normSq (1 + μ) := by
    simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_re,
      sub_re, one_re, sub_im, one_im, add_re, add_im, zero_add]
    simp only [Complex.normSq_apply]
    ring
  rw [he]
  exact div_pos (sub_pos.mpr hn) (Complex.normSq_pos.mpr hd)

/-- Unscale the actual normalized solution; the actual nonzero first derivative
is multiplied by the nonzero inverse radius. -/
private theorem unscale_local_first_order_solution
    {U : Set ℂ} {p : ℂ} {r : ℝ} (hr : 0 < r)
    (himage : ∀ z ∈ closedBall (0 : ℂ) 1, p + r • z ∈ U)
    {q f : ℂ → ℂ} (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f (ball (0 : ℂ) (1 / 2)))
    (heq : ∀ z ∈ ball (0 : ℂ) (1 / 2),
      fderiv ℝ f z I = q (p + r • z) * fderiv ℝ f z 1)
    (hcrit : fderiv ℝ f 0 1 ≠ 0) :
    ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ∃ F : ℂ → ℂ, ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F V ∧
        (∀ z ∈ V, fderiv ℝ F z I = q z * fderiv ℝ F z 1) ∧
          fderiv ℝ F p 1 ≠ 0 := by
  let V : Set ℂ := ball p (r / 2)
  let T : ℂ → ℂ := fun z ↦ r⁻¹ • (z - p)
  have hT : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) T := (contDiff_id.sub contDiff_const).const_smul r⁻¹
  have hTV {z : ℂ} (hz : z ∈ V) : T z ∈ ball (0 : ℂ) (1 / 2) := by
    have hz' : ‖z - p‖ < r / 2 := by simpa only [V, mem_ball, dist_eq_norm] using hz
    simp only [T, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    calc
      _ < r⁻¹ * (r / 2) := mul_lt_mul_of_pos_left hz' (inv_pos.mpr hr)
      _ = 1 / 2 := by field_simp
  have hback (z : ℂ) : p + r • T z = z := by
    simp only [T, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  let F : ℂ → ℂ := fun z ↦ f (T z)
  have hFs : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F V := hf.comp hT.contDiffOn (fun z hz ↦ hTV hz)
  have hD (z : ℂ) (hz : z ∈ V) (v : ℂ) :
      fderiv ℝ F z v = r⁻¹ • fderiv ℝ f (T z) v := by
    have hfz := ((hf (T z) (hTV hz)).contDiffAt (isOpen_ball.mem_nhds (hTV hz))).differentiableAt (by simp)
    have hdt : HasFDerivAt T (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
      ((hasFDerivAt_id z).sub_const p).const_smul r⁻¹
    have hd := hfz.hasFDerivAt.comp z hdt
    change (fderiv ℝ (f ∘ T) z) v = _
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul]
  have hpV : p ∈ V := mem_ball_self (half_pos hr)
  refine ⟨V, isOpen_ball, hpV, ?_, F, hFs, ?_, ?_⟩
  · intro z hz
    have hi := himage (T z) (ball_subset_closedBall ((ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)) (hTV hz)))
    simpa only [hback] using hi
  · intro z hz
    rw [hD z hz I, hD z hz 1, heq (T z) (hTV hz), hback]
    simp only [Complex.real_smul]
    ring
  · rw [hD p hpV 1]
    have hTp : T p = 0 := by simp only [T, sub_self, smul_zero]
    rw [hTp]
    exact smul_ne_zero (inv_ne_zero hr.ne') hcrit


private theorem gradient_re_apply (du : ℂ →L[ℝ] ℝ) :
    ((InnerProductSpace.toDual ℝ ℂ).symm du).re = du 1 := by
  simpa only [Complex.inner, one_mul, conj_re] using (show inner ℝ ((InnerProductSpace.toDual ℝ ℂ).symm du) (1 : ℂ) = du 1 from
    InnerProductSpace.toDual_symm_apply)

private theorem gradient_im_apply (du : ℂ →L[ℝ] ℝ) :
    ((InnerProductSpace.toDual ℝ ℂ).symm du).im = du I := by
  simpa only [Complex.inner, mul_re, I_re, I_im, conj_re, conj_im, zero_mul, one_mul,
    zero_sub, neg_neg] using (show inner ℝ ((InnerProductSpace.toDual ℝ ℂ).symm du) I = du I from
    InnerProductSpace.toDual_symm_apply)

private theorem elliptic_operator_gradient_flux (q : ℂ) (u : ℂ → ℝ) (z : ℂ) :
    beltramiEllipticOperator q (gradient u z) = ellipticFlux q (fderiv ℝ u z) := by
  rw [beltramiEllipticOperator_apply]
  simp only [gradient, gradient_re_apply, gradient_im_apply, ellipticFlux]

private theorem planar_flux_test_formula (V : ℂ) (L : ℂ →L[ℝ] ℝ) :
    inner ℝ V ((InnerProductSpace.toDual ℝ ℂ).symm L) = V.re * L 1 + V.im * L I := by
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  conv_lhs => rw [← re_add_im V]
  rw [map_add]
  have h1 := L.map_smul V.re (1 : ℂ)
  have hI := L.map_smul V.im I
  simpa only [Complex.real_smul, smul_eq_mul, mul_one] using congrArg₂ (· + ·) h1 hI


/-- A genuinely smooth local weak flux has its literal classical planar
divergence zero at every point of the original open test domain. -/
private theorem planar_divergence_eq_zero_of_smooth_weak_flux
    {U : TopologicalSpace.Opens ℂ} {X : ℂ → ℂ}
    (hX : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) X (U : Set ℂ))
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ z in U, inner ℝ (X z)
        ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ : ℂ → ℝ) z))) = 0) :
    ∀ z ∈ (U : Set ℂ), (fderiv ℝ X z 1).re + (fderiv ℝ X z I).im = 0 := by
  let D : ℂ → ℝ := fun z ↦ fderiv ℝ (fun y ↦ (X y).re) z 1 +
    fderiv ℝ (fun y ↦ (X y).im) z I
  have hR : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ (X z).re) (U : Set ℂ) :=
    reCLM.contDiff.comp_contDiffOn hX
  have hJ : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ (X z).im) (U : Set ℂ) :=
    imCLM.contDiff.comp_contDiffOn hX
  have hDR : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ fderiv ℝ (fun y ↦ (X y).re) z 1) (U : Set ℂ) :=
    (hR.fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const
  have hDJ : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ fderiv ℝ (fun y ↦ (X y).im) z I) (U : Set ℂ) :=
    (hJ.fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const
  have hDc : ContinuousOn D (U : Set ℂ) := (hDR.add hDJ).continuousOn
  have htest (ψ : TestFunction U ℝ ⊤) : (∫ z : ℂ, D z * ψ z) = 0 := by
    have hmul (f : ℂ → ℝ) (hf : ContinuousOn f (U : Set ℂ)) :
        Integrable (fun z ↦ f z * ψ z) :=
      (continuous_mul_compact_local hf ψ.continuous ψ.tsupport_subset).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_left
    have hψderiv : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (ψ : ℂ → ℝ)) :=
      ψ.contDiff.fderiv_right (by simp)
    have hdψ (v : ℂ) : Continuous (fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z v) :=
      hψderiv.continuous.clm_apply continuous_const
    have hdψs (v : ℂ) : tsupport (fun z ↦ fderiv ℝ (ψ : ℂ → ℝ) z v) ⊆
        tsupport (ψ : ℂ → ℝ) :=
      (tsupport_comp_subset (g := fun L : ℂ →L[ℝ] ℝ ↦ L v) (by simp)
        (fderiv ℝ (ψ : ℂ → ℝ))).trans (tsupport_fderiv_subset ℝ)
    have hdir (f : ℂ → ℝ) (hf : ContinuousOn f (U : Set ℂ)) (v : ℂ) :
        Integrable (fun z ↦ f z * fderiv ℝ (ψ : ℂ → ℝ) z v) :=
      (continuous_mul_compact_local hf (hdψ v)
        ((hdψs v).trans ψ.tsupport_subset)).integrable_of_hasCompactSupport
        (ψ.hasCompactSupport.mono' ((subset_tsupport _).trans (hdψs v))).mul_left
    have hIBP : (∫ z : ℂ, inner ℝ (X z)
        ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ : ℂ → ℝ) z))) =
        -(∫ z : ℂ, D z * ψ z) := by
      simp_rw [planar_flux_test_formula]
      rw [integral_add (hdir _ hR.continuousOn 1) (hdir _ hJ.continuousOn I),
        local_test_ibp hR ψ 1, local_test_ibp hJ ψ I, ← neg_add]
      congr 1
      simp only [D, add_mul]
      exact (integral_add (hmul _ hDR.continuousOn) (hmul _ hDJ.continuousOn)).symm
    have hfull : (∫ z in U, inner ℝ (X z)
        ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ : ℂ → ℝ) z))) =
        ∫ z : ℂ, inner ℝ (X z)
          ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ : ℂ → ℝ) z)) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (ψ.tsupport_subset h)), map_zero,
        inner_zero_right]
    have h := hweak ψ
    rw [hfull, hIBP] at h
    exact neg_eq_zero.mp h
  have hAE : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ (U : Set ℂ) → D z = 0 := by
    apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hDc.locallyIntegrableOn U.isOpen.measurableSet)
    intro φ hφ hφc hφU
    let ψ : TestFunction U ℝ ⊤ := ⟨φ, hφ, hφc, hφU⟩
    have h := htest ψ
    change (∫ z : ℂ, D z * φ z) = 0 at h
    simpa only [smul_eq_mul, mul_comm] using h
  have hDzero : EqOn D (fun _ ↦ (0 : ℝ)) (U : Set ℂ) :=
    volume.eqOn_open_of_ae_eq ((ae_restrict_iff' U.isOpen.measurableSet).mpr hAE)
      U.isOpen hDc continuousOn_const
  intro z hz
  have hdz := ((hX z hz).contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hRe : fderiv ℝ (fun y ↦ (X y).re) z 1 = (fderiv ℝ X z 1).re := by
    exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1)
      (reCLM.hasFDerivAt.comp z hdz.hasFDerivAt).fderiv
  have hIm : fderiv ℝ (fun y ↦ (X y).im) z I = (fderiv ℝ X z I).im := by
    exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L I)
      (imCLM.hasFDerivAt.comp z hdz.hasFDerivAt).fderiv
  have h := hDzero hz
  change fderiv ℝ (fun y ↦ (X y).re) z 1 + fderiv ℝ (fun y ↦ (X y).im) z I = 0 at h
  rwa [hRe, hIm] at h


/-- Genuine smooth local first-order elliptic solvability with an actual
nonzero first derivative, derived from the original coefficient alone. -/
private theorem exists_local_smooth_positive_im_first_order_solution
    {U : Set ℂ} (hU : IsOpen U) {p : ℂ} (hp : p ∈ U)
    {q : ℂ → ℂ} (hq : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) q U)
    (hpos : ∀ z ∈ U, 0 < (q z).im) :
    ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ∃ f : ℂ → ℂ, ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f V ∧
        (∀ z ∈ V, fderiv ℝ f z I = q z * fderiv ℝ f z 1) ∧
          fderiv ℝ f p 1 ≠ 0 := by
  let A : ℂ → (ℂ →L[ℝ] ℂ) := fun z ↦ beltramiEllipticOperator (q z)
  let c : ℝ := (q p).im / (1 + (q p).re ^ 2 + (q p).im ^ 2)
  have hc : 0 < c := div_pos (hpos p hp) (by positivity)
  have hA : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) A U :=
    beltramiEllipticOperator_contDiffOn hq hpos
  obtain ⟨r, hr, himage, w, hw, hcrit, hweak⟩ :=
    exists_rescaled_noncritical_smooth_weak_harmonic hU hp hA hc
      (beltramiEllipticOperator_coercive (q p) (hpos p hp))
  let Ω : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (1 / 2), isOpen_ball⟩
  have hqR : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z ↦ q (p + r • z)) (Ω : Set ℂ) :=
    hq.comp (show ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : ℂ ↦ p + r • z) from contDiff_const.add (contDiff_id.const_smul r)).contDiffOn
      (fun z hz ↦ himage z (ball_subset_closedBall ((ball_subset_ball (by norm_num)) hz)))
  have hqpos : ∀ z ∈ (Ω : Set ℂ), 0 < (q (p + r • z)).im := by
    intro z hz
    exact hpos _ (himage z (ball_subset_closedBall ((ball_subset_ball (by norm_num)) hz)))
  let X : ℂ → ℂ := fun z ↦ ellipticFlux (q (p + r • z)) (fderiv ℝ w z)
  have hX : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) X (Ω : Set ℂ) :=
    ellipticFlux_contDiffOn Ω.isOpen hqR hqpos hw
  have hXweak : ∀ ψ : TestFunction Ω ℝ ⊤,
      (∫ z in Ω, inner ℝ (X z)
        ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ : ℂ → ℝ) z))) = 0 := by
    intro ψ
    have hpde := hweak ψ
    change (∫ z in Ω, inner ℝ (beltramiEllipticOperator (q (p + r • z)) (gradient w z))
      ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (ψ : ℂ → ℝ) z))) = 0 at hpde
    simp_rw [elliptic_operator_gradient_flux] at hpde
    exact hpde
  have hdiv := planar_divergence_eq_zero_of_smooth_weak_flux hX hXweak
  obtain ⟨f, hf, heq, hDf⟩ := exists_beltrami_solution_of_scalar_harmonic Ω.isOpen (convex_ball _ _)
    (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)) hqR hqpos hw hcrit hdiv
  exact unscale_local_first_order_solution hr himage hf heq hDf

/-- Every actual smooth Beltrami coefficient of norm strictly less than one
admits a genuine smooth local solution with nonzero first derivative. -/
theorem exists_local_smooth_beltrami_solution
    {U : Set ℂ} (hU : IsOpen U) {p : ℂ} (hp : p ∈ U)
    {μ : ℂ → ℂ} (hμ : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) μ U)
    (hμnorm : ∀ z ∈ U, ‖μ z‖ < 1) :
    ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ∃ f : ℂ → ℂ, ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f V ∧
        (∀ z ∈ V, fderiv ℝ f z I = I * ((1 - μ z) / (1 + μ z)) * fderiv ℝ f z 1) ∧
          fderiv ℝ f p 1 ≠ 0 := by
  have hden : ∀ z ∈ U, 1 + μ z ≠ 0 := fun z hz ↦ disk_denominator_ne_zero (hμnorm z hz)
  have hnum : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ 1 - μ z) U :=
    contDiffOn_const.sub hμ
  have hdn : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ 1 + μ z) U :=
    contDiffOn_const.add hμ
  have hq : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z ↦ I * ((1 - μ z) / (1 + μ z))) U :=
    by
      intro z hz
      have hdiv : ContDiffWithinAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          (fun y ↦ (1 - μ y) * (1 + μ y)⁻¹) U z :=
        (hnum z hz).mul ((hdn z hz).inv (hden z hz))
      simpa only [div_eq_mul_inv] using
        (contDiffWithinAt_const (c := I)).mul hdiv
  exact exists_local_smooth_positive_im_first_order_solution hU hp hq
    (fun z hz ↦ disk_ratio_im_pos (hμnorm z hz))

end CriticalPoint
