module
public import CriticalPoint.Geometry.SingularLogEnergyBounds
public import CriticalPoint.Analysis.WeakDerivativeOfSmoothApproximation
import CriticalPoint.Analysis.CenteredL1Convergence
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import Mathlib.Geometry.Manifold.Algebra.Structures
public import CriticalPoint.Geometry.SurfaceCutoffLocalizationLp
import CriticalPoint.Geometry.ChartScalarLocalizationDerivative
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Actual weak derivatives of chart-localized singular logarithmic energy

A finite-critical-point eigenfunction with a normalized logarithmic mean has
chart-localized logarithmic energy whose actual Fréchet derivative is its weak
derivative. A regularized Lorentzian estimate supplies a uniform L3/2 derivative
bound, chosen before the eigenfunction and eigenvalue. No Morse or regular-zero
assumption is used.

Positive logarithmic regularizations are smooth and have common cutoff support.
The chart chain rule identifies their derivative limit away from the finite
critical image. The finite-mean theorem and the ordered logarithms give strong
L1 convergence. The smooth-approximation weak derivative theorem passes the
native tests to the same actual derivative and preserves its L3/2 bound.

Source role: the finite-singularity extension of Gu–Yau §4, used in the canonical
weighted auxiliary chart tests. The Lorentzian bound is an explicit hypothesis,
which the finite-critical energy estimate must supply.
-/

public section
open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint
namespace SingularLogChartWeakGradient

private theorem tendsto_fderiv_log_product
    (c E : Plane → ℝ) (z : Plane)
    (hc : DifferentiableAt ℝ c z) (hE : DifferentiableAt ℝ E z) (hpos : 0 < E z)
    (eps m : ℕ → ℝ) (heps : ∀ n, 0 < eps n)
    (hepslim : Tendsto eps atTop (𝓝 0)) (hmlim : Tendsto m atTop (𝓝 0)) :
    Tendsto (fun n ↦ fderiv ℝ (fun w ↦ c w * (Real.log (E w + eps n) - m n)) z)
      atTop (𝓝 (fderiv ℝ (fun w ↦ c w * Real.log (E w)) z)) := by
  have hd (n : ℕ) := hc.hasFDerivAt.mul
    ((((hE.hasFDerivAt.add_const (eps n)).log (by linarith [heps n])).sub_const (m n)))
  have h := hc.hasFDerivAt.mul (hE.hasFDerivAt.log hpos.ne')
  have hdEq (n : ℕ) : fderiv ℝ (fun w ↦ c w * (Real.log (E w + eps n) - m n)) z =
      c z • ((E z + eps n)⁻¹ • fderiv ℝ E z) +
        (Real.log (E z + eps n) - m n) • fderiv ℝ c z := (hd n).fderiv
  have hEq : fderiv ℝ (fun w ↦ c w * Real.log (E w)) z =
      c z • ((E z)⁻¹ • fderiv ℝ E z) + Real.log (E z) • fderiv ℝ c z := h.fderiv
  simp_rw [hdEq, hEq]
  have hsum : Tendsto (fun n ↦ E z + eps n) atTop (𝓝 (E z)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hepslim
  have hlog : Tendsto (fun n ↦ Real.log (E z + eps n) - m n) atTop (𝓝 (Real.log (E z))) := by
    simpa only [sub_zero] using (hsum.log hpos.ne').sub hmlim
  exact ((hsum.inv₀ hpos.ne').smul_const (fderiv ℝ E z)).const_smul (c z) |>.add
    (hlog.smul_const (fderiv ℝ c z))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem loc_on (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p f z = f ((extChartAt model p).symm z) := by
  dsimp only [chartScalarLocalization]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem loc_off (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∉ (extChartAt model p).target) : chartScalarLocalization p f z = 0 := by
  dsimp only [chartScalarLocalization]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y, hy⟩
  exact hz (hy ▸ y.property)

/-- The genuine chart derivatives of centered positive regularizations converge
almost everywhere to the derivative of the actual zero-mean logarithm. -/
theorem ae_tendsto_fderiv_centeredRegularizedLogEnergy
    (g : SmoothMetric M) (p : M) (χ u : M → ℝ)
    (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (extChartAt model p).source)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ) (hlam : 0 < lam)
    (hcrit : (criticalSet u).Finite)
    (eps : ℕ → ℝ) (heps : ∀ n, 0 < eps n) (hepslim : Tendsto eps atTop (𝓝 0))
    (hmean : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      Tendsto (fun n ↦ ⨍ x, regularizedLogEnergy u lam (eps n) x ∂riemannianVolume g)
        atTop (𝓝 0)) :
    let _singularLogChartMetric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ᵐ z ∂(volume : Measure Plane),
      Tendsto (fun n ↦ fderiv ℝ (chartScalarLocalization p (fun x ↦ χ x *
        centeredRegularizedLogEnergy (riemannianVolume g) u lam (eps n) x)) z)
        atTop (𝓝 (fderiv ℝ (chartScalarLocalization p (fun x ↦ χ x *
          Real.log (energy lam (u x) (gradient u x)))) z)) := by
  let _singularLogChartMetric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let e := extChartAt model p
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let c := chartScalarLocalization p χ
  let H := chartScalarLocalization p E
  let v : M → ℝ := fun x ↦ Real.log (E x)
  let w (n : ℕ) := centeredRegularizedLogEnergy (riemannianVolume g) u lam (eps n)
  let m (n : ℕ) := ⨍ x, regularizedLogEnergy u lam (eps n) x ∂riemannianVolume g
  obtain ⟨hc, _, _⟩ := contDiff_hasCompactSupport_chartScalarLocalization p χ hχ
    (HasCompactSupport.of_compactSpace _) hs
  obtain ⟨_, ht, hsupport⟩ := chartScalarLocalization_fixedSupport p χ
    (HasCompactSupport.of_compactSpace _) hs
  filter_upwards [(hcrit.image e).countable.ae_notMem (volume : Measure Plane)] with z hz
  by_cases hzt : z ∈ e.target
  · have hx : e.symm z ∉ criticalSet u := by
      intro h
      exact hz ⟨e.symm z, h, e.right_inv hzt⟩
    have hEpos : 0 < H z := by
      rw [show H z = E (e.symm z) from loc_on p E hzt]
      exact (energy_pos_iff hlam).mpr (Or.inl (fun h ↦ hx ((gradient_eq_zero_iff u _).mp h)))
    have hH : DifferentiableAt ℝ H z :=
      (hasFDerivAt_chartScalarLocalization p E hzt
        ((energy_contMDiff u hu lam).mdifferentiableAt (by simp))).differentiableAt
    have hlim := tendsto_fderiv_log_product c H z (hc.differentiable (by simp) z)
      hH hEpos eps m heps hepslim hmean
    have heq (n : ℕ) : chartScalarLocalization p (fun x ↦ χ x * w n x) =ᶠ[𝓝 z]
        (fun y ↦ c y * (Real.log (H y + eps n) - m n)) := by
      filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hzt] with y hy
      rw [loc_on p _ hy, show c y = χ (e.symm y) from loc_on p χ hy,
        show H y = E (e.symm y) from loc_on p E hy]
      rfl
    have heqv : chartScalarLocalization p (fun x ↦ χ x * v x) =ᶠ[𝓝 z]
        (fun y ↦ c y * Real.log (H y)) := by
      filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hzt] with y hy
      rw [loc_on p _ hy, show c y = χ (e.symm y) from loc_on p χ hy,
        show H y = E (e.symm y) from loc_on p E hy]
    change Tendsto (fun n ↦ fderiv ℝ (chartScalarLocalization p (fun x ↦ χ x * w n x)) z)
      atTop (𝓝 (fderiv ℝ (chartScalarLocalization p (fun x ↦ χ x * v x)) z))
    simp_rw [(heq _).fderiv_eq, heqv.fderiv_eq]
    exact hlim
  · have hd (f : M → ℝ) : fderiv ℝ (chartScalarLocalization p (fun x ↦ χ x * f x)) z = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun h ↦ hzt (ht (hsupport f h)))
    simp_rw [hd]
    exact tendsto_const_nhds

end SingularLogChartWeakGradient
open SingularLogChartWeakGradient

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- Uniform regularized energy estimates give the genuine distributional
Fréchet derivative of each chart-localized singular logarithm, with one bound
chosen before the eigenfunction and eigenvalue. -/
theorem exists_uniform_finite_critical_logEnergy_chart_weak_derivative
    (g : SmoothMetric M) (C₀ : ℝ) (hC₀ : 0 < C₀) (p : M) (χ : M → ℝ)
    (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (extChartAt model p).source) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ B : ℝ, 0 < B ∧ ∀ (u : M → ℝ) (lam : ℝ),
      IsEigenfunction u lam → 0 < lam → (criticalSet u).Finite →
      (∀ eps : ℝ, 0 < eps → ∀ R : ℝ, 0 < R →
        (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
          (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g) u lam eps x ^ 2)
          ∂riemannianVolume g) ≤ C₀ * Real.pi / R) →
      (∫ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g) = 0 →
      let W := chartScalarLocalization p (fun x ↦ χ x *
        Real.log (energy lam (u x) (gradient u x)))
      Measurable W ∧ Integrable W volume ∧
        MemLp (fderiv ℝ W) (3 / 2) volume ∧
        eLpNorm (fderiv ℝ W) (3 / 2) volume ≤ ENNReal.ofReal B ∧
        ∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
          Integrable (fun z ↦ W z * fderiv ℝ (ψ : Plane → ℝ) z a) volume ∧
          Integrable (fun z ↦ fderiv ℝ W z a * ψ z) volume ∧
          (∫ z, W z * fderiv ℝ (ψ : Plane → ℝ) z a) =
            -(∫ z, fderiv ℝ W z a * ψ z) := by
  let _singularLogChartMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨hp, hq⟩ := exists_uniform_regularized_logEnergy_bounds g C₀ hC₀
  obtain ⟨A, hA, hscalar⟩ := hq (3 / 2) (by norm_num)
  obtain ⟨D, hD, hgradient⟩ := hp (3 / 2) (by norm_num) (by norm_num)
  obtain ⟨L, hL, _, hlocalD⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs
    (3 / 2) (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num) (by finiteness)
  obtain ⟨L₁, _hL₁, hlocal₁, _⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs
    1 le_rfl (by simp)
  refine ⟨L * (A + D), by positivity, ?_⟩
  intro u lam hu hlam hcrit hLor hzero
  dsimp only
  let μ := riemannianVolume g
  let V : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  let eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let w (n : ℕ) := centeredRegularizedLogEnergy μ u lam (eps n)
  let F (n : ℕ) := chartScalarLocalization p (fun x ↦ χ x * w n x)
  let W := chartScalarLocalization p (fun x ↦ χ x * V x)
  have heps (n : ℕ) : 0 < eps n := by dsimp [eps]; positivity
  have hw (n : ℕ) : ContMDiff model 𝓘(ℝ, ℝ) ∞ (w n) :=
    centeredRegularizedLogEnergy_contMDiff μ u hu.1 lam (eps n) hlam.le (heps n)
  have hF (n : ℕ) : ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) :=
    (contDiff_hasCompactSupport_chartScalarLocalization p _ (hχ.mul (hw n))
      (HasCompactSupport.of_compactSpace _) (tsupport_mul_subset_left.trans hs)).imp_right
        (fun h ↦ h.1)
  have hVm : Measurable V := (energy_contMDiff u hu.1 lam).continuous.measurable.log
  obtain ⟨hVi, hm⟩ := integrable_logEnergy_of_regularized_lorentzian_bounds
    g C₀ hC₀ u lam hu hlam hcrit hLor
  have havg : (⨍ x, V x ∂μ) = 0 := by rw [average_eq, hzero, smul_zero]
  have hmzero : Tendsto (fun n ↦ ⨍ x, regularizedLogEnergy u lam (eps n) x ∂μ)
      atTop (𝓝 0) := by simpa only [← havg] using hm
  have hWLp : MemLp W 1 volume := (hlocal₁ V hVm).2.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_one_iff_integrable.mpr hVi).eLpNorm_lt_top)
  have hglobal : Tendsto (fun n ↦ eLpNorm (w n - V) 1 μ) atTop (𝓝 0) := by
    have hfi (n : ℕ) : Integrable (regularizedLogEnergy u lam (eps n)) μ :=
      (regularizedLogEnergy_contMDiff u hu.1 lam (eps n) hlam.le (heps n)).continuous
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle (n : ℕ) : ∀ᵐ x ∂μ, V x ≤ regularizedLogEnergy u lam (eps n) x := by
      filter_upwards [hcrit.countable.ae_notMem μ] with x hx
      have hE : 0 < energy lam (u x) (gradient u x) :=
        (energy_pos_iff hlam).mpr (Or.inl (fun hz ↦ hx ((gradient_eq_zero_iff u x).mp hz)))
      exact Real.log_le_log hE (le_add_of_nonneg_right (heps n).le)
    have h := tendsto_centered_eLpNorm_one_of_ae_le_of_tendsto_average μ
      (fun n ↦ regularizedLogEnergy u lam (eps n)) V hfi hVi hle hm
    change Tendsto (fun n ↦ eLpNorm
      ((fun x ↦ regularizedLogEnergy u lam (eps n) x - ⨍ y, regularizedLogEnergy u lam (eps n) y ∂μ) - V) 1 μ) atTop (𝓝 0)
    simpa only [havg, sub_zero] using h
  have hlocalLim : Tendsto (fun n ↦ eLpNorm (F n - W) 1 volume) atTop (𝓝 0) := by
    have hmajor : Tendsto (fun n ↦ ENNReal.ofReal L₁ * eLpNorm (w n - V) 1 μ)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hglobal (Or.inr ENNReal.ofReal_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
    intro n
    have heq : chartScalarLocalization p (fun x ↦ χ x * (w n - V) x) = F n - W := by
      funext z
      by_cases hz : z ∈ (extChartAt model p).target
      · simp only [loc_on p _ hz, F, W, Pi.sub_apply]
        ring
      · simp only [loc_off p _ hz, F, W, Pi.sub_apply]
        simp
    simpa only [heq] using (hlocal₁ (w n - V) ((hw n).continuous.measurable.sub hVm)).2
  have hbound (n : ℕ) : eLpNorm (fderiv ℝ (F n)) (3 / 2) volume ≤
      ENNReal.ofReal (L * (A + D)) := by
    have hAvalue := hscalar u lam (eps n) hu.1 hlam.le (heps n) (hLor _ (heps n))
    have hDvalue := hgradient u lam (eps n) hu.1 hlam.le (heps n) (hLor _ (heps n))
    norm_num only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat] at hAvalue hDvalue
    have hAw : eLpNorm (w n) (3 / 2) μ ≤ ENNReal.ofReal A := by
      rw [← ofReal_lpNorm hAvalue.1]
      exact ENNReal.ofReal_le_ofReal hAvalue.2
    have hDw : eLpNorm (fun x ↦ ‖gradient (w n) x‖) (3 / 2) μ ≤ ENNReal.ofReal D := by
      rw [← ofReal_lpNorm hDvalue.2.1]
      exact ENNReal.ofReal_le_ofReal (hDvalue.2.2.1.trans hDvalue.2.2.2)
    calc
      _ ≤ ENNReal.ofReal L * (eLpNorm (w n) (3 / 2) μ +
          eLpNorm (fun x ↦ ‖gradient (w n) x‖) (3 / 2) μ) := hlocalD (w n) (hw n)
      _ ≤ ENNReal.ofReal L * (ENNReal.ofReal A + ENNReal.ofReal D) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_add hA.le hD.le, ← ENNReal.ofReal_mul hL.le]
  have hDlim := ae_tendsto_fderiv_centeredRegularizedLogEnergy g p χ u hχ hs hu.1
    lam hlam hcrit eps heps tendsto_one_div_add_atTop_nhds_zero_nat hmzero
  obtain ⟨hmem, hb, hweak⟩ := weak_derivative_of_ae_limit_smooth_derivatives F W (fderiv ℝ W)
    (fun n ↦ (hF n).1) (fun n ↦ (hF n).2) (measurable_fderiv ℝ W).aestronglyMeasurable
    ENNReal.ofReal_lt_top hbound hlocalLim hDlim
  exact ⟨(hlocal₁ V hVm).1, memLp_one_iff_integrable.mp hWLp, hmem, hb, hweak⟩

end CriticalPoint
