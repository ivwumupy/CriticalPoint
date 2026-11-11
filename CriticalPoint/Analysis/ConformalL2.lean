module

public import CriticalPoint.Geometry.RiemannianVolumeConformal
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The actual conformal L2 equivalence

For a positive smooth real factor `ρ`, multiplication by `sqrt ρ` identifies
native real L2 for the actual metric `conformalMetric g ρ` with native real L2
for `g`. The inverse multiplies by `(sqrt ρ)⁻¹`. Both representative formulas
hold almost everywhere for their actual target measures, and the constructed
object is a native real linear isometry equivalence, not a replacement L2 record.

The proved conformal volume law and positivity give both absolute-continuity
directions. The exact p=2 seminorm formula, with genuine AE-strong-measurability
guards, reduces norm preservation to nonnegative integration with density `ρ`
and `(sqrt ρ)² = ρ`. The weight is measurable and finite; no finite total mass
is needed. Forward and reciprocal products really satisfy MemLp before toLp
is used. The native toLp and Lp coercion laws, transferred between the equivalent
actual measures, prove linearity and both inverse identities. In particular,
the inverse is the constructed reciprocal map, not an unspecified fallback.

Compactness and Hausdorffness are exactly those of the canonical volume
constructor. No nonempty surface, positive total mass, default MeasureSpace or
alternate metric/module/norm instance is imposed. Source: the standard weighted
L2 isometry needed to compare conformal spectral problems on a fixed Hilbert
space. For `ρ = exp(2*t*φ)`, the multipliers are `exp(t*φ)` and `exp(-t*φ)`.
No unbounded Laplacian realization, self-adjointness or perturbation theorem
is asserted here.
-/

public section

open Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private lemma conformalVolume_mutualAC (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x) :
    riemannianVolume (conformalMetric g ρ hρ hρpos) ≪ riemannianVolume g ∧
      riemannianVolume g ≪ riemannianVolume (conformalMetric g ρ hρ hρpos) := by
  rw [riemannianVolume_conformalMetric]
  refine ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous'
    hρ.continuous.measurable.ennreal_ofReal.aemeasurable ?_⟩
  exact Filter.Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hρpos x)).ne'

private lemma conformal_eLpNorm (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x)
    (f : M → ℝ) (hf : AEStronglyMeasurable f
      (riemannianVolume (conformalMetric g ρ hρ hρpos))) :
    eLpNorm (fun x ↦ Real.sqrt (ρ x) * f x) 2 (riemannianVolume g) =
      eLpNorm f 2 (riemannianVolume (conformalMetric g ρ hρ hρpos)) := by
  have hac := (conformalVolume_mutualAC g ρ hρ hρpos).2
  have hw : Measurable (fun x ↦ Real.sqrt (ρ x)) := hρ.continuous.sqrt.measurable
  have hfw : AEStronglyMeasurable (fun x ↦ Real.sqrt (ρ x) * f x) (riemannianVolume g) :=
    hw.stronglyMeasurable.aestronglyMeasurable.mul (hf.mono_ac hac)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) two_ne_zero ENNReal.ofNat_ne_top hfw,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  congr 1
  rw [riemannianVolume_conformalMetric,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      hρ.continuous.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply, enorm_mul, mul_pow]
  rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hρpos x).le]

/-- Native real L2 equivalence for the actual conformal metrics, with both AE laws. -/
theorem exists_conformalL2LinearIsometryEquiv (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x) :
    ∃ e : Lp ℝ 2 (riemannianVolume (conformalMetric g ρ hρ hρpos)) ≃ₗᵢ[ℝ]
        Lp ℝ 2 (riemannianVolume g),
      (∀ f, (e f : M → ℝ) =ᵐ[riemannianVolume g] fun x ↦ Real.sqrt (ρ x) * f x) ∧
      (∀ k, (e.symm k : M → ℝ) =ᵐ[riemannianVolume (conformalMetric g ρ hρ hρpos)]
        fun x ↦ (Real.sqrt (ρ x))⁻¹ * k x) := by
  let μ := riemannianVolume g
  let ν := riemannianVolume (conformalMetric g ρ hρ hρpos)
  let w : M → ℝ := fun x ↦ Real.sqrt (ρ x)
  obtain ⟨hνμ, hμν⟩ := conformalVolume_mutualAC g ρ hρ hρpos
  have hw : Measurable w := hρ.continuous.sqrt.measurable
  have hwne (x : M) : w x ≠ 0 := (Real.sqrt_pos.mpr (hρpos x)).ne'
  have hnorm (f : M → ℝ) (hf : AEStronglyMeasurable f ν) :
      eLpNorm (fun x ↦ w x * f x) 2 μ = eLpNorm f 2 ν :=
    conformal_eLpNorm g ρ hρ hρpos f hf
  have hforward (f : M → ℝ) (hf : MemLp f 2 ν) :
      MemLp (fun x ↦ w x * f x) 2 μ :=
    (hnorm f hf.aestronglyMeasurable).trans_lt hf.eLpNorm_lt_top
  have hbackward (k : Lp ℝ 2 μ) : MemLp (fun x ↦ (w x)⁻¹ * k x) 2 ν := by
    have hki : AEStronglyMeasurable (fun x ↦ (w x)⁻¹ * k x) ν :=
      hw.inv.stronglyMeasurable.aestronglyMeasurable.mul
        (Lp.stronglyMeasurable k).aestronglyMeasurable
    change eLpNorm (fun x ↦ (w x)⁻¹ * k x) 2 ν < (∞ : ℝ≥0∞)
    rw [← hnorm _ hki]
    have hcancel : (fun x ↦ w x * ((w x)⁻¹ * k x)) = (k : M → ℝ) := by
      funext x
      rw [← mul_assoc, mul_inv_cancel₀ (hwne x), one_mul]
    rw [hcancel]
    exact Lp.eLpNorm_lt_top k
  let F (f : Lp ℝ 2 ν) : Lp ℝ 2 μ :=
    (hforward f (Lp.memLp f)).toLp (fun x ↦ w x * f x)
  let G (k : Lp ℝ 2 μ) : Lp ℝ 2 ν :=
    (hbackward k).toLp (fun x ↦ (w x)⁻¹ * k x)
  have hF (f : Lp ℝ 2 ν) : (F f : M → ℝ) =ᵐ[μ] fun x ↦ w x * f x :=
    (hforward f (Lp.memLp f)).coeFn_toLp
  have hG (k : Lp ℝ 2 μ) : (G k : M → ℝ) =ᵐ[ν] fun x ↦ (w x)⁻¹ * k x :=
    (hbackward k).coeFn_toLp
  let e : Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
    { toFun := F
      invFun := G
      left_inv := by
        intro f
        apply Lp.ext
        filter_upwards [hG (F f), hνμ.ae_eq (hF f)] with x h₁ h₂
        rw [h₁, h₂, ← mul_assoc, inv_mul_cancel₀ (hwne x), one_mul]
      right_inv := by
        intro k
        apply Lp.ext
        filter_upwards [hF (G k), hμν.ae_eq (hG k)] with x h₁ h₂
        rw [h₁, h₂, ← mul_assoc, mul_inv_cancel₀ (hwne x), one_mul]
      map_add' := by
        intro f k
        apply Lp.ext
        filter_upwards [hF (f + k), hF f, hF k, Lp.coeFn_add (F f) (F k),
          hμν.ae_eq (Lp.coeFn_add f k)] with x h₁ h₂ h₃ h₄ h₅
        simp only [Pi.add_apply] at h₄ h₅
        rw [h₁, h₄, h₂, h₃, h₅, mul_add]
      map_smul' := by
        intro r f
        change F (r • f) = r • F f
        apply Lp.ext
        filter_upwards [hF (r • f), hF f, Lp.coeFn_smul r (F f),
          hμν.ae_eq (Lp.coeFn_smul r f)] with x h₁ h₂ h₃ h₄
        simp only [Pi.smul_apply, smul_eq_mul] at h₃ h₄
        rw [h₁, h₃, h₂, h₄]
        ring
      norm_map' := by
        intro f
        change ‖(hforward f (Lp.memLp f)).toLp (fun x ↦ w x * f x)‖ = ‖f‖
        rw [Lp.norm_toLp, Lp.norm_def, hnorm f (Lp.aestronglyMeasurable f)] }
  exact ⟨e, hF, hG⟩

end CriticalPoint
