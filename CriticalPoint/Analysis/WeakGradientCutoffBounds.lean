module

public import CriticalPoint.Analysis.WeakGradientCutoffDifference
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum

/-!
# Quantitative compact localization of actual local weak-gradient data

For a genuine local L2 scalar function `u` and vector weak gradient `G` on an
open subset `U` of a finite-dimensional real Hilbert space, a smooth compact
cutoff supported in `U` gives the literal global pair
`w = χ * u`, `W = χ • G + u • Riesz(dχ)`. The pair belongs to the original
global Lebesgue L1 and L2 spaces, has compact support almost everywhere, and
satisfies genuine global native test-function integration by parts. On any
open set `V` where the cutoff is one, both members equal the original data
pointwise.

Bounds `‖χ‖ ≤ Cχ` and `‖dχ‖ ≤ Cd` give the explicit global L2 estimates
`‖w‖₂ ≤ Cχ ‖u‖₂,U` and `‖W‖₂ ≤ Cχ ‖G‖₂,U + Cd ‖u‖₂,U`, stated as native
`eLpNorm` inequalities. No norm of any replacement or unspecified extension
occurs on their right-hand sides. The actual finite real bounds imply their
nonnegativity, so a separate nonnegativity hypothesis is unnecessary.

The qualitative weak-gradient localization is the proved
`compact_cutoff_weak_gradient`. The quantitative proof compares each cutoff
product pointwise with the product of the original restricted-domain indicator,
uses the native Lp norm monotonicity theorem, and applies the triangle inequality
to the actual product-rule gradient. The Riesz isometry preserves the differential
norm. Global L1 integrability follows from L2 local integrability on compact
support. Where χ is locally constant one, its true Frechet differential is zero.

This is the original-data local-to-global cutoff bridge needed for the interior
elliptic finite-difference estimate and L2 derivative extraction. Its role in the
geometric elliptic realization is analytic groundwork behind Gu–Yau,
`critical-points.pdf`, Theorem 1.2. It assumes no H2 estimate, Sobolev approximation,
or classical derivative of `u`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

noncomputable section
namespace CriticalPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem compact_memLp_integrable {F : Type*} [NormedAddCommGroup F]
    {f : E → F} (hf : MemLp f 2 volume) {K : Set E} (hK : IsCompact K)
    (hfs : ∀ᵐ x ∂volume, x ∉ K → f x = 0) : Integrable f volume :=
  ((hf.locallyIntegrable (by norm_num)).integrableOn_isCompact hK).integrable_of_ae_notMem_eq_zero hfs

private theorem cutoff_smul_eLpNorm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens E} {f : E → F} (hf : MemLp f 2 (volume.restrict U))
    (χ : E → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C) :
    eLpNorm (fun x ↦ χ x • f x) 2 volume ≤
      ENNReal.ofReal C * eLpNorm f 2 (volume.restrict U) := by
  have hi : MemLp ((U : Set E).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).mpr hf
  have hm : MemLp (fun x ↦ χ x • (U : Set E).indicator f x) 2 volume :=
    (hχ.memLp_top_of_hasCompactSupport hχc volume).smul hi
  have heq : (fun x ↦ χ x • f x) = fun x ↦ χ x • (U : Set E).indicator f x := by
    funext x
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx]
    · have hc : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hχU h))
      simp only [hc, zero_smul]
  rw [heq]
  calc
    _ ≤ ENNReal.ofReal C * eLpNorm ((U : Set E).indicator f) 2 volume :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)) 2
    _ = _ := by rw [eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet]

private theorem cutoff_vector_eLpNorm_le {U : TopologicalSpace.Opens E} {f : E → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (V : E → E)
    (hV : Continuous V) (hVc : HasCompactSupport V) (hVU : tsupport V ⊆ U)
    {C : ℝ} (hC : ∀ x, ‖V x‖ ≤ C) :
    eLpNorm (fun x ↦ f x • V x) 2 volume ≤
      ENNReal.ofReal C * eLpNorm f 2 (volume.restrict U) := by
  have hi : MemLp ((U : Set E).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).mpr hf
  have hm : MemLp (fun x ↦ (U : Set E).indicator f x • V x) 2 volume :=
    hi.smul (hV.memLp_top_of_hasCompactSupport hVc volume)
  have heq : (fun x ↦ f x • V x) = fun x ↦ (U : Set E).indicator f x • V x := by
    funext x
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx]
    · have hc : V x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hVU h))
      simp only [hc, smul_zero]
  rw [heq]
  calc
    _ ≤ ENNReal.ofReal C * eLpNorm ((U : Set E).indicator f) 2 volume :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)) 2
    _ = _ := by rw [eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet]

/-- A smooth compact cutoff yields a genuine global L1/L2 weak-gradient pair
with explicit L2 bounds in terms of the original restricted-domain data. On any
open set where the cutoff is one, both members equal the original data pointwise.
The displayed constants are bounds on the actual cutoff and its differential. -/
theorem compact_cutoff_weak_gradient_bounds
    {U V : TopologicalSpace.Opens E} {u : E → ℝ} {G : E → E}
    (hu : MemLp u 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
    (hgrad : ∀ (v : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, inner ℝ (G x) v * ψ x))
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) (hχV : ∀ x ∈ V, χ x = 1)
    {Cχ Cd : ℝ} (hCχ : ∀ x, ‖χ x‖ ≤ Cχ) (hCd : ∀ x, ‖fderiv ℝ χ x‖ ≤ Cd) :
    let w : E → ℝ := fun x ↦ χ x * u x
    let W : E → E := fun x ↦ χ x • G x + u x •
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x)
    MemLp w 2 volume ∧ MemLp W 2 volume ∧
    Integrable w volume ∧ Integrable W volume ∧
    (∀ᵐ x ∂volume, x ∉ tsupport χ → w x = 0) ∧
    (∀ᵐ x ∂volume, x ∉ tsupport χ → W x = 0) ∧
    eLpNorm w 2 volume ≤ ENNReal.ofReal Cχ * eLpNorm u 2 (volume.restrict U) ∧
    eLpNorm W 2 volume ≤ ENNReal.ofReal Cχ * eLpNorm G 2 (volume.restrict U) +
      ENNReal.ofReal Cd * eLpNorm u 2 (volume.restrict U) ∧
    (∀ x ∈ V, w x = u x ∧ W x = G x) ∧
    ∀ (v : E) (ψ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤),
      (∫ x : E, w x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x : E, inner ℝ (W x) v * ψ x) := by
  dsimp only
  obtain ⟨hw, hW, hws, hWs, hgw⟩ := compact_cutoff_weak_gradient hu hG hgrad χ hχ hχc hχU
  let Dχ : E → E := fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x)
  have hDχ : Continuous Dχ :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ.continuous_fderiv (by simp))
  have hDχc : HasCompactSupport Dχ :=
    (hχc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E).symm) (by simp)
  have hDχU : tsupport Dχ ⊆ U :=
    (tsupport_comp_subset (g := (InnerProductSpace.toDual ℝ E).symm) (by simp) _).trans
      ((tsupport_fderiv_subset ℝ).trans hχU)
  have hDχbound (x : E) : ‖Dχ x‖ ≤ Cd := by
    dsimp only [Dχ]
    rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
    exact hCd x
  refine ⟨hw, hW, compact_memLp_integrable hw hχc hws,
    compact_memLp_integrable hW hχc hWs, hws, hWs, ?_, ?_, ?_, hgw⟩
  · simpa only [smul_eq_mul] using cutoff_smul_eLpNorm_le hu χ hχ.continuous hχc hχU hCχ
  · calc
      _ ≤ eLpNorm (fun x ↦ χ x • G x) 2 volume + eLpNorm (fun x ↦ u x • Dχ x) 2 volume :=
        eLpNorm_add_le (by norm_num)
      _ ≤ _ := add_le_add (cutoff_smul_eLpNorm_le hG χ hχ.continuous hχc hχU hCχ)
        (cutoff_vector_eLpNorm_le hu Dχ hDχ hDχc hDχU hDχbound)
  · intro x hx
    have heq : χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (V.isOpen.mem_nhds hx) fun y hy ↦ hχV y hy
    have hd : fderiv ℝ χ x = 0 := by simpa using heq.fderiv_eq (𝕜 := ℝ)
    simp only [hχV x hx, one_mul, one_smul, hd, map_zero, smul_zero, add_zero, and_self]

end CriticalPoint
