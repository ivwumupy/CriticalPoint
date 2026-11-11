module

public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! The removable singularity in the isothermal coordinates of §5.4. -/

public section
open Complex Filter Set Function
open scoped Topology ContDiff

namespace CriticalPoint

/-- The three coordinate Killing equations for the metric
`exp (2 * σ) (dx² + dy²)`, with vector components bundled as a complex number. -/
def IsIsothermalKillingAt (σ : ℂ → ℝ) (F : ℂ → ℂ) (z : ℂ) : Prop :=
  let D := fderiv ℝ F z
  (D 1).re + fderiv ℝ σ z (F z) = 0 ∧
  (D I).im + fderiv ℝ σ z (F z) = 0 ∧
  (D I).re + (D 1).im = 0

/-- The field with value zero inserted at the puncture is smooth and still
satisfies the three Killing equations there. The norm hypothesis comes from
unit length for the complete flat metric and the logarithmic residue −1. -/
theorem extend_isothermal_killing_at_puncture
    {F : ℂ → ℂ} {σ ψ : ℂ → ℝ} {s : Set ℂ} {p : ℂ}
    (hs : IsOpen s) (hp : p ∈ s) (hσ : ContDiffOn ℝ ∞ σ s) (hψ : ContinuousAt ψ p)
    (hd : DifferentiableOn ℝ F (s \ {p}))
    (hk : ∀ z ∈ s \ {p}, IsIsothermalKillingAt σ F z)
    (hn : ∀ z ∈ s \ {p}, ‖F z‖ = ‖z - p‖ * Real.exp (-ψ z)) :
    let G := update F p 0
    ContDiffOn ℝ ∞ G s ∧ G p = 0 ∧ ∀ z ∈ s, IsIsothermalKillingAt σ G z := by
  let G := update F p 0
  have hsp := hs.sdiff (isClosed_singleton (X := ℂ) (x := p))
  have hagree {z : ℂ} (hz : z ≠ p) : G =ᶠ[𝓝 z] F :=
    Filter.mem_of_superset (isOpen_ne.mem_nhds hz) fun _ h ↦ update_of_ne h ..
  have hhol : DifferentiableOn ℂ G (s \ {p}) := by
    intro z hz
    have ha := hagree hz.2
    obtain ⟨hx, hy, hxy⟩ := hk z hz
    apply DifferentiableAt.differentiableWithinAt
    apply (differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hd.differentiableAt
      (hsp.mem_nhds hz), ?_⟩).congr_of_eventuallyEq ha
    apply Complex.ext <;> simp only [smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im] <;> linarith
  have h0 : Tendsto F (𝓝[≠] p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hc : ContinuousAt (fun z : ℂ ↦ ‖z - p‖ * Real.exp (-ψ z)) p := by fun_prop
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
    apply Tendsto.congr' _ (by simpa only [sub_self, norm_zero, zero_mul] using h :
      Tendsto (fun z : ℂ ↦ ‖z - p‖ * Real.exp (-ψ z)) (𝓝[≠] p) (𝓝 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hp)]
      with z hz hzs using (hn z ⟨hzs, hz⟩).symm
  have hall := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (hs.mem_nhds hp)).mp ⟨hhol, continuousAt_update_same.mpr h0⟩
  have hG : ContDiffOn ℝ ∞ G s := (hall.contDiffOn hs).restrict_scalars ℝ
  change ContDiffOn ℝ ∞ G s ∧ G p = 0 ∧ ∀ z ∈ s, IsIsothermalKillingAt σ G z
  refine ⟨hG, update_self .., ?_⟩
  intro z hz
  by_cases hzp : z = p
  · subst z
    have hDG := (hG.contDiffAt (hs.mem_nhds hp)).continuousAt_fderiv (by simp)
    have hDσ := (hσ.contDiffAt (hs.mem_nhds hp)).continuousAt_fderiv (by simp)
    have hval := hG.continuousOn.continuousAt (hs.mem_nhds hp)
    have heq : ∀ᶠ z in 𝓝[≠] p, IsIsothermalKillingAt σ G z := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hp)]
        with z hne hz
      have he := hagree hne
      simpa only [IsIsothermalKillingAt, he.fderiv_eq, he.eq_of_nhds] using hk z ⟨hz, hne⟩
    have hRe (a : ℂ) := continuous_re.continuousAt.comp (hDG.clm_apply (continuousAt_const (y := a)))
    have hIm (a : ℂ) := continuous_im.continuousAt.comp (hDG.clm_apply (continuousAt_const (y := a)))
    have h₃ := hDσ.clm_apply hval
    refine ⟨?_, ?_, ?_⟩
    · exact tendsto_nhds_unique (((hRe 1).add h₃).tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.1.symm))
    · exact tendsto_nhds_unique (((hIm I).add h₃).tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.2.1.symm))
    · exact tendsto_nhds_unique (((hRe I).add (hIm 1)).tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.2.2.symm))
  · have he := hagree hzp
    simpa only [IsIsothermalKillingAt, he.fderiv_eq, he.eq_of_nhds] using hk z ⟨hz, hzp⟩

end CriticalPoint
