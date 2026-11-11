module

public import CriticalPoint.Analysis.HelmholtzEnergyDilation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic

/-! Compact convergence of the differentiated energy in the Fourier–Bessel expansion. -/

public noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace CriticalPoint

private abbrev EnergyJet := ℝ × (ℂ →L[ℝ] ℝ)

private def energyOnJet (p : EnergyJet) : ℝ := p.1 ^ 2 + ‖p.2‖ ^ 2

private theorem energyOnJet_smooth : ContDiff ℝ ∞ energyOnJet := by
  let L := (InnerProductSpace.toDual ℝ ℂ).symm
  have h : ContDiff ℝ ∞ (fun p : EnergyJet ↦ L p.2) :=
    L.toContinuousLinearEquiv.contDiff.comp contDiff_snd
  apply (contDiff_fst.pow 2).add
  simpa only [L, LinearIsometryEquiv.norm_map] using h.norm_sq ℝ

/-- The Euclidean energy of a smooth real field is smooth, including at a zero of its differential. -/
theorem contDiff_helmholtzEnergy {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (helmholtzEnergy u) :=
  energyOnJet_smooth.comp (hu.prodMk (hu.fderiv_right (by simp)))

private theorem fderiv_energyOnJet_comp {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (x : ℂ) :
    fderiv ℝ (helmholtzEnergy u) x =
      (fderiv ℝ energyOnJet (u x, fderiv ℝ u x)).comp
        ((fderiv ℝ u x).prod (fderiv ℝ (fderiv ℝ u) x)) := by
  exact ((energyOnJet_smooth.differentiable (by simp) _).hasFDerivAt.comp x
    ((hu.differentiable (by simp) x).hasFDerivAt.prodMk
      (((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt))).fderiv

/-- Uniform convergence of jets through order two on a compact set implies
uniform convergence of the first derivative of the Helmholtz energy there. -/
theorem tendstoUniformlyOn_fderiv_helmholtzEnergy_of_jets {ι : Type*} {l : Filter ι}
    {V : ι → ℂ → ℝ} {U : ℂ → ℝ} (hV : ∀ i, ContDiff ℝ ∞ (V i)) (hU : ContDiff ℝ ∞ U)
    {K : Set ℂ} (hK : IsCompact K)
    (hj : ∀ n ≤ 2, TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ n (V i))
      (iteratedFDeriv ℝ n U) l K) :
    TendstoUniformlyOn (fun i ↦ fderiv ℝ (helmholtzEnergy (V i))) (fderiv ℝ (helmholtzEnergy U)) l K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  let p := l ×ˢ 𝓝[K] x
  have hJ (n : ℕ) (hn : n ≤ 2) : Tendsto (fun y : ι × ℂ ↦ iteratedFDeriv ℝ n (V y.1) y.2)
      p (𝓝 (iteratedFDeriv ℝ n U x)) := by
    have hc : ContinuousWithinAt (iteratedFDeriv ℝ n U) K x :=
      (hU.continuous_iteratedFDeriv (m := n) (by simp)).continuousAt.continuousWithinAt
    exact (hc.tendsto.comp tendsto_snd).congr_uniformity
      (tendstoLocallyUniformlyOn_iff_forall_tendsto.mp (hj n hn).tendstoLocallyUniformlyOn x hx)
  let A := continuousMultilinearCurryFin0 ℝ ℂ ℝ
  have h₀ : Tendsto (fun y : ι × ℂ ↦ V y.1 y.2) p (𝓝 (U x)) := by
    simpa only [A, Function.comp_def, iteratedFDeriv_zero_eq_comp,
      LinearIsometryEquiv.apply_symm_apply] using (A.continuous.tendsto _).comp (hJ 0 (by decide))
  let cur {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] := continuousMultilinearCurryFin1 ℝ ℂ F
  have hcur {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℂ → F) (z : ℂ) :
      cur (iteratedFDeriv ℝ 1 f z) = fderiv ℝ f z := by
    ext v
    simp [cur, continuousMultilinearCurryFin1_apply]
  have h₁ := ((cur (F := ℝ)).continuous.tendsto _).comp (hJ 1 (by decide))
  simp only [Function.comp_def, hcur] at h₁
  let T := continuousMultilinearCurryRightEquiv' ℝ 1 ℂ ℝ
  have hT (f : ℂ → ℝ) (z : ℂ) : T (iteratedFDeriv ℝ 2 f z) =
      iteratedFDeriv ℝ 1 (fderiv ℝ f) z := by
    change T (iteratedFDeriv ℝ (1+1) f z) = _
    rw [iteratedFDeriv_succ_eq_comp_right]
    exact T.apply_symm_apply _
  have h₂ := ((cur (F := ℂ →L[ℝ] ℝ)).continuous.tendsto _).comp
    ((T.continuous.tendsto _).comp (hJ 2 le_rfl))
  simp only [Function.comp_def, hT, hcur] at h₂
  let P : ((ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) ≃ₗᵢ[ℝ] _ := ContinuousLinearMap.prodₗᵢ ℝ
  have hD := ((energyOnJet_smooth.continuous_fderiv (by simp)).tendsto _).comp (h₀.prodMk_nhds h₁)
  have hL := (P.continuous.tendsto _).comp (h₁.prodMk_nhds h₂)
  have he : Tendsto (fun y : ι × ℂ ↦ fderiv ℝ (helmholtzEnergy (V y.1)) y.2)
      p (𝓝 (fderiv ℝ (helmholtzEnergy U) x)) := by
    simp only [fderiv_energyOnJet_comp hU, fderiv_energyOnJet_comp (hV _)]
    exact ((continuous_fst.clm_comp continuous_snd).tendsto _).comp (hD.prodMk_nhds hL)
  have h := (contDiff_helmholtzEnergy hU).continuous_fderiv (by simp)
  exact ((h.continuousAt.continuousWithinAt.tendsto.comp tendsto_snd).prodMk_nhds he).mono_right
    (nhds_le_uniformity _)

end CriticalPoint
