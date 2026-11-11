module

public import CriticalPoint.Analysis.RotationFourierJet
public import CriticalPoint.Analysis.FourierCompactDecay
public import CriticalPoint.Analysis.FourierJetReconstruction
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-! Uniform convergence of all spatial derivatives in the angular expansion of Lemma A.10. -/

public noncomputable section
open Complex Filter Set
open scoped Real ContDiff Topology
namespace CriticalPoint

/-- Finite angular partial sums converge with all spatial derivatives on each compact set. -/
theorem tendstoUniformlyOn_angularProjector_jets (U : ℂ → ℂ) (hU : ContDiff ℝ ∞ U)
    (K : Set ℂ) (hK : IsCompact K) (n : ℕ) :
    TendstoUniformlyOn (fun s : Finset ℤ ↦ iteratedFDeriv ℝ n (∑ m ∈ s, angularProjector U m))
      (iteratedFDeriv ℝ n U) atTop K := by
  let f (p : ℂ × ℝ) := U (p.1 * exp (p.2 * I))
  let J (p : ℝ × ℂ) := iteratedFDeriv ℝ n (fun y : ℂ ↦ f (y,p.1)) p.2
  have hf : ContDiff ℝ ∞ f := by
    unfold f
    exact hU.comp (contDiff_fst.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))
  have hJ : ContDiff ℝ ∞ J := (joint_spatialJet_smooth f hf n).comp (contDiff_snd.prodMk contDiff_fst)
  have hp (x : ℂ) : Function.Periodic (fun t ↦ J (t,x)) (2*π) := by
    intro t
    simp [J, f, add_mul, exp_add, exp_two_pi_mul_I]
  obtain ⟨B,hB,hb⟩ := exists_summable_bound_fourierCoeffOn J hJ hp K hK
  let a (m : ℤ) (x : ℂ) := fourierCoeffOn Real.two_pi_pos (fun t ↦ J (t,x)) m
  have hs (x : ℂ) (hx : x ∈ K) : HasSum (fun m ↦ a m x) (iteratedFDeriv ℝ n U x) := by
    have hf₀ : Continuous (fun t ↦ J (t,x)) := hJ.continuous.comp (continuous_id.prodMk continuous_const)
    have hrec := hasSum_fourierCoeffOn_zero hf₀ (by simpa using ((hp x) 0).symm)
      (hB.of_norm_bounded (fun m ↦ hb m x hx))
    simpa [a,J,f] using hrec
  have hu := tendstoUniformlyOn_tsum hB (f := a) (s := K) hb
  apply (hu.congr_right (fun x hx ↦ (hs x hx).tsum_eq)).congr
  filter_upwards [] with s x _
  rw [iteratedFDeriv_sum_apply (fun m _ ↦ (angularProjector_contDiff hU m).contDiffAt.of_le (by simp))]
  exact Finset.sum_congr rfl (fun m _ ↦ (iteratedFDeriv_angularProjector hU m n x).symm)

end CriticalPoint
