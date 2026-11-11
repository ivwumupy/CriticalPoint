module

public import CriticalPoint.Analysis.WeakL2Jet
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Smooth native L2 derivatives give actual weak jets

A scalar function smooth only on an open finite-dimensional real inner-product
domain, with native iterated Fréchet derivatives through order n in L² and with
a common L² bound C, has an actual native order-n L² weak jet with that same C.
No global smooth extension, finite-volume domain, weak derivative package, or
elliptic regularity hypothesis is assumed.

This is the smooth-source interface to the genuine quantitative interior
elliptic bootstrap in the local coordinate and geometric regularity constructions
underlying Gu–Yau, `critical-points.pdf`, Theorem 1.2. In particular, the actual
affine source div(Aξ) obtains its weak jets from its proved coefficient derivative
bounds, rather than receiving source jets as an extra solvability assumption.

The proof recursively uses the actual derivatives Df applied to the unit vectors
of the standard orthonormal basis. Native derivative evaluation contracts each
iterated derivative norm, and the curry isometry identifies the next derivative
norm of f with the current derivative norm of Df. This preserves both genuine L²
membership and the same bound C. Local compact-test integration by parts gives
each true weak derivative identity: support containment supplies all necessary
integrability using smoothness only on the open test domain. At order zero the
native iterated derivative norm equals the original scalar norm.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology ENNReal

namespace CriticalPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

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


/-- Integration by parts for a smooth scalar on the open support domain of a test. -/
public theorem integral_mul_fderiv_test_on_open {U : TopologicalSpace.Opens E}
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (ψ : TestFunction U ℝ ⊤) (v : E) :
    (∫ x in U, f x * fderiv ℝ (ψ : E → ℝ) x v) =
      -(∫ x in U, fderiv ℝ f x v * ψ x) := by
  have heL : (∫ x in U, f x * fderiv ℝ (ψ : E → ℝ) x v) =
      ∫ x, f x * fderiv ℝ (ψ : E → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun hm ↦ hx (ψ.tsupport_subset hm))]
    simp only [zero_apply, mul_zero]
  have heR : (∫ x in U, fderiv ℝ f x v * ψ x) =
      ∫ x, fderiv ℝ f x v * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
  rw [heL, heR]
  exact local_test_ibp hf ψ v

/-- The actual local smooth scalar whose native finite-order Fréchet derivatives
have a common L² bound has genuine native weak jets with that same bound. -/
theorem hasL2WeakJet_of_iteratedFDeriv
    {U : TopologicalSpace.Opens E} {n : ℕ} {f : E → ℝ} {C : ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hC : 0 ≤ C)
    (hjet : ∀ k ≤ n,
      MemLp (iteratedFDeriv ℝ k f) 2 (volume.restrict U) ∧
        eLpNorm (iteratedFDeriv ℝ k f) 2 (volume.restrict U) ≤ ENNReal.ofReal C) :
    HasL2WeakJet U n f C := by
  have hbase {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U)
      (h0 : MemLp (iteratedFDeriv ℝ 0 g) 2 (volume.restrict U) ∧
        eLpNorm (iteratedFDeriv ℝ 0 g) 2 (volume.restrict U) ≤ ENNReal.ofReal C) :
      MemLp g 2 (volume.restrict U) ∧ eLpNorm g 2 (volume.restrict U) ≤ ENNReal.ofReal C := by
    have hmg : AEStronglyMeasurable g (volume.restrict U) :=
      hg.continuousOn.aestronglyMeasurable U.isOpen.measurableSet
    have hm : MemLp g 2 (volume.restrict U) := h0.1.congr_norm hmg
      (Filter.Eventually.of_forall fun x ↦ norm_iteratedFDeriv_zero)
    have he0 : eLpNorm g 2 (volume.restrict U) =
        eLpNorm (iteratedFDeriv ℝ 0 g) 2 (volume.restrict U) :=
      eLpNorm_congr_norm_ae hmg h0.1.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ norm_iteratedFDeriv_zero.symm)
    exact ⟨hm, he0.trans_le h0.2⟩
  induction n generalizing f with
  | zero =>
      obtain ⟨hm, hnorm⟩ := hbase hf (hjet 0 le_rfl)
      exact ⟨hC, hm, hnorm⟩
  | succ n ih =>
      obtain ⟨hm, hnorm⟩ := hbase hf (hjet 0 (Nat.zero_le _))
      let b := stdOrthonormalBasis ℝ E
      let d : Fin (Module.finrank ℝ E) → E → ℝ := fun i x ↦ fderiv ℝ f x (b i)
      have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen U.isOpen (by simp)
      have hds (i : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (d i) U :=
        hdf.clm_apply contDiffOn_const
      have hder (i : Fin (Module.finrank ℝ E)) (k : ℕ) (x : E) (hx : x ∈ U) :
          ‖iteratedFDeriv ℝ k (d i) x‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
        calc
          _ ≤ ‖b i‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖ :=
            norm_iteratedFDeriv_clm_apply_const (hdf.contDiffAt (U.isOpen.mem_nhds hx)) (by simp)
          _ = _ := by rw [b.norm_eq_one, one_mul, norm_iteratedFDeriv_fderiv]
      have hdjet (i : Fin (Module.finrank ℝ E)) : ∀ k ≤ n,
          MemLp (iteratedFDeriv ℝ k (d i)) 2 (volume.restrict U) ∧
            eLpNorm (iteratedFDeriv ℝ k (d i)) 2 (volume.restrict U) ≤ ENNReal.ofReal C := by
        intro k hk
        have hmc : AEStronglyMeasurable (iteratedFDeriv ℝ k (d i)) (volume.restrict U) := by
          have hc : ContinuousOn (iteratedFDeriv ℝ k (d i)) U := by
            intro x hx
            exact (((hds i x hx).contDiffAt (U.isOpen.mem_nhds hx)).continuousAt_iteratedFDeriv
              (k := k) (by simp)).continuousWithinAt
          exact hc.aestronglyMeasurable U.isOpen.measurableSet
        have hn : ∀ᵐ x ∂volume.restrict (U : Set E),
            ‖iteratedFDeriv ℝ k (d i) x‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
          filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
          exact hder i k x hx
        have hj := hjet (k + 1) (Nat.succ_le_succ hk)
        exact ⟨hj.1.mono hmc hn, (eLpNorm_mono_ae hmc hn).trans hj.2⟩
      refine ⟨hC, hm, hnorm, d, ?_, ?_⟩
      · intro i
        exact ih (hds i) (hdjet i)
      · intro i ψ
        exact integral_mul_fderiv_test_on_open hf ψ (b i)

end CriticalPoint
