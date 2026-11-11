module

public import CriticalPoint.Analysis.LocalEllipticH2
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic

/-!
Interior L2 control of the actual Hessian of a smooth scalar solution of a
coercive divergence-form equation on nested balls in a finite-dimensional real
Hilbert space. The estimate uses the supplied Hilbert and measurable structures
and their native volume. The smooth coefficient is only required to be coercive;
the forcing is L2. The constant depends on the fixed coefficient and balls and
is chosen before the solution and forcing. The right-hand side contains the
three outer L2 norms of the forcing, solution, and actual Riesz gradient.

Choose an intermediate radius and bound the coefficient and its first derivative
on the compact closed ball. Local integration by parts supplies the weak-gradient
identity, and restriction preserves the original compact-test equation.
`local_elliptic_H2_gain_ball` then produces a weak Hessian with an explicit energy
bound. Integration by parts, scalar test separation, and a finite orthonormal
basis identify it almost everywhere with `fderiv ℝ (_root_.gradient u)`.
Homogeneity of the energy bound and monotonicity of the finite L2 norms give
the stated estimate.

This is the local H2 input to the scalar pointwise gradient estimate used in
the elliptic and Sobolev steps of Gu–Yau, `critical-points.pdf`, Theorem 3.6,
p. 11. It preserves the actual differential and volume needed by chart consumers.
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


private theorem local_test_ibp_restrict {U : TopologicalSpace.Opens E}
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


private theorem smooth_weak_derivative_eq {U : TopologicalSpace.Opens E}
    {g h : E → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    (hh : LocallyIntegrableOn h (U : Set E) volume) (v : E)
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, g x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, h x * ψ x)) :
    (fun x ↦ fderiv ℝ g x v) =ᵐ[volume.restrict U] h := by
  let d : E → ℝ := fun x ↦ fderiv ℝ g x v
  have hd : LocallyIntegrableOn d (U : Set E) volume :=
    ((hg.fderiv_of_isOpen (m := ∞) U.isOpen (by simp)).continuousOn.clm_apply
      continuousOn_const).locallyIntegrableOn U.isOpen.measurableSet
  have hae : ∀ᵐ x ∂volume, x ∈ U → (d - h) x = 0 := by
    apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hd.sub hh)
    intro κ hκ hκc hκU
    let ψ : TestFunction U ℝ ⊤ := ⟨κ, hκ, hκc, hκU⟩
    have hdψ : Integrable (fun x ↦ ψ x * d x) volume := by
      simpa only [smul_eq_mul] using ψ.integrable_smul hd
    have hhψ : Integrable (fun x ↦ ψ x * h x) volume := by
      simpa only [smul_eq_mul] using ψ.integrable_smul hh
    have hid : (∫ x in U, d x * ψ x) = ∫ x in U, h x * ψ x :=
      neg_inj.mp ((local_test_ibp_restrict hg ψ v).symm.trans (hweak ψ))
    have hfull (q : E → ℝ) : (∫ x in U, q x * ψ x) = ∫ x, q x * ψ x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
    rw [hfull d, hfull h] at hid
    change (∫ x, ψ x * (d x - h x)) = 0
    simp_rw [mul_sub]
    rw [integral_sub hdψ hhψ, sub_eq_zero]
    simpa only [mul_comm] using hid
  filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).mpr hae] with x hx
  exact sub_eq_zero.mp hx

private theorem smooth_weak_hessian_eq {U : TopologicalSpace.Opens E}
    {G : E → E} {H : E → E →L[ℝ] E}
    (hG : ContDiffOn ℝ ∞ G U) (hH : MemLp H 2 (volume.restrict U))
    (hweak : ∀ (v w : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, inner ℝ (G x) w * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, inner ℝ (H x v) w * ψ x)) :
    fderiv ℝ G =ᵐ[volume.restrict U] H := by
  let b := stdOrthonormalBasis ℝ E
  have he (i j : Fin (Module.finrank ℝ E)) :
      (fun x ↦ inner ℝ (fderiv ℝ G x (b i)) (b j)) =ᵐ[volume.restrict U]
        (fun x ↦ inner ℝ (H x (b i)) (b j)) := by
    have hHij : MemLp (fun x ↦ inner ℝ (H x (b i)) (b j)) 2 (volume.restrict U) :=
      ((ContinuousLinearMap.apply ℝ E (b i)).comp_memLp' hH).inner_const (b j)
    have hid := smooth_weak_derivative_eq (hG.inner ℝ contDiffOn_const)
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hHij.locallyIntegrable (by norm_num)))
      (b i) (hweak (b i) (b j))
    filter_upwards [hid, ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
    have hdG : DifferentiableAt ℝ G x :=
      ((hG x hxU).contDiffAt (U.isOpen.mem_nhds hxU)).differentiableAt (by simp)
    have hc : fderiv ℝ (fun _ : E ↦ b j) x = 0 := fderiv_const_apply (b j)
    simpa only [fderiv_inner_apply ℝ hdG (differentiableAt_const (b j)),
      hc, zero_apply, inner_zero_right, zero_add] using hx
  have hall := (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ he i j)
  filter_upwards [hall] with x hx
  have hmap : (fderiv ℝ G x).toLinearMap = (H x).toLinearMap := by
    apply b.toBasis.ext
    intro i
    apply b.repr.injective
    ext j
    simpa only [b.repr_apply_apply, real_inner_comm, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe] using hx i j
  exact ContinuousLinearMap.coe_injective hmap

private theorem energy_constant_le_scaled {c L D B g z Q S : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hg : 0 ≤ g) (hz : 0 ≤ z) (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (hgQ : g ≤ Q * S) (hzS : z ≤ S) :
    Real.sqrt ((L * (2 * B * g) + D * g + z) ^ 2 / c ^ 2 +
      2 * ((D * g + z) * (2 * B * g)) / c) ≤
      Real.sqrt ((L * (2 * B * Q) + D * Q + 1) ^ 2 / c ^ 2 +
        2 * ((D * Q + 1) * (2 * B * Q)) / c) * S := by
  have hm : (L * (2 * B * g) + D * g + z) ^ 2 / c ^ 2 +
      2 * ((D * g + z) * (2 * B * g)) / c ≤
      (L * (2 * B * (Q * S)) + D * (Q * S) + S) ^ 2 / c ^ 2 +
        2 * ((D * (Q * S) + S) * (2 * B * (Q * S))) / c := by
    gcongr
  have heq : (L * (2 * B * (Q * S)) + D * (Q * S) + S) ^ 2 / c ^ 2 +
        2 * ((D * (Q * S) + S) * (2 * B * (Q * S))) / c =
      ((L * (2 * B * Q) + D * Q + 1) ^ 2 / c ^ 2 +
        2 * ((D * Q + 1) * (2 * B * Q)) / c) * S ^ 2 := by ring
  rw [heq] at hm
  apply (Real.sqrt_le_sqrt hm).trans_eq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hS]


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


private theorem uniform_hessian_bound {a : E} {r R c L D : ℝ}
    (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hL : 0 ≤ L) (hD : 0 ≤ D) :
    ∃ Q : ℝ, 0 < Q ∧
    ∀ {u f : E → ℝ} {G : E → E} {A : E → E →L[ℝ] E}
      (_hu : MemLp u 2 (volume.restrict (Metric.ball a R)))
      (_hG : MemLp G 2 (volume.restrict (Metric.ball a R)))
      (_hf : MemLp f 2 (volume.restrict (Metric.ball a R))),
      (∀ (v : E) (ψ : TestFunction ⟨Metric.ball a R, Metric.isOpen_ball⟩ ℝ ⊤),
        (∫ x in Metric.ball a R, u x * fderiv ℝ (ψ : E → ℝ) x v) =
          -(∫ x in Metric.ball a R, inner ℝ (G x) v * ψ x)) →
      (∀ ψ : TestFunction ⟨Metric.ball a R, Metric.isOpen_ball⟩ ℝ ⊤,
        (∫ x in Metric.ball a R, inner ℝ (A x (G x)) (_root_.gradient (ψ : E → ℝ) x)) =
          ∫ x in Metric.ball a R, f x * ψ x) →
      ContDiffOn ℝ 1 A (Metric.ball a R) →
      (∀ x ∈ Metric.ball a R, ‖A x‖ ≤ L) →
      (∀ x ∈ Metric.ball a R, ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) →
      (∀ x ∈ Metric.ball a R, ‖fderiv ℝ A x‖ ≤ D) →
      ContDiffOn ℝ ∞ G (Metric.ball a R) →
      MemLp (fderiv ℝ G) 2 (volume.restrict (Metric.ball a r)) ∧
      (eLpNorm (fderiv ℝ G) 2 (volume.restrict (Metric.ball a r))).toReal ≤
        Q * ((eLpNorm f 2 (volume.restrict (Metric.ball a R))).toReal +
          (eLpNorm u 2 (volume.restrict (Metric.ball a R))).toReal +
          (eLpNorm G 2 (volume.restrict (Metric.ball a R))).toReal) := by
  obtain ⟨K, hK, hgain⟩ := local_elliptic_H2_gain_ball (E := E)
  let B := 4 * K / (R - r)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let F := Real.sqrt ((L * (2 * B * (1 + B)) + D * (1 + B) + 1) ^ 2 / c ^ 2 +
    2 * ((D * (1 + B) + 1) * (2 * B * (1 + B))) / c)
  let Q := 1 + (Module.finrank ℝ E : ℝ) ^ 2 * F
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨Q, hQ, ?_⟩
  intro u f G A hu hG hf hgrad hweak hA hAop hAc hAD hGs
  let S := ‖hf.toLp f‖ + ‖hu.toLp u‖ + ‖hG.toLp G‖
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have huS : ‖hu.toLp u‖ ≤ S := by
    dsimp only [S]; linarith [norm_nonneg (hG.toLp G), norm_nonneg (hf.toLp f)]
  have hGS : ‖hG.toLp G‖ ≤ S := by
    dsimp only [S]; linarith [norm_nonneg (hu.toLp u), norm_nonneg (hf.toLp f)]
  have hfS : ‖hf.toLp f‖ ≤ S := by
    dsimp only [S]; linarith [norm_nonneg (hu.toLp u), norm_nonneg (hG.toLp G)]
  have hgS : ‖hG.toLp G‖ + B * ‖hu.toLp u‖ ≤ (1 + B) * S := by nlinarith
  obtain ⟨H, hH, hnH, hHweak⟩ := hgain a r R hr hrR hu hG hf hgrad hweak hA
    hc hL hD hAop hAc hAD
  have hnH' : eLpNorm H 2 (volume.restrict (Metric.ball a r)) ≤ ENNReal.ofReal (Q * S) := by
    apply hnH.trans
    apply ENNReal.ofReal_le_ofReal
    have he := energy_constant_le_scaled hc hL hD hB (by positivity) (by positivity)
      (by positivity : 0 ≤ 1 + B) hS hgS hfS
    dsimp only [B, F, Q] at he ⊢
    nlinarith [sq_nonneg (Module.finrank ℝ E : ℝ)]
  have heq := smooth_weak_hessian_eq
    (hGs.mono (Metric.ball_subset_ball hrR.le)) hH hHweak
  change fderiv ℝ G =ᵐ[volume.restrict (Metric.ball a r)] H at heq
  refine ⟨hH.ae_eq heq.symm, ?_⟩
  rw [eLpNorm_congr_ae heq]
  have hb := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hQ.le hS) hnH'
  simpa only [S, Lp.norm_toLp] using hb

private abbrev normp {V : Type*} [NormedAddCommGroup V]
    (f : E → V) (p : ℝ≥0∞) (μ : Measure E) : ℝ := (eLpNorm f p μ).toReal

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem normp_mono_measure {F : Type*} [NormedAddCommGroup F]
    {μ ν : Measure E} {p : ℝ≥0∞} {g : E → F} (hg : MemLp g p ν) (hm : μ ≤ ν) :
    normp g p μ ≤ normp g p ν :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_measure (f := g) hm)

/-- Quantitative L2 control of the actual derivative of the Riesz gradient. -/
theorem local_elliptic_scalar_hessian_bound
    {a : E} {r R c : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    {A : E → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A (Metric.ball a R))
    (hAc : ∀ x ∈ Metric.ball a R, ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u f : E → ℝ}, ContDiffOn ℝ ∞ u (Metric.ball a R) →
        MemLp u 2 (volume.restrict (Metric.ball a R)) →
        MemLp (_root_.gradient u) 2 (volume.restrict (Metric.ball a R)) →
        MemLp f 2 (volume.restrict (Metric.ball a R)) →
        (∀ ψ : TestFunction ⟨Metric.ball a R, Metric.isOpen_ball⟩ ℝ ⊤,
          (∫ x in Metric.ball a R, inner ℝ (A x (_root_.gradient u x))
            (_root_.gradient (ψ : E → ℝ) x)) = ∫ x in Metric.ball a R, f x * ψ x) →
        MemLp (fderiv ℝ (_root_.gradient u)) 2 (volume.restrict (Metric.ball a r)) ∧
        (eLpNorm (fderiv ℝ (_root_.gradient u)) 2 (volume.restrict (Metric.ball a r))).toReal ≤
          C * ((eLpNorm f 2 (volume.restrict (Metric.ball a R))).toReal +
            (eLpNorm u 2 (volume.restrict (Metric.ball a R))).toReal +
            (eLpNorm (_root_.gradient u) 2 (volume.restrict (Metric.ball a R))).toReal) := by
  let s := r
  let t := (s + R) / 2
  have hs : 0 < s := hr
  have hst : s < t := by dsimp only [t]; linarith
  have htR : t < R := by dsimp only [t]; linarith
  have htU : Metric.ball a t ⊆ Metric.ball a R := Metric.ball_subset_ball htR.le
  have hKU : Metric.closedBall a t ⊆ Metric.ball a R := Metric.closedBall_subset_ball htR
  have hDA : ContDiffOn ℝ ∞ (fderiv ℝ A) (Metric.ball a R) :=
    hA.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall a t).exists_bound_of_continuousOn (f := A)
    (hA.continuousOn.mono hKU)
  obtain ⟨D₀, hD₀⟩ := (isCompact_closedBall a t).exists_bound_of_continuousOn (f := fderiv ℝ A)
    (hDA.continuousOn.mono hKU)
  let L := max 0 L₀
  let D := max 0 D₀
  have hL : 0 ≤ L := le_max_left _ _
  have hD : 0 ≤ D := le_max_left _ _
  have hAb : ∀ x ∈ Metric.ball a t, ‖A x‖ ≤ L := fun x hx ↦
    (hL₀ x (Metric.ball_subset_closedBall hx)).trans (le_max_right _ _)
  have hDAb : ∀ x ∈ Metric.ball a t, ‖fderiv ℝ A x‖ ≤ D := fun x hx ↦
    (hD₀ x (Metric.ball_subset_closedBall hx)).trans (le_max_right _ _)
  obtain ⟨Q, hQ, hgain⟩ := uniform_hessian_bound (a := a) hs hst hc hL hD
  refine ⟨Q, hQ, ?_⟩
  intro u f hus hu hG hf hweak
  have hDus : ContDiffOn ℝ ∞ (fderiv ℝ u) (Metric.ball a R) :=
    hus.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have hGs : ContDiffOn ℝ ∞ (_root_.gradient u) (Metric.ball a R) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hDus
  have hmT : volume.restrict (Metric.ball a t) ≤ volume.restrict (Metric.ball a R) :=
    Measure.restrict_mono htU le_rfl
  have huT := hu.mono_measure hmT
  have hGT := hG.mono_measure hmT
  have hfT := hf.mono_measure hmT
  have hgrad : ∀ (v : E) (ψ : TestFunction ⟨Metric.ball a t, Metric.isOpen_ball⟩ ℝ ⊤),
      (∫ x in Metric.ball a t, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in Metric.ball a t, inner ℝ (_root_.gradient u x) v * ψ x) := by
    intro v ψ
    have h := local_test_ibp_restrict (hus.mono htU) ψ v
    change (∫ x in Metric.ball a t, u x * fderiv ℝ (ψ : E → ℝ) x v) =
      -(∫ x in Metric.ball a t, fderiv ℝ u x v * ψ x) at h
    simpa only [inner_gradient_left] using h
  have hweakT := restrict_weak_equation (U := ⟨Metric.ball a R, Metric.isOpen_ball⟩)
    (V := ⟨Metric.ball a t, Metric.isOpen_ball⟩) htU hweak
  obtain ⟨hDG, hnbDG⟩ := hgain huT hGT hfT hgrad hweakT
    ((hA.mono htU).of_le (by simp)) hAb (fun x hx ↦ hAc x (htU hx)) hDAb (hGs.mono htU)
  refine ⟨hDG, hnbDG.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hQ.le
  exact add_le_add (add_le_add (normp_mono_measure hf hmT)
    (normp_mono_measure hu hmT)) (normp_mono_measure hG hmT)

end CriticalPoint
