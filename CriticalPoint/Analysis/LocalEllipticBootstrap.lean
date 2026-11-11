module

import CriticalPoint.Analysis.LocalEllipticH2
public import CriticalPoint.Analysis.WeakL2JetDerivative
public import Mathlib.Analysis.InnerProductSpace.Dual
import CriticalPoint.Analysis.EllipticCommutatorWeakJet
import CriticalPoint.Analysis.EllipticWeakEquationDerivative
import Mathlib.Tactic

/-!
# Genuine quantitative finite-order interior elliptic regularity

For a real finite-dimensional Hilbert domain, an original scalar `u` and its
actual weak gradient `G` satisfy the original divergence equation with smooth
uniformly coercive coefficient `A`. The source-data theorem gains two actual L2
weak derivatives beyond the order of the original source. The eigen-source
theorem derives every finite weak jet from the original L2 scalar and gradient
when the original source is `b*u`; no higher solution or source regularity is
supplied. In both estimates a positive constant is chosen before `A`, `b`, the
original solution, gradient, and source data. It depends only on the finite
order, dimension, fixed radii, coercivity and the stated finite native
coefficient derivative bound. The quantitative norm bound is linear in the
original scalar/gradient L2 norms and, for the source theorem, source jet bound.

The all-order eigen companion derives the finite coefficient bounds internally
on an intermediate compact closed ball. Its inputs are only local smoothness,
original L2 data, genuine weak identities and coercivity. It gives the native
weak jets consumed by the independent local smooth-representative theorem.

The proof first rescales the genuine automatic-ball H2 estimate to a common
linear bound for the Hessian and recursive two-jet. For the source induction,
choose the midpoint radius internally. The preceding case supplies the original
scalar's higher jet on that ball. Uniqueness of genuine weak derivatives then
identifies the original gradient and Hessian components with its child jets.
The actual differentiated divergence equation and proved coefficient-product
commutator calculus produce the differentiated source jet. Apply the preceding
case to each basis component under the same elliptic coefficient and reconstruct
the next scalar jet. Every restricted weak identity follows from actual compact
test support. For an eigen source, the preceding scalar jet and true smooth
multiplication produce the source jet internally before applying this gain.

This supplies the standard elliptic Sobolev bootstrap needed for the geometric
regularity behind Gu–Yau, `critical-points.pdf`, Theorems 1.2 and 3.6, and the
uniform finite-order estimates needed for coefficient freezing. Native Sobolev
embedding and local smooth representative assembly are separate results.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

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

private theorem jet_two_of_weak_hessian {U : TopologicalSpace.Opens E}
    {u : E → ℝ} {G : E → E} {H : E → (E →L[ℝ] E)} {C : ℝ}
    (hC : 0 ≤ C) (hu : MemLp u 2 (volume.restrict U))
    (hG : MemLp G 2 (volume.restrict U)) (hH : MemLp H 2 (volume.restrict U))
    (hnu : eLpNorm u 2 (volume.restrict U) ≤ ENNReal.ofReal C)
    (hnG : eLpNorm G 2 (volume.restrict U) ≤ ENNReal.ofReal C)
    (hnH : eLpNorm H 2 (volume.restrict U) ≤ ENNReal.ofReal C)
    (hgrad : ∀ (v : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, inner ℝ (G x) v * ψ x))
    (hHweak : ∀ (v w : E) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, inner ℝ (G x) w * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in U, inner ℝ (H x v) w * ψ x)) : HasL2WeakJet U 2 u C := by
  let b := stdOrthonormalBasis ℝ E
  have hGi (i : Fin (Module.finrank ℝ E)) :
      eLpNorm (fun x ↦ inner ℝ (G x) (b i)) 2 (volume.restrict U) ≤ ENNReal.ofReal C := by
    apply (eLpNorm_mono_ae (hG.inner_const (b i)).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)).trans hnG
    simpa only [b.norm_eq_one, mul_one] using norm_inner_le_norm (G x) (b i)
  have hHij (i j : Fin (Module.finrank ℝ E)) (x : E) :
      ‖inner ℝ (H x (b j)) (b i)‖ ≤ ‖H x‖ := by
    calc
      ‖inner ℝ (H x (b j)) (b i)‖ ≤ ‖H x (b j)‖ * ‖b i‖ := norm_inner_le_norm _ _
      _ = ‖H x (b j)‖ := by rw [b.norm_eq_one, mul_one]
      _ ≤ ‖H x‖ := by simpa only [b.norm_eq_one, mul_one] using (H x).le_opNorm (b j)
  have hHm (i j : Fin (Module.finrank ℝ E)) :
      MemLp (fun x ↦ inner ℝ (H x (b j)) (b i)) 2 (volume.restrict U) := by
    apply hH.of_le_mul ((hH.aestronglyMeasurable.apply_continuousLinearMap (b j)).inner_const (c := b i))
    exact Filter.Eventually.of_forall fun x ↦ (hHij i j x).trans_eq (one_mul _).symm
  refine ⟨hC, hu, hnu, fun i x ↦ inner ℝ (G x) (b i), ?_, fun i ↦ hgrad (b i)⟩
  intro i
  refine ⟨hC, hG.inner_const (b i), hGi i,
    fun j x ↦ inner ℝ (H x (b j)) (b i), ?_, fun j ↦ hHweak (b j) (b i)⟩
  intro j
  refine ⟨hC, hHm i j, ?_⟩
  exact (eLpNorm_mono_ae (hHm i j).aestronglyMeasurable (Filter.Eventually.of_forall (hHij i j))).trans hnH

private theorem uniform_ball_hessian_gain
    {a : E} {r R c L D : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : 0 < c) (hL : 0 ≤ L) (hD : 0 ≤ D) :
    ∃ Q : ℝ, 0 < Q ∧
      let U : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
      let V : TopologicalSpace.Opens E := ⟨Metric.ball a r, Metric.isOpen_ball⟩
      ∀ {u f : E → ℝ} {G : E → E} {A : E → (E →L[ℝ] E)}
        (hu : MemLp u 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
        (hf : MemLp f 2 (volume.restrict U)),
        (∀ (v : E) (ψ : TestFunction U ℝ ⊤),
          (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
            -(∫ x in U, inner ℝ (G x) v * ψ x)) →
        (∀ ψ : TestFunction U ℝ ⊤,
          (∫ x in U, inner ℝ (A x (G x))
            ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
              ∫ x in U, f x * ψ x) →
        ContDiffOn ℝ 1 A (U : Set E) →
        (∀ x ∈ (U : Set E), ‖A x‖ ≤ L) →
        (∀ x ∈ (U : Set E), ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) →
        (∀ x ∈ (U : Set E), ‖fderiv ℝ A x‖ ≤ D) →
        let S := ‖hu.toLp u‖ + ‖hG.toLp G‖ + ‖hf.toLp f‖
        ∃ H : E → (E →L[ℝ] E), MemLp H 2 (volume.restrict V) ∧
          eLpNorm H 2 (volume.restrict V) ≤ ENNReal.ofReal (Q * S) ∧
          HasL2WeakJet V 2 u (Q * S) ∧
          ∀ (v w : E) (ψ : TestFunction V ℝ ⊤),
            (∫ x in V, inner ℝ (G x) w * fderiv ℝ (ψ : E → ℝ) x v) =
              -(∫ x in V, inner ℝ (H x v) w * ψ x) := by
  obtain ⟨K, hK, hgain⟩ := local_elliptic_H2_gain_ball (E := E)
  let B := 4 * K / (R - r)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let F := Real.sqrt ((L * (2 * B * (1 + B)) + D * (1 + B) + 1) ^ 2 / c ^ 2 +
    2 * ((D * (1 + B) + 1) * (2 * B * (1 + B))) / c)
  let Q := 1 + (Module.finrank ℝ E : ℝ) ^ 2 * F
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨Q, hQ, ?_⟩
  dsimp only
  intro u f G A hu hG hf hgrad hweak hA hAop hAc hAD
  let U : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
  let V : TopologicalSpace.Opens E := ⟨Metric.ball a r, Metric.isOpen_ball⟩
  have hVU : (V : Set E) ⊆ (U : Set E) := Metric.ball_subset_ball hrR.le
  have hm : volume.restrict (V : Set E) ≤ volume.restrict (U : Set E) :=
    Measure.restrict_mono hVU le_rfl
  let S := ‖hu.toLp u‖ + ‖hG.toLp G‖ + ‖hf.toLp f‖
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have huS : ‖hu.toLp u‖ ≤ S := by dsimp only [S]; linarith [norm_nonneg (hG.toLp G), norm_nonneg (hf.toLp f)]
  have hGS : ‖hG.toLp G‖ ≤ S := by dsimp only [S]; linarith [norm_nonneg (hu.toLp u), norm_nonneg (hf.toLp f)]
  have hfS : ‖hf.toLp f‖ ≤ S := by dsimp only [S]; linarith [norm_nonneg (hu.toLp u), norm_nonneg (hG.toLp G)]
  have hgS : ‖hG.toLp G‖ + B * ‖hu.toLp u‖ ≤ (1 + B) * S := by nlinarith
  have hQS : S ≤ Q * S := by
    have hn : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 * F * S := by positivity
    dsimp only [Q]
    nlinarith
  have huV := hu.mono_measure hm
  have hGV := hG.mono_measure hm
  have hnuV : eLpNorm u 2 (volume.restrict V) ≤ ENNReal.ofReal (Q * S) := by
    apply (eLpNorm_mono_measure (f := u) hm).trans
    rw [← Lp.enorm_toLp hu, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (huS.trans hQS)
  have hnGV : eLpNorm G 2 (volume.restrict V) ≤ ENNReal.ofReal (Q * S) := by
    apply (eLpNorm_mono_measure (f := G) hm).trans
    rw [← Lp.enorm_toLp hG, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hGS.trans hQS)
  obtain ⟨H, hH, hnH, hHweak⟩ := hgain a r R hr hrR hu hG hf hgrad hweak hA
    hc hL hD hAop hAc hAD
  have hnH' : eLpNorm H 2 (volume.restrict V) ≤ ENNReal.ofReal (Q * S) := by
    apply hnH.trans
    apply ENNReal.ofReal_le_ofReal
    have he := energy_constant_le_scaled hc hL hD hB (by positivity) (by positivity)
      (by positivity : 0 ≤ 1 + B) hS hgS hfS
    dsimp only [B, F, Q] at he ⊢
    nlinarith [sq_nonneg (Module.finrank ℝ E : ℝ)]
  have hgradV : ∀ (v : E) (ψ : TestFunction V ℝ ⊤),
      (∫ x in V, u x * fderiv ℝ (ψ : E → ℝ) x v) =
        -(∫ x in V, inner ℝ (G x) v * ψ x) := by
    intro v ψ
    let ψ₀ : TestFunction U ℝ ⊤ :=
      ⟨(ψ : E → ℝ), ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hVU⟩
    have ht := hgrad v ψ₀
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
        (∫ x in W, inner ℝ (G x) v * ψ x) = ∫ x, inner ℝ (G x) v * ψ x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [(hz x (fun hm ↦ hx (hVW hm))).1, mul_zero]
    change (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
      -(∫ x in U, inner ℝ (G x) v * ψ x) at ht
    rw [hp U hVU, hq U hVU] at ht
    rw [hp V Subset.rfl, hq V Subset.rfl]
    exact ht
  exact ⟨H, hH, hnH', jet_two_of_weak_hessian (mul_nonneg hQ.le hS)
    huV hGV hH hnuV hnGV hnH' hgradV hHweak, hHweak⟩

private theorem norm_toLp_le_jet {U : TopologicalSpace.Opens E} {n : ℕ}
    {u : E → ℝ} {C : ℝ} (h : HasL2WeakJet U n u C) : ‖h.memLp.toLp u‖ ≤ C := by
  simpa only [Lp.norm_toLp, ENNReal.toReal_ofReal h.nonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h.norm_le

private theorem norm_toLp_restrict_le {F : Type*} [NormedAddCommGroup F]
    {U V : TopologicalSpace.Opens E} {u : E → F}
    (hu : MemLp u 2 (volume.restrict U)) (hVU : (V : Set E) ⊆ (U : Set E)) :
    ‖(hu.mono_measure (Measure.restrict_mono hVU le_rfl)).toLp u‖ ≤ ‖hu.toLp u‖ := by
  simp only [Lp.norm_toLp]
  exact ENNReal.toReal_mono hu.eLpNorm_ne_top
    (eLpNorm_mono_measure u (Measure.restrict_mono hVU le_rfl))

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

omit [MeasurableSpace E] [BorelSpace E] in
private theorem directional_derivative_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens E} {f : E → F} {M : ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E))
    (hb : ∀ k ≤ 2, ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ k f x‖ ≤ M)
    (i : Fin (Module.finrank ℝ E)) :
    ∀ x ∈ (U : Set E), ‖fderiv ℝ (fun y ↦ fderiv ℝ f y (stdOrthonormalBasis ℝ E i)) x‖ ≤ M := by
  intro x hx
  have hdf := hf.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)
  have hh := norm_iteratedFDeriv_clm_apply_const
    (hdf.contDiffAt (U.isOpen.mem_nhds hx)) (n := 1)
    (c := stdOrthonormalBasis ℝ E i) (by simp)
  rw [(stdOrthonormalBasis ℝ E).norm_eq_one, one_mul, norm_iteratedFDeriv_fderiv] at hh
  simpa only [norm_iteratedFDeriv_one] using hh.trans (hb 2 le_rfl x hx)

private theorem memLp_apply_basis {U : TopologicalSpace.Opens E}
    {H : E → E →L[ℝ] E} (hH : MemLp H 2 (volume.restrict U))
    (i : Fin (Module.finrank ℝ E)) :
    MemLp (fun x ↦ H x (stdOrthonormalBasis ℝ E i)) 2 (volume.restrict U) := by
  apply hH.of_le_mul (c := (1 : ℝ)) (hH.aestronglyMeasurable.apply_continuousLinearMap _)
  filter_upwards [] with x
  simpa only [(stdOrthonormalBasis ℝ E).norm_eq_one, mul_one, one_mul] using
    (H x).le_opNorm (stdOrthonormalBasis ℝ E i)

private theorem norm_toLp_apply_basis_le {U : TopologicalSpace.Opens E}
    {H : E → E →L[ℝ] E} (hH : MemLp H 2 (volume.restrict U))
    (i : Fin (Module.finrank ℝ E)) :
    ‖(memLp_apply_basis hH i).toLp (fun x ↦ H x (stdOrthonormalBasis ℝ E i))‖ ≤ ‖hH.toLp H‖ := by
  simp only [Lp.norm_toLp]
  apply ENNReal.toReal_mono hH.eLpNorm_ne_top
  apply eLpNorm_mono_ae (memLp_apply_basis hH i).aestronglyMeasurable
  filter_upwards [] with x
  simpa only [(stdOrthonormalBasis ℝ E).norm_eq_one, mul_one] using
    (H x).le_opNorm (stdOrthonormalBasis ℝ E i)

private theorem norm_toLp_inner_basis_le {U : TopologicalSpace.Opens E}
    {G : E → E} (hG : MemLp G 2 (volume.restrict U)) (i : Fin (Module.finrank ℝ E)) :
    ‖(hG.inner_const (stdOrthonormalBasis ℝ E i)).toLp
      (fun x ↦ inner ℝ (G x) (stdOrthonormalBasis ℝ E i))‖ ≤ ‖hG.toLp G‖ := by
  simp only [Lp.norm_toLp]
  apply ENNReal.toReal_mono hG.eLpNorm_ne_top
  apply eLpNorm_mono_ae (hG.inner_const (stdOrthonormalBasis ℝ E i)).aestronglyMeasurable
  filter_upwards [] with x
  simpa only [(stdOrthonormalBasis ℝ E).norm_eq_one, mul_one] using
    norm_inner_le_norm (G x) (stdOrthonormalBasis ℝ E i)

/-- Two actual interior weak derivatives beyond the original source jet, with
one uniform constant chosen before all original coefficient and solution data. -/
theorem local_elliptic_source_weak_jet (n : ℕ)
    {a : E} {r R c M : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ Q : ℝ, 0 < Q ∧
      let U : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
      let V : TopologicalSpace.Opens E := ⟨Metric.ball a r, Metric.isOpen_ball⟩
      ∀ {u f : E → ℝ} {G : E → E} {A : E → E →L[ℝ] E} {C : ℝ}
        (hu : MemLp u 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
        (_hf : HasL2WeakJet U n f C),
        (∀ (v : E) (ψ : TestFunction U ℝ ⊤),
          (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
            -(∫ x in U, inner ℝ (G x) v * ψ x)) →
        (∀ ψ : TestFunction U ℝ ⊤,
          (∫ x in U, inner ℝ (A x (G x))
            ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
              ∫ x in U, f x * ψ x) →
        ContDiffOn ℝ ∞ A (U : Set E) →
        (∀ k ≤ n + 2, ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ k A x‖ ≤ M) →
        (∀ x ∈ (U : Set E), ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) →
        HasL2WeakJet V (n + 2) u (Q * (‖hu.toLp u‖ + ‖hG.toLp G‖ + C)) := by
  induction n generalizing r R with
  | zero =>
    obtain ⟨Q, hQ, hgain⟩ := uniform_ball_hessian_gain (a := a) hr hrR hc hM hM
    refine ⟨Q, hQ, ?_⟩
    dsimp only
    intro u f G A C hu hG hf hgrad hpde hA hAb hAc
    have hA0 : ∀ x ∈ Metric.ball a R, ‖A x‖ ≤ M := by
      intro x hx
      simpa only [norm_iteratedFDeriv_zero] using hAb 0 (by omega) x hx
    have hA1 : ∀ x ∈ Metric.ball a R, ‖fderiv ℝ A x‖ ≤ M := by
      intro x hx
      simpa only [norm_iteratedFDeriv_one] using hAb 1 (by omega) x hx
    obtain ⟨H, _hH, _hnH, hj, _hHweak⟩ := hgain hu hG hf.memLp hgrad hpde
      (hA.of_le (by simp)) hA0 hAc hA1
    apply hj.mono
    apply mul_le_mul_of_nonneg_left _ hQ.le
    linarith [norm_toLp_le_jet hf]
  | succ n ih =>
    let s := (r + R) / 2
    have hrs : r < s := by dsimp only [s]; linarith
    have hsR : s < R := by dsimp only [s]; linarith
    have hs : 0 < s := hr.trans hrs
    obtain ⟨Q₁, hQ₁, hgain₁⟩ := ih hs hsR
    obtain ⟨Q₂, hQ₂, hgainH⟩ := uniform_ball_hessian_gain (a := a) hs hsR hc hM hM
    obtain ⟨Q₃, hQ₃, hgain₃⟩ := ih hr hrs
    let T := (Module.finrank ℝ E : ℝ) ^ 2 * 2 ^ (n + 1) * M * Q₁
    have hT : 0 ≤ T := by dsimp only [T]; positivity
    let Q := 1 + Q₃ * (2 + Q₂ + T)
    have hQ : 0 < Q := by dsimp only [Q]; positivity
    refine ⟨Q, hQ, ?_⟩
    dsimp only
    intro u f G A C hu hG hf hgrad hpde hA hAb hAc
    let U : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
    let W : TopologicalSpace.Opens E := ⟨Metric.ball a s, Metric.isOpen_ball⟩
    let V : TopologicalSpace.Opens E := ⟨Metric.ball a r, Metric.isOpen_ball⟩
    have hWU : (W : Set E) ⊆ (U : Set E) := Metric.ball_subset_ball hsR.le
    have hVW : (V : Set E) ⊆ (W : Set E) := Metric.ball_subset_ball hrs.le
    have hVU : (V : Set E) ⊆ (U : Set E) := hVW.trans hWU
    have hm : volume.restrict (W : Set E) ≤ volume.restrict (U : Set E) :=
      Measure.restrict_mono hWU le_rfl
    have huW := hu.mono_measure hm
    have hGW := hG.mono_measure hm
    have hfW := hf.restrict hWU
    let S := ‖hu.toLp u‖ + ‖hG.toLp G‖ + C
    have hC := hf.nonneg
    have hS : 0 ≤ S := by dsimp only [S]; positivity
    have hCS : C ≤ S := by dsimp only [S]; linarith [norm_nonneg (hu.toLp u), norm_nonneg (hG.toLp G)]
    have huS : ‖hu.toLp u‖ ≤ S := by dsimp only [S]; linarith [norm_nonneg (hG.toLp G), hf.nonneg]
    have hGS : ‖hG.toLp G‖ ≤ S := by dsimp only [S]; linarith [norm_nonneg (hu.toLp u), hf.nonneg]
    have hQS : S ≤ Q * S := by
      have hp : 0 ≤ Q₃ * (2 + Q₂ + T) * S := by positivity
      dsimp only [Q]
      nlinarith
    have hA0 : ∀ x ∈ (U : Set E), ‖A x‖ ≤ M := by
      intro x hx
      simpa only [norm_iteratedFDeriv_zero] using hAb 0 (by omega) x hx
    have hA1 : ∀ x ∈ (U : Set E), ‖fderiv ℝ A x‖ ≤ M := by
      intro x hx
      simpa only [norm_iteratedFDeriv_one] using hAb 1 (by omega) x hx
    have hgradW : ∀ (v : E) (ψ : TestFunction W ℝ ⊤),
        (∫ x in W, u x * fderiv ℝ (ψ : E → ℝ) x v) =
          -(∫ x in W, inner ℝ (G x) v * ψ x) :=
      fun v ↦ restrict_weak_identity v hWU (hgrad v)
    have hpdeW := restrict_weak_equation hWU hpde
    have hAW : ContDiffOn ℝ ∞ A (W : Set E) := hA.mono hWU
    have hAbW : ∀ k ≤ n + 2, ∀ x ∈ (W : Set E), ‖iteratedFDeriv ℝ k A x‖ ≤ M :=
      fun k hk x hx ↦ hAb k (by omega) x (hWU hx)
    have hAcW : ∀ x ∈ (W : Set E), ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v :=
      fun x hx ↦ hAc x (hWU hx)
    have hujet : HasL2WeakJet W (n + 2) u (Q₁ * S) :=
      hgain₁ hu hG (hf.down (by omega)) hgrad hpde hA
        (fun k hk ↦ hAb k (by omega)) hAc
    obtain ⟨H, hH, hnH, _hjet₂, hHweak⟩ := hgainH hu hG hf.memLp hgrad hpde
      (hA.of_le (by simp)) hA0 hAc hA1
    have hSS : ‖hu.toLp u‖ + ‖hG.toLp G‖ + ‖hf.memLp.toLp f‖ ≤ S := by
      dsimp only [S]
      linarith [norm_toLp_le_jet hf]
    have hnH' : eLpNorm H 2 (volume.restrict W) ≤ ENNReal.ofReal (Q₂ * S) :=
      hnH.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hSS hQ₂.le))
    have hHnorm : ‖hH.toLp H‖ ≤ Q₂ * S := by
      simpa only [Lp.norm_toLp, ENNReal.toReal_ofReal (mul_nonneg hQ₂.le hS)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hnH'
    let b := stdOrthonormalBasis ℝ E
    have hGjet (j : Fin (Module.finrank ℝ E)) :
        HasL2WeakJet W (n + 1) (fun x ↦ inner ℝ (G x) (b j)) (Q₁ * S) :=
      hujet.weak_derivative (hGW.inner_const (b j)) j (hgradW (b j))
    have hHjet (j k : Fin (Module.finrank ℝ E)) :
        HasL2WeakJet W n (fun x ↦ inner ℝ (H x (b k)) (b j)) (Q₁ * S) :=
      (hGjet j).weak_derivative ((memLp_apply_basis hH k).inner_const (b j)) k
        (hHweak (b k) (b j))
    obtain ⟨_hC, _hf, _hnf, df, hdf, hdfweak⟩ := hfW
    have huV := hu.mono_measure (Measure.restrict_mono hVU le_rfl)
    have hnuV : eLpNorm u 2 (volume.restrict V) ≤ ENNReal.ofReal (Q * S) := by
      apply (eLpNorm_mono_measure u (Measure.restrict_mono hVU le_rfl)).trans
      rw [← Lp.enorm_toLp hu, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (huS.trans hQS)
    change HasL2WeakJet V ((n + 2) + 1) u (Q * S)
    refine ⟨mul_nonneg hQ.le hS, huV, hnuV, fun i x ↦ inner ℝ (G x) (b i), ?_,
      fun i ↦ restrict_weak_identity (b i) hVU (hgrad (b i))⟩
    intro i
    have hsource := hasL2WeakJet_elliptic_commutator_source hAW hM hAbW
      (fun j ↦ (hGjet j).down (by omega)) hHjet (hdf i) i
    have hAv0 : ∃ B : ℝ, ∀ x ∈ (W : Set E), ‖fderiv ℝ A x (b i)‖ ≤ B := by
      refine ⟨M, fun x hx ↦ ?_⟩
      exact ((fderiv ℝ A x).le_opNorm (b i)).trans (by simpa only [b.norm_eq_one, mul_one] using hA1 x (hWU hx))
    have hAv1 : ∃ B : ℝ, ∀ x ∈ (W : Set E),
        ‖fderiv ℝ (fun y ↦ fderiv ℝ A y (b i)) x‖ ≤ B :=
      ⟨M, directional_derivative_bound hAW (fun k hk ↦ hAbW k (by omega)) i⟩
    obtain ⟨_hsL2, hgrad_i, hpde_i⟩ := differentiated_elliptic_weak_equation
      huW hGW hH (hf.memLp.mono_measure hm) (hdf i).memLp hgradW hHweak
      hAW ⟨M, fun x hx ↦ hA0 x (hWU hx)⟩ (b i) hAv0 hAv1 hpdeW (hdfweak i)
    have hji := hgain₃ (hGW.inner_const (b i)) (memLp_apply_basis hH i) hsource
      hgrad_i hpde_i hAW hAbW hAcW
    apply hji.mono
    have hGiS : ‖(hGW.inner_const (b i)).toLp (fun x ↦ inner ℝ (G x) (b i))‖ ≤ S :=
      (norm_toLp_inner_basis_le hGW i).trans ((norm_toLp_restrict_le hG hWU).trans hGS)
    have hHiS : ‖(memLp_apply_basis hH i).toLp (fun x ↦ H x (b i))‖ ≤ Q₂ * S :=
      (norm_toLp_apply_basis_le hH i).trans hHnorm
    have hsum : ‖(hGW.inner_const (b i)).toLp (fun x ↦ inner ℝ (G x) (b i))‖ +
        ‖(memLp_apply_basis hH i).toLp (fun x ↦ H x (b i))‖ +
        (C + (Module.finrank ℝ E : ℝ) ^ 2 * 2 ^ (n + 1) * M * (Q₁ * S)) ≤
        (2 + Q₂ + T) * S := by
      dsimp only [T]
      nlinarith
    calc
      _ ≤ Q₃ * ((2 + Q₂ + T) * S) := mul_le_mul_of_nonneg_left hsum hQ₃.le
      _ ≤ Q * S := by dsimp only [Q]; nlinarith

/-- Every finite-order actual weak jet for the original eigen-source equation.
Higher solution and source jets are derived internally, with a uniform constant. -/
theorem local_elliptic_eigen_weak_jet (n : ℕ)
    {a : E} {r R c M : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ Q : ℝ, 0 < Q ∧
      let U : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
      let V : TopologicalSpace.Opens E := ⟨Metric.ball a r, Metric.isOpen_ball⟩
      ∀ {u b : E → ℝ} {G : E → E} {A : E → E →L[ℝ] E}
        (hu : MemLp u 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U)),
        (∀ (v : E) (ψ : TestFunction U ℝ ⊤),
          (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
            -(∫ x in U, inner ℝ (G x) v * ψ x)) →
        (∀ ψ : TestFunction U ℝ ⊤,
          (∫ x in U, inner ℝ (A x (G x))
            ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
              ∫ x in U, (b x * u x) * ψ x) →
        ContDiffOn ℝ ∞ A (U : Set E) →
        ContDiffOn ℝ ∞ b (U : Set E) →
        (∀ k ≤ n + 2, ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ k A x‖ ≤ M) →
        (∀ k ≤ n, ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ k b x‖ ≤ M) →
        (∀ x ∈ (U : Set E), ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) →
        HasL2WeakJet V n u (Q * (‖hu.toLp u‖ + ‖hG.toLp G‖)) := by
  induction n generalizing r R with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    dsimp only
    intro u b G A hu hG _hgrad _hpde _hA _hb _hAb _hbb _hAc
    have hm : volume.restrict (Metric.ball a r) ≤ volume.restrict (Metric.ball a R) :=
      Measure.restrict_mono (Metric.ball_subset_ball hrR.le) le_rfl
    refine ⟨by positivity, hu.mono_measure hm, ?_⟩
    apply (eLpNorm_mono_measure u hm).trans
    have he : eLpNorm u 2 (volume.restrict (Metric.ball a R)) = ‖hu.toLp u‖ₑ :=
      (Lp.enorm_toLp hu).symm
    rw [he, ← ofReal_norm, one_mul]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg _))
  | succ n ih =>
    let s := (r + R) / 2
    have hrs : r < s := by dsimp only [s]; linarith
    have hsR : s < R := by dsimp only [s]; linarith
    have hs : 0 < s := hr.trans hrs
    obtain ⟨Q₁, hQ₁, hgain₁⟩ := ih hs hsR
    obtain ⟨Q₂, hQ₂, hgain₂⟩ := local_elliptic_source_weak_jet n (a := a) hr hrs hc hM
    let P := 2 ^ n * M * Q₁
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    let Q := Q₂ * (1 + P)
    have hQ : 0 < Q := by dsimp only [Q]; positivity
    refine ⟨Q, hQ, ?_⟩
    dsimp only
    intro u b G A hu hG hgrad hpde hA hb hAb hbb hAc
    let U : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
    let W : TopologicalSpace.Opens E := ⟨Metric.ball a s, Metric.isOpen_ball⟩
    let V : TopologicalSpace.Opens E := ⟨Metric.ball a r, Metric.isOpen_ball⟩
    have hWU : (W : Set E) ⊆ (U : Set E) := Metric.ball_subset_ball hsR.le
    have hm : volume.restrict (W : Set E) ≤ volume.restrict (U : Set E) :=
      Measure.restrict_mono hWU le_rfl
    have huW := hu.mono_measure hm
    have hGW := hG.mono_measure hm
    let S := ‖hu.toLp u‖ + ‖hG.toLp G‖
    have hjet : HasL2WeakJet W n u (Q₁ * S) :=
      hgain₁ hu hG hgrad hpde hA hb (fun k hk ↦ hAb k (by omega))
        (fun k hk ↦ hbb k (by omega)) hAc
    have hproduct := hjet.smooth_mul_of_iteratedFDeriv (hb.mono hWU) hM
      (fun k hk x hx ↦ hbb k (by omega) x (hWU hx))
    have hsource : HasL2WeakJet W n (fun x ↦ b x * u x) (P * S) := by
      convert hproduct using 1
      dsimp only [P]
      ring
    have hgradW : ∀ (v : E) (ψ : TestFunction W ℝ ⊤),
        (∫ x in W, u x * fderiv ℝ (ψ : E → ℝ) x v) =
          -(∫ x in W, inner ℝ (G x) v * ψ x) :=
      fun v ↦ restrict_weak_identity v hWU (hgrad v)
    have hpdeW := restrict_weak_equation hWU hpde
    have hji := hgain₂ huW hGW hsource hgradW hpdeW (hA.mono hWU)
      (fun k hk x hx ↦ hAb k (by omega) x (hWU hx))
      (fun x hx ↦ hAc x (hWU hx))
    apply (hji.down (show n + 1 ≤ n + 2 by omega)).mono
    have hsum : ‖huW.toLp u‖ + ‖hGW.toLp G‖ ≤ S := by
      dsimp only [S]
      linarith [norm_toLp_restrict_le hu hWU, norm_toLp_restrict_le hG hWU]
    calc
      _ ≤ Q₂ * (S + P * S) := mul_le_mul_of_nonneg_left (by linarith) hQ₂.le
      _ = Q * S := by dsimp only [Q]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_compact_jet_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens E} {K : Set E} {f : E → F}
    (hf : ContDiffOn ℝ ∞ f (U : Set E)) (hK : IsCompact K) (hKU : K ⊆ (U : Set E)) (N : ℕ) :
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

/-- Original local smooth eigen coefficients and actual weak L2 data give every
interior weak jet; the finite coefficient derivative bounds are chosen internally. -/
theorem local_elliptic_eigen_all_weak_jets {a : E} {r R c : ℝ}
    (hr : 0 < r) (hrR : r < R) (hc : 0 < c) :
    let U : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
    let V : TopologicalSpace.Opens E := ⟨Metric.ball a r, Metric.isOpen_ball⟩
    ∀ {u b : E → ℝ} {G : E → E} {A : E → E →L[ℝ] E}
      (_hu : MemLp u 2 (volume.restrict U)) (_hG : MemLp G 2 (volume.restrict U)),
      (∀ (v : E) (ψ : TestFunction U ℝ ⊤),
        (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
          -(∫ x in U, inner ℝ (G x) v * ψ x)) →
      (∀ ψ : TestFunction U ℝ ⊤,
        (∫ x in U, inner ℝ (A x (G x))
          ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
            ∫ x in U, (b x * u x) * ψ x) →
      ContDiffOn ℝ ∞ A (U : Set E) → ContDiffOn ℝ ∞ b (U : Set E) →
      (∀ x ∈ (U : Set E), ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) →
      ∀ n : ℕ, ∃ C : ℝ, HasL2WeakJet V n u C := by
  dsimp only
  intro u b G A hu hG hgrad hpde hA hb hAc n
  let U : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
  let s := (r + R) / 2
  have hrs : r < s := by dsimp only [s]; linarith
  have hsR : s < R := by dsimp only [s]; linarith
  let W : TopologicalSpace.Opens E := ⟨Metric.ball a s, Metric.isOpen_ball⟩
  have hWU : (W : Set E) ⊆ (U : Set E) := Metric.ball_subset_ball hsR.le
  have hKU : Metric.closedBall a s ⊆ (U : Set E) := Metric.closedBall_subset_ball hsR
  obtain ⟨MA, hMA, hAb⟩ := exists_compact_jet_bound hA (isCompact_closedBall a s) hKU (n + 2)
  obtain ⟨Mb, hMb, hbb⟩ := exists_compact_jet_bound hb (isCompact_closedBall a s) hKU (n + 2)
  let M := max MA Mb
  have hM : 0 ≤ M := hMA.trans (le_max_left _ _)
  obtain ⟨Q, _hQ, hgain⟩ := local_elliptic_eigen_weak_jet n (a := a) hr hrs hc hM
  have hm : volume.restrict (W : Set E) ≤ volume.restrict (U : Set E) :=
    Measure.restrict_mono hWU le_rfl
  have huW := hu.mono_measure hm
  have hGW := hG.mono_measure hm
  refine ⟨Q * (‖huW.toLp u‖ + ‖hGW.toLp G‖), ?_⟩
  apply hgain huW hGW
    (fun v ↦ restrict_weak_identity v hWU (hgrad v))
    (restrict_weak_equation hWU hpde) (hA.mono hWU) (hb.mono hWU)
  · intro k hk x hx
    exact (hAb k hk x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)
  · intro k hk x hx
    exact (hbb k (by omega) x (Metric.ball_subset_closedBall hx)).trans (le_max_right _ _)
  · exact fun x hx ↦ hAc x (hWU hx)

end CriticalPoint
