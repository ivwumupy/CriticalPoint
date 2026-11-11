module

public import CriticalPoint.Analysis.LocalEllipticBootstrap
import CriticalPoint.Analysis.SmoothL2WeakJet
import CriticalPoint.Analysis.WeakL2JetDerivative
import CriticalPoint.Analysis.WeakL2JetProduct
import Mathlib.Tactic

/-!
# Actual weak jets for finite scalar-principal elliptic systems

Let the original scalar fields `u i` and their actual weak gradients `G i` be L2
on a ball in a finite-dimensional real Hilbert space. Each component satisfies
the genuine compact-test scalar elliptic equation with one common smooth
uniformly coercive principal coefficient `A` and the literal source
`F i + sum j k, B i j k * inner (G j) e_k + sum j, Z i j * u j`.
Here `F`, `B` and `Z` are smooth on the original ball. Then every prescribed
strictly smaller positive-radius ball has actual weak L2 jets of every order
for every original `u i`, with one finite-family bound at each order.

No higher derivatives of the unknowns, source jets, coefficient bounds near the
outer boundary, smooth representatives or differentiated PDE are assumed.
Finite-dimensional compact subballs supply the needed actual derivative bounds
of the original smooth coefficients and the L2 jets of each original smooth
`F i`. A joint induction retains jets of both the original scalar fields and the
original gradient components. The proved smooth weak-jet product rule and finite
addition give jets of the literal coupled source. The scalar elliptic source
gain gives two more derivatives of each original scalar, and weak-derivative
uniqueness identifies one more jet of each original gradient component.
Restriction and finite common bounds close the induction. The finite component
family may be empty; there is no division by its size or by the dimension.

This is the scalar-principal system bootstrap for the smooth mass-only dual test
field in the tracefree correction argument behind Gu–Yau, `critical-points.pdf`,
Theorem 3.6. In an actual metric Hilbert--Schmidt orthonormal tracefree frame the
intended principal coefficient is one half of the metric-density inverse metric.
Constructing that frame and transferring the original tensor variational equation
to the genuine component equations are separate geometric obligations, not
hypotheses silently supplied by this theorem. Arbitrary L2 derivative forcing
is only H^{-1} data and is not asserted to give smooth solutions here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff

namespace CriticalPoint.EllipticSystem
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem finite_common_bound {I : Type*} [Fintype I] {P : I → ℝ → Prop}
    (h : ∀ i, ∃ C : ℝ, P i C)
    (hmono : ∀ i {C D : ℝ}, C ≤ D → P i C → P i D) :
    ∃ D : ℝ, ∀ i, P i D := by
  classical
  choose C hC using h
  refine ⟨∑ i, |C i|, fun i ↦ hmono i ?_ (hC i)⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i))

private theorem zero_jet {U : TopologicalSpace.Opens E} {u : E → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) : ∃ C : ℝ, HasL2WeakJet U 0 u C := by
  refine ⟨(eLpNorm u 2 (volume.restrict U)).toReal, ENNReal.toReal_nonneg, hu, ?_⟩
  rw [ENNReal.ofReal_toReal hu.eLpNorm_ne_top]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem compact_derivative_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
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

private theorem smooth_jet_on_ball {U : TopologicalSpace.Opens E} {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E)) {a : E} {r : ℝ}
    (hclosed : Metric.closedBall a r ⊆ (U : Set E)) (n : ℕ) :
    ∃ C : ℝ, HasL2WeakJet (⟨Metric.ball a r, Metric.isOpen_ball⟩) n f C := by
  let V : TopologicalSpace.Opens E := ⟨Metric.ball a r, Metric.isOpen_ball⟩
  have hVU : (V : Set E) ⊆ (U : Set E) := Metric.ball_subset_closedBall.trans hclosed
  have : IsFiniteMeasure (volume.restrict (V : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨M, _, hb⟩ := compact_derivative_bound hf (isCompact_closedBall a r) hclosed n
  have hm (k : Fin (n + 1)) : MemLp (iteratedFDeriv ℝ k.val f) 2 (volume.restrict V) := by
    have hc : ContinuousOn (iteratedFDeriv ℝ k.val f) (V : Set E) := by
      intro x hx
      exact (((hf x (hVU hx)).contDiffAt (U.isOpen.mem_nhds (hVU hx))).continuousAt_iteratedFDeriv
        (k := k.val) (by simp)).continuousWithinAt
    apply (memLp_top_of_bound (hc.aestronglyMeasurable V.isOpen.measurableSet) M ?_).mono_exponent (by simp)
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
    exact hb k.val (by omega) x (Metric.ball_subset_closedBall hx)
  let C : ℝ := ∑ k : Fin (n + 1), (eLpNorm (iteratedFDeriv ℝ k.val f) 2 (volume.restrict V)).toReal
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)
  refine ⟨C, hasL2WeakJet_of_iteratedFDeriv (hf.mono hVU) hC ?_⟩
  intro k hk
  let j : Fin (n + 1) := ⟨k, by omega⟩
  refine ⟨hm j, ?_⟩
  apply (ENNReal.le_ofReal_iff_toReal_le (hm j).eLpNorm_ne_top hC).mpr
  exact Finset.single_le_sum
    (f := fun k : Fin (n + 1) ↦ (eLpNorm (iteratedFDeriv ℝ k.val f) 2 (volume.restrict V)).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j)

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

private theorem sum_jets {I : Type*} [Fintype I] {U : TopologicalSpace.Opens E}
    {n : ℕ} {u : I → E → ℝ} (h : ∀ i, ∃ C : ℝ, HasL2WeakJet U n (u i) C) :
    ∃ C : ℝ, HasL2WeakJet U n (fun x ↦ ∑ i, u i x) C := by
  classical
  have hs (s : Finset I) : ∃ C : ℝ, HasL2WeakJet U n (fun x ↦ ∑ i ∈ s, u i x) C := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simpa using HasL2WeakJet.zero U n⟩
    | @insert i s hi ih =>
      obtain ⟨C, hC⟩ := h i
      obtain ⟨D, hD⟩ := ih
      exact ⟨C + D, by simpa [hi, Pi.add_def] using hC.add hD⟩
  simpa using hs Finset.univ

private theorem smooth_mul_jet {U : TopologicalSpace.Opens E} {c u : E → ℝ}
    {a : E} {r : ℝ} {n : ℕ} {D : ℝ}
    (hc : ContDiffOn ℝ ∞ c (U : Set E))
    (hclosed : Metric.closedBall a r ⊆ (U : Set E))
    (hu : HasL2WeakJet (⟨Metric.ball a r, Metric.isOpen_ball⟩) n u D) :
    ∃ C : ℝ, HasL2WeakJet (⟨Metric.ball a r, Metric.isOpen_ball⟩) n (c * u) C := by
  obtain ⟨M, hM, hb⟩ := compact_derivative_bound hc (isCompact_closedBall a r) hclosed n
  refine ⟨2 ^ n * M * D, hu.smooth_mul_of_iteratedFDeriv
    (hc.mono (Metric.ball_subset_closedBall.trans hclosed)) hM ?_⟩
  exact fun k hk x hx ↦ hb k hk x (Metric.ball_subset_closedBall hx)

private theorem source_jet {I : Type*} [Fintype I]
    {U : TopologicalSpace.Opens E} {a : E} {r : ℝ} {n : ℕ} {D : ℝ}
    {u F : I → E → ℝ} {G : I → E → E}
    {B : I → I → Fin (Module.finrank ℝ E) → E → ℝ} {Z : I → I → E → ℝ}
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (U : Set E))
    (hB : ∀ i j k, ContDiffOn ℝ ∞ (B i j k) (U : Set E))
    (hZ : ∀ i j, ContDiffOn ℝ ∞ (Z i j) (U : Set E))
    (hclosed : Metric.closedBall a r ⊆ (U : Set E))
    (hu : ∀ i, HasL2WeakJet (⟨Metric.ball a r, Metric.isOpen_ball⟩) n (u i) D)
    (hG : ∀ i k, HasL2WeakJet (⟨Metric.ball a r, Metric.isOpen_ball⟩) n
      (fun x ↦ inner ℝ (G i x) (stdOrthonormalBasis ℝ E k)) D) (i : I) :
    ∃ C : ℝ, HasL2WeakJet (⟨Metric.ball a r, Metric.isOpen_ball⟩) n
      (fun x ↦ F i x + ∑ j, ∑ k, B i j k x * inner ℝ (G j x) (stdOrthonormalBasis ℝ E k) +
        ∑ j, Z i j x * u j x) C := by
  obtain ⟨C₀, h₀⟩ := smooth_jet_on_ball (hF i) hclosed n
  have h₁ : ∃ C : ℝ, HasL2WeakJet (⟨Metric.ball a r, Metric.isOpen_ball⟩) n
      (fun x ↦ ∑ j, ∑ k, B i j k x * inner ℝ (G j x) (stdOrthonormalBasis ℝ E k)) C := by
    apply sum_jets
    intro j
    apply sum_jets
    intro k
    exact smooth_mul_jet (hB i j k) hclosed (hG j k)
  have h₂ : ∃ C : ℝ, HasL2WeakJet (⟨Metric.ball a r, Metric.isOpen_ball⟩) n
      (fun x ↦ ∑ j, Z i j x * u j x) C := by
    apply sum_jets
    intro j
    exact smooth_mul_jet (hZ i j) hclosed (hu j)
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  exact ⟨C₀ + C₁ + C₂, by simpa only [Pi.add_def] using (h₀.add h₁).add h₂⟩

end CriticalPoint.EllipticSystem

namespace CriticalPoint
open EllipticSystem
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Original weak L2 data for a smooth finite scalar-principal elliptic system
give actual weak jets of every order on each prescribed inner ball. -/
theorem local_elliptic_system_all_weak_jets {I : Type*} [Fintype I]
    {a : E} {r R c : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) :
    let U : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
    let V : TopologicalSpace.Opens E := ⟨Metric.ball a r, Metric.isOpen_ball⟩
    ∀ {u F : I → E → ℝ} {G : I → E → E} {A : E → E →L[ℝ] E}
      {B : I → I → Fin (Module.finrank ℝ E) → E → ℝ} {Z : I → I → E → ℝ},
      (∀ i, MemLp (u i) 2 (volume.restrict U)) →
      (∀ i, MemLp (G i) 2 (volume.restrict U)) →
      (∀ i (v : E) (ψ : TestFunction U ℝ ⊤),
        (∫ x in U, u i x * fderiv ℝ (ψ : E → ℝ) x v) =
          -(∫ x in U, inner ℝ (G i x) v * ψ x)) →
      (∀ i (ψ : TestFunction U ℝ ⊤),
        (∫ x in U, inner ℝ (A x (G i x))
          ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x))) =
            ∫ x in U, (F i x +
              ∑ j, ∑ k, B i j k x * inner ℝ (G j x) (stdOrthonormalBasis ℝ E k) +
              ∑ j, Z i j x * u j x) * ψ x) →
      ContDiffOn ℝ ∞ A (U : Set E) →
      (∀ i, ContDiffOn ℝ ∞ (F i) (U : Set E)) →
      (∀ i j k, ContDiffOn ℝ ∞ (B i j k) (U : Set E)) →
      (∀ i j, ContDiffOn ℝ ∞ (Z i j) (U : Set E)) →
      (∀ x ∈ (U : Set E), ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) →
      ∀ n : ℕ, ∃ D : ℝ, ∀ i, HasL2WeakJet V n (u i) D := by
  classical
  dsimp only
  intro u F G A B Z hu hG hgrad hpde hA hF hB hZ hAc
  let U : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
  have hjoint : ∀ n : ℕ, ∀ t : ℝ, 0 < t → t < R → ∃ D : ℝ, ∀ i,
      HasL2WeakJet (⟨Metric.ball a t, Metric.isOpen_ball⟩) n (u i) D ∧
      ∀ k, HasL2WeakJet (⟨Metric.ball a t, Metric.isOpen_ball⟩) n
        (fun x ↦ inner ℝ (G i x) (stdOrthonormalBasis ℝ E k)) D := by
    intro n
    induction n with
    | zero =>
      intro t _ht htR
      let V : TopologicalSpace.Opens E := ⟨Metric.ball a t, Metric.isOpen_ball⟩
      have hVU : (V : Set E) ⊆ (U : Set E) := Metric.ball_subset_ball htR.le
      have hm : volume.restrict (V : Set E) ≤ volume.restrict (U : Set E) :=
        Measure.restrict_mono hVU le_rfl
      apply finite_common_bound
      · intro i
        obtain ⟨C₀, h₀⟩ := zero_jet ((hu i).mono_measure hm)
        have hG₀ (k : Fin (Module.finrank ℝ E)) : ∃ C : ℝ,
            HasL2WeakJet V 0 (fun x ↦ inner ℝ (G i x) (stdOrthonormalBasis ℝ E k)) C :=
          zero_jet (((hG i).mono_measure hm).inner_const (stdOrthonormalBasis ℝ E k))
        obtain ⟨C₁, h₁⟩ := finite_common_bound hG₀ (fun _ _ _ hCD h ↦ h.mono hCD)
        exact ⟨max C₀ C₁, h₀.mono (le_max_left _ _), fun k ↦ (h₁ k).mono (le_max_right _ _)⟩
      · intro i C D hCD h
        exact ⟨h.1.mono hCD, fun k ↦ (h.2 k).mono hCD⟩
    | succ n ih =>
      intro t ht htR
      let s : ℝ := (t + R) / 2
      have hts : t < s := by dsimp only [s]; linarith
      have hsR : s < R := by dsimp only [s]; linarith
      have hs : 0 < s := ht.trans hts
      let W : TopologicalSpace.Opens E := ⟨Metric.ball a s, Metric.isOpen_ball⟩
      let V : TopologicalSpace.Opens E := ⟨Metric.ball a t, Metric.isOpen_ball⟩
      have hWU : (W : Set E) ⊆ (U : Set E) := Metric.ball_subset_ball hsR.le
      have hVU : (V : Set E) ⊆ (U : Set E) := Metric.ball_subset_ball htR.le
      have hKU : Metric.closedBall a s ⊆ (U : Set E) := Metric.closedBall_subset_ball hsR
      have hmW : volume.restrict (W : Set E) ≤ volume.restrict (U : Set E) :=
        Measure.restrict_mono hWU le_rfl
      have hmV : volume.restrict (V : Set E) ≤ volume.restrict (U : Set E) :=
        Measure.restrict_mono hVU le_rfl
      obtain ⟨D, hD⟩ := ih s hs hsR
      obtain ⟨M, hM, hAb⟩ := compact_derivative_bound hA (isCompact_closedBall a s) hKU (n + 2)
      obtain ⟨Q, _hQ, hgain⟩ := local_elliptic_source_weak_jet n (a := a) ht hts hc hM
      apply finite_common_bound
      · intro i
        obtain ⟨C, hsource⟩ := source_jet hF hB hZ hKU
          (fun j ↦ (hD j).1) (fun j k ↦ (hD j).2 k) i
        have huW := (hu i).mono_measure hmW
        have hGW := (hG i).mono_measure hmW
        have hhigh : HasL2WeakJet V (n + 2) (u i)
            (Q * (‖huW.toLp (u i)‖ + ‖hGW.toLp (G i)‖ + C)) := by
          apply hgain huW hGW hsource
          · exact fun v ↦ restrict_weak_identity v hWU (hgrad i v)
          · exact restrict_weak_equation hWU (hpde i)
          · exact hA.mono hWU
          · exact fun k hk x hx ↦ hAb k hk x (Metric.ball_subset_closedBall hx)
          · exact fun x hx ↦ hAc x (hWU hx)
        refine ⟨Q * (‖huW.toLp (u i)‖ + ‖hGW.toLp (G i)‖ + C), hhigh.down (by omega), ?_⟩
        intro k
        apply hhigh.weak_derivative (((hG i).mono_measure hmV).inner_const
          (stdOrthonormalBasis ℝ E k)) k
        exact restrict_weak_identity (stdOrthonormalBasis ℝ E k) hVU (hgrad i _)
      · intro i C D hCD h
        exact ⟨h.1.mono hCD, fun k ↦ (h.2 k).mono hCD⟩
  intro n
  obtain ⟨D, hD⟩ := hjoint n r hr hrR
  exact ⟨D, fun i ↦ (hD i).1⟩

end CriticalPoint
