module

public import CriticalPoint.Analysis.WeakL2Jet
import CriticalPoint.Analysis.PlanarWeakJetFirstJet
import CriticalPoint.Analysis.WeakL2JetProduct
import CriticalPoint.Analysis.BallAveragePointBound
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Uniform local C³ bounds from genuine order-six weak jets

A real scalar smooth on a planar ball, with its actual order-six `HasL2WeakJet`
bounded by `B` for planar volume, has all native iterated Fréchet derivative
operator norms through order three bounded by `C * B` on any smaller closed
ball. The positive constant depends only on the two balls and is chosen before
the scalar and `B`. No classical derivative bounds are assumed.

Fix a smooth cutoff equal to one near the smaller closed ball. Compactness
bounds its derivatives through order six by a common `M`; the quantitative
weak product rule gives the cutoff scalar a genuine jet bounded by `64 * M * B`.
The compact smooth product is a Schwartz function. Integration by parts and
uniqueness of weak derivatives identify its successive basis derivatives with
the weak-jet children, preserving the bound. The planar weak-jet first-derivative
estimate applies after up to two such derivatives. Orthonormal basis expansion
and the native currying isometries bound each multilinear operator norm by
`2 ^ k` times the common basis-component bound. Finally, L²-to-L¹ comparison on
a fixed unit ball and the ball-average Lipschitz estimate control the scalar
value; neighborhood equality transfers every derivative back to the original
scalar on the smaller closed ball.

This quantitative interior Sobolev estimate supplies the C³ input to local C²
convergence of uniformly bounded weak jets. It supports the smooth elliptic
regularity and parameter continuity used in Uhlenbeck, *Generic Properties of
Eigenfunctions*, pp. 1063–1064 and 1067, and hence the genericity argument in
Gu–Yau, `critical-points.pdf`, Theorem 1.2. The measure, derivatives and norms
throughout are the actual planar ones.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped SchwartzMap LineDeriv ContDiff Topology
namespace CriticalPoint

private theorem planar_linear_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℂ →L[ℝ] F) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i, ‖L (stdOrthonormalBasis ℝ ℂ i)‖ ≤ M) : ‖L‖ ≤ 2 * M := by
  let b := stdOrthonormalBasis ℝ ℂ
  apply L.opNorm_le_bound (by positivity)
  intro v
  calc
    ‖L v‖ = ‖∑ i, inner ℝ (b i) v • L (b i)‖ := by
      conv_lhs => rw [← b.sum_repr' v]
      simp only [map_sum, map_smul]
    _ ≤ ∑ i, ‖inner ℝ (b i) v • L (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (Module.finrank ℝ ℂ), ‖v‖ * M := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      apply mul_le_mul _ (hb i) (norm_nonneg _) (norm_nonneg _)
      simpa only [b.norm_eq_one, one_mul] using norm_inner_le_norm (𝕜 := ℝ) (b i) v
    _ = (2 * M) * ‖v‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Complex.finrank_real_complex, nsmul_eq_mul, Nat.cast_ofNat]
      ring

private theorem planar_multilinear_norm_le {k : ℕ}
    (A : ℂ [×k]→L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ σ : Fin k → Fin (Module.finrank ℝ ℂ),
      ‖A (fun j ↦ stdOrthonormalBasis ℝ ℂ (σ j))‖ ≤ M) :
    ‖A‖ ≤ 2 ^ k * M := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    apply ContinuousMultilinearMap.opNorm_le_bound hM
    intro m
    have he : m = (fun j : Fin 0 ↦ stdOrthonormalBasis ℝ ℂ (Fin.elim0 j)) :=
      funext fun j ↦ Fin.elim0 j
    simpa only [he, Finset.prod_empty, Finset.univ_eq_empty, mul_one] using
      hb (fun j ↦ Fin.elim0 j)
  | succ k ih =>
    rw [← A.curryLeft_norm]
    have h := planar_linear_norm_le A.curryLeft (M := 2 ^ k * M) (by positivity) ?_
    · exact h.trans_eq (by rw [pow_succ]; ring)
    · intro i
      apply ih (A.curryLeft (stdOrthonormalBasis ℝ ℂ i))
      intro σ
      have hσ := hb (Fin.cons i σ)
      change ‖A ((stdOrthonormalBasis ℝ ℂ) ∘ Fin.cons i σ)‖ ≤ M at hσ
      rw [Fin.comp_cons] at hσ
      exact hσ

private theorem schwartz_directional_weak {U : TopologicalSpace.Opens ℂ}
    (φ : 𝓢(ℂ, ℝ)) (v : ℂ) (ψ : TestFunction U ℝ ⊤) :
    (∫ x in U, φ x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
      -(∫ x in U, (∂_{v} φ) x * ψ x) := by
  let ψs : 𝓢(ℂ, ℝ) := ψ.hasCompactSupport.toSchwartzMap ψ.contDiff
  have hfull := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
    (μ := (volume : Measure ℂ)) φ ψs v
  have hL : (∫ x in U, φ x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
      ∫ x, φ x * fderiv ℝ (ψ : ℂ → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (ψ.tsupport_subset h))]
    simp only [zero_apply, mul_zero]
  have hR : (∫ x in U, (∂_{v} φ) x * ψ x) = ∫ x, (∂_{v} φ) x * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
  rw [hL, hR]
  have he : (ψs : ℂ → ℝ) = (ψ : ℂ → ℝ) := rfl
  simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, he] using hfull

private theorem schwartz_derivative_jet {U : TopologicalSpace.Opens ℂ}
    {φ : 𝓢(ℂ, ℝ)} {n : ℕ} {B : ℝ} (hj : HasL2WeakJet U (n + 1) φ B)
    (i : Fin (Module.finrank ℝ ℂ)) :
    HasL2WeakJet U n (∂_{stdOrthonormalBasis ℝ ℂ i} φ : 𝓢(ℂ, ℝ)) B := by
  apply hj.weak_derivative
    (((∂_{stdOrthonormalBasis ℝ ℂ i} φ : 𝓢(ℂ, ℝ)).memLp 2 volume).mono_measure
      Measure.restrict_le_self) i
  intro ψ
  exact schwartz_directional_weak φ (stdOrthonormalBasis ℝ ℂ i) ψ

private theorem schwartz_iterated_derivative_jet {U : TopologicalSpace.Opens ℂ}
    {φ : 𝓢(ℂ, ℝ)} {n k : ℕ} {B : ℝ} (hj : HasL2WeakJet U n φ B) (hk : k ≤ n)
    (σ : Fin k → Fin (Module.finrank ℝ ℂ)) :
    HasL2WeakJet U (n - k) (∂^{fun j ↦ stdOrthonormalBasis ℝ ℂ (σ j)} φ : 𝓢(ℂ, ℝ)) B := by
  induction k with
  | zero => simpa only [LineDeriv.iteratedLineDerivOp_fin_zero, Nat.sub_zero] using hj
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    have h := ih (by omega) (Fin.tail σ)
    have he : n - k = (n - (k + 1)) + 1 := by omega
    rw [he] at h
    exact schwartz_derivative_jet h (σ 0)

private theorem schwartz_iterated_derivative_support (φ : 𝓢(ℂ, ℝ)) {k : ℕ}
    (v : Fin k → ℂ) :
    tsupport (∂^{v} φ : 𝓢(ℂ, ℝ)) ⊆ tsupport (φ : ℂ → ℝ) := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    exact (SchwartzMap.tsupport_lineDerivOp_subset _ _).trans (ih (Fin.tail v))

private theorem schwartz_positive_derivatives_bound
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ U : TopologicalSpace.Opens ℂ, ∀ φ : 𝓢(ℂ, ℝ), ∀ B : ℝ,
      HasL2WeakJet U 4 φ B → tsupport (φ : ℂ → ℝ) ⊆ (U : Set ℂ) →
      ∀ x : ℂ, ‖fderiv ℝ (φ : ℂ → ℝ) x‖ ≤ C * B)
    {U : TopologicalSpace.Opens ℂ} {φ : 𝓢(ℂ, ℝ)} {B : ℝ}
    (hj : HasL2WeakJet U 6 φ B) (hs : tsupport (φ : ℂ → ℝ) ⊆ (U : Set ℂ))
    {k : ℕ} (hk : k ≤ 2) (x : ℂ) :
    ‖iteratedFDeriv ℝ (k + 1) (φ : ℂ → ℝ) x‖ ≤ 2 ^ (k + 1) * (C * B) := by
  apply planar_multilinear_norm_le _ (mul_nonneg hC.le hj.nonneg)
  intro σ
  let v : Fin k → ℂ := fun j ↦ stdOrthonormalBasis ℝ ℂ (σ j.succ)
  let ψ : 𝓢(ℂ, ℝ) := ∂^{v} φ
  have hψ : HasL2WeakJet U 4 ψ B :=
    (schwartz_iterated_derivative_jet hj (by omega : k ≤ 6) (Fin.tail σ)).down (by omega)
  have hsψ : tsupport (ψ : ℂ → ℝ) ⊆ (U : Set ℂ) :=
    (schwartz_iterated_derivative_support φ v).trans hs
  rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,
    LineDeriv.iteratedLineDerivOp_succ_left, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h := (fderiv ℝ (ψ : ℂ → ℝ) x).le_opNorm (stdOrthonormalBasis ℝ ℂ (σ 0))
  rw [(stdOrthonormalBasis ℝ ℂ).norm_eq_one, mul_one] at h
  exact h.trans (hbound U ψ B hψ hsψ x)

private theorem schwartz_L2_norm_le {U : TopologicalSpace.Opens ℂ}
    {φ : 𝓢(ℂ, ℝ)} {n : ℕ} {B : ℝ} (hj : HasL2WeakJet U n φ B)
    (hs : tsupport (φ : ℂ → ℝ) ⊆ (U : Set ℂ)) :
    eLpNorm (φ : ℂ → ℝ) 2 volume ≤ ENNReal.ofReal B := by
  have hn := hj.norm_le
  rw [eLpNorm_restrict_eq_of_support_subset φ.continuous.aestronglyMeasurable
    ((subset_tsupport (φ : ℂ → ℝ)).trans hs)] at hn
  exact hn

private theorem schwartz_ball_L1_bound (φ : 𝓢(ℂ, ℝ)) (a : ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hb : eLpNorm (φ : ℂ → ℝ) 2 volume ≤ ENNReal.ofReal B) :
    (∫ y in ball a 1, ‖φ y‖) ≤
      B * (volume (ball a 1) ^ (1 / 2 : ℝ)).toReal := by
  have hm : AEStronglyMeasurable (φ : ℂ → ℝ) (volume.restrict (ball a 1)) :=
    φ.continuous.aestronglyMeasurable.restrict
  have h2 : eLpNorm (φ : ℂ → ℝ) 2 (volume.restrict (ball a 1)) ≤ ENNReal.ofReal B :=
    (eLpNorm_mono_measure (f := (φ : ℂ → ℝ)) Measure.restrict_le_self).trans hb
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ENNReal) ≤ 2) hm
  have he : eLpNorm (φ : ℂ → ℝ) 1 (volume.restrict (ball a 1)) ≤
      ENNReal.ofReal B * volume (ball a 1) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ eLpNorm (φ : ℂ → ℝ) 2 (volume.restrict (ball a 1)) *
          volume (ball a 1) ^ (1 / 2 : ℝ) := by
        convert h1 using 1
        norm_num
      _ ≤ _ := by gcongr
  have ht : ENNReal.ofReal B * volume (ball a 1) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_ne_top)
  have h := ENNReal.toReal_mono ht he
  rw [eLpNorm_one_eq_lintegral_enorm hm, ← integral_norm_eq_lintegral_enorm hm,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at h
  exact h

private theorem schwartz_value_bound (a : ℂ) {s C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (φ : 𝓢(ℂ, ℝ))
    (hD : ∀ x, ‖fderiv ℝ (φ : ℂ → ℝ) x‖ ≤ C * B)
    (hL2 : eLpNorm (φ : ℂ → ℝ) 2 volume ≤ ENNReal.ofReal B)
    (x : ℂ) (hx : x ∈ closedBall a s) :
    ‖φ x‖ ≤ ((volume (ball a 1) ^ (1 / 2 : ℝ)).toReal / volume.real (ball a 1) +
      C * (1 + s)) * B := by
  let L : NNReal := ⟨C * B, mul_nonneg hC hB⟩
  have hLip : LipschitzWith L (φ : ℂ → ℝ) :=
    lipschitzWith_of_nnnorm_fderiv_le φ.differentiable hD
  let weakJetBallFinite : IsFiniteMeasure (volume.restrict (ball a 1)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hint : IntegrableOn (φ : ℂ → ℝ) (ball a 1) volume :=
    ((φ.memLp 2 volume).mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have ha := norm_center_le_average_norm_add_of_lipschitzOnWith
    (by norm_num : (0 : ℝ) < 1) hint hLip.lipschitzOnWith
  have hi := schwartz_ball_L1_bound φ a hB hL2
  have hav : ‖φ a‖ ≤ B * (volume (ball a 1) ^ (1 / 2 : ℝ)).toReal /
      volume.real (ball a 1) + C * B := by
    exact ha.trans (by
      change _ + (C * B) * 1 ≤ _
      rw [mul_one]
      exact add_le_add
        (div_le_div_of_nonneg_right hi (show 0 ≤ volume.real (ball a 1) from measureReal_nonneg)) le_rfl)
  have hdist : ‖x - a‖ ≤ s := by simpa only [mem_closedBall, dist_eq_norm] using hx
  have hxa : ‖φ x - φ a‖ ≤ C * B * s :=
    (hLip.norm_sub_le x a).trans (mul_le_mul_of_nonneg_left hdist (mul_nonneg hC hB))
  calc
    ‖φ x‖ ≤ ‖φ x - φ a‖ + ‖φ a‖ := norm_le_norm_sub_add _ _
    _ ≤ C * B * s + (B * (volume (ball a 1) ^ (1 / 2 : ℝ)).toReal /
        volume.real (ball a 1) + C * B) := add_le_add hxa hav
    _ = _ := by ring

private theorem fixed_cutoff_jet_bound {a : ℂ} (η : ContDiffBump a) :
    ∃ M : ℝ, 0 < M ∧ ∀ k ≤ 6, ∀ x : ℂ, ‖iteratedFDeriv ℝ k (η : ℂ → ℝ) x‖ ≤ M := by
  classical
  have hb (k : Fin 7) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℂ,
      ‖iteratedFDeriv ℝ k.val (η : ℂ → ℝ) x‖ ≤ B := by
    have hc : Continuous (fun x : ℂ ↦ ‖iteratedFDeriv ℝ k.val (η : ℂ → ℝ) x‖) :=
      (show ContDiff ℝ (k.val : WithTop ℕ∞) (η : ℂ → ℝ) from η.contDiff).continuous_iteratedFDeriv'.norm
    have ht : HasCompactSupport (fun x : ℂ ↦ ‖iteratedFDeriv ℝ k.val (η : ℂ → ℝ) x‖) :=
      (η.hasCompactSupport.iteratedFDeriv k.val).norm
    obtain ⟨x, hx⟩ := hc.exists_forall_ge_of_hasCompactSupport ht
    exact ⟨‖iteratedFDeriv ℝ k.val (η : ℂ → ℝ) x‖, norm_nonneg _, hx⟩
  choose B hB hbound using hb
  have hsum : 0 ≤ ∑ k, B k := Finset.sum_nonneg fun k _ ↦ hB k
  refine ⟨1 + ∑ k, B k, by linarith, ?_⟩
  intro k hk x
  let i : Fin 7 := ⟨k, by omega⟩
  exact (hbound i x).trans ((Finset.single_le_sum (fun j _ ↦ hB j) (Finset.mem_univ i)).trans
    (by linarith))

/-- A smooth scalar with a genuine order-six L² weak jet has a uniform local
C³ bound in the native iterated Fréchet derivative operator norms. The constant
is chosen before the scalar and its weak-jet bound. -/
theorem exists_local_C3_bound_of_hasL2WeakJet_six
    (a : ℂ) (R s : ℝ) (hs : 0 < s) (hsR : s < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℂ → ℝ) (B : ℝ),
      ContDiffOn ℝ ∞ u (ball a R) →
      HasL2WeakJet ⟨ball a R, isOpen_ball⟩ 6 u B →
      ∀ k ≤ 3, ∀ x ∈ closedBall a s, ‖iteratedFDeriv ℝ k u x‖ ≤ C * B := by
  let η : ContDiffBump a := ⟨(s + R) / 2, (s + 3 * R) / 4, by linarith, by linarith⟩
  have hηU : tsupport (η : ℂ → ℝ) ⊆ ball a R := by
    rw [η.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [η]; linarith)
  have hsη : s < η.rIn := by dsimp [η]; linarith
  obtain ⟨M, hM, hMb⟩ := fixed_cutoff_jet_bound η
  obtain ⟨D, hD, hDb⟩ := exists_planar_real_weak_jet_first_jet_bound
  let A : ℝ := (volume (ball a 1) ^ (1 / 2 : ℝ)).toReal / volume.real (ball a 1)
  have hA : 0 ≤ A := div_nonneg ENNReal.toReal_nonneg measureReal_nonneg
  let K : ℝ := A + D * (1 + s) + 8 * D
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K * (64 * M), mul_pos hK (by positivity), ?_⟩
  intro u B hu hj
  let φ : ℂ → ℝ := fun x ↦ η x * u x
  have hφ : ContDiff ℝ ∞ φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport (η : ℂ → ℝ)
    · exact η.contDiff.contDiffAt.mul
        ((hu x (hηU hx)).contDiffAt (isOpen_ball.mem_nhds (hηU hx)))
    · have hzero : φ =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
        (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy ↦ by
          simp only [φ, hy, Pi.zero_apply, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hφc : HasCompactSupport φ := η.hasCompactSupport.mul_right
  let φs : 𝓢(ℂ, ℝ) := hφc.toSchwartzMap hφ
  have hφj : HasL2WeakJet ⟨ball a R, isOpen_ball⟩ 6 φs (64 * M * B) := by
    have hp := hj.smooth_mul_of_iteratedFDeriv (c := (η : ℂ → ℝ))
      η.contDiff.contDiffOn hM.le (fun k hk x _ ↦ hMb k hk x)
    change HasL2WeakJet ⟨ball a R, isOpen_ball⟩ 6 ((η : ℂ → ℝ) * u) _
    simpa only [show (2 : ℝ) ^ 6 = 64 by norm_num] using hp
  have hφs : tsupport (φs : ℂ → ℝ) ⊆ ball a R :=
    (tsupport_mul_subset_left (f := (η : ℂ → ℝ)) (g := u)).trans hηU
  have hφD := hDb _ φs (64 * M * B) (hφj.down (by norm_num : 4 ≤ 6)) hφs
  have hφL2 := schwartz_L2_norm_le hφj hφs
  intro k hk x hx
  have he : φ =ᶠ[𝓝 x] u := by
    have hxη : x ∈ ball a η.rIn := (closedBall_subset_ball hsη) hx
    filter_upwards [isOpen_ball.mem_nhds hxη] with y hy
    simp only [φ, η.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  have heD : iteratedFDeriv ℝ k (φs : ℂ → ℝ) x = iteratedFDeriv ℝ k u x :=
    (he.iteratedFDeriv ℝ k).eq_of_nhds
  rw [← heD]
  have hKbound : ‖iteratedFDeriv ℝ k (φs : ℂ → ℝ) x‖ ≤ K * (64 * M * B) := by
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (schwartz_value_bound a hD.le hφj.nonneg φs hφD hφL2 x hx).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [K, A]; linarith) hφj.nonneg)
    | succ k =>
      have h := schwartz_positive_derivatives_bound hD hDb hφj hφs (by omega : k ≤ 2) x
      have hp : (2 : ℝ) ^ (k + 1) ≤ 8 := by
        have hk2 : k ≤ 2 := by omega
        interval_cases k <;> norm_num
      calc
        _ ≤ 2 ^ (k + 1) * (D * (64 * M * B)) := h
        _ ≤ 8 * (D * (64 * M * B)) :=
          mul_le_mul_of_nonneg_right hp (mul_nonneg hD.le hφj.nonneg)
        _ ≤ K * (64 * M * B) := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ hφj.nonneg
          dsimp only [K]
          have : 0 ≤ D * (1 + s) := by positivity
          linarith
  exact hKbound.trans_eq (by ring)

end CriticalPoint
