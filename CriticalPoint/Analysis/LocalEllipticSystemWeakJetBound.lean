module

public import CriticalPoint.Analysis.LocalEllipticBootstrap
import CriticalPoint.Analysis.WeakL2JetProduct
import Mathlib.Tactic

/-!
# Uniform weak-jet bounds for finite scalar-principal elliptic systems

The original L2 scalar fields and weak gradients solve a coupled divergence-form
system on a ball. Uniform coercivity and bounds on the actual coefficient
operator-norm derivatives through order `n+2`, together with order-`n` L2 weak
jets of the original sources, give order-`n+2` jets on a smaller ball. A positive
constant is chosen before all coefficients, unknowns and source bounds. It
multiplies the sum of the original outer L2 norms plus the common source bound.
Neither the unknowns nor the sources are assumed smooth.

Induction on the source order uses a midpoint ball. The preceding estimate and
uniqueness of weak derivatives give jets of the original gradient components.
The genuine smooth-product rule and finite addition bound the literal coupled
source; the scalar quantitative elliptic theorem then gains two derivatives.
The base case uses only L2 norms. Restricting compact-test equations and L2 norms
keeps the estimates in terms of the original data. Cardinalities appear only
multiplicatively, so empty component families and zero-dimensional domains are
allowed.

This is the uniform local analytic estimate supporting the parameter regularity
in Uhlenbeck, pp.1063–1064 and 1067, used for the genericity input to Gu–Yau,
`critical-points.pdf`, Theorem 1.2. The actual manifold chart equations, metric
coefficient bounds and C-infinity metric topology remain in their geometric
consumers; this result uses native volume on a finite-dimensional real Hilbert
space and the production `HasL2WeakJet` throughout.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace CriticalPoint.UniformEllipticSystem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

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

private theorem zero_jet {U : TopologicalSpace.Opens E} {u : E → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) : HasL2WeakJet U 0 u ‖hu.toLp u‖ := by
  refine ⟨norm_nonneg _, hu, ?_⟩
  rw [Lp.norm_toLp, ENNReal.ofReal_toReal hu.eLpNorm_ne_top]

private theorem sum_jets {I : Type*} [Fintype I]
    {U : TopologicalSpace.Opens E} {n : ℕ} {u : I → E → ℝ} {C : ℝ}
    (hu : ∀ i, HasL2WeakJet U n (u i) C) :
    HasL2WeakJet U n (fun x ↦ ∑ i, u i x) ((Fintype.card I : ℝ) * C) := by
  classical
  have hs (s : Finset I) :
      HasL2WeakJet U n (fun x ↦ ∑ i ∈ s, u i x) ((s.card : ℝ) * C) := by
    induction s using Finset.induction_on with
    | empty => simpa using HasL2WeakJet.zero U n
    | @insert i s hi ih =>
      convert (hu i).add ih using 1 <;> simp [hi, add_mul, add_comm, Pi.add_def]
  simpa using hs Finset.univ

private theorem source_jet {I : Type*} [Fintype I]
    {U : TopologicalSpace.Opens E} {n : ℕ} {D T H : ℝ}
    {u F : I → E → ℝ} {G : I → E → E}
    {B : I → I → Fin (Module.finrank ℝ E) → E → ℝ} {Z : I → I → E → ℝ}
    (hD : 0 ≤ D) (hF : ∀ i, HasL2WeakJet U n (F i) H)
    (hB : ∀ i j k, ContDiffOn ℝ ∞ (B i j k) (U : Set E))
    (hZ : ∀ i j, ContDiffOn ℝ ∞ (Z i j) (U : Set E))
    (hBb : ∀ i j k, ∀ l ≤ n, ∀ x ∈ (U : Set E),
      ‖iteratedFDeriv ℝ l (B i j k) x‖ ≤ D)
    (hZb : ∀ i j, ∀ l ≤ n, ∀ x ∈ (U : Set E),
      ‖iteratedFDeriv ℝ l (Z i j) x‖ ≤ D)
    (hu : ∀ i, HasL2WeakJet U n (u i) T)
    (hG : ∀ i k, HasL2WeakJet U n
      (fun x ↦ inner ℝ (G i x) (stdOrthonormalBasis ℝ E k)) T) (i : I) :
    HasL2WeakJet U n
      (fun x ↦ F i x + ∑ j, ∑ k, B i j k x * inner ℝ (G j x) (stdOrthonormalBasis ℝ E k) +
        ∑ j, Z i j x * u j x)
      (H + (Fintype.card I : ℝ) * ((Module.finrank ℝ E : ℝ) + 1) * 2 ^ n * D * T) := by
  have h₁ := sum_jets fun j ↦ sum_jets fun k ↦
    (hG j k).smooth_mul_of_iteratedFDeriv (hB i j k) hD (hBb i j k)
  have h₂ := sum_jets fun j ↦
    (hu j).smooth_mul_of_iteratedFDeriv (hZ i j) hD (hZb i j)
  convert ((hF i).add h₁).add h₂ using 1
  simp only [Fintype.card_fin]
  ring

end CriticalPoint.UniformEllipticSystem

namespace CriticalPoint
open UniformEllipticSystem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform interior gain of two L2 weak derivatives for a finite coupled
scalar-principal system, with the constant before all coefficient and solution data. -/
theorem local_elliptic_system_weakJet_bound {I : Type*} [Fintype I] (n : ℕ)
    {a : E} {r R c D : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      let U : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
      let V : TopologicalSpace.Opens E := ⟨Metric.ball a r, Metric.isOpen_ball⟩
      ∀ {u F : I → E → ℝ} {G : I → E → E} {A : E → E →L[ℝ] E}
        {B : I → I → Fin (Module.finrank ℝ E) → E → ℝ} {Z : I → I → E → ℝ}
        {H : ℝ} (hu : ∀ i, MemLp (u i) 2 (volume.restrict U))
        (hG : ∀ i, MemLp (G i) 2 (volume.restrict U)),
        0 ≤ H → (∀ i, HasL2WeakJet U n (F i) H) →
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
        (∀ i j k, ContDiffOn ℝ ∞ (B i j k) (U : Set E)) →
        (∀ i j, ContDiffOn ℝ ∞ (Z i j) (U : Set E)) →
        (∀ l ≤ n + 2, ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ l A x‖ ≤ D) →
        (∀ i j k, ∀ l ≤ n + 2, ∀ x ∈ (U : Set E),
          ‖iteratedFDeriv ℝ l (B i j k) x‖ ≤ D) →
        (∀ i j, ∀ l ≤ n + 2, ∀ x ∈ (U : Set E),
          ‖iteratedFDeriv ℝ l (Z i j) x‖ ≤ D) →
        (∀ x ∈ (U : Set E), ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) →
        ∀ i, HasL2WeakJet V (n + 2) (u i)
          (C * ((∑ j, (‖(hu j).toLp (u j)‖ + ‖(hG j).toLp (G j)‖)) + H)) := by
  classical
  induction n generalizing r R with
  | zero =>
    obtain ⟨Q, hQ, hgain⟩ := local_elliptic_source_weak_jet 0 (a := a) hr hrR hc hD
    let K : ℝ := (Fintype.card I : ℝ) * ((Module.finrank ℝ E : ℝ) + 1) * 2 ^ 0 * D
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    refine ⟨Q * (2 + K), by positivity, ?_⟩
    dsimp only
    intro u F G A B Z H hu hG hH hF hgrad hpde hA hB hZ hAb hBb hZb hAc
    let U : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
    let S : ℝ := (∑ j, (‖(hu j).toLp (u j)‖ + ‖(hG j).toLp (G j)‖)) + H
    have hsum : 0 ≤ ∑ j, (‖(hu j).toLp (u j)‖ + ‖(hG j).toLp (G j)‖) :=
      Finset.sum_nonneg (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hHS : H ≤ S := by dsimp only [S]; linarith
    have hiS (i : I) : ‖(hu i).toLp (u i)‖ + ‖(hG i).toLp (G i)‖ ≤ S := by
      have hi := Finset.single_le_sum
        (f := fun j ↦ ‖(hu j).toLp (u j)‖ + ‖(hG j).toLp (G j)‖)
        (fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
      dsimp only [S]
      linarith
    have hujet (i : I) : HasL2WeakJet U 0 (u i) S :=
      (zero_jet (hu i)).mono (by linarith [hiS i, norm_nonneg ((hG i).toLp (G i))])
    have hGjet (i : I) (k : Fin (Module.finrank ℝ E)) :
        HasL2WeakJet U 0 (fun x ↦ inner ℝ (G i x) (stdOrthonormalBasis ℝ E k)) S := by
      apply (zero_jet ((hG i).inner_const (stdOrthonormalBasis ℝ E k))).mono
      exact (norm_toLp_inner_basis_le (hG i) k).trans
        (by linarith [hiS i, norm_nonneg ((hu i).toLp (u i))])
    intro i
    have hsource := source_jet hD hF hB hZ
      (fun i j k l hl ↦ hBb i j k l (by omega))
      (fun i j l hl ↦ hZb i j l (by omega)) hujet hGjet i
    have hj := hgain (hu i) (hG i) hsource (hgrad i) (hpde i) hA hAb hAc
    apply hj.mono
    change Q * (‖(hu i).toLp (u i)‖ + ‖(hG i).toLp (G i)‖ + (H + K * S)) ≤
      Q * (2 + K) * S
    calc
      _ ≤ Q * (S + (S + K * S)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hiS i) (add_le_add hHS le_rfl)) hQ.le
      _ = _ := by ring
  | succ n ih =>
    let s : ℝ := (r + R) / 2
    have hrs : r < s := by dsimp only [s]; linarith
    have hsR : s < R := by dsimp only [s]; linarith
    have hs : 0 < s := hr.trans hrs
    obtain ⟨C₁, hC₁, hprev⟩ := ih hs hsR
    obtain ⟨Q, hQ, hgain⟩ := local_elliptic_source_weak_jet (n + 1) (a := a) hr hrs hc hD
    let K : ℝ := (Fintype.card I : ℝ) * ((Module.finrank ℝ E : ℝ) + 1) * 2 ^ (n + 1) * D
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    refine ⟨Q * (2 + K * C₁), by positivity, ?_⟩
    dsimp only
    intro u F G A B Z H hu hG hH hF hgrad hpde hA hB hZ hAb hBb hZb hAc
    let U : TopologicalSpace.Opens E := ⟨Metric.ball a R, Metric.isOpen_ball⟩
    let W : TopologicalSpace.Opens E := ⟨Metric.ball a s, Metric.isOpen_ball⟩
    have hWU : (W : Set E) ⊆ (U : Set E) := Metric.ball_subset_ball hsR.le
    have hm : volume.restrict (W : Set E) ≤ volume.restrict (U : Set E) :=
      Measure.restrict_mono hWU le_rfl
    have huW (i : I) := (hu i).mono_measure hm
    have hGW (i : I) := (hG i).mono_measure hm
    let S : ℝ := (∑ j, (‖(hu j).toLp (u j)‖ + ‖(hG j).toLp (G j)‖)) + H
    have hsum : 0 ≤ ∑ j, (‖(hu j).toLp (u j)‖ + ‖(hG j).toLp (G j)‖) :=
      Finset.sum_nonneg (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hHS : H ≤ S := by dsimp only [S]; linarith
    have hiS (i : I) : ‖(huW i).toLp (u i)‖ + ‖(hGW i).toLp (G i)‖ ≤ S := by
      have hi := Finset.single_le_sum
        (f := fun j ↦ ‖(hu j).toLp (u j)‖ + ‖(hG j).toLp (G j)‖)
        (fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
      have hu_le := norm_toLp_restrict_le (hu i) hWU
      have hG_le := norm_toLp_restrict_le (hG i) hWU
      dsimp only [S]
      linarith
    have hj (i : I) : HasL2WeakJet W (n + 2) (u i) (C₁ * S) :=
      hprev hu hG hH (fun i ↦ (hF i).down (by omega)) hgrad hpde hA hB hZ
        (fun l hl ↦ hAb l (by omega))
        (fun i j k l hl ↦ hBb i j k l (by omega))
        (fun i j l hl ↦ hZb i j l (by omega)) hAc i
    have hgradW (i : I) (v : E) := restrict_weak_identity v hWU (hgrad i v)
    have hGjet (i : I) (k : Fin (Module.finrank ℝ E)) :
        HasL2WeakJet W (n + 1)
          (fun x ↦ inner ℝ (G i x) (stdOrthonormalBasis ℝ E k)) (C₁ * S) :=
      (hj i).weak_derivative ((hGW i).inner_const (stdOrthonormalBasis ℝ E k)) k (hgradW i _)
    intro i
    have hsource := source_jet hD (fun j ↦ (hF j).restrict hWU)
      (fun i j k ↦ (hB i j k).mono hWU) (fun i j ↦ (hZ i j).mono hWU)
      (fun i j k l hl x hx ↦ hBb i j k l (by omega) x (hWU hx))
      (fun i j l hl x hx ↦ hZb i j l (by omega) x (hWU hx))
      (fun j ↦ (hj j).down (by omega)) hGjet i
    have hhigh := hgain (huW i) (hGW i) hsource (hgradW i)
      (restrict_weak_equation hWU (hpde i)) (hA.mono hWU)
      (fun l hl x hx ↦ hAb l hl x (hWU hx)) (fun x hx ↦ hAc x (hWU hx))
    apply hhigh.mono
    change Q * (‖(huW i).toLp (u i)‖ + ‖(hGW i).toLp (G i)‖ + (H + K * (C₁ * S))) ≤
      Q * (2 + K * C₁) * S
    calc
      _ ≤ Q * (S + (S + K * (C₁ * S))) :=
        mul_le_mul_of_nonneg_left (add_le_add (hiS i) (add_le_add hHS le_rfl)) hQ.le
      _ = _ := by ring

end CriticalPoint
