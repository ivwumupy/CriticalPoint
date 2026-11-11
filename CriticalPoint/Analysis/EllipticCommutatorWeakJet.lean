module

public import CriticalPoint.Analysis.WeakL2JetProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# Quantitative weak jets of the literal elliptic commutator source

For a smooth operator coefficient A on an open subset U of a finite-dimensional
real Hilbert space, assume its actual native iterated Frechet derivatives through
order n+2 have norm at most a nonnegative M. If every original scalar component
of G and matrix entry of H has a genuine order-n L2 weak jet with common bound C,
and the original source derivative fv has such a jet with bound F, then the
literal differentiated elliptic source

  fv + sum_k <D(D_i A)[e_k] G + D_i A (H e_k), e_k>

has an actual order-n L2 weak jet with bound
F + (dim E)^2 * 2^(n+1) * M * C. Here e_i are the standard real orthonormal basis
vectors and all weak identities use the original canonical volume and native
smooth compact scalar tests on U. No PDE, smoothness of G/H, already-closed
commutator jet, or recursively supplied coefficient derivative bound is assumed.
In particular H is the given original operator field, without a symmetry premise.

The proof contracts native iterated derivatives with unit basis vectors, lowering
the available order twice, and contracts operator values with unit scalar matrix
projections. Each scalar coefficient retains bound M. Expand the given G/H in
the same finite orthonormal basis, obtaining two scalar products for each of
(dim E)^2 entries. The proved quantitative smooth weak-jet product rule bounds
each product by 2^n M C; finite jet addition gives the claimed constant. This
also covers the zero-dimensional case without division or positivity of dim E.

This is a pure coefficient/weak-jet closure prerequisite for repeated use of the
genuine differentiated elliptic weak equation. It is not an elliptic regularity
or jet-existence theorem. Source: standard commutator bookkeeping in local
elliptic bootstrapping behind Gu–Yau, `critical-points.pdf`, Theorem 1.2.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace CriticalPoint.EllipticCommutatorWeakJet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem directional_native_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens E} {f : E → F} {n : ℕ} {M : ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E))
    (hb : ∀ k ≤ n + 1, ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ k f x‖ ≤ M)
    (i : Fin (Module.finrank ℝ E)) :
    ∀ k ≤ n, ∀ x ∈ (U : Set E),
      ‖iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ f y (stdOrthonormalBasis ℝ E i)) x‖ ≤ M := by
  intro k hk x hx
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) (U : Set E) :=
    hf.fderiv_of_isOpen U.isOpen (by simp)
  calc
    _ ≤ ‖stdOrthonormalBasis ℝ E i‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖ :=
      norm_iteratedFDeriv_clm_apply_const (hdf.contDiffAt (U.isOpen.mem_nhds hx)) (by simp)
    _ = ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
      rw [(stdOrthonormalBasis ℝ E).norm_eq_one, one_mul, norm_iteratedFDeriv_fderiv]
    _ ≤ M := hb (k + 1) (by omega) x hx

omit [MeasurableSpace E] [BorelSpace E] in
private theorem scalar_entry_native_bound
    {U : TopologicalSpace.Opens E} {B : E → E →L[ℝ] E} {n : ℕ} {M : ℝ}
    (hB : ContDiffOn ℝ ∞ B (U : Set E))
    (hb : ∀ k ≤ n, ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ k B x‖ ≤ M)
    (i j : Fin (Module.finrank ℝ E)) :
    ∀ k ≤ n, ∀ x ∈ (U : Set E),
      ‖iteratedFDeriv ℝ k
        (fun y ↦ inner ℝ (B y (stdOrthonormalBasis ℝ E i)) (stdOrthonormalBasis ℝ E j)) x‖ ≤ M := by
  intro k hk x hx
  let b := stdOrthonormalBasis ℝ E
  have hm : ContDiffOn ℝ ∞ (fun y ↦ B y (b i)) (U : Set E) :=
    hB.clm_apply contDiffOn_const
  have hinner := (innerSL ℝ (b j)).norm_iteratedFDeriv_comp_left
    (hm.contDiffAt (U.isOpen.mem_nhds hx)) (n := k) (by simp)
  have happly := norm_iteratedFDeriv_clm_apply_const
    (hB.contDiffAt (U.isOpen.mem_nhds hx)) (n := k) (c := b i) (by simp)
  have hn : ‖innerSL ℝ (b j)‖ = 1 := by simp [b]
  calc
    _ = ‖iteratedFDeriv ℝ k ((innerSL ℝ (b j)) ∘ (fun y ↦ B y (b i))) x‖ := by
      congr 2
      funext y
      exact real_inner_comm _ _
    _ ≤ 1 * ‖iteratedFDeriv ℝ k (fun y ↦ B y (b i)) x‖ := by simpa only [hn] using hinner
    _ ≤ 1 * (1 * ‖iteratedFDeriv ℝ k B x‖) := by
      gcongr
      simpa only [show ‖b i‖ = 1 from (stdOrthonormalBasis ℝ E).norm_eq_one i] using happly
    _ ≤ M := by simpa only [one_mul] using hb k hk x hx

private theorem weakJet_sum {I : Type*} [Fintype I]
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

end CriticalPoint.EllipticCommutatorWeakJet

namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual literal differentiated source has genuine bounded L2 weak jets,
with the same scalar fields and native coefficient derivatives as the elliptic
weak equation. Its explicit bound is independent of the original functions. -/
public theorem hasL2WeakJet_elliptic_commutator_source
    {U : TopologicalSpace.Opens E} {n : ℕ} {A : E → E →L[ℝ] E}
    {G : E → E} {H : E → E →L[ℝ] E} {fv : E → ℝ} {M C F : ℝ}
    (hA : ContDiffOn ℝ ∞ A (U : Set E)) (hM : 0 ≤ M)
    (hAderiv : ∀ k ≤ n + 2, ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ k A x‖ ≤ M)
    (hGjet : ∀ j, HasL2WeakJet U n (fun x ↦ inner ℝ (G x) (stdOrthonormalBasis ℝ E j)) C)
    (hHjet : ∀ j k, HasL2WeakJet U n
      (fun x ↦ inner ℝ (H x (stdOrthonormalBasis ℝ E k)) (stdOrthonormalBasis ℝ E j)) C)
    (hfvjet : HasL2WeakJet U n fv F) (i : Fin (Module.finrank ℝ E)) :
    HasL2WeakJet U n
      (fun x ↦ fv x + ∑ k, inner ℝ
        (fderiv ℝ (fun y ↦ fderiv ℝ A y (stdOrthonormalBasis ℝ E i)) x
            (stdOrthonormalBasis ℝ E k) (G x) +
          fderiv ℝ A x (stdOrthonormalBasis ℝ E i) (H x (stdOrthonormalBasis ℝ E k)))
        (stdOrthonormalBasis ℝ E k))
      (F + (Module.finrank ℝ E : ℝ) ^ 2 * 2 ^ (n + 1) * M * C) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let B := fun x ↦ fderiv ℝ A x (b i)
  let D := fun k x ↦ fderiv ℝ B x (b k)
  have hB : ContDiffOn ℝ ∞ B (U : Set E) :=
    (hA.fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const
  have hbB : ∀ r ≤ n + 1, ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ r B x‖ ≤ M := by
    apply EllipticCommutatorWeakJet.directional_native_bound hA _ i
    simpa only [Nat.add_assoc] using hAderiv
  have hD (k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (D k) (U : Set E) :=
    (hB.fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const
  have hbD (k : Fin (Module.finrank ℝ E)) :
      ∀ r ≤ n, ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ r (D k) x‖ ≤ M :=
    EllipticCommutatorWeakJet.directional_native_bound hB hbB k
  let a := fun k j x ↦ inner ℝ (D k x (b j)) (b k)
  let c := fun k j x ↦ inner ℝ (B x (b j)) (b k)
  have ha (k j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (a k j) (U : Set E) :=
    ((hD k).clm_apply contDiffOn_const).inner ℝ contDiffOn_const
  have hc (k j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (c k j) (U : Set E) :=
    (hB.clm_apply contDiffOn_const).inner ℝ contDiffOn_const
  have hba (k j : Fin (Module.finrank ℝ E)) :
      ∀ r ≤ n, ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ r (a k j) x‖ ≤ M :=
    EllipticCommutatorWeakJet.scalar_entry_native_bound (hD k) (hbD k) j k
  have hbc (k j : Fin (Module.finrank ℝ E)) :
      ∀ r ≤ n, ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ r (c k j) x‖ ≤ M :=
    EllipticCommutatorWeakJet.scalar_entry_native_bound hB
      (fun r hr ↦ hbB r (by omega)) j k
  let t := fun k j x ↦ a k j x * inner ℝ (G x) (b j) +
    c k j x * inner ℝ (H x (b k)) (b j)
  have ht (k j : Fin (Module.finrank ℝ E)) :
      HasL2WeakJet U n (t k j) (2 ^ (n + 1) * M * C) := by
    have h₁ := (hGjet j).smooth_mul_of_iteratedFDeriv (ha k j) hM (hba k j)
    have h₂ := (hHjet j k).smooth_mul_of_iteratedFDeriv (hc k j) hM (hbc k j)
    convert h₁.add h₂ using 1
    simp only [pow_succ]
    ring
  have htrace := EllipticCommutatorWeakJet.weakJet_sum fun k ↦
    EllipticCommutatorWeakJet.weakJet_sum (ht k)
  have heq (x : E) : (∑ k, ∑ j, t k j x) =
      ∑ k, inner ℝ (D k x (G x) + B x (H x (b k))) (b k) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [inner_add_left, Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [← b.sum_repr (G x)]
      simp only [map_sum, map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real]
      apply Finset.sum_congr rfl
      intro j _
      simp only [a, OrthonormalBasis.repr_apply_apply, real_inner_comm]
      ring
    · conv_rhs => rw [← b.sum_repr (H x (b k))]
      simp only [map_sum, map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real]
      apply Finset.sum_congr rfl
      intro j _
      simp only [c, OrthonormalBasis.repr_apply_apply, real_inner_comm]
      ring
  have hsum := hfvjet.add htrace
  convert hsum using 1
  · funext x
    simp only [Pi.add_apply]
    rw [heq]
  · simp only [Fintype.card_fin]
    ring

end CriticalPoint
