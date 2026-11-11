module

public import CriticalPoint.Analysis.RectangleTestPrimitive
public import CriticalPoint.Analysis.RectangleTestMarginal
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual joint a.e. fiber constancy from zero weak vertical derivative

Let w be actual L1 data on the nondegenerate rectangle `(A,B)×(C,D)`. If its
vertical weak derivative vanishes against every genuine compact C∞ joint
test, then w agrees jointly almost everywhere with an L1 function of the
horizontal variable alone. No regularity of w or of its fibers is assumed.

Choose an actual normalized compact C∞ vertical test ρ and define c(r) by
integrating w(r,θ)ρ(θ) over the vertical interval. Continuous weights are
bounded on the closed rectangle; actual product-restriction Fubini gives
c∈L1. The finite vertical interval and genuine product integrability give
c∘fst∈L1 on the rectangle. For each arbitrary genuine joint test Φ, the
proved compact marginal supplies m(r)=∫Φ(r,θ)dθ. Construct the actual product
test m(r)ρ(θ); subtracting it has zero fiber means. The proved supported
vertical primitive and the original weak identity remove this difference.
Actual Fubini identifies the remaining pairings with those of c∘fst. The
TWO-dimensional fundamental lemma then gives one joint a.e. equality.

This is the zero-derivative step toward the genuine Sobolev circle slicing
needed in Gu–Yau, Theorem 5.3, pp. 17–18. There is no assumed fiberwise weak
identity, marginal regularity, or uncountable intersection of per-test
exceptional sets. This theorem is not yet the full ACL or surface result.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Filter Function Metric
open scoped Topology ContDiff

namespace CriticalPoint

private theorem fiberConstancy_unit_test {C D : ℝ} (hCD : C < D) :
    ∃ ρ : TestFunction (⟨Ioo C D, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤,
      (∫ t : ℝ, ρ t ∂volume) = 1 := by
  let β : ContDiffBump ((C + D) / 2) :=
    ⟨(D - C) / 8, (D - C) / 4, by linarith, by linarith⟩
  have hs : tsupport (β.normed volume) ⊆ Ioo C D := by
    rw [β.tsupport_normed_eq]
    intro t ht
    rw [mem_closedBall, Real.dist_eq] at ht
    change |t - (C + D) / 2| ≤ (D - C) / 4 at ht
    rcases abs_le.mp ht with ⟨hl, hr⟩
    constructor <;> linarith
  exact ⟨⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, hs⟩,
    β.integral_normed⟩

private noncomputable def fiberConstancy_productTest {A B C D : ℝ}
    (m : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤)
    (ρ : TestFunction (⟨Ioo C D, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤) :
    TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤ := by
  classical
  let F : ℝ × ℝ → ℝ := fun p ↦ m p.1 * ρ p.2
  let K : Set (ℝ × ℝ) := tsupport (m : ℝ → ℝ) ×ˢ tsupport (ρ : ℝ → ℝ)
  have hK : IsCompact K := m.hasCompactSupport.prod ρ.hasCompactSupport
  have hz (p : ℝ × ℝ) (hp : p ∉ K) : F p = 0 := by
    dsimp [F]
    by_cases hm : p.1 ∈ tsupport (m : ℝ → ℝ)
    · have ht : p.2 ∉ tsupport (ρ : ℝ → ℝ) := fun h ↦ hp ⟨hm, h⟩
      rw [image_eq_zero_of_notMem_tsupport ht, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hm, zero_mul]
  have hs : tsupport F ⊆ K :=
    closure_minimal (Function.support_subset_iff'.mpr hz) hK.isClosed
  refine ⟨F, (m.contDiff.comp contDiff_fst).mul (ρ.contDiff.comp contDiff_snd),
    HasCompactSupport.intro hK hz, ?_⟩
  intro p hp
  exact ⟨m.tsupport_subset (hs hp).1, ρ.tsupport_subset (hs hp).2⟩

private theorem fiberConstancy_fiber_integrable {A B C D : ℝ}
    (Φ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤) (r : ℝ) :
    Integrable (fun t : ℝ ↦ Φ (r, t)) volume := by
  let K : Set ℝ := Prod.snd '' tsupport (Φ : ℝ × ℝ → ℝ)
  have hK : IsCompact K := Φ.hasCompactSupport.image continuous_snd
  have hcomp : HasCompactSupport (fun t : ℝ ↦ Φ (r, t)) := by
    apply HasCompactSupport.intro hK
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hp
    exact ht ⟨(r, t), hp, rfl⟩
  exact (Φ.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    hcomp

private theorem fiberConstancy_mul_continuous {A B C D : ℝ} {w v : ℝ × ℝ → ℝ}
    (hw : IntegrableOn w (Ioo A B ×ˢ Ioo C D) volume) (hv : Continuous v) :
    IntegrableOn (fun p ↦ w p * v p) (Ioo A B ×ˢ Ioo C D) volume :=
  hw.mul_continuousOn_of_subset hv.continuousOn (measurableSet_Ioo.prod measurableSet_Ioo)
    (isCompact_Icc.prod isCompact_Icc)
    (fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩)

/-- An actual zero weak vertical derivative gives one joint a.e. fiber-constant representative. -/
theorem exists_ae_eq_fiber_const_of_weak_vertical_derivative_zero
    {A B C D : ℝ} (hAB : A < B) (hCD : C < D) {w : ℝ × ℝ → ℝ}
    (hw : IntegrableOn w (Ioo A B ×ˢ Ioo C D) volume)
    (hweak : ∀ Ψ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤,
      (∫ p in Ioo A B ×ˢ Ioo C D,
        w p * fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) = 0) :
    ∃ c : ℝ → ℝ, IntegrableOn c (Ioo A B) volume ∧
      w =ᵐ[volume.restrict (Ioo A B ×ˢ Ioo C D)] (fun p ↦ c p.1) := by
  classical
  obtain ⟨ρ, hρ⟩ := fiberConstancy_unit_test hCD
  have hρint : Integrable (ρ : ℝ → ℝ) volume :=
    ρ.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport
  let c : ℝ → ℝ := fun r ↦ ∫ t in Ioo C D, w (r, t) * ρ t
  have hwρ : IntegrableOn (fun p ↦ w p * ρ p.2) (Ioo A B ×ˢ Ioo C D) volume :=
    fiberConstancy_mul_continuous hw (ρ.continuous.comp continuous_snd)
  have hwρprod : Integrable (fun p : ℝ × ℝ ↦ w p * ρ p.2)
      ((volume.restrict (Ioo A B)).prod (volume.restrict (Ioo C D))) := by
    simpa only [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using hwρ
  have hc : IntegrableOn c (Ioo A B) volume := hwρprod.integral_prod_left
  have hone : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo C D) volume :=
    integrableOn_const (by simp)
  have hclift : IntegrableOn (fun p : ℝ × ℝ ↦ c p.1) (Ioo A B ×ˢ Ioo C D) volume := by
    simpa only [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod, mul_one] using hc.mul_prod hone
  have hpair (Φ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤) :
      (∫ p in Ioo A B ×ˢ Ioo C D, w p * Φ p) =
        ∫ p in Ioo A B ×ˢ Ioo C D, c p.1 * Φ p := by
    obtain ⟨m, hm⟩ := exists_rectangle_test_marginal Φ
    let Btest := fiberConstancy_productTest m ρ
    let η := Φ - Btest
    have hmean (r : ℝ) : (∫ t : ℝ, η (r, t)) = 0 := by
      change (∫ t : ℝ, Φ (r, t) - m r * ρ t) = 0
      rw [integral_sub (fiberConstancy_fiber_integrable Φ r) (hρint.const_mul (m r)),
        integral_const_mul, hρ, mul_one, ← hm r, sub_self]
    obtain ⟨Ψ, hΨ⟩ := exists_rectangle_test_primitive_of_zero_fiber_integrals hAB hCD η hmean
    have hWΦ := fiberConstancy_mul_continuous hw Φ.continuous
    have hWB := fiberConstancy_mul_continuous hw Btest.continuous
    have hCΦ := fiberConstancy_mul_continuous hclift Φ.continuous
    have hi : (∫ p in Ioo A B ×ˢ Ioo C D, w p * (Φ p - Btest p)) = 0 := by
      simpa only [hΨ, η, FunLike.coe_sub, Pi.sub_apply] using hweak Ψ
    simp_rw [mul_sub] at hi
    rw [integral_sub hWΦ hWB] at hi
    have hmeanY (r : ℝ) : (∫ t in Ioo C D, Φ (r, t)) = m r := by
      calc
        (∫ t in Ioo C D, Φ (r, t)) = ∫ t : ℝ, Φ (r, t) := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro t ht
          apply image_eq_zero_of_notMem_tsupport
          intro hp
          exact ht (Φ.tsupport_subset hp).2
        _ = m r := (hm r).symm
    have hBpair : (∫ p in Ioo A B ×ˢ Ioo C D, w p * Btest p) =
        ∫ r in Ioo A B, m r * c r := by
      rw [Measure.volume_eq_prod, setIntegral_prod _ hWB]
      apply integral_congr_ae
      filter_upwards [] with r
      change (∫ t in Ioo C D, w (r, t) * (m r * ρ t)) = m r * c r
      have heval (t : ℝ) : w (r, t) * (m r * ρ t) = m r * (w (r, t) * ρ t) := by ring
      simp_rw [heval]
      rw [integral_const_mul]
    have hCpair : (∫ p in Ioo A B ×ˢ Ioo C D, c p.1 * Φ p) =
        ∫ r in Ioo A B, c r * m r := by
      rw [Measure.volume_eq_prod, setIntegral_prod _ hCΦ]
      apply integral_congr_ae
      filter_upwards [] with r
      change (∫ t in Ioo C D, c r * Φ (r, t)) = c r * m r
      rw [integral_const_mul, hmeanY]
    calc
      (∫ p in Ioo A B ×ˢ Ioo C D, w p * Φ p) =
          ∫ p in Ioo A B ×ˢ Ioo C D, w p * Btest p := sub_eq_zero.mp hi
      _ = ∫ r in Ioo A B, m r * c r := hBpair
      _ = ∫ r in Ioo A B, c r * m r :=
        integral_congr_ae (Filter.Eventually.of_forall fun r ↦ mul_comm (m r) (c r))
      _ = ∫ p in Ioo A B ×ˢ Ioo C D, c p.1 * Φ p := hCpair.symm
  refine ⟨c, hc, ?_⟩
  have hz : ∀ᵐ p : ℝ × ℝ, p ∈ Ioo A B ×ˢ Ioo C D → w p - c p.1 = 0 := by
    apply (isOpen_Ioo.prod isOpen_Ioo).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hw.sub hclift).locallyIntegrableOn
    intro ζ hζ hcomp hsub
    let Φ : TestFunction
        (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
          TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤ := ⟨ζ, hζ, hcomp, hsub⟩
    have hζzero (p : ℝ × ℝ) (hp : p ∉ Ioo A B ×ˢ Ioo C D) : ζ p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hts ↦ hp (hsub hts))
    calc
      (∫ p : ℝ × ℝ, ζ p • (w p - c p.1)) =
          ∫ p in Ioo A B ×ˢ Ioo C D, ζ p * (w p - c p.1) := by
        simp only [smul_eq_mul]
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro p hp
        rw [hζzero p hp, zero_mul]
      _ = (∫ p in Ioo A B ×ˢ Ioo C D, w p * ζ p) -
          (∫ p in Ioo A B ×ˢ Ioo C D, c p.1 * ζ p) := by
        have heval (p : ℝ × ℝ) : ζ p * (w p - c p.1) = w p * ζ p - c p.1 * ζ p := by ring
        simp_rw [heval]
        rw [integral_sub (fiberConstancy_mul_continuous hw hζ.continuous)
          (fiberConstancy_mul_continuous hclift hζ.continuous)]
      _ = 0 := sub_eq_zero.mpr (hpair Φ)
  apply (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2
  filter_upwards [hz] with p hp hmem
  exact sub_eq_zero.mp (hp hmem)

end CriticalPoint
