module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# An actual L1 weak vertical primitive on a rectangle

For the original L1 data `g` on a finite rectangle, `weakVerticalPrimitive` is
literally the interval integral from the lower vertical endpoint. The principal
theorem proves that this actual primitive is jointly L1 and has weak vertical
derivative `g` against every genuine compact C∞ rectangle test. The stated
nondegenerate-rectangle hypotheses are retained.

The L1 proof lifts `g` across the finite vertical interval, using native
measure-preserving reassociation and coordinate exchange. Restricting by the
measurable strict triangular indicator and applying genuine Fubini gives joint L1
of its integral. Canonical real volume has null singleton endpoints, identifying
this integral with the literal oriented interval primitive on the rectangle.

For the weak identity, the vertical derivative of a genuine test is again a
compact C∞ test; the valid infinite-order branch is identified with the actual
Fréchet derivative. Triangular Fubini and FTC for this SMOOTH TEST, together with
its zero value at the upper endpoint, prove the fiber pairing. Both joint
pairings are L1 by bounded continuous weights on the compact closed rectangle,
and actual L1-data fibers and product Fubini assemble the identity. No
pointwise derivative or AC regularity of rough data or the primitive is assumed.

This is the nonzero-derivative prerequisite for the Sobolev angular slicing in
Gu–Yau §5.3. Assembly with zero-derivative constancy, polar-coordinate transport,
and periodic trace identification remain separate results.
-/

public section

open Set MeasureTheory
open scoped ContDiff

namespace CriticalPoint

/-- The literal vertical interval primitive of the original data. -/
@[expose] noncomputable def weakVerticalPrimitive
    (C : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ s in C..p.2, g (p.1, s)

private noncomputable def weakPrimitive_testDerivative {A B C D : ℝ}
    (Ψ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤) :
    TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤ :=
  TestFunction.lineDerivCLM ℝ (0, 1) Ψ

private theorem weakPrimitive_testDerivative_apply {A B C D : ℝ}
    (Ψ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤) (p : ℝ × ℝ) :
    weakPrimitive_testDerivative Ψ p = fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1) := by
  simp only [weakPrimitive_testDerivative, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply, le_top, ite_true]

private theorem weakPrimitive_fiber_integrable {A B C D : ℝ}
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

private theorem weakPrimitive_mul_continuous {A B C D : ℝ} {w v : ℝ × ℝ → ℝ}
    (hw : IntegrableOn w (Ioo A B ×ˢ Ioo C D) volume) (hv : Continuous v) :
    IntegrableOn (fun p ↦ w p * v p) (Ioo A B ×ˢ Ioo C D) volume :=
  hw.mul_continuousOn_of_subset hv.continuousOn (measurableSet_Ioo.prod measurableSet_Ioo)
    (isCompact_Icc.prod isCompact_Icc)
    (fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩)

private theorem weakPrimitive_lowerIntegral {C D t : ℝ} (ht : t ∈ Ioo C D) (v : ℝ → ℝ) :
    (∫ s in Ioo C D, (Iio t).indicator v s) = ∫ s in C..t, v s := by
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio t ∩ Ioo C D = Ioo C t := by
    ext s
    constructor
    · rintro ⟨hst, hCs, _⟩
      exact ⟨hCs, hst⟩
    · rintro ⟨hCs, hst⟩
      exact ⟨hst, hCs, hst.trans ht.2⟩
  rw [hset, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]

private theorem weakPrimitive_upperIntegral {C D s : ℝ} (hs : s ∈ Ioo C D) (v : ℝ → ℝ) :
    (∫ t in Ioo C D, (Ioi s).indicator v t) = ∫ t in s..D, v t := by
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hset : Ioi s ∩ Ioo C D = Ioo s D := by
    ext t
    constructor
    · rintro ⟨hst, _, htD⟩
      exact ⟨hst, htD⟩
    · rintro ⟨hst, htD⟩
      exact ⟨hst, hs.1.trans hst, htD⟩
  rw [hset, intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo]

private theorem weakPrimitive_integrable {A B C D : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g (Ioo A B ×ˢ Ioo C D) volume) :
    IntegrableOn (weakVerticalPrimitive C g) (Ioo A B ×ˢ Ioo C D) volume := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioo A B)
  let ν : Measure ℝ := volume.restrict (Ioo C D)
  have hgprod : Integrable g (μ.prod ν) := by
    simpa only [μ, ν, IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using hg
  have hone : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν := integrableOn_const (by simp)
  have hlift₀ : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ g q.1) ((μ.prod ν).prod ν) := by
    simpa only [mul_one] using hgprod.mul_prod hone
  have hassoc := measurePreserving_prodAssoc μ ν ν
  have hswap := (MeasurePreserving.id μ).prod
    (Measure.measurePreserving_swap (μ := ν) (ν := ν))
  have hlift : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ g (q.1.1, q.2)) ((μ.prod ν).prod ν) := by
    simpa [Function.comp_def, MeasurableEquiv.prodAssoc] using
      hassoc.integrable_comp_of_integrable (hswap.integrable_comp_of_integrable
        ((MeasurePreserving.symm _ hassoc).integrable_comp_of_integrable hlift₀))
  let K : (ℝ × ℝ) × ℝ → ℝ :=
    {q : (ℝ × ℝ) × ℝ | q.2 < q.1.2}.indicator (fun q ↦ g (q.1.1, q.2))
  have hK : Integrable K ((μ.prod ν).prod ν) := hlift.indicator
    (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
  have hI : IntegrableOn (fun p : ℝ × ℝ ↦ ∫ s, K (p, s) ∂ν)
      (Ioo A B ×ˢ Ioo C D) volume := by
    simpa only [μ, ν, IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using
      hK.integral_prod_left
  refine hI.congr_fun ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
  intro p hp
  exact weakPrimitive_lowerIntegral hp.2 (fun s ↦ g (p.1, s))

private theorem weakPrimitive_pair_fiber {A B C D : ℝ} {v : ℝ → ℝ}
    (Ψ : TestFunction
      (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤) (r : ℝ)
    (hv : IntegrableOn v (Ioo C D) volume) :
    (∫ t in Ioo C D,
      (∫ s in C..t, v s) * weakPrimitive_testDerivative Ψ (r, t)) =
      -(∫ t in Ioo C D, v t * Ψ (r, t)) := by
  classical
  let ν : Measure ℝ := volume.restrict (Ioo C D)
  let d : ℝ → ℝ := fun t ↦ weakPrimitive_testDerivative Ψ (r, t)
  have hdInt : Integrable d volume :=
    weakPrimitive_fiber_integrable (weakPrimitive_testDerivative Ψ) r
  have hdY : Integrable d ν := hdInt.integrableOn
  have hderiv (t : ℝ) : HasDerivAt (fun u : ℝ ↦ Ψ (r, u)) (d t) t := by
    change HasDerivAt (fun u : ℝ ↦ Ψ (r, u)) (weakPrimitive_testDerivative Ψ (r, t)) t
    rw [weakPrimitive_testDerivative_apply]
    simpa only [Function.comp_def] using
      (Ψ.contDiff.differentiable (by simp) (r, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))
  have hboundary : Ψ (r, D) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hp
    exact (lt_irrefl D) (Ψ.tsupport_subset hp).2.2
  have hFTC (s : ℝ) : (∫ t in s..D, d t) = -Ψ (r, s) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      hdInt.intervalIntegrable, hboundary, zero_sub]
  have hbase : Integrable (fun q : ℝ × ℝ ↦ v q.1 * d q.2) (ν.prod ν) := hv.mul_prod hdY
  let K : ℝ × ℝ → ℝ := {q : ℝ × ℝ | q.1 < q.2}.indicator (fun q ↦ v q.1 * d q.2)
  have hK : Integrable K (ν.prod ν) :=
    hbase.indicator (measurableSet_lt measurable_fst measurable_snd)
  calc
    (∫ t in Ioo C D, (∫ s in C..t, v s) * d t) = ∫ t, ∫ s, K (s, t) ∂ν ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      change (∫ s in C..t, v s) * d t =
        ∫ s in Ioo C D, (Iio t).indicator (fun s ↦ v s * d t) s
      rw [weakPrimitive_lowerIntegral ht (fun s ↦ v s * d t), intervalIntegral.integral_mul_const]
    _ = ∫ s, ∫ t, K (s, t) ∂ν ∂ν :=
      (integral_integral_swap (f := fun s t ↦ K (s, t)) hK).symm
    _ = ∫ s, -(v s * Ψ (r, s)) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      change (∫ t in Ioo C D, (Ioi s).indicator (fun t ↦ v s * d t) t) = _
      rw [weakPrimitive_upperIntegral hs (fun t ↦ v s * d t),
        intervalIntegral.integral_const_mul, hFTC, mul_neg]
    _ = -(∫ s in Ioo C D, v s * Ψ (r, s)) := integral_neg _

/-- The literal primitive is jointly L1 and has the original data as its weak vertical derivative. -/
theorem integrable_weakVerticalPrimitive
    {A B C D : ℝ} (_hAB : A < B) (_hCD : C < D) {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g (Ioo A B ×ˢ Ioo C D) volume) :
    IntegrableOn (weakVerticalPrimitive C g) (Ioo A B ×ˢ Ioo C D) volume ∧
      ∀ Ψ : TestFunction
        (⟨Ioo A B ×ˢ Ioo C D, isOpen_Ioo.prod isOpen_Ioo⟩ :
          TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤,
        (∫ p in Ioo A B ×ˢ Ioo C D,
          weakVerticalPrimitive C g p * fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) =
          -(∫ p in Ioo A B ×ˢ Ioo C D, g p * Ψ p) := by
  have hP := weakPrimitive_integrable hg
  refine ⟨hP, ?_⟩
  intro Ψ
  let Δ := weakPrimitive_testDerivative Ψ
  have hPD : IntegrableOn (fun p ↦ weakVerticalPrimitive C g p * Δ p)
      (Ioo A B ×ˢ Ioo C D) volume := weakPrimitive_mul_continuous hP Δ.continuous
  have hgΨ : IntegrableOn (fun p ↦ g p * Ψ p) (Ioo A B ×ˢ Ioo C D) volume :=
    weakPrimitive_mul_continuous hg Ψ.continuous
  have hgprod : Integrable g
      ((volume.restrict (Ioo A B)).prod (volume.restrict (Ioo C D))) := by
    simpa only [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using hg
  calc
    (∫ p in Ioo A B ×ˢ Ioo C D,
        weakVerticalPrimitive C g p * fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) =
        ∫ p in Ioo A B ×ˢ Ioo C D, weakVerticalPrimitive C g p * Δ p := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro p _
      exact congrArg (fun x : ℝ ↦ weakVerticalPrimitive C g p * x)
        (weakPrimitive_testDerivative_apply Ψ p).symm
    _ = ∫ r in Ioo A B, ∫ t in Ioo C D, weakVerticalPrimitive C g (r, t) * Δ (r, t) := by
      rw [Measure.volume_eq_prod, setIntegral_prod _ hPD]
    _ = ∫ r in Ioo A B, -(∫ t in Ioo C D, g (r, t) * Ψ (r, t)) := by
      apply integral_congr_ae
      filter_upwards [hgprod.prod_right_ae] with r hr
      exact weakPrimitive_pair_fiber Ψ r hr
    _ = -(∫ p in Ioo A B ×ˢ Ioo C D, g p * Ψ p) := by
      rw [integral_neg, Measure.volume_eq_prod, setIntegral_prod _ hgΨ]

end CriticalPoint
