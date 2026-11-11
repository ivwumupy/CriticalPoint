module

public import CriticalPoint.Analysis.WeakGradientChartChange
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic

/-!
# Local L1 weak chart transport with a smooth linear coefficient

For finite-dimensional real normed spaces, a genuine smooth planar partial
homeomorphism transports an L1 field and its L1 weak derivative. Applying a
smooth continuous-linear-map coefficient on the target gives the literal
product and chain rule. On every open set with compact closure inside the true
chart target, both the transformed field and its full operator-valued jet are
L1 with respect to native planar volume, and all scalar-functional compact-test
weak derivative identities hold. The input field need not be smooth or L2;
there are no global bounds on the coefficient or chart derivatives.

The native Jacobian change-of-variables theorem gives local L1 pullbacks on
`Ω` from integrability on `e.symm '' Ω`: the forward Jacobian is bounded on the
compact inverse image of `closure Ω`. Compact bounds and continuous bilinear
maps then control coefficient application and both operator-valued jet terms.
For the weak identity, represent each scalar-functional derivative by its real
Riesz gradient and apply `weak_gradient_comp_openPartialHomeomorph`. Extending
a test from `Ω` to the target changes no pairing because the test and its
directional derivative vanish outside `Ω`. Multiplication by a locally smooth
scalar coefficient preserves genuine compact smooth tests; the ordinary test
product rule proves the L1 weak product rule. A finite basis of the original
value space assembles these scalar identities into the stated linear coefficient
formula. Every integral split is justified by L1 data times compact smooth tests.

This is the analytic coordinate-transfer prerequisite for the weak tensor
conjugation used in Gu--Yau, `critical-points.pdf`, Propositions 5.1--5.2,
pp. 16--17, for the weak tensors supplied by Proposition 4.4. It preserves the
actual chart, inverse, derivatives, and planar volume; the subsequent geometric
assembly supplies the original manifold and its Riemannian structures.
-/

public section
open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace CriticalPoint

private theorem integrable_bilin_compact
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {s K : Set ℂ}
    (hs : MeasurableSet s) (hK : IsCompact K) (hsK : s ⊆ K)
    {c : ℂ → E} (hc : ContinuousOn c K) {u : ℂ → F}
    (hu : IntegrableOn u s volume) :
    IntegrableOn (fun x ↦ B (c x) (u x)) s volume := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  apply B.integrable_of_bilin_of_bdd_left C
    ((hc.mono hsK).aestronglyMeasurable hs) _ hu
  filter_upwards [ae_restrict_mem hs] with x hx
  exact hC x (hsK hx)

private theorem integrable_comp_chart_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph ℂ ℂ) (he : ContDiffOn ℝ ∞ e e.source)
    {u : ℂ → E} (hu : IntegrableOn u e.source volume)
    (Ω : TopologicalSpace.Opens ℂ) (hΩ : IsCompact (closure (Ω : Set ℂ)))
    (hsub : closure (Ω : Set ℂ) ⊆ e.target) :
    IntegrableOn (fun y ↦ u (e.symm y)) (Ω : Set ℂ) volume := by
  let s := e.symm '' (Ω : Set ℂ)
  let K := e.symm '' closure (Ω : Set ℂ)
  have hΩt : (Ω : Set ℂ) ⊆ e.target := subset_closure.trans hsub
  have hs : IsOpen s := e.isOpen_image_symm_of_subset_target Ω.isOpen hΩt
  have hK : IsCompact K := hΩ.image_of_continuousOn (e.continuousOn_symm.mono hsub)
  have hsK : s ⊆ K := image_mono subset_closure
  have hKs : K ⊆ e.source := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_target (hsub hy)
  have hss : s ⊆ e.source := hsK.trans hKs
  have hD : ContinuousOn (fun x ↦ |(fderiv ℝ e x).det|) K :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((he.fderiv_of_isOpen e.open_source (m := ∞) (by simp)).continuousOn.mono hKs)).abs
  have hi := integrable_bilin_compact (ContinuousLinearMap.lsmul ℝ ℝ)
    hs.measurableSet hK hsK hD (hu.mono_set hss)
  have hDF (x : ℂ) (hx : x ∈ s) : HasFDerivWithinAt e (fderiv ℝ e x) s x :=
    ((he.contDiffAt (e.open_source.mem_nhds (hss hx))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hi' : IntegrableOn (fun x ↦ |(fderiv ℝ e x).det| • u (e.symm (e x))) s volume := by
    apply hi.congr
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    rw [e.left_inv (hss hx)]
    rfl
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    hs.measurableSet hDF (e.injOn.mono hss) (fun y ↦ u (e.symm y))).mpr hi'
  change IntegrableOn (fun y ↦ u (e.symm y)) (e '' (e.symm '' (Ω : Set ℂ))) volume at h
  have him : e '' (e.symm '' (Ω : Set ℂ)) = (Ω : Set ℂ) :=
    e.image_symm_image_of_subset_target hΩt
  rwa [him] at h

private theorem integrable_test_mul {U : TopologicalSpace.Opens ℂ} {u : ℂ → ℝ}
    (hu : IntegrableOn u U volume) (ψ : TestFunction U ℝ ⊤) :
    IntegrableOn (fun x ↦ u x * ψ x) U volume := by
  have h := (ψ.integrable_smul hu.locallyIntegrableOn).integrableOn (s := (U : Set ℂ))
  simpa only [smul_eq_mul, mul_comm] using h

private theorem compact_mul_contDiff {U : TopologicalSpace.Opens ℂ} {c : ℂ → ℝ}
    (hc : ContDiffOn ℝ ∞ c U) (ψ : TestFunction U ℝ ⊤) :
    ContDiff ℝ ∞ (fun x ↦ c x * ψ x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ (U : Set ℂ)
  · exact (hc.contDiffAt (U.isOpen.mem_nhds hx)).mul ψ.contDiff.contDiffAt
  · have hxs : x ∉ tsupport (ψ : ℂ → ℝ) := fun hs ↦ hx (ψ.tsupport_subset hs)
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (ψ : ℂ → ℝ)).isOpen_compl.mem_nhds hxs] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

private def coefficient_test {U : TopologicalSpace.Opens ℂ} {c : ℂ → ℝ}
    (hc : ContDiffOn ℝ ∞ c U) (ψ : TestFunction U ℝ ⊤) : TestFunction U ℝ ⊤ :=
  ⟨fun x ↦ c x * ψ x, compact_mul_contDiff hc ψ,
    ψ.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans ψ.tsupport_subset⟩

private theorem integrable_coefficient_test {U : TopologicalSpace.Opens ℂ} {u c : ℂ → ℝ}
    (hu : IntegrableOn u U volume) (hc : ContDiffOn ℝ ∞ c U)
    (ψ : TestFunction U ℝ ⊤) :
    IntegrableOn (fun x ↦ (c x * u x) * ψ x) U volume := by
  simpa only [coefficient_test, TestFunction.coe_mk, mul_left_comm, mul_assoc] using
    integrable_test_mul hu (coefficient_test hc ψ)

private theorem weak_mul_l1 {U : TopologicalSpace.Opens ℂ} {u w c : ℂ → ℝ}
    (hu : IntegrableOn u U volume) (hw : IntegrableOn w U volume) (a : ℂ)
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, u x * fderiv ℝ (ψ : ℂ → ℝ) x a) = -(∫ x in U, w x * ψ x))
    (hc : ContDiffOn ℝ ∞ c U) (ψ : TestFunction U ℝ ⊤) :
    (∫ x in U, (c x * u x) * fderiv ℝ (ψ : ℂ → ℝ) x a) =
      -(∫ x in U, (fderiv ℝ c x a * u x + c x * w x) * ψ x) := by
  let Φ := coefficient_test hc ψ
  have hdφ (x : ℂ) (hx : x ∈ U) :
      fderiv ℝ (Φ : ℂ → ℝ) x a =
        c x * fderiv ℝ (ψ : ℂ → ℝ) x a + fderiv ℝ c x a * ψ x := by
    change fderiv ℝ (fun x ↦ c x * ψ x) x a = _
    simpa only [Pi.mul_def, add_apply, smul_apply, smul_eq_mul, mul_comm] using
      congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L a)
        ((((hc.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.mul
          ((ψ.contDiff.differentiable (by simp) x).hasFDerivAt)).fderiv)
  have hdc : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ c x a) U :=
    (hc.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hli := integrable_coefficient_test hu hc (TestFunction.lineDerivCLM ℝ a ψ)
  simp only [TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)] at hli
  have hci := integrable_coefficient_test hu hdc ψ
  have hri := integrable_coefficient_test hw hc ψ
  have heq : (∫ x in U, u x * fderiv ℝ (Φ : ℂ → ℝ) x a) =
      (∫ x in U, (c x * u x) * fderiv ℝ (ψ : ℂ → ℝ) x a) +
        ∫ x in U, (fderiv ℝ c x a * u x) * ψ x := by
    rw [← integral_add hli hci]
    apply setIntegral_congr_fun U.isOpen.measurableSet
    intro x hx
    dsimp only
    rw [hdφ x hx]
    ring
  have ht := hweak Φ
  rw [heq] at ht
  have hright : (∫ x in U, w x * Φ x) = ∫ x in U, (c x * w x) * ψ x := by
    apply integral_congr_ae
    filter_upwards [] with x
    change w x * (c x * ψ x) = _
    ring
  rw [hright] at ht
  simp_rw [add_mul]
  rw [integral_add hci hri]
  linarith

private theorem weak_comp_chart_functional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {u : ℂ → E} {H : ℂ → ℂ →L[ℝ] E}
    (hu : IntegrableOn u e.source volume) (hH : IntegrableOn H e.source volume)
    (hweak : ∀ (ell : E →L[ℝ] ℝ) (a : ℂ)
      (ψ : TestFunction ⟨e.source, e.open_source⟩ ℝ ⊤),
      (∫ x in e.source, ell (u x) * fderiv ℝ (ψ : ℂ → ℝ) x a) =
        -(∫ x in e.source, ell (H x a) * ψ x))
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ e.target)
    (ell : E →L[ℝ] ℝ) (a : ℂ) (ψ : TestFunction U ℝ ⊤) :
    (∫ y in U, ell (u (e.symm y)) * fderiv ℝ (ψ : ℂ → ℝ) y a) =
      -(∫ y in U, ell (H (e.symm y) (fderiv ℝ e.symm y a)) * ψ y) := by
  let G := fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (ell.comp (H x))
  have hG : IntegrableOn G e.source volume :=
    (InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      (((ContinuousLinearMap.compL ℝ ℂ E ℝ) ell).integrable_comp hH)
  have hGi (x v : ℂ) : inner ℝ (G x) v = ell (H x v) :=
    InnerProductSpace.toDual_symm_apply
  let η : TestFunction ⟨e.target, e.open_target⟩ ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hU⟩
  have hw := (weak_gradient_comp_openPartialHomeomorph e he hes (ell.integrable_comp hu) hG
    (fun v κ ↦ by simpa only [hGi] using hweak ell v κ) a η).2.2
  change (∫ y in e.target, ell (u (e.symm y)) * fderiv ℝ (ψ : ℂ → ℝ) y a) =
    -(∫ y in e.target, inner ℝ (G (e.symm y)) (fderiv ℝ e.symm y a) * ψ y) at hw
  simp only [hGi] at hw
  have hL : (∫ y in e.target, ell (u (e.symm y)) * fderiv ℝ (ψ : ℂ → ℝ) y a) =
      ∫ y in U, ell (u (e.symm y)) * fderiv ℝ (ψ : ℂ → ℝ) y a := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet hU
    intro y hy
    have hz := (TestFunction.lineDerivCLM (k := ⊤) ℝ a ψ).zero_on_compl hy.2
    simp only [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp), Pi.zero_apply] at hz
    rw [hz, mul_zero]
  have hR : (∫ y in e.target, ell (H (e.symm y) (fderiv ℝ e.symm y a)) * ψ y) =
      ∫ y in U, ell (H (e.symm y) (fderiv ℝ e.symm y a)) * ψ y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet hU
    intro y hy
    simp only [ψ.zero_on_compl hy.2, Pi.zero_apply, mul_zero]
  rwa [hL, hR] at hw

private theorem weak_linear_coefficient_l1
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens ℂ} {u : ℂ → E} {H : ℂ → ℂ →L[ℝ] E}
    (hu : IntegrableOn u U volume) (hH : IntegrableOn H U volume)
    (hweak : ∀ (ell : E →L[ℝ] ℝ) (a : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, ell (u x) * fderiv ℝ (ψ : ℂ → ℝ) x a) =
        -(∫ x in U, ell (H x a) * ψ x))
    {A : ℂ → E →L[ℝ] F} (hA : ContDiffOn ℝ ∞ A U)
    (ell : F →L[ℝ] ℝ) (a : ℂ) (ψ : TestFunction U ℝ ⊤) :
    (∫ x in U, ell (A x (u x)) * fderiv ℝ (ψ : ℂ → ℝ) x a) =
      -(∫ x in U, ell (fderiv ℝ A x a (u x) + A x (H x a)) * ψ x) := by
  classical
  let b := Module.finBasis ℝ E
  let l (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let c (i : Fin (Module.finrank ℝ E)) (x : ℂ) : ℝ := ell (A x (b i))
  have hc (i : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (c i) U :=
    ell.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)
  have hdc (i : Fin (Module.finrank ℝ E)) (x : ℂ) (hx : x ∈ U) :
      fderiv ℝ (c i) x a = ell (fderiv ℝ A x a (b i)) := by
    let L : (E →L[ℝ] F) →L[ℝ] ℝ := ell.comp (ContinuousLinearMap.apply ℝ F (b i))
    exact congrArg (fun T : ℂ →L[ℝ] ℝ ↦ T a)
      (L.hasFDerivAt.comp x
        ((hA.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hsum (T : E →L[ℝ] F) (z : E) :
      ∑ i, ell (T (b i)) * l i z = ell (T z) := by
    have hz : ∑ i, l i z • b i = z := b.sum_repr z
    have ht := congrArg (ell.comp T) hz
    simpa only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      mul_comm] using ht
  have hui (i : Fin (Module.finrank ℝ E)) := (l i).integrable_comp hu
  have hwi (i : Fin (Module.finrank ℝ E)) : IntegrableOn (fun x ↦ l i (H x a)) U volume :=
    (l i).integrable_comp ((ContinuousLinearMap.apply ℝ E a).integrable_comp hH)
  have hLI (i : Fin (Module.finrank ℝ E)) :
      IntegrableOn (fun x ↦ (c i x * l i (u x)) * fderiv ℝ (ψ : ℂ → ℝ) x a) U volume := by
    simpa only [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)] using
      integrable_coefficient_test (hui i) (hc i) (TestFunction.lineDerivCLM ℝ a ψ)
  have hRI (i : Fin (Module.finrank ℝ E)) :
      IntegrableOn (fun x ↦
        (fderiv ℝ (c i) x a * l i (u x) + c i x * l i (H x a)) * ψ x) U volume := by
    have hdc' : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ (c i) x a) U :=
      ((hc i).fderiv_of_isOpen U.isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const
    simpa only [add_mul, Pi.add_def] using
      (integrable_coefficient_test (hui i) hdc' ψ).add
        (integrable_coefficient_test (hwi i) (hc i) ψ)
  calc
    _ = ∫ x in U, ∑ i, (c i x * l i (u x)) * fderiv ℝ (ψ : ℂ → ℝ) x a := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← Finset.sum_mul]
      exact congrArg (fun t : ℝ ↦ t * fderiv ℝ (ψ : ℂ → ℝ) x a) (hsum (A x) (u x)).symm
    _ = ∑ i, ∫ x in U, (c i x * l i (u x)) * fderiv ℝ (ψ : ℂ → ℝ) x a :=
      integral_finsetSum _ (fun i _ ↦ hLI i)
    _ = ∑ i, -(∫ x in U,
        (fderiv ℝ (c i) x a * l i (u x) + c i x * l i (H x a)) * ψ x) := by
      apply Finset.sum_congr rfl
      intro i _
      exact weak_mul_l1 (hui i) (hwi i) a (hweak (l i) a) (hc i) ψ
    _ = -(∫ x in U, ∑ i,
        (fderiv ℝ (c i) x a * l i (u x) + c i x * l i (H x a)) * ψ x) := by
      rw [integral_finsetSum _ (fun i _ ↦ hRI i), Finset.sum_neg_distrib]
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun U.isOpen.measurableSet
      intro x hx
      dsimp only
      simp_rw [hdc _ x hx]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, hsum (fderiv ℝ A x a) (u x),
        show (∑ i, c i x * l i (H x a)) = ell (A x (H x a)) from hsum (A x) (H x a),
        map_add]

/-- A smooth linear coefficient and smooth planar change of coordinates preserve
local L1 weak differentiability, with the literal coefficient and inverse-chart
product rule for the full operator-valued jet. -/
theorem weak_derivative_linear_coefficient_comp_chart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (u : ℂ → E) (H : ℂ → ℂ →L[ℝ] E)
    (hu : IntegrableOn u e.source volume) (hH : IntegrableOn H e.source volume)
    (hweak : ∀ (ell : E →L[ℝ] ℝ) (a : ℂ)
      (ψ : TestFunction ⟨e.source, e.open_source⟩ ℝ ⊤),
      (∫ x in e.source, ell (u x) * fderiv ℝ (ψ : ℂ → ℝ) x a) =
        -(∫ x in e.source, ell (H x a) * ψ x))
    (A : ℂ → E →L[ℝ] F) (hA : ContDiffOn ℝ ∞ A e.target)
    (Ω : TopologicalSpace.Opens ℂ) (hΩ : IsCompact (closure (Ω : Set ℂ)))
    (hsub : closure (Ω : Set ℂ) ⊆ e.target) :
    let v := fun y ↦ A y (u (e.symm y))
    let J := fun y ↦ (fderiv ℝ A y).flip (u (e.symm y)) +
      (A y).comp ((H (e.symm y)).comp (fderiv ℝ e.symm y))
    IntegrableOn v (Ω : Set ℂ) volume ∧ IntegrableOn J (Ω : Set ℂ) volume ∧
      ∀ (ell : F →L[ℝ] ℝ) (a : ℂ) (ψ : TestFunction Ω ℝ ⊤),
        (∫ y in (Ω : Set ℂ), ell (v y) * fderiv ℝ (ψ : ℂ → ℝ) y a) =
          -(∫ y in (Ω : Set ℂ), ell (J y a) * ψ y) := by
  dsimp only
  have hΩt : (Ω : Set ℂ) ⊆ e.target := subset_closure.trans hsub
  have hup := integrable_comp_chart_local e he hu Ω hΩ hsub
  have hHp := integrable_comp_chart_local e he hH Ω hΩ hsub
  have hDi := (hes.fderiv_of_isOpen e.open_target (m := ∞) (by simp)).continuousOn.mono hsub
  have hAc := hA.continuousOn.mono hsub
  have hDA := (hA.fderiv_of_isOpen e.open_target (m := ∞) (by simp)).continuousOn.mono hsub
  have hchain : IntegrableOn
      (fun y ↦ (H (e.symm y)).comp (fderiv ℝ e.symm y)) (Ω : Set ℂ) volume :=
    integrable_bilin_compact (ContinuousLinearMap.compL ℝ ℂ ℂ E).flip
      Ω.isOpen.measurableSet hΩ subset_closure hDi hHp
  have hv : IntegrableOn (fun y ↦ A y (u (e.symm y))) (Ω : Set ℂ) volume :=
    integrable_bilin_compact (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
      Ω.isOpen.measurableSet hΩ subset_closure hAc hup
  have hJ0 : IntegrableOn (fun y ↦ (fderiv ℝ A y).flip (u (e.symm y)))
      (Ω : Set ℂ) volume := by
    let B : (ℂ →L[ℝ] E →L[ℝ] F) →L[ℝ] E →L[ℝ] ℂ →L[ℝ] F :=
      (ContinuousLinearMap.flipₗᵢ ℝ ℂ E F).toContinuousLinearEquiv.toContinuousLinearMap
    have hi := integrable_bilin_compact (E := ℂ →L[ℝ] E →L[ℝ] F) (F := E) (G := ℂ →L[ℝ] F)
      (c := fderiv ℝ A) (u := fun y ↦ u (e.symm y)) B
      Ω.isOpen.measurableSet hΩ subset_closure hDA hup
    exact hi
  have hJ1 : IntegrableOn
      (fun y ↦ (A y).comp ((H (e.symm y)).comp (fderiv ℝ e.symm y))) (Ω : Set ℂ) volume :=
    integrable_bilin_compact (ContinuousLinearMap.compL ℝ ℂ E F)
      Ω.isOpen.measurableSet hΩ subset_closure hAc hchain
  refine ⟨hv, ?_, ?_⟩
  · simpa only [Pi.add_def] using hJ0.add hJ1
  intro ell a ψ
  simpa only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply] using
    weak_linear_coefficient_l1 hup hchain
      (weak_comp_chart_functional e he hes hu hH hweak Ω hΩt)
      (hA.mono hΩt) ell a ψ

end CriticalPoint
