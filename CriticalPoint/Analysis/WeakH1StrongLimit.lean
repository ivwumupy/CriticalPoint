module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Holder

/-!
# Weak H1 closedness under strong L2 convergence

For fields on the native Euclidean model plane with values in any finite-dimensional
real normed space, a strong L2 limit of L2 fields with uniformly L2-bounded actual
operator-valued weak derivatives has an actual operator-valued L2 weak derivative.
The original compact-test integration-by-parts identities hold for every continuous
linear scalar functional and every constant direction. The bound is finite and
uniform in the sequence; no common support, supplied limit derivative, or weak
convergence premise is needed.

This supplies the H1 regularity of the strong L2 limit in Gu–Yau,
`critical-points.pdf`, Proposition 4.3, p.13. It applies directly after
`exists_subseq_tendsto_L2_of_finiteDim_weak_derivative` to the genuine localized
chart fields whose identities are given by
`tracefreeH1Chart_weakDerivative_functional`. The target can be the model-plane
endomorphism space with its existing operator norm. The geometric chart maps,
Levi-Civita correction, and original Riemannian metric and measure remain in the
localization and assembly modules.

Choose continuous coordinates from finite bases of the domain and target.
Each scalar derivative sequence is bounded in scalar planar L2. Mathlib's
sequential Banach–Alaoglu theorem and Hilbert Riesz representation produce an
actual L2 limit for each coordinate. Strong L2 convergence of the original
fields identifies every limiting compact-test pairing. These coordinate
extractions may differ, since each is identified against the same strong limit.
A finite sum of rank-one operators reconstructs the derivative in the original
operator norm. Hölder integrability and equality of operator-valued Bochner
integrals on the two bases recover the identities for arbitrary directions and
functionals. Only scalar planar L2 separability is used; no Hilbert structure on
the target or separability of a geometric tensor completion is imposed.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace CriticalPoint

private instance two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

private theorem inner_comp_toLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ell : E →L[ℝ] ℝ) {f : Plane → E} (hf : MemLp f 2 volume)
    {ψ : Plane → ℝ} (hψ : MemLp ψ 2 volume) :
    inner ℝ (ell.compLpL 2 volume (hf.toLp f)) (hψ.toLp ψ) =
      ∫ x, ell (f x) * ψ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ell.coeFn_compLpL (hf.toLp f), hf.coeFn_toLp, hψ.coeFn_toLp]
    with x hx hy hz
  rw [hx, hy, hz]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Strong L2 limits with uniformly bounded genuine L2 weak derivatives have
an operator-valued L2 weak derivative in the original finite-dimensional norm. -/
theorem exists_weak_derivative_of_strongL2_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℕ → Plane → E) (D : ℕ → Plane → (Plane →L[ℝ] E))
    {u : Plane → E} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hf : ∀ n, MemLp (f n) 2 volume) (hD : ∀ n, MemLp (D n) 2 volume)
    (hu : MemLp u 2 volume)
    (hgrad : ∀ (n : ℕ) (ell : E →L[ℝ] ℝ) (v : Plane)
      (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ x, ell (f n x) * fderiv ℝ (ψ : Plane → ℝ) x v) =
        -(∫ x, ell (D n x v) * ψ x))
    (hDb : ∀ n, eLpNorm (D n) 2 volume ≤ B)
    (hlim : Tendsto (fun n ↦ eLpNorm (f n - u) 2 volume) atTop (𝓝 0)) :
    ∃ H : Plane → (Plane →L[ℝ] E), MemLp H 2 volume ∧
      ∀ (ell : E →L[ℝ] ℝ) (v : Plane)
        (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
        (∫ x, ell (u x) * fderiv ℝ (ψ : Plane → ℝ) x v) =
          -(∫ x, ell (H x v) * ψ x) := by
  classical
  let a := Module.finBasis ℝ Plane
  let b := Module.finBasis ℝ E
  let I := Fin (Module.finrank ℝ E)
  let J := Fin (Module.finrank ℝ Plane)
  let ell : I → E →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  let q : J → Plane →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj j).comp a.equivFunL.toContinuousLinearMap
  have hstrong : Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hu.toLp u)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf u hu).2 hlim
  have hex (i : I) (j : J) : ∃ d : Lp ℝ 2 (volume : Measure Plane),
      ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤,
        (∫ x, ell i (u x) * fderiv ℝ (ψ : Plane → ℝ) x (a j)) =
          -(∫ x, d x * ψ x) := by
    let ev : (Plane →L[ℝ] E) →L[ℝ] ℝ :=
      (ell i).comp (ContinuousLinearMap.apply ℝ E (a j))
    let T := ev.compLpL 2 (volume : Measure Plane)
    let W : ℕ → Lp ℝ 2 (volume : Measure Plane) := fun n ↦ T ((hD n).toLp (D n))
    let F : ℕ → WeakDual ℝ (Lp ℝ 2 (volume : Measure Plane)) := fun n ↦
      StrongDual.toWeakDual (InnerProductSpace.toDual ℝ _ (W n))
    have hW (n : ℕ) : ‖W n‖ ≤ ‖T‖ * B.toReal := by
      apply (T.le_opNorm _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg T)
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_mono hB (hDb n)
    have hF (n : ℕ) : F n ∈ WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 2 (volume : Measure Plane)))
          (‖T‖ * B.toReal) := by
      change dist (InnerProductSpace.toDual ℝ _ (W n)) 0 ≤ _
      rw [dist_zero_right, (InnerProductSpace.toDual ℝ _).norm_map]
      exact hW n
    obtain ⟨L, _hL, φ, hφ, hφlim⟩ :=
      (WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 (volume : Measure Plane))
        0 (‖T‖ * B.toReal)).subseq_of_frequently_in
          (Filter.Eventually.frequently (Filter.Eventually.of_forall hF))
    let d := (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure Plane))).symm
      (WeakDual.toStrongDual L)
    refine ⟨d, fun ψ ↦ ?_⟩
    have hψ : MemLp (ψ : Plane → ℝ) 2 volume :=
      ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
    let η : Plane → ℝ := fun x ↦ fderiv ℝ (ψ : Plane → ℝ) x (a j)
    have hη : MemLp η 2 volume := by
      have hc : Continuous η :=
        (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      exact hc.memLp_of_hasCompactSupport
        ((ψ.hasCompactSupport.fderiv ℝ).comp_left
          (g := fun A : Plane →L[ℝ] ℝ ↦ A (a j)) (by simp))
    have hpair (n : ℕ) : F n (hψ.toLp ψ) = ∫ x, ell i (D n x (a j)) * ψ x :=
      inner_comp_toLp ev (hD n) hψ
    have hrepr : L (hψ.toLp ψ) = ∫ x, d x * ψ x := by
      have hdrepr : inner ℝ d (hψ.toLp ψ) = L (hψ.toLp ψ) :=
        InnerProductSpace.toDual_symm_apply
      rw [← hdrepr, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hψ.coeFn_toLp] with x hx
      rw [hx]
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    have hweak : Tendsto (fun n ↦ ∫ x, ell i (D (φ n) x (a j)) * ψ x) atTop
        (𝓝 (∫ x, d x * ψ x)) := by
      have he := (WeakDual.eval_continuous (hψ.toLp ψ)).continuousAt.tendsto.comp hφlim
      simpa only [Function.comp_def, hpair, hrepr] using he
    have hleft : Tendsto
        (fun n ↦ ∫ x, ell i (f (φ n) x) * fderiv ℝ (ψ : Plane → ℝ) x (a j))
        atTop (𝓝 (∫ x, ell i (u x) * fderiv ℝ (ψ : Plane → ℝ) x (a j))) := by
      have he := (((ell i).compLpL 2 (volume : Measure Plane)).continuous.tendsto _).comp
        (hstrong.comp hφ.tendsto_atTop)
      have hi := he.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hη.toLp η))
      simpa only [Function.comp_apply, inner_comp_toLp, η] using hi
    apply tendsto_nhds_unique hleft
    simpa only [hgrad] using hweak.neg
  choose d hid using hex
  let H : Plane → (Plane →L[ℝ] E) := fun x ↦
    ∑ ij : I × J, d ij.1 ij.2 x • (q ij.2).smulRight (b ij.1)
  have hH : MemLp H 2 volume := by
    apply memLp_finsetSum (p := (2 : ℝ≥0∞)) (μ := (volume : Measure Plane))
      (f := fun ij : I × J ↦ fun x ↦
        d ij.1 ij.2 x • (q ij.2).smulRight (b ij.1)) Finset.univ
    intro ij _
    exact (ContinuousLinearMap.toSpanSingleton ℝ
      ((q ij.2).smulRight (b ij.1))).comp_memLp (d ij.1 ij.2)
  have hell (i k : I) : ell i (b k) = if k = i then 1 else 0 := by
    simp [ell, Module.Basis.equivFunL_apply, Finsupp.single_apply]
  have hq (j k : J) : q j (a k) = if k = j then 1 else 0 := by
    simp [q, Module.Basis.equivFunL_apply, Finsupp.single_apply]
  have hHentry (x : Plane) (i : I) (j : J) : ell i (H x (a j)) = d i j x := by
    simp [H, Fintype.sum_prod_type, hell, hq, apply_ite]
    rw [Finset.sum_congr rfl (fun k _ ↦ Finset.sum_ite_eq _ j
      (fun l ↦ if k = i then d k l x else 0))]
    simp only [Finset.mem_univ, ite_true]
    simpa only [Finset.mem_univ, ite_true] using
      (Finset.sum_ite_eq' Finset.univ i (fun k : I ↦ d k j x))
  refine ⟨H, hH, ?_⟩
  intro e v ψ
  let L : Plane → (Plane →L[ℝ] E) := fun x ↦
    (fderiv ℝ (ψ : Plane → ℝ) x).smulRight (u x)
  let R : Plane → (Plane →L[ℝ] E) := fun x ↦ ψ x • H x
  have hdψ : MemLp (fderiv ℝ (ψ : Plane → ℝ)) 2 volume :=
    (ψ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (ψ.hasCompactSupport.fderiv ℝ)
  have hL : Integrable L volume := memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.smulRightL ℝ Plane E).memLp_of_bilin 1 hdψ hu)
  have hψ : MemLp (ψ : Plane → ℝ) 2 volume :=
    ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hR : Integrable R volume := memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 1 hψ hH)
  have hLeval (e' : E →L[ℝ] ℝ) (v' : Plane) : e' ((∫ x, L x) v') =
      ∫ x, e' (u x) * fderiv ℝ (ψ : Plane → ℝ) x v' := by
    rw [ContinuousLinearMap.integral_apply hL,
      ← e'.integral_comp_comm (hL.apply_continuousLinearMap v')]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [L, ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, mul_comm]
  have hReval (e' : E →L[ℝ] ℝ) (v' : Plane) : e' ((∫ x, R x) v') =
      ∫ x, e' (H x v') * ψ x := by
    rw [ContinuousLinearMap.integral_apply hR,
      ← e'.integral_comp_comm (hR.apply_continuousLinearMap v')]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [R, smul_apply, map_smul, smul_eq_mul, mul_comm]
  have hLR : (∫ x, L x) = -(∫ x, R x) := by
    apply ContinuousLinearMap.coe_injective
    apply a.ext
    intro j
    apply b.equivFunL.injective
    funext i
    change ell i ((∫ x, L x) (a j)) = ell i (-((∫ x, R x) (a j)))
    rw [map_neg, hLeval, hReval]
    simpa only [hHentry] using hid i j ψ
  rw [← hLeval e v, hLR, neg_apply, map_neg, hReval]

end CriticalPoint
