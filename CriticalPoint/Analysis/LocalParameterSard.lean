module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Local almost-everywhere regularity of parameter slices

For a C¹ map `f : P × E → F`, with `P` Euclidean and `E`, `F` finite dimensional,
a surjective total derivative at `(p, x)` and `dim E ≤ dim F` give an open
neighborhood on whose level set almost every parameter has surjective spatial
derivative. Almost everywhere refers to actual Euclidean volume, and the
statement includes the zero-dimensional parameter space.

The implicit function theorem supplies a C¹ inverse chart `F × K → P × E`,
where `K` is the kernel of the total derivative at the base point. Rank-nullity
gives `dim K ≤ dim P`. Splitting a linear injection `K → P` gives a surjection
`L : P → K`; composing the level-set chart with `L` makes its parameter
projection a map `P → P`. If its derivative is surjective, differentiating the
chart identity `f ∘ chart = fst` proves surjectivity of the spatial derivative.
Thus every bad parameter lies in an image of singular points, which has zero
volume by Mathlib's equal-dimensional Sard estimate. This same reduction
handles strict dimension inequality without an additional measure comparison.

Source role: the finite-dimensional transversality input for the Uhlenbeck
genericity argument cited on p. 2 of `critical-points.pdf`. The proof uses
Mathlib's implicit function theorem and Jacobian null-image theorem directly.
-/

public section

open Function Set Filter MeasureTheory Module
open scoped Topology ContDiff

noncomputable section
namespace CriticalPoint

/-- A surjective parameter projection of a level-set chart lets us cancel the
parameter component of a lift of any prescribed value in `F`. -/
private theorem slice_surjective_of_chart_projection
    {P E F K : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {f : P × E → F} {ψ : F × K → P × E} {b : F × K}
    (hf : DifferentiableAt ℝ f (ψ b)) (hψ : DifferentiableAt ℝ ψ b)
    (hcomp : (fun z ↦ f (ψ z)) =ᶠ[𝓝 b] Prod.fst)
    (hproj : Surjective ((ContinuousLinearMap.fst ℝ P E).comp
      ((fderiv ℝ ψ b).comp (ContinuousLinearMap.inr ℝ F K)))) :
    Surjective (fderiv ℝ (fun y ↦ f ((ψ b).1, y)) (ψ b).2) := by
  let A := fderiv ℝ f (ψ b)
  let D := fderiv ℝ ψ b
  have hAD : A.comp D = ContinuousLinearMap.fst ℝ F K := by
    exact ((hf.hasFDerivAt.comp b hψ.hasFDerivAt).congr_of_eventuallyEq
      hcomp.symm).unique hasFDerivAt_fst
  have hslice : fderiv ℝ (fun y ↦ f ((ψ b).1, y)) (ψ b).2 =
      A.comp (ContinuousLinearMap.inr ℝ P E) := by
    exact (hf.hasFDerivAt.comp (ψ b).2
      ((hasFDerivAt_const (ψ b).1 (ψ b).2).prodMk (hasFDerivAt_id (ψ b).2))).fderiv
  intro v
  obtain ⟨k, hk⟩ := hproj (D (v, 0)).1
  change (D (0, k)).1 = (D (v, 0)).1 at hk
  refine ⟨(D (v, 0)).2 - (D (0, k)).2, ?_⟩
  rw [hslice]
  change A (0, (D (v, 0)).2 - (D (0, k)).2) = v
  have heq : (0, (D (v, 0)).2 - (D (0, k)).2) = D (v, 0) - D (0, k) := by
    ext <;> simp [hk]
  rw [heq, map_sub]
  have h₁ := congrArg (fun T : F × K →L[ℝ] F ↦ T (v, 0)) hAD
  have h₂ := congrArg (fun T : F × K →L[ℝ] F ↦ T (0, k)) hAD
  change A (D (v, 0)) = v at h₁
  change A (D (0, k)) = 0 at h₂
  rw [h₁, h₂, sub_zero]

/-- Local almost-everywhere slice regularity for a C¹ submersion of index at most zero. -/
theorem exists_local_ae_surjective_slice_fderiv
    {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : EuclideanSpace ℝ (Fin n) × E → F) (p : EuclideanSpace ℝ (Fin n)) (x : E)
    (hf : ContDiffAt ℝ 1 f (p, x))
    (hs : Surjective (fderiv ℝ f (p, x))) (hdim : finrank ℝ E ≤ finrank ℝ F) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n) × E), IsOpen W ∧ (p, x) ∈ W ∧
      ∀ᵐ q : EuclideanSpace ℝ (Fin n) ∂volume, ∀ y : E, (q, y) ∈ W →
        f (q, y) = f (p, x) →
        Surjective (fderiv ℝ (fun z ↦ f (q, z)) y) := by
  classical
  let P := EuclideanSpace ℝ (Fin n)
  let A := fderiv ℝ f (p, x)
  let K := A.ker
  have hA : A.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have hdimK : finrank ℝ K ≤ finrank ℝ P := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    change finrank ℝ A.range + finrank ℝ K = finrank ℝ (P × E) at h
    rw [hA, finrank_top, finrank_prod] at h
    omega
  -- Pad the kernel coordinates to the parameter dimension.
  obtain ⟨i, hi⟩ := (finrank_le_iff_exists_linearMap (R := ℝ)).mp hdimK
  obtain ⟨L₀, hL₀⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let L : P →L[ℝ] K := L₀.toContinuousLinearMap
  have hL : Surjective L := by
    intro k
    refine ⟨i k, ?_⟩
    exact congrArg (fun T : K →ₗ[ℝ] K ↦ T k) hL₀
  let hker := A.ker_closedComplemented_of_finiteDimensional_range
  -- Use the public data structure so its two functions stay explicit.
  let d : ImplicitFunctionData ℝ (P × E) F K := {
    leftFun := f
    leftDeriv := A
    rightFun := fun z ↦ (Classical.choose hker) (z - (p, x))
    rightDeriv := Classical.choose hker
    pt := (p, x)
    hasStrictFDerivAt_leftFun := hf.hasStrictFDerivAt (by norm_num)
    hasStrictFDerivAt_rightFun := (Classical.choose hker).hasStrictFDerivAt.comp (p, x)
      ((hasStrictFDerivAt_id (p, x)).sub_const (p, x))
    range_leftDeriv := hA
    range_rightDeriv := LinearMap.range_eq_of_proj (Classical.choose_spec hker)
    isCompl_ker := LinearMap.isCompl_of_proj (Classical.choose_spec hker) }
  let e := d.toOpenPartialHomeomorph
  have hsource : (p, x) ∈ e.source := d.pt_mem_toOpenPartialHomeomorph_source
  have efst (z : P × E) : (e z).1 = f z :=
    congrArg Prod.fst (d.toOpenPartialHomeomorph_apply z)
  have hright : ContDiffAt ℝ 1 d.rightFun (p, x) := by
    change ContDiffAt ℝ 1 (fun z ↦ (Classical.choose hker) (z - (p, x))) (p, x)
    exact (Classical.choose hker).contDiff.contDiffAt.comp _
      (contDiffAt_id.sub contDiffAt_const)
  have hinv : ContDiffAt ℝ 1 e.symm (e (p, x)) := by
    have h := d.contDiffAt_implicitFunction (n := 1)
      hf hright (by norm_num)
    simpa only [Function.uncurry_def, ImplicitFunctionData.implicitFunction_apply,
      ← ImplicitFunctionData.toOpenPartialHomeomorph_coe] using h
  have hloc : ∀ᶠ z in 𝓝 (p, x), z ∈ e.source ∧ DifferentiableAt ℝ f z ∧
      DifferentiableAt ℝ e.symm (e z) := by
    filter_upwards [e.open_source.mem_nhds hsource, hf.eventually (by simp),
      (e.continuousAt hsource).eventually (hinv.eventually (by simp))] with z hz hzf hzi
    exact ⟨hz, hzf.differentiableAt_one, hzi.differentiableAt_one⟩
  obtain ⟨W, hW, hWopen, hbase⟩ := mem_nhds_iff.mp hloc
  let ψ : P → P × E := fun t ↦ e.symm (f (p, x), L t)
  let g : P → P := fun t ↦ (ψ t).1
  let S : Set P := {t | (f (p, x), L t) ∈ e.target ∧ ψ t ∈ W ∧
    ¬ Surjective (fderiv ℝ (fun y ↦ f ((ψ t).1, y)) (ψ t).2)}
  have hderiv (t : P) (ht : t ∈ S) :
      HasFDerivAt g ((ContinuousLinearMap.fst ℝ P E).comp
        ((fderiv ℝ e.symm (f (p, x), L t)).comp
          ((0 : P →L[ℝ] F).prod L))) t := by
    have hinv_t := (hW ht.2.1).2.2
    have heq : e (ψ t) = (f (p, x), L t) := e.right_inv ht.1
    rw [heq] at hinv_t
    exact (hinv_t.hasFDerivAt.comp t
      ((hasFDerivAt_const (f (p, x)) t).prodMk L.hasFDerivAt)).fst
  -- Bad spatial slices give singular points of the padded parameter projection.
  have hzero : volume (g '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fderiv ℝ g)
    · intro t ht
      exact (hderiv t ht).differentiableAt.hasFDerivAt.hasFDerivWithinAt
    · intro t ht
      apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
      intro hker_g
      have hsurj : Surjective (fderiv ℝ g t) :=
        LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker_g)
      apply ht.2.2
      have heq : e (ψ t) = (f (p, x), L t) := e.right_inv ht.1
      have hinv_t := (hW ht.2.1).2.2
      rw [heq] at hinv_t
      apply slice_surjective_of_chart_projection (ψ := e.symm)
        (b := (f (p, x), L t)) (hW ht.2.1).2.1 hinv_t
      · filter_upwards [e.eventually_right_inverse ht.1] with z hz
        simpa only [efst] using congrArg Prod.fst hz
      · intro q
        obtain ⟨v, hv⟩ := hsurj q
        refine ⟨L v, ?_⟩
        rw [(hderiv t ht).fderiv] at hv
        simpa using hv
  have hgood : ∀ᵐ q : P ∂volume, q ∉ g '' S :=
    measure_eq_zero_iff_ae_notMem.mp hzero
  refine ⟨W, hWopen, hbase, ?_⟩
  filter_upwards [hgood] with q hq
  intro y hy hlevel
  by_contra hbad
  obtain ⟨t, ht⟩ := hL (e (q, y)).2
  have heq : (f (p, x), L t) = e (q, y) := by
    apply Prod.ext
    · simpa only [efst] using hlevel.symm
    · exact ht
  have hψ : ψ t = (q, y) := by
    change e.symm (f (p, x), L t) = (q, y)
    rw [heq]
    exact e.left_inv (hW hy).1
  apply hq
  refine ⟨t, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [heq]
      exact e.map_source (hW hy).1
    · simpa only [hψ] using hy
    · simpa only [hψ] using hbad
  · exact congrArg Prod.fst hψ

end CriticalPoint
