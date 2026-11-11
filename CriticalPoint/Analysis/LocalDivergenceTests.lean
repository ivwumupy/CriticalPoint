module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-! Locality of the distributional divergence on a punctured coordinate patch. -/

public section
open MeasureTheory Set Filter
open scoped Manifold ContDiff

namespace CriticalPoint

private theorem integrableOn_derivative_pairing {Ω : TopologicalSpace.Opens ℂ} {G : ℂ → ℂ}
    (hG : IntegrableOn G (Ω : Set ℂ)) {V : TopologicalSpace.Opens ℂ}
    (f : TestFunction V ℝ ⊤) :
    IntegrableOn (fun x ↦ fderiv ℝ (f : ℂ → ℝ) x (G x)) (Ω : Set ℂ) := by
  have hcont := f.contDiff.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := (f.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hcont
  have heval : Continuous (fun t : (ℂ →L[ℝ] ℝ) × ℂ ↦ t.1 t.2) :=
    continuous_fst.clm_apply continuous_snd
  apply (hG.norm.const_mul B).mono' (heval.comp_aestronglyMeasurable
    (hcont.aestronglyMeasurable.prodMk hG.aestronglyMeasurable))
  exact Eventually.of_forall fun x ↦ ((fderiv ℝ (f : ℂ → ℝ) x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))

/-- If the divergence vanishes on a neighborhood of each point of the test
support, its pairing against the test vanishes on the full domain. -/
theorem integral_fderiv_eq_zero_of_locally_zero_on_support
    {Ω : TopologicalSpace.Opens ℂ} {G : ℂ → ℂ} (hG : IntegrableOn G (Ω : Set ℂ))
    (f : TestFunction Ω ℝ ⊤)
    (hlocal : ∀ x ∈ tsupport (f : ℂ → ℝ), ∃ U : TopologicalSpace.Opens ℂ,
      x ∈ U ∧ U ≤ Ω ∧ ∀ φ : TestFunction U ℝ ⊤,
      (∫ y in (U : Set ℂ), fderiv ℝ (φ : ℂ → ℝ) y (G y)) = 0) :
    (∫ y in (Ω : Set ℂ), fderiv ℝ (f : ℂ → ℝ) y (G y)) = 0 := by
  classical
  let K := tsupport (f : ℂ → ℝ)
  choose U hxU hUΩ htest using fun x : K ↦ hlocal x x.property
  have hcover : K ⊆ ⋃ i : K, (U i : Set ℂ) := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU _⟩
  obtain ⟨t, ht⟩ := f.hasCompactSupport.elim_finite_subcover _ (fun i ↦ (U i).isOpen) hcover
  have ht' : K ⊆ ⋃ i : t, (U i : Set ℂ) := by
    intro x hx
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hi'⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ)
    (isClosed_tsupport (f : ℂ → ℝ)) _ (fun i : t ↦ (U i).isOpen) ht'
  let ψ (i : t) : TestFunction (U i) ℝ ⊤ :=
    ⟨(ρ i : ℂ → ℝ) * (f : ℂ → ℝ), ((ρ i).contMDiff.contDiff).mul f.contDiff,
      f.hasCompactSupport.mul_left, tsupport_mul_subset_left.trans (hρ i)⟩
  have hf : (f : ℂ → ℝ) = fun x ↦ ∑ i : t, ψ i x := by
    funext x
    change f x = ∑ i : t, ρ i x * f x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ K
    · rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one hx, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hpiece (i : t) : (∫ y in (Ω : Set ℂ), fderiv ℝ (ψ i : ℂ → ℝ) y (G y)) = 0 := by
    let F (y : ℂ) := fderiv ℝ (ψ i : ℂ → ℝ) y (G y)
    have hzero : ∀ y ∉ U i, F y = 0 := by
      intro y hy
      simp [F, fderiv_of_notMem_tsupport ℝ (fun h ↦ hy ((ψ i).tsupport_subset h))]
    have hall (s : Set ℂ) (hs : (U i : Set ℂ) ⊆ s) : (∫ y in s, F y) = ∫ y, F y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ hzero y (fun hu ↦ hy (hs hu)))
    exact ((hall _ (hUΩ i)).trans (hall _ Subset.rfl).symm).trans (htest i (ψ i))
  have hD (x : ℂ) : fderiv ℝ (f : ℂ → ℝ) x (G x) =
      ∑ i : t, fderiv ℝ (ψ i : ℂ → ℝ) x (G x) := by
    rw [hf, fderiv_fun_sum (fun i _ ↦ (ψ i).contDiff.differentiable (by simp) x)]
    simp
  simp_rw [hD]
  rw [integral_finsetSum _ (fun i _ ↦ integrableOn_derivative_pairing hG (ψ i))]
  simp [hpiece]

/-- Tests supported away from a prescribed point are annihilated when the
field has weak divergence zero locally throughout the punctured domain. -/
theorem integral_fderiv_eq_zero_off_point_of_locally_zero
    {Ω : TopologicalSpace.Opens ℂ} {p : ℂ} {G : ℂ → ℂ}
    (hG : IntegrableOn G (Ω : Set ℂ))
    (hlocal : ∀ x ∈ Ω, x ≠ p → ∃ U : TopologicalSpace.Opens ℂ,
      x ∈ U ∧ U ≤ Ω ∧ ∀ φ : TestFunction U ℝ ⊤,
      (∫ y in (U : Set ℂ), fderiv ℝ (φ : ℂ → ℝ) y (G y)) = 0)
    (f : TestFunction Ω ℝ ⊤) (hp : p ∉ tsupport (f : ℂ → ℝ)) :
    (∫ y in (Ω : Set ℂ), fderiv ℝ (f : ℂ → ℝ) y (G y)) = 0 :=
  integral_fderiv_eq_zero_of_locally_zero_on_support hG f fun x hx ↦
    hlocal x (f.tsupport_subset hx) (fun he ↦ hp (he ▸ hx))

end CriticalPoint
