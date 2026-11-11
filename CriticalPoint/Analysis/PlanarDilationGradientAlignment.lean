module

public import CriticalPoint.Analysis.PlanarDilationDeterminant
public import CriticalPoint.Analysis.PlanarDilationDivergencePointwise
public import CriticalPoint.Analysis.PlanarDilationTransverse
import CriticalPoint.Analysis.PlanarDivergenceIdentification
import CriticalPoint.Analysis.PlanarGradientProjection
import CriticalPoint.Algebra.TransverseProjection
import Mathlib.Tactic

/-! The limiting gradient is fixed by the planar dilation projection, §4.3. -/

public noncomputable section
open MeasureTheory Set Filter Laplacian
open scoped ENNReal ContDiff Topology
namespace CriticalPoint

/-- Apply the finite-stage complementary balance to an extracted Helmholtz
sequence on one disk. A further extraction of its two divergences identifies
the transverse component of the already fixed gradient and projection. -/
theorem planarDilation_gradient_alignment (k : ℕ) (u : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hu : ∀ l, ContDiff ℝ ∞ (u l)) (he : ∀ l z, -Δ (u l) z = (R l)^2 * u l z)
    (w : ℂ → ℝ) (G : ℂ → ℂ) (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure k)) :
    let μ := dilationDiskMeasure k
    let V := fun l x ↦ Real.log ((R l)^2 * u l x^2 + ‖fderiv ℝ (u l) x‖^2)
    let H := fun l x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (V l) x)
    let Q (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := 1 - (Real.pi/2) •
      (show Matrix (Fin 2) (Fin 2) ℝ from fun i j ↦ A i j z)
    MemLp w 3 μ → (∀ l, MemLp (V l) 3 μ) →
    Tendsto (fun l ↦ eLpNorm (V l - w) 3 μ) atTop (𝓝 0) →
    MemLp G (3/2) μ → (∀ l, MemLp (H l) (3/2) μ) →
    HasLogEndWeakGradient (dilationDiskOpen k) w G →
    (∀ l, HasLogEndWeakGradient (dilationDiskOpen k) (V l) (H l)) →
    (∀ i j (ψ : Lp ℝ 2 μ), Tendsto (fun l ↦ ∫ z,
      planarWeightedComplementEntry (u l) (R l) i j z * ψ z ∂μ) atTop
      (𝓝 (∫ z, A i j z * ψ z ∂μ))) →
    (∀ᵐ z ∂μ, (Q z).IsSymm ∧ (Q z).trace = 1 ∧ Q z * Q z = Q z) →
    (∀ i j, Tendsto (fun l ↦ eLpNorm (fun z ↦ planarGradientProjectionEntry (u l) i j z -
      Q z i j) 3 μ) atTop (𝓝 0)) →
    (∃ B : ℝ, ∀ l i, eLpNorm (planarWeightedComplementDiv (u l) (R l) i) (3/2) μ ≤
      ENNReal.ofReal B) →
    (∀ l i (ψ : TestFunction (dilationDiskOpen k) ℝ ⊤),
      (∫ z, planarWeightedComplementEntry (u l) (R l) i 0 z * fderiv ℝ (ψ : ℂ → ℝ) z 1 +
        planarWeightedComplementEntry (u l) (R l) i 1 z * fderiv ℝ (ψ : ℂ → ℝ) z Complex.I ∂μ) =
      -(∫ z, planarWeightedComplementDiv (u l) (R l) i z * ψ z ∂μ)) →
    (∀ i (ψ : TestFunction (dilationDiskOpen k) ℝ ⊤),
      (∑ j, ∫ z, Q z i j * fderiv ℝ (ψ : ℂ → ℝ) z (planarCoordinateAxis j) ∂μ) =
        ∫ z, ψ z * ∑ j, Q z i j * inner ℝ (G z) (planarCoordinateAxis j) ∂μ) →
    ∀ᵐ z ∂μ, ∀ i, ∑ j, Q z i j * inner ℝ (G z) (planarCoordinateAxis j) =
      inner ℝ (G z) (planarCoordinateAxis i) := by
  intro μ V H Q hw hV hVc hG hH hg hGs hA hQ hQc hDb hdiv hdivQ
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let Ω := dilationDiskOpen k
  let W := fun l i j ↦ planarWeightedComplementEntry (u l) (R l) i j
  let D := fun l i ↦ planarWeightedComplementDiv (u l) (R l) i
  let q := fun l i j ↦ planarGradientProjectionEntry (u l) i j
  let δ (i j : Fin 2) : ℝ := if i = j then 1 else 0
  let P (i j : Fin 2) (z : ℂ) := δ i j - Q z i j
  let Ps (l : ℕ) (i j : Fin 2) (z : ℂ) := δ i j - q l i j z
  let T (i j : Fin 2) (z : ℂ) := A i j z
  let c := 2/Real.pi
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have heq (i j z) : T i j z = c * P i j z := by
    change A i j z = 2/Real.pi * (δ i j - ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (Real.pi/2) • (show Matrix (Fin 2) (Fin 2) ℝ from fun a b ↦ A a b z)) i j)
    change A i j z = 2/Real.pi * (δ i j - (δ i j - Real.pi / 2 * A i j z))
    field_simp
    ring
  have hQm (i j : Fin 2) : MemLp (fun z ↦ Q z i j) ⊤ μ := by
    refine memLp_top_of_bound ?_ 1 ?_
    · change AEStronglyMeasurable (fun z ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (Real.pi/2) • (show Matrix (Fin 2) (Fin 2) ℝ from fun a b ↦ A a b z)) i j) μ
      change AEStronglyMeasurable (fun z ↦ δ i j - Real.pi / 2 * A i j z) μ
      exact aestronglyMeasurable_const.sub ((Lp.memLp (A i j)).aestronglyMeasurable.const_mul _)
    · exact hQ.mono (fun z hz ↦ projection_frobenius_entry_bounds (Q z) hz.1 hz.2.1 hz.2.2 i j)
  have hP (i j : Fin 2) : MemLp (P i j) ⊤ μ := (memLp_const (δ i j)).sub (hQm i j)
  have hT (i j : Fin 2) : MemLp (T i j) ⊤ μ := by
    change MemLp (fun z ↦ T i j z) ⊤ μ
    simp_rw [heq]
    exact (hP i j).const_mul _
  have hW (l i j) : MemLp (W l i j) ⊤ μ :=
    memLp_top_of_bound (planarWeightedComplementEntry_measurable (hu l) _ _ _).aestronglyMeasurable 2
      (.of_forall fun _ ↦ planarWeightedComplementEntry_abs_le ..)
  have hPs (l i j) : MemLp (Ps l i j) 3 μ :=
    (memLp_const (δ i j)).sub (MemLp.of_bound
      (planarGradientProjectionEntry_measurable (hu l) _ _).aestronglyMeasurable 1
      (.of_forall fun _ ↦ planarGradientProjectionEntry_abs_le ..))
  have hPc (i j : Fin 2) : Tendsto (fun l ↦ eLpNorm (Ps l i j - P i j) 3 μ) atTop (𝓝 0) := by
    apply (hQc i j).congr
    intro l
    apply eLpNorm_congr_norm_ae ((planarGradientProjectionEntry_measurable (hu l) i j).aestronglyMeasurable.sub
      (hQm i j).aestronglyMeasurable) ((hPs l i j).sub ((hP i j).mono_exponent le_top)).aestronglyMeasurable
    filter_upwards with z
    change ‖q l i j z - Q z i j‖ = ‖(δ i j - q l i j z) - (δ i j - Q z i j)‖
    rw [show (δ i j - q l i j z) - (δ i j - Q z i j) = -(q l i j z - Q z i j) by ring,norm_neg]
  obtain ⟨B,hB⟩ := hDb
  have hDm (l i) : MemLp (D l i) (3/2) μ := (hB l i).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨p,d,hp,hD⟩ := exists_planar_divergence_weak_subsequence hDm hB
  have hWc (i j) : HasBoundedWeakThreeHalvesLimit μ (fun l ↦ W (p l) i j) (T i j) :=
    boundedWeakThreeHalvesLimit_of_bounded_weakL2
      (fun l ↦ (hW (p l) i j).aestronglyMeasurable)
      (fun l ↦ .of_forall (fun _ ↦ planarWeightedComplementEntry_abs_le ..))
      (Lp.memLp _) (fun ψ ↦ (hA i j ψ).comp hp.tendsto_atTop)
  have hrow (l i) (ψ : TestFunction Ω ℝ ⊤) :
      (∑ j, ∫ z, W (p l) i j z * fderiv ℝ (ψ : ℂ → ℝ) z (planarCoordinateAxis j) ∂μ) =
      -(∫ z, D (p l) i z * ψ z ∂μ) := by
    have hi (j : Fin 2) : Integrable (fun z ↦ W (p l) i j z * fderiv ℝ (ψ : ℂ → ℝ) z
        (planarCoordinateAxis j)) μ := by
      exact (((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (ψ.hasCompactSupport.fderiv_apply ℝ (planarCoordinateAxis j))).integrableOn.mul_of_top_right (hW ..)
    rw [← integral_finsetSum _ (fun j _ ↦ hi j)]
    simpa [W,D,Fin.sum_univ_two,planarCoordinateAxis] using hdiv (p l) i ψ
  have hpoint (l i) : ∀ᵐ z ∂μ, (∑ j, W (p l) i j z * inner ℝ (H (p l) z) (planarCoordinateAxis j)) =
      -2 * ∑ j, Ps (p l) i j z * D (p l) j z := by
    apply Eventually.of_forall
    intro z
    simp only [H,InnerProductSpace.toDual_symm_apply]
    have h := planarWeightedComplement_transverse_div (hu (p l)) (R (p l)) (he (p l)) i z
    change (∑ j, Ps (p l) i j z * D (p l) j z) =
      -(1/2 : ℝ) * ∑ j, W (p l) i j z * fderiv ℝ (V (p l)) z (planarCoordinateAxis j) at h
    linarith
  have hlim := planar_transverse_limit (Ω := Ω) planarCoordinateAxis (fun l ↦ hV (p l)) hw
    (hVc.comp hp.tendsto_atTop) (fun l ↦ hH (p l)) hG (fun l ↦ hGs (p l)) hg
    (fun l ↦ hPs (p l)) (fun i j ↦ (hP i j).mono_exponent le_top)
    (fun i j ↦ (hPc i j).comp hp.tendsto_atTop)
    (fun l ↦ hW (p l)) hT hWc hD hrow hpoint
  have hid := planar_complement_divergence_identification (Ω := Ω) planarCoordinateAxis hG hQm
    (fun i ↦ (hD i).mem_limit) (fun i j ↦ .of_forall (heq i j))
    (planar_row_divergence_weak_limit (Ω := Ω) planarCoordinateAxis hWc hD hrow) hdivQ
  filter_upwards [hQ,ae_all_iff.mpr hlim,ae_all_iff.mpr hid] with z hqz ht hd
  exact projection_fixes_gradient_of_transverse_balance (Q z) (fun i j ↦ T i j z)
    (fun j ↦ inner ℝ (G z) (planarCoordinateAxis j)) (fun i ↦ d i z) hc hqz.2.2
    (fun i j ↦ heq i j z) hd ht

end CriticalPoint
