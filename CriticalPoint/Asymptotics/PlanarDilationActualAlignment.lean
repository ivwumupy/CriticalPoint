module

public import CriticalPoint.Analysis.PlanarDilationGradientAlignment
public import CriticalPoint.Asymptotics.PlanarDilationWeakExtraction
public import CriticalPoint.Asymptotics.PlanarDilationActualGradient
public import CriticalPoint.Asymptotics.PlanarDilationWeakDivergence
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-! Transverse alignment of the actual dilated gradient projections in Proposition 6.8. -/

public noncomputable section
open Real MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff Topology Manifold
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

private theorem actual_log_energy_weak_derivative {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 ((U ∘ J) x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ (U ∘ J) x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (U ∘ J)) x)))
    (hp : ∀ᵐ z ∂volume, 0 < helmholtzEnergy U z) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    let a := helmholtzDilation U R
    let V := fun x ↦ log (R^2 * a x^2 + ‖fderiv ℝ a x‖^2)
    let H := fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ V z)
    MemLp H (3/2) (dilationDiskMeasure n) ∧ HasLogEndWeakGradient (dilationDiskOpen n) V H := by
  intro a V H
  let μ := dilationDiskMeasure n
  let m := diskMean (fun z ↦ log (helmholtzEnergy U z)) R
  let v := centeredDilationLogEnergy U R
  have he : (U ∘ J) ∘ J.symm = U := by ext z; simp
  have hUJ : ContDiff ℝ ∞ (U ∘ J) := hU.comp J.toContinuousLinearEquiv.contDiff
  have hg := s.planar_dilation_weak_derivative (U := U ∘ J) hφ hUJ hu hd hdd J.symm
    (he.symm ▸ hp) hR (by positivity : 0 < (n : ℝ)+1) m
  rw [he] at hg
  have hW : HasLogEndWeakGradient (dilationDiskOpen n) v
      (fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ v z)) := hg.2.2
  obtain ⟨B,_,hB⟩ := s.complex_dilation_gradient_bounds (U := U ∘ J) hφ hUJ hu hd hdd J.symm
    (n+1) (by positivity)
  rw [he] at hB
  have hF : MemLp (fderiv ℝ v) (3/2) μ := ((hB R hR).2.2 m).trans_lt ENNReal.ofReal_lt_top
  have hloc : ∀ᵐ z ∂μ, V =ᶠ[𝓝 z] v := ae_restrict_of_ae (helmholtzDilation_log_agrees_ae hU hp hR)
  have hH : H =ᵐ[μ] (fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ v z)) :=
    hloc.mono fun z hx ↦ congrArg (InnerProductSpace.toDual ℝ ℂ).symm hx.fderiv_eq
  refine ⟨?_,fun b ψ ↦ ?_⟩
  · apply (memLp_congr_ae hH).mpr
    exact (InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hF
  · calc
      _ = ∫ z, v z * fderiv ℝ (ψ : ℂ → ℝ) z b ∂μ :=
        integral_congr_ae (hloc.mono fun z hz ↦ congrArg (· * fderiv ℝ (ψ : ℂ → ℝ) z b) hz.self_of_nhds)
      _ = -(∫ z, inner ℝ ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ v z)) b * ψ z ∂μ) :=
        hW b ψ
      _ = _ := congrArg Neg.neg (integral_congr_ae (hH.mono fun z hz ↦ by rw [hz]))

/-- The weak projection balance forces the limiting gradient to lie in the
image of the extracted rank-one projection on each fixed dilation disk. -/
theorem planar_dilation_actual_alignment {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z) (hn : U ≠ 0)
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    (hj : ∀ K : Set Plane, IsCompact K → ∀ i ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ i (s.rescaled (φ j))) (iteratedFDeriv ℝ i (U ∘ J)) atTop K)
    (R : ℕ → ℝ) (hR : ∀ l, 0 < R l) (n : ℕ) (k : ℕ → ℕ)
    (w : ℂ → ℝ) (G : ℂ → ℂ) (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n))
    (hL : PlanarDilationWeakLimit U R n k w G A) :
    let Q (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := 1 - (π/2) •
      (show Matrix (Fin 2) (Fin 2) ℝ from fun i j ↦ A i j z)
    (∀ᵐ z ∂dilationDiskMeasure n, (Q z).IsSymm ∧ (Q z).trace = 1 ∧ Q z * Q z = Q z) →
    (∀ i j, Tendsto (fun l ↦ eLpNorm (fun z ↦
      planarGradientProjectionEntry (helmholtzDilation U (R (k l))) i j z - Q z i j) 3
        (dilationDiskMeasure n)) atTop (𝓝 0)) →
    (∀ i (ψ : TestFunction (dilationDiskOpen n) ℝ ⊤),
      (∑ j, ∫ z, Q z i j * fderiv ℝ (ψ : ℂ → ℝ) z (planarCoordinateAxis j) ∂dilationDiskMeasure n) =
        ∫ z, ψ z * ∑ j, Q z i j * inner ℝ (G z) (planarCoordinateAxis j) ∂dilationDiskMeasure n) →
    ∀ᵐ z ∂dilationDiskMeasure n, ∀ i, ∑ j, Q z i j * inner ℝ (G z) (planarCoordinateAxis j) =
      inner ℝ (G z) (planarCoordinateAxis i) := by
  intro Q hQ hc ht
  let μ := dilationDiskMeasure n
  let a := R ∘ k
  let u := fun l ↦ helmholtzDilation U (a l)
  let V := fun l x ↦ log ((a l)^2 * u l x^2 + ‖fderiv ℝ (u l) x‖^2)
  let f := fun l ↦ centeredDilationLogEnergy U (a l)
  have heq : (U ∘ J) ∘ J.symm = U := by ext z; simp
  have hD (x : Plane) := fderiv_limits_of_iteratedFDeriv x
    (fun i hi ↦ (hj {x} isCompact_singleton i hi).tendsto_at (mem_singleton x))
  have hpt (x : Plane) := (hu {x} isCompact_singleton).tendsto_at (mem_singleton x)
  have hUJ : ContDiff ℝ ∞ (U ∘ J) := hU.comp J.toContinuousLinearEquiv.contDiff
  have hp : ∀ᵐ z ∂volume, 0 < helmholtzEnergy U z := by
    filter_upwards [ae_fderiv_ne_zero_of_helmholtz U hU he hn] with z hz
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  have hag (l : ℕ) := s.actual_log_energy_weak_derivative hφ J hU hpt
    (fun x ↦ (hD x).1) (fun x ↦ (hD x).2) hp (hR (k l)) n
  have hV (l : ℕ) : V l =ᵐ[μ] f l :=
    ae_restrict_of_ae ((helmholtzDilation_log_agrees_ae hU hp (hR (k l))).mono
      fun _ hz ↦ hz.self_of_nhds)
  have hd := s.complex_dilation_divergence_bounds hφ hUJ hpt
    (fun x ↦ (hD x).1) (fun x ↦ (hD x).2) J.symm (heq.symm ▸ he)
    (n+1) (by positivity)
  rw [heq] at hd
  obtain ⟨B,_,hB⟩ := hd
  apply planarDilation_gradient_alignment n u a
    (fun l ↦ contDiff_const.mul (hU.comp (contDiff_id.const_smul (a l))))
    (fun l ↦ helmholtzDilation_equation U hU he (a l)) w G A hL.scalar_three.1
    (fun l ↦ (memLp_congr_ae (hV l)).mpr (hL.scalar_three.2.1 l))
    (hL.scalar_three.2.2.congr (fun l ↦ eLpNorm_congr_ae ((hV l).symm.sub EventuallyEq.rfl)))
    hL.gradient.1 (fun l ↦ (hag l).1) (hL.gradw _) (fun l ↦ (hag l).2) hL.tensor
    hQ hc ⟨B,fun l i ↦ (hB _ (hR (k l)) i).2⟩ _ ht
  intro l i ψ
  have h := s.helmholtzDilation_row_ibp hφ hUJ hpt (fun x ↦ (hD x).1)
    (fun x ↦ (hD x).2) J.symm (heq.symm ▸ he) (heq.symm ▸ hp) (hR (k l)) n i ψ
  rwa [heq] at h

end CriticalPoint.SphereWavelengthSequence
