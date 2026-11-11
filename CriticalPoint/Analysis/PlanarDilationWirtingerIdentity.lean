module

public import CriticalPoint.Analysis.PlanarDilationTensorLimit
public import CriticalPoint.Analysis.WeakLogEndSystem
import CriticalPoint.Analysis.WeakProjectionCutoff
import CriticalPoint.Analysis.SmoothL2WeakJet
import Mathlib.Tactic

/-! The two real Wirtinger tests of the weighted planar projection in §5.1. -/

@[expose] public noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ComplexConjugate Topology
namespace CriticalPoint

/-- The weighted auxiliary balance of §4.2 on an open Euclidean domain. -/
def HasPlanarWeightedProjectionBalance (D : TopologicalSpace.Opens ℂ)
    (Q : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (w : ℂ → ℝ) (G : ℂ → ℂ) : Prop :=
  ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ (i : Fin 2) (φ : TestFunction D ℝ ⊤),
      (∑ j, ∫ z in (D : Set ℂ), f (w z) * Q z i j *
        fderiv ℝ (φ : ℂ → ℝ) z (planarCoordinateAxis j)) =
        -(∫ z in (D : Set ℂ), (deriv f (w z) - f (w z)) *
          (∑ j, Q z i j * inner ℝ (G z) (planarCoordinateAxis j)) * φ z)

/-- The unit constraint and complex reflection formula in (5.1) follow
from the matrix projection identities and the transverse equation. -/
theorem planar_projection_scalar_geometry (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : ℂ)
    (hQ : Q.IsSymm ∧ Q.trace = 1 ∧ Q * Q = Q)
    (hfix : ∀ i, ∑ j, Q i j * inner ℝ v (planarCoordinateAxis j) =
      inner ℝ v (planarCoordinateAxis i)) :
    let a := 2 * Q 0 0 - 1
    let b := 2 * Q 1 0
    a ^ 2 + b ^ 2 = 1 ∧ ((a : ℂ) + (b : ℂ) * Complex.I) * conj v = v := by
  intro a b
  have hs := hQ.1.apply 0 1
  have ht := hQ.2.1
  have hid := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℝ ↦ T 0 0) hQ.2.2
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at ht
  change (Q * Q) 0 0 = Q 0 0 at hid
  simp only [Matrix.mul_apply, Fin.sum_univ_two, ← hs] at hid
  have h₀ := hfix 0
  have h₁ := hfix 1
  simp [Fin.sum_univ_two, planarCoordinateAxis, Complex.inner, ← hs] at h₀ h₁
  dsimp only [a,b]
  constructor
  · nlinarith
  · apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    · linarith only [h₀]
    · linear_combination 2 * h₁ - 2 * v.im * ht

/-- Chain rule for the compact scalar weights in the weak row tests. -/
theorem hasLogEndWeakGradient_compact_weight {D : TopologicalSpace.Opens ℂ}
    [IsFiniteMeasure (volume.restrict (D : Set ℂ))] {w : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w D volume) (hG : IntegrableOn G D volume)
    (hgrad : HasLogEndWeakGradient D w G)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    HasLogEndWeakGradient D (fun z ↦ f (w z)) (fun z ↦ deriv f (w z) • G z) := by
  have hOne : HasLogEndWeakGradient D (fun _ ↦ 1) (fun _ ↦ 0) := by
    intro v ψ
    simpa using integral_mul_fderiv_test_on_open
      (f := fun _ : ℂ ↦ (1 : ℝ)) contDiffOn_const ψ v
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨L,hL⟩ := hc.deriv.exists_bound_of_continuous (hf.continuous_deriv (by simp))
  intro v φ
  have h := weak_chain_product_of_bounded hw hG (integrable_const 1) (integrable_const (0:ℂ))
    hgrad hOne zero_le_one (.of_forall fun _ ↦ by simp) f hf ((norm_nonneg _).trans (hL 0))
    hB hL v φ
  simpa only [mul_one, smul_zero, add_zero] using h

/-- The weak projection balance and the weak derivative of its scalar weight
give the real and imaginary Wirtinger tests of the weighted double angle. -/
theorem planar_projection_wirtinger_tests {D : TopologicalSpace.Opens ℂ}
    [IsFiniteMeasure (volume.restrict (D : Set ℂ))]
    {Q : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {w : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w D volume) (hG : IntegrableOn G D volume)
    (hgrad : HasLogEndWeakGradient D w G)
    (hQ : ∀ i j, IntegrableOn (fun z ↦ Q z i j) D volume)
    (hproj : ∀ᵐ z ∂volume.restrict (D : Set ℂ), (Q z).IsSymm ∧ (Q z).trace = 1)
    (hal : ∀ᵐ z ∂volume.restrict (D : Set ℂ), ∀ i, ∑ j, Q z i j *
      inner ℝ (G z) (planarCoordinateAxis j) = inner ℝ (G z) (planarCoordinateAxis i))
    (hbal : HasPlanarWeightedProjectionBalance D Q w G)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    let a := fun z ↦ 2 * Q z 0 0 - 1
    let b := fun z ↦ 2 * Q z 1 0
    let t := fun z ↦ f (w z)
    let d := fun z ↦ deriv f (w z)
    ∀ φ : TestFunction D ℝ ⊤,
      (∫ z in (D : Set ℂ), t z * a z * fderiv ℝ (φ : ℂ → ℝ) z 1 +
        t z * b z * fderiv ℝ (φ : ℂ → ℝ) z Complex.I) =
        -(∫ z in (D : Set ℂ), (d z - 2 * t z) * (G z).re * φ z) ∧
      (∫ z in (D : Set ℂ), t z * b z * fderiv ℝ (φ : ℂ → ℝ) z 1 -
        t z * a z * fderiv ℝ (φ : ℂ → ℝ) z Complex.I) =
        -(∫ z in (D : Set ℂ), (d z - 2 * t z) * (G z).im * φ z) := by
  intro a b t d φ
  let μ := volume.restrict (D : Set ℂ)
  let e := planarCoordinateAxis
  let p (i : Fin 2) (z : ℂ) := fderiv ℝ (φ : ℂ → ℝ) z (e i)
  let L (i j : Fin 2) (z : ℂ) := t z * Q z i j * p j z
  let H (i : Fin 2) (z : ℂ) := inner ℝ (G z) (e i) * φ z
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨K',hK'⟩ := hc.deriv.exists_bound_of_continuous (hf.continuous_deriv (by simp))
  have ht : MemLp t ⊤ μ := memLp_top_of_bound
    (hf.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable) K
    (.of_forall fun z ↦ hK _)
  have hd : MemLp d ⊤ μ := memLp_top_of_bound
    ((hf.continuous_deriv (by simp)).comp_aestronglyMeasurable hw.aestronglyMeasurable) K'
    (.of_forall fun z ↦ hK' _)
  have hpc (i : Fin 2) : Continuous (p i) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpm (i : Fin 2) : MemLp (p i) ⊤ μ :=
    (hpc i).memLp_of_hasCompactSupport (φ.hasCompactSupport.fderiv_apply ℝ _)
  have hL (i j : Fin 2) : Integrable (L i j) μ :=
    ((hQ i j).mul_of_top_right ht).mul_of_top_left (hpm j)
  have hT (i : Fin 2) : Integrable (fun z ↦ t z * p i z) μ :=
    (ht.integrable (by simp)).mul_of_top_left (hpm i)
  have hH (i : Fin 2) : Integrable (H i) μ :=
     (hG.inner_const (e i)).mul_of_top_left φ.memLp_top
  have hr (i : Fin 2) :
      (∫ z, L i 0 z ∂μ) + (∫ z, L i 1 z ∂μ) = -(∫ z, (d z - t z) * H i z ∂μ) := by
    have h := hbal f hf hc i φ
    rw [Fin.sum_univ_two] at h
    refine h.trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [hal] with z hz
    rw [hz i]
    exact mul_assoc ..
  have hc' (i : Fin 2) : (∫ z, t z * p i z ∂μ) = -(∫ z, d z * H i z ∂μ) := by
    refine (hasLogEndWeakGradient_compact_weight hw hG hgrad hf hc (e i) φ).trans ?_
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [d,H]
    rw [real_inner_smul_left, mul_assoc]
  have hright (i : Fin 2) : (∫ z, (d z - 2 * t z) * H i z ∂μ) =
      2 * (∫ z, (d z - t z) * H i z ∂μ) - (∫ z, d z * H i z ∂μ) := by
    have hsub : Integrable (fun z ↦ (d z - t z) * H i z) μ :=
      (hH i).mul_of_top_right (hd.sub ht)
    have hdH : Integrable (fun z ↦ d z * H i z) μ :=
      (hH i).mul_of_top_right hd
    calc
      _ = ∫ z, (2 * ((d z - t z) * H i z) - d z * H i z) ∂μ := by
        apply integral_congr_ae
        filter_upwards with z
        ring
      _ = _ := by
        rw [integral_sub (hsub.const_mul _) hdH, integral_const_mul]
  have hleft (i : Fin 2) : (∫ z, 2 * (L i 0 z + L i 1 z) - t z * p i z ∂μ) =
      -(∫ z, (d z - 2 * t z) * H i z ∂μ) := by
    have hsum : Integrable (fun z ↦ L i 0 z + L i 1 z) μ := (hL i 0).add (hL i 1)
    calc
      _ = 2 * (∫ z, (L i 0 z + L i 1 z) ∂μ) - ∫ z, t z * p i z ∂μ := by
        rw [integral_sub (hsum.const_mul _) (hT i), integral_const_mul]
      _ = 2 * (-(∫ z, (d z - t z) * H i z ∂μ)) - (-(∫ z, d z * H i z ∂μ)) := by
        rw [integral_add (hL i 0) (hL i 1), hr i, hc' i]
      _ = _ := by rw [hright i]; ring
  have go (i : Fin 2) {F : ℂ → ℝ}
      (hF : ∀ᵐ z ∂μ, F z = 2 * (L i 0 z + L i 1 z) - t z * p i z) :
      (∫ z, F z ∂μ) = -(∫ z, (d z - 2 * t z) * inner ℝ (G z) (e i) * φ z ∂μ) := by
    have h := (integral_congr_ae hF).trans (hleft i)
    simpa only [H, mul_assoc] using h
  have h0 : e 0 = 1 := by simp [e, planarCoordinateAxis]
  have h1 : e 1 = Complex.I := by simp [e, planarCoordinateAxis]
  constructor
  · convert go 0 (F := fun z ↦ t z * a z * p 0 z + t z * b z * p 1 z) ?_ using 1
    · simp [p,h0,h1,μ]
    · simp [h0,Complex.inner,μ]
    filter_upwards [hproj] with z hz
    dsimp only [a,b,L]
    rw [hz.1.apply 0 1]
    ring
  · convert go 1 (F := fun z ↦ t z * b z * p 0 z - t z * a z * p 1 z) ?_ using 1
    · simp [p,h0,h1,μ]
    · simp [h1,Complex.inner,μ]
    filter_upwards [hproj] with z hz
    have htr := hz.2
    simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two] at htr
    dsimp only [a,b,L]
    linear_combination -2 * t z * p 1 z * htr

end CriticalPoint
