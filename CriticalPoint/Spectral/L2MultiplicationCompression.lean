module

public import CriticalPoint.Analysis.ContinuousL2Multiplier
public import CriticalPoint.Geometry.RiemannianVolume
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonscalar smooth multiplication on arbitrary native metric L2 families

For the original smooth metric on a compact Hausdorff smooth Borel surface,
every finite orthonormal family in the original real L2 space of rank at least
two admits a native smooth real coefficient whose full multiplication
compression is nonscalar. The multiplier is literally the existing continuous
coefficient operator on the same native L2 space and Riemannian volume. Family
members need only be L2 classes: no smooth representative, L4 membership,
eigenfunction regularity, connectedness or unique continuation is assumed.

The multiplier's actual almost-everywhere action and the native L2 inner
product identify each compression entry with the original integral of the
coefficient times the two L2 representatives. Holder gives L1 for all products.
If every smooth coefficient had scalar compression, its first off-diagonal
entry would vanish and its first two diagonal entries would agree for every
smooth compact test. Native smooth-test uniqueness on the original manifold
and measure makes the first product zero and the two squares equal almost
everywhere. Elementary real algebra then makes the first member zero in the
actual L2 space, contradicting its orthonormal unit norm. This argument does not
select smooth representatives or infer field regularity from L2 membership.

Source role: the nonscalar multiplication prerequisite for splitting actual
multiple spectral subspaces in the Uhlenbeck genericity route, *Generic
properties of eigenfunctions* (1976), cited by Gu–Yau, `critical-points.pdf`,
p. 2, Theorem 1.2. This extends the smooth-family prerequisite to arbitrary
native L2 families. Conformal derivative identification, spectral-window
stability, and actual splitting or genericity remain separate later results.
-/

public section

open Bundle MeasureTheory Matrix Filter
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace CriticalPoint

private theorem multiplicationCompression_pairing
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    (a : C(X, ℝ)) (f k : Lp ℝ 2 μ) :
    inner ℝ (continuousL2Multiplier μ a f) k = ∫ x, a x * f x * k x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [continuousL2Multiplier_ae μ a f] with x hx
  rw [hx, Real.inner_apply]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- Every finite original metric L2 orthonormal family of rank at least two
admits a native smooth multiplier with nonscalar full compression. -/
theorem exists_nonscalar_L2_multiplication_compression (g : SmoothMetric M)
    {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Lp ℝ 2 (riemannianVolume g))
    (hf : Orthonormal ℝ f) :
    ∃ φ : C^∞⟮model, M; ℝ⟯, ∀ c : ℝ,
      Matrix.of (fun i j : Fin n ↦ inner ℝ
        (continuousL2Multiplier (riemannianVolume g) ⟨φ, φ.contMDiff.continuous⟩ (f i))
        (f j)) ≠ Matrix.scalar (Fin n) c := by
  classical
  by_contra h
  simp only [not_exists, not_forall, not_not] at h
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := by simp [i₀, i₁]
  have h01 (φ : C^∞⟮model, M; ℝ⟯) :
      ∫ x, φ x * f i₀ x * f i₁ x ∂riemannianVolume g = 0 := by
    obtain ⟨c, hc⟩ := h φ
    have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i₀ i₁) hc
    simp only [Matrix.of_apply, multiplicationCompression_pairing] at he
    simpa [Matrix.scalar_apply, Matrix.diagonal_apply, hij] using he
  have hdiag (φ : C^∞⟮model, M; ℝ⟯) :
      ∫ x, φ x * f i₀ x * f i₀ x ∂riemannianVolume g =
        ∫ x, φ x * f i₁ x * f i₁ x ∂riemannianVolume g := by
    obtain ⟨c, hc⟩ := h φ
    have he0 := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i₀ i₀) hc
    have he1 := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i₁ i₁) hc
    simp only [Matrix.of_apply, multiplicationCompression_pairing] at he0 he1
    calc
      _ = c := by simpa [Matrix.scalar_apply, Matrix.diagonal_apply] using he0
      _ = _ := by simpa [Matrix.scalar_apply, Matrix.diagonal_apply] using he1.symm
  have hprod : Integrable (fun x ↦ f i₀ x * f i₁ x) (riemannianVolume g) :=
    (Lp.memLp (f i₀)).integrable_mul (Lp.memLp (f i₁))
  have hsq0 : Integrable (fun x ↦ f i₀ x * f i₀ x) (riemannianVolume g) :=
    (Lp.memLp (f i₀)).integrable_mul (Lp.memLp (f i₀))
  have hsq1 : Integrable (fun x ↦ f i₁ x * f i₁ x) (riemannianVolume g) :=
    (Lp.memLp (f i₁)).integrable_mul (Lp.memLp (f i₁))
  have hprod0 : ∀ᵐ x ∂riemannianVolume g, f i₀ x * f i₁ x = 0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero model hprod.locallyIntegrable
    intro φ hφ _
    simpa only [smul_eq_mul, ContMDiffMap.coeFn_mk, mul_assoc] using h01 ⟨φ, hφ⟩
  have hsquare : ∀ᵐ x ∂riemannianVolume g,
      f i₀ x * f i₀ x - f i₁ x * f i₁ x = 0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero model (hsq0.sub hsq1).locallyIntegrable
    intro φ hφ _
    have hφtop : MemLp φ ⊤ (riemannianVolume g) :=
      hφ.continuous.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        (riemannianVolume g)
    have h0 : Integrable (fun x ↦ φ x * (f i₀ x * f i₀ x)) (riemannianVolume g) :=
      (hsq0.mul_of_top_left hφtop).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
    have h1 : Integrable (fun x ↦ φ x * (f i₁ x * f i₁ x)) (riemannianVolume g) :=
      (hsq1.mul_of_top_left hφtop).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
    simp only [smul_eq_mul, Pi.sub_apply, mul_sub, integral_sub h0 h1]
    have he := hdiag ⟨φ, hφ⟩
    simp only [ContMDiffMap.coeFn_mk, mul_assoc] at he
    exact sub_eq_zero.mpr he
  have hfzero : f i₀ = 0 := by
    apply Lp.ext
    filter_upwards [hprod0, hsquare, Lp.coeFn_zero ℝ 2 (riemannianVolume g)] with x hp hs hz
    rw [hz]
    rcases mul_eq_zero.mp hp with h0 | h1
    · exact h0
    · rw [h1, mul_zero, sub_zero] at hs
      exact mul_self_eq_zero.mp hs
  have hn0 := hf.1 i₀
  rw [hfzero, norm_zero] at hn0
  norm_num at hn0

end CriticalPoint
