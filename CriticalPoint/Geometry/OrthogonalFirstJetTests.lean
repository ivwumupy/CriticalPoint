module

public import CriticalPoint.Geometry.ChartSupportedDifferential
public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import CriticalPoint.Geometry.RiemannianVolumePositive
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Smooth orthogonal tests with arbitrary actual first jet

On the original compact Hausdorff smooth Borel surface, fix an actual smooth
metric and any nonzero smooth real function `u`. At any point, every real value
and continuous tangent covector are realized by a globally smooth function `f`
with `∫ f*u = 0` against the actual Riemannian volume. The product is proved
integrable. No eigenfunction, simplicity, normalization, or connectedness
hypothesis is needed, and no tangent metric instance is replaced.

First realize the covector by a chart-supported scalar vanishing at the point,
and add the prescribed constant value. Full support and null singletons of the
actual volume imply that `u` is nonzero at some other point. A native smooth
bump `η` centered there has closed support avoiding the prescribed point and
satisfies `∫ η*u² > 0`. Subtracting the appropriate multiple of `η*u` enforces
orthogonality. This correction vanishes on a neighborhood of the prescribed
point, so its value and actual manifold differential are unchanged. Compactness
and continuity supply every required integrability assertion.

Source role: the smooth-test separation step for the value-and-derivative
annihilator argument in Uhlenbeck (1976), Proposition 2.10, pp.1067–1069, and
Proposition 3.3, pp.1072–1073, used for the genericity input cited by Gu–Yau,
`critical-points.pdf`, p.2. The construction uses no unproved modified-Green
properties from Uhlenbeck p.1063; Green representation and conformal response
surjectivity remain separate results.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- Every actual first jet is realized by a smooth test orthogonal to any given
nonzero smooth scalar, with respect to the original Riemannian volume. -/
theorem exists_smooth_orthogonal_prescribed_firstJet (g : SmoothMetric M)
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hu0 : u ≠ 0)
    (p : M) (a : ℝ) (A : TangentSpace model p →L[ℝ] ℝ) :
    ∃ f : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ f ∧ f p = a ∧
      mvfderiv model f p = A ∧
      Integrable (fun x ↦ f x * u x) (riemannianVolume g) ∧
      (∫ x, f x * u x ∂(riemannianVolume g)) = 0 := by
  classical
  have hq : ∃ q : M, q ≠ p ∧ u q ≠ 0 := by
    by_contra h
    push Not at h
    have hne : ∀ᵐ x ∂(riemannianVolume g), x ≠ p := by
      simp [ae_iff]
    apply hu0
    apply (riemannianVolume g).eq_of_ae_eq ?_ hu.continuous continuous_const
    filter_upwards [hne] with x hx
    exact h x hx
  obtain ⟨q, hqp, huq⟩ := hq
  obtain ⟨η, _, hηS⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := model) q).mem_iff.mp
    (isClosed_singleton.isOpen_compl.mem_nhds (show q ∈ ({p} : Set M)ᶜ from hqp))
  have hη0 : (η : M → ℝ) =ᶠ[𝓝 p] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hp ↦ hηS hp (mem_singleton p))
  let w : M → ℝ := fun x ↦ η x * u x
  have hw : ContMDiff model 𝓘(ℝ, ℝ) ∞ w := η.contMDiff.mul hu
  have hw0 : w =ᶠ[𝓝 p] 0 := by
    filter_upwards [hη0] with x hx
    change η x * u x = 0
    change η x = 0 at hx
    rw [hx, zero_mul]
  have hwu : Continuous (fun x ↦ w x * u x) := hw.continuous.mul hu.continuous
  have hwuInt : Integrable (fun x ↦ w x * u x) (riemannianVolume g) :=
    hwu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmass : 0 < ∫ x, w x * u x ∂(riemannianVolume g) := by
    apply hwu.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (x := q)
    · intro x
      change η x * u x * u x ≥ 0
      rw [mul_assoc]
      exact mul_nonneg η.nonneg (mul_self_nonneg (u x))
    · change η q * u q * u q ≠ 0
      rw [η.eq_one, one_mul]
      exact mul_ne_zero huq huq
  obtain ⟨v, hv, _, _, hvp, hdv⟩ :=
    exists_chartSupported_scalar_prescribed_differential p A
  let F : M → ℝ := fun x ↦ v x + a
  have hF : ContMDiff model 𝓘(ℝ, ℝ) ∞ F := hv.add contMDiff_const
  have hFp : F p = a := by simp [F, hvp]
  have hdF : mvfderiv model F p = A := by
    change mvfderiv model (v + fun _ ↦ a) p = A
    rw [mvfderiv_add (hv.mdifferentiable (by simp) p) mdifferentiableAt_const,
      mvfderiv_const, add_zero, hdv]
  let c : ℝ := (∫ x, F x * u x ∂(riemannianVolume g)) /
    (∫ x, w x * u x ∂(riemannianVolume g))
  let f : M → ℝ := fun x ↦ F x - c * w x
  have hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f := hF.sub (contMDiff_const.mul hw)
  have hfgerm : f =ᶠ[𝓝 p] F := by
    filter_upwards [hw0] with x hx
    change w x = 0 at hx
    simp [f, hx]
  refine ⟨f, hf, hfgerm.eq_of_nhds.trans hFp, ?_, ?_, ?_⟩
  · have hd := hfgerm.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
    change mvfderiv model f p = A
    rw [mvfderiv, hd]
    exact hdF
  · exact (hf.continuous.mul hu.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · have hFu : Integrable (fun x ↦ F x * u x) (riemannianVolume g) :=
      (hF.continuous.mul hu.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      (∫ x, f x * u x ∂(riemannianVolume g)) =
          ∫ x, F x * u x - c * (w x * u x) ∂(riemannianVolume g) := by
            congr 1
            funext x
            dsimp [f]
            ring
      _ = (∫ x, F x * u x ∂(riemannianVolume g)) -
          c * (∫ x, w x * u x ∂(riemannianVolume g)) := by
            rw [integral_sub hFu (hwuInt.const_mul c), integral_const_mul]
      _ = 0 := by
        dsimp [c]
        rw [div_mul_cancel₀ _ hmass.ne', sub_self]

end CriticalPoint
