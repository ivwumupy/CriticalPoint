module

public import CriticalPoint.Geometry.Surface
public import CriticalPoint.Geometry.RiemannianVolume
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CriticalPoint.Geometry.SurfaceUniqueContinuation
import CriticalPoint.Geometry.RiemannianVolumePositive
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# L1 annihilators of actual conformal eigenfunction sources

On a compact Hausdorff preconnected smooth Borel surface, let `u` be a nonzero
smooth eigenfunction for the actual metric `g`. An integrable scalar `W`,
continuous away from one point, vanishes almost everywhere if
`∫ W * φ * u dvol_g = 0` for every smooth real test `φ`.

Smooth-test separation first gives `W*u = 0` almost everywhere. Its local
integrability follows from that of `W` and continuity of `u`; compactness also
makes all the smooth test products integrable. The actual volume has full
support, so the product vanishes pointwise away from the exceptional point.
If `W` were nonzero there, its nonzero locus would contain a nonempty open
set on which `u` vanishes. Weak unique continuation for the actual
Laplace–Beltrami equation contradicts the nonzero eigenfunction hypothesis.
Null singletons for the actual volume finish the almost-everywhere conclusion.

Source: the parameter-image annihilator condition in Uhlenbeck, *Generic
properties of eigenfunctions* (1976), Proposition 2.10, pp. 1067–1069, and
the dimension-two conformal variation remark following Theorem 8, p. 1076.
This supplies one step of the genericity input cited by Gu–Yau,
`critical-points.pdf`, p. 2. For positive eigenvalues the actual conformal
sources are smooth multiples of `u`, up to a nonzero constant. This lemma
itself requires neither positivity, simplicity nor normalization. It retains
the exact metric bundle, Levi-Civita Laplacian and Riemannian volume.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- An L1 annihilator of all smooth multiples of a nonzero actual eigenfunction
vanishes almost everywhere if it is continuous off one point. -/
theorem ae_eq_zero_of_conformal_source_annihilator
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ) (p : M) (W : M → ℝ) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    IsEigenfunction u lam →
    Integrable W (riemannianVolume g) →
    ContinuousOn W ({p}ᶜ) →
    (∀ φ : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ φ →
      (∫ x, W x * φ x * u x ∂riemannianVolume g) = 0) →
    W =ᵐ[riemannianVolume g] 0 := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hu hW hWcont hann
  have hprod : LocallyIntegrable (fun x ↦ W x * u x) (riemannianVolume g) :=
    hW.locallyIntegrable.mul_continuous hu.1.continuous
  have hprod_ae : (fun x ↦ W x * u x) =ᵐ[riemannianVolume g] 0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero model hprod
    intro φ hφ _
    simpa only [smul_eq_mul, mul_left_comm, mul_assoc] using hann φ hφ
  have hprod_eq : EqOn (fun x ↦ W x * u x) 0 ({p}ᶜ) :=
    (riemannianVolume g).eqOn_open_of_ae_eq (ae_restrict_of_ae hprod_ae)
      isOpen_compl_singleton (hWcont.mul hu.1.continuous.continuousOn) continuousOn_const
  have hzero : EqOn W 0 ({p}ᶜ) := by
    intro x hx
    by_contra hWx
    let V : Set M := {p}ᶜ ∩ W ⁻¹' ({0}ᶜ)
    have hV : IsOpen V :=
      hWcont.isOpen_inter_preimage isOpen_compl_singleton isOpen_compl_singleton
    have hVne : V.Nonempty := ⟨x, hx, hWx⟩
    have huV : EqOn u 0 V := by
      intro y hy
      exact (mul_eq_zero.mp (hprod_eq hy.1)).resolve_left hy.2
    apply hu.2.1
    apply eq_zero_of_surface_laplacian_eq_mul_of_zero_on_open
      g u (fun _ ↦ -lam) hu.1 continuous_const _ V hV hVne huV
    intro y
    simpa only [neg_neg, neg_mul] using congrArg Neg.neg (hu.2.2 y)
  filter_upwards [(riemannianVolume g).ae_ne p] with x hx
  exact hzero hx

end CriticalPoint
