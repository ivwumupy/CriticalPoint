module

public import CriticalPoint.Analysis.SurfaceForcedRegularity
import CriticalPoint.Genericity.ConformalSourceAnnihilator
import CriticalPoint.Geometry.OrthogonalFirstJetTests
import CriticalPoint.Spectral.PointJetGreenRepresentation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Surjectivity of actual conformal eigenfunction first jets

On a compact Hausdorff preconnected smooth Borel surface, fix a normalized
smooth eigenfunction `u` of the original metric at a positive eigenvalue `lam`,
whose native resolvent eigenspace has dimension at most one. We construct the
real-linear smooth response `R` uniquely determined by

`(-Δ_g - lam) (R φ) = 2*lam*(φ - ∫ φ*u²) * u`, with `∫ (R φ)*u = 0`.

At every point, the map `φ ↦ ((R φ)(p), d(R φ)(p))` is onto the real value
and actual continuous cotangent fiber. No restriction to nonnodal points or
hypothesis about the response image is imposed. All integrals are against the
original Riemannian volume, and the Laplacian uses exactly the bundle instance
`⟨g.toRiemannianMetric⟩`. The normalization is in that fixed original volume,
as required for the reduced response of `exp(2*t*φ)g`.

The genuine smooth reduced inverse constructs the response on the source
`2*lam*φ*u`; its native L2 identity and full support of the volume prove
linearity. To prove surjectivity, take a linear functional annihilating the
first-jet image. Finite-dimensional biduality writes it as
`a*f(p) + d f(p)(b)`. Its proved point-jet Green representative `W` has zero
pairing with `u`. The response equation and orthogonality therefore give
`∫ W*φ*u = 0` for every smooth `φ`. Smooth-test separation and actual unique
continuation, packaged in `ConformalSourceAnnihilator`, imply `W = 0` almost
everywhere. The Green identity then kills the functional on every smooth
`u`-orthogonal test. Such tests realize all actual first jets by
`OrthogonalFirstJetTests`, so the annihilator is zero and the image is the
whole first-jet space. Compactness supplies integrability of all smooth
factors, including the product of the L1 Green representative with them.

Source: Gu–Yau, `critical-points.pdf`, p.2, invokes Uhlenbeck's genericity
Theorem 8 in the proof of Theorem 1.2. Uhlenbeck (1976), Proposition 2.10,
pp.1067–1069, supplies the Green-duality strategy; Proposition 3.3,
pp.1072–1073, uses simultaneous value and derivative functionals. The remark
on p.1076 explicitly permits global conformal variations and reduces their
annihilator equation in dimension two to `W*u=0`. The Green representation,
unique continuation and prescribed jets used here are proved production
results, not assumed source properties. This theorem supplies the response
maps for finite simultaneous direction selection and finite-band density.
-/

public section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private theorem smoothL2_injective (g : SmoothMetric M) :
    Function.Injective (fun u : C^∞⟮model, M; ℝ⟯ ↦ h1ToL2 g (smoothToH1 g u)) := by
  intro u v h
  change h1ToL2 g (smoothToH1 g u) = h1ToL2 g (smoothToH1 g v) at h
  have hu := h1ToL2_coeFn g u
  have hv := h1ToL2_coeFn g v
  rw [h] at hu
  apply Subtype.ext
  exact (riemannianVolume g).eq_of_ae_eq (hu.symm.trans hv)
    u.contMDiff.continuous v.contMDiff.continuous

private def smoothFirstJet (p : M) :
    C^∞⟮model, M; ℝ⟯ →ₗ[ℝ] ℝ × (TangentSpace model p →L[ℝ] ℝ) where
  toFun f := (f p, mvfderiv model f p)
  map_add' f h := by
    apply Prod.ext
    · rfl
    · exact mvfderiv_add (f.contMDiff.mdifferentiable (by simp) p)
        (h.contMDiff.mdifferentiable (by simp) p)
  map_smul' c f := by
    apply Prod.ext
    · rfl
    · change mvfderiv model (fun x ↦ c • f x) p = c • mvfderiv model f p
      simpa only [Pi.smul_apply, mvfderiv_const, ContinuousLinearMap.zero_smulRight,
        add_zero] using
        (mvfderiv_fun_smul (a := fun _ : M ↦ c) mdifferentiableAt_const
          (f.contMDiff.mdifferentiable (by simp) p))

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] in
private theorem jetDual_representation (p : M)
    (ell : (ℝ × (TangentSpace model p →L[ℝ] ℝ)) →ₗ[ℝ] ℝ) :
    ∃ a : ℝ, ∃ b : TangentSpace model p,
      ∀ z : ℝ × (TangentSpace model p →L[ℝ] ℝ), ell z = a * z.1 + z.2 b := by
  let L : Module.Dual ℝ (Module.Dual ℝ (TangentSpace model p)) :=
    (ell.comp (LinearMap.inr ℝ ℝ (TangentSpace model p →L[ℝ] ℝ))).comp
      LinearMap.toContinuousLinearMap.toLinearMap
  let b := (Module.evalEquiv ℝ (TangentSpace model p)).symm L
  refine ⟨ell (1, 0), b, ?_⟩
  rintro ⟨r, A⟩
  have hA : A b = ell (0, A) :=
    Module.apply_evalEquiv_symm_apply ℝ (TangentSpace model p) A.toLinearMap L
  have hsum : (r, A) = r • (1, (0 : TangentSpace model p →L[ℝ] ℝ)) + (0, A) := by
    simp
  conv_lhs => rw [hsum, map_add, map_smul]
  change r * ell (1, 0) + ell (0, A) = ell (1, 0) * r + A b
  rw [hA, mul_comm r]

private theorem exists_conformal_response (g : SmoothMetric M)
    (lam : ℝ) (hlam : 0 < lam) (u : C^∞⟮model, M; ℝ⟯)
    (heigen : letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      IsEigenfunction (u : M → ℝ) lam)
    (hnorm : ‖h1ToL2 g (smoothToH1 g u)‖ = 1)
    (hsimple : Module.finrank ℝ
      (Module.End.eigenspace (geometricResolvent g).toLinearMap (lam + 1)⁻¹) ≤ 1) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ R : C^∞⟮model, M; ℝ⟯ →ₗ[ℝ] C^∞⟮model, M; ℝ⟯,
      ∀ φ : C^∞⟮model, M; ℝ⟯,
        (∀ x, -laplacian (R φ) x - lam * R φ x =
          2 * lam * (φ x - ∫ y, φ y * u y ^ 2 ∂riemannianVolume g) * u x) ∧
        (∫ x, R φ x * u x ∂riemannianVolume g) = 0 ∧
        ∀ w : C^∞⟮model, M; ℝ⟯,
          (∀ x, -laplacian w x - lam * w x =
            2 * lam * (φ x - ∫ y, φ y * u y ^ 2 ∂riemannianVolume g) * u x) →
          (∫ x, w x * u x ∂riemannianVolume g) = 0 → w = R φ := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨S, _, _, _, _, hsol⟩ :=
    exists_smooth_reduced_solution g lam hlam u heigen hnorm hsimple
  let J := (h1ToL2 g).toLinearMap.comp (smoothToH1 g)
  let F : C^∞⟮model, M; ℝ⟯ →ₗ[ℝ] C^∞⟮model, M; ℝ⟯ :=
    { toFun := fun φ ↦ (2 * lam) • (φ * u)
      map_add' := fun φ ψ ↦ by
        apply Subtype.ext
        funext x
        change 2 * lam * ((φ x + ψ x) * u x) =
          2 * lam * (φ x * u x) + 2 * lam * (ψ x * u x)
        ring
      map_smul' := fun c φ ↦ by
        apply Subtype.ext
        funext x
        change 2 * lam * ((c * φ x) * u x) = c * (2 * lam * (φ x * u x))
        ring }
  choose v hvJ hvP hvO hvuniq using fun φ ↦ hsol (F φ)
  change ∀ φ, J (v φ) = S (J (F φ)) at hvJ
  let R : C^∞⟮model, M; ℝ⟯ →ₗ[ℝ] C^∞⟮model, M; ℝ⟯ :=
    { toFun := v
      map_add' := fun φ ψ ↦ by
        apply smoothL2_injective g
        change J (v (φ + ψ)) = J (v φ + v ψ)
        rw [map_add, hvJ, hvJ, hvJ, map_add, map_add, map_add]
      map_smul' := fun c φ ↦ by
        apply smoothL2_injective g
        change J (v (c • φ)) = J (c • v φ)
        rw [map_smul, hvJ, hvJ, map_smul, map_smul, map_smul] }
  refine ⟨R, fun φ ↦ ?_⟩
  have hsource (x : M) : F φ x - (∫ y, F φ y * u y ∂riemannianVolume g) * u x =
      2 * lam * (φ x - ∫ y, φ y * u y ^ 2 ∂riemannianVolume g) * u x := by
    have hi : (∫ y, F φ y * u y ∂riemannianVolume g) =
        2 * lam * ∫ y, φ y * u y ^ 2 ∂riemannianVolume g := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y ↦ by
        change (2 * lam * (φ y * u y)) * u y = 2 * lam * (φ y * u y ^ 2)
        ring
    rw [hi]
    change 2 * lam * (φ x * u x) - _ = _
    ring
  refine ⟨fun x ↦ (hvP φ x).trans (hsource x), hvO φ, ?_⟩
  intro w hw hwo
  exact hvuniq φ w (fun x ↦ (hw x).trans (hsource x).symm) hwo

variable [PreconnectedSpace M]

/-- At a normalized simple positive eigenpair, the unique smooth orthogonal
conformal response is linear and realizes every value and actual cotangent
vector at every point, including the nodal set of the eigenfunction. -/
theorem surjective_conformal_eigenfunction_firstJet_response (g : SmoothMetric M)
    (lam : ℝ) (hlam : 0 < lam) (u : C^∞⟮model, M; ℝ⟯)
    (heigen : letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      IsEigenfunction (u : M → ℝ) lam)
    (hnorm : ‖h1ToL2 g (smoothToH1 g u)‖ = 1)
    (hsimple : Module.finrank ℝ
      (Module.End.eigenspace (geometricResolvent g).toLinearMap (lam + 1)⁻¹) ≤ 1) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ R : C^∞⟮model, M; ℝ⟯ →ₗ[ℝ] C^∞⟮model, M; ℝ⟯,
      (∀ φ : C^∞⟮model, M; ℝ⟯,
        (∀ x, -laplacian (R φ) x - lam * R φ x =
          2 * lam * (φ x - ∫ y, φ y * u y ^ 2 ∂riemannianVolume g) * u x) ∧
        (∫ x, R φ x * u x ∂riemannianVolume g) = 0 ∧
        ∀ w : C^∞⟮model, M; ℝ⟯,
          (∀ x, -laplacian w x - lam * w x =
            2 * lam * (φ x - ∫ y, φ y * u y ^ 2 ∂riemannianVolume g) * u x) →
          (∫ x, w x * u x ∂riemannianVolume g) = 0 → w = R φ) ∧
      ∀ p : M, Function.Surjective
        (fun φ : C^∞⟮model, M; ℝ⟯ ↦ (R φ p, mvfderiv model (R φ) p)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨R, hR⟩ := exists_conformal_response g lam hlam u heigen hnorm hsimple
  refine ⟨R, hR, fun p ↦ ?_⟩
  let T := (smoothFirstJet p).comp R
  change Function.Surjective T
  rw [← LinearMap.range_eq_top, ← Submodule.dualAnnihilator_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro ell hell
  change ell = 0
  obtain ⟨a, b, hab⟩ := jetDual_representation p ell
  have hann (φ : C^∞⟮model, M; ℝ⟯) :
      a * R φ p + mvfderiv model (R φ) p b = 0 := by
    rw [← hab (R φ p, mvfderiv model (R φ) p)]
    exact (Submodule.mem_dualAnnihilator ell).mp hell (T φ) ⟨φ, rfl⟩
  obtain ⟨W, hWi, hWs, hWui, hWu, hgreen⟩ :=
    exists_pointJet_green_representative g lam hlam u heigen hnorm hsimple p a b
  have hWzero : W =ᵐ[riemannianVolume g] 0 := by
    apply ae_eq_zero_of_conformal_source_annihilator g u lam p W
      heigen hWi hWs.continuousOn
    intro φ hφ
    let ψ : C^∞⟮model, M; ℝ⟯ := ⟨φ, hφ⟩
    have horth : (∫ x, u x * R ψ x ∂riemannianVolume g) = 0 := by
      simpa only [mul_comm] using (hR ψ).2.1
    have hzero : (∫ x, W x * (-laplacian (R ψ) x - lam * R ψ x)
        ∂riemannianVolume g) = 0 := by
      rw [(hgreen (R ψ) (R ψ).contMDiff).2.2, hann, horth, mul_zero, sub_zero]
    have hI : Integrable (fun x ↦ W x * φ x * u x) (riemannianVolume g) := by
      have hi := hWi.mul_of_top_left
        ((hφ.continuous.mul u.contMDiff.continuous).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      exact hi.congr (Filter.Eventually.of_forall fun x ↦ (mul_assoc (W x) (φ x) (u x)).symm)
    have hfun : (fun x ↦ W x * (-laplacian (R ψ) x - lam * R ψ x)) =
        fun x ↦ (2 * lam) * (W x * φ x * u x) -
          (2 * lam * ∫ y, φ y * u y ^ 2 ∂riemannianVolume g) * (W x * u x) := by
      funext x
      rw [(hR ψ).1 x]
      change W x * (2 * lam * (φ x - ∫ y, φ y * u y ^ 2 ∂riemannianVolume g) * u x) = _
      ring
    rw [hfun, integral_sub (hI.const_mul _) (hWui.const_mul _),
      integral_const_mul, integral_const_mul, hWu, mul_zero, sub_zero] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) hlam.ne')
  apply LinearMap.ext
  intro z
  obtain ⟨f, hf, hfp, hdf, _, hfu⟩ :=
    exists_smooth_orthogonal_prescribed_firstJet g u u.contMDiff heigen.2.1 p z.1 z.2
  have huf : (∫ x, u x * f x ∂riemannianVolume g) = 0 := by
    simpa only [mul_comm] using hfu
  have hzero : (∫ x, W x * (-laplacian f x - lam * f x) ∂riemannianVolume g) = 0 := by
    calc
      _ = ∫ _ : M, (0 : ℝ) ∂riemannianVolume g := by
        apply integral_congr_ae
        filter_upwards [hWzero] with x hx
        simp only [Pi.zero_apply] at hx
        rw [hx, zero_mul]
      _ = 0 := integral_zero _ _
  have hjet := (hgreen f hf).2.2
  rw [hzero, huf, mul_zero, sub_zero, hfp, hdf] at hjet
  exact (hab z).trans hjet.symm

end CriticalPoint
