module

public import CriticalPoint.Spectral.ReducedGeometricResolvent
public import CriticalPoint.Analysis.SurfaceEllipticRegularity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Smooth solutions of the actual reduced Laplace equation

On a compact Hausdorff smooth Borel surface, fix a normalized smooth
positive-eigenvalue eigenfunction of the original metric Laplacian whose
native resolvent eigenspace has dimension at most one. The actual bounded
self-adjoint reduced inverse has a unique smooth representative on every
smooth source. This representative solves `(-Δ_g - lam) v = f - (∫ f*u) u`
and satisfies `∫ v*u = 0`, with all integrals against the original Riemannian
volume. Uniqueness holds among all smooth solutions satisfying that equation
and orthogonality, without assuming their L2 class is the reduced inverse.

Write `J` for the native smooth-to-L2 map, `R` for the geometric resolvent,
and `S` for the reduced inverse constructed in `ReducedGeometricResolvent`.
For `q = f - (∫ f*u) u`, the identity `(I - (lam+1) R) S = R (I - P)`
shows that `h1RieszSolution g ((lam+1) • S(J f) + J q)` has L2 class `S(J f)`.
Its defining Riesz identity gives the actual forced H1 weak equation.
`exists_smooth_representative_of_h1_weak_forced` provides a smooth H1
representative, and the original shifted-Laplacian resolvent identity and
full support of the volume give the pointwise PDE. The identity `P S = 0`
gives orthogonality. For uniqueness, pair the reduced identity with an
orthogonal kernel element; symmetry and the genuine resolvent energy identity
force its H1 Riesz solution to vanish, hence the element itself vanishes.

This is the smooth reduced-inverse input to the Uhlenbeck Theorem 8 genericity
argument cited by Gu–Yau, `critical-points.pdf`, p. 2, underlying Theorem 1.2;
see Uhlenbeck, pp. 1063–1064, for the elliptic inverse background. The proof
uses the production manifold, smooth metric, Levi-Civita Laplacian, H1
completion and Riemannian volume, with exactly the bundle instance of `g`.
-/

public section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private theorem smooth_metricL2_inner (g : SmoothMetric M)
    (u v : C^∞⟮model, M; ℝ⟯) :
    inner ℝ (h1ToL2 g (smoothToH1 g u)) (h1ToL2 g (smoothToH1 g v)) =
      ∫ x, u x * v x ∂riemannianVolume g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h1ToL2_coeFn g u, h1ToL2_coeFn g v] with x hu hv
  simp only [hu, hv, Real.inner_apply]

private theorem smooth_metricL2_injective (g : SmoothMetric M) :
    Function.Injective (fun u : C^∞⟮model, M; ℝ⟯ ↦ h1ToL2 g (smoothToH1 g u)) := by
  intro u v h
  change h1ToL2 g (smoothToH1 g u) = h1ToL2 g (smoothToH1 g v) at h
  have hu := h1ToL2_coeFn g u
  have hv := h1ToL2_coeFn g v
  rw [h] at hu
  apply Subtype.ext
  exact (riemannianVolume g).eq_of_ae_eq (hu.symm.trans hv)
    u.contMDiff.continuous v.contMDiff.continuous

private theorem reduced_kernel_eq_zero (g : SmoothMetric M) (a : ℝ)
    (U : Lp ℝ 2 (riemannianVolume g))
    (S : Lp ℝ 2 (riemannianVolume g) →L[ℝ] Lp ℝ 2 (riemannianVolume g))
    (hS : (ContinuousLinearMap.id ℝ _ - a • geometricResolvent g).comp S =
      (geometricResolvent g).comp
        (ContinuousLinearMap.id ℝ _ - InnerProductSpace.rankOne ℝ U U))
    (d : Lp ℝ 2 (riemannianVolume g))
    (hd : d - a • geometricResolvent g d = 0) (horth : inner ℝ U d = 0) : d = 0 := by
  have hSd := congrArg (fun T ↦ T d) hS
  change S d - a • geometricResolvent g (S d) =
    geometricResolvent g (d - inner ℝ U d • U) at hSd
  rw [horth, zero_smul, sub_zero] at hSd
  have hzero : inner ℝ (geometricResolvent g d) d = 0 := by
    calc
      _ = inner ℝ (S d - a • geometricResolvent g (S d)) d := by rw [hSd]
      _ = inner ℝ (S d) (d - a • geometricResolvent g d) := by
        have hsym := geometricResolvent_isSymmetric g (S d) d
        change inner ℝ (geometricResolvent g (S d)) d =
          inner ℝ (S d) (geometricResolvent g d) at hsym
        rw [inner_sub_left, real_inner_smul_left, inner_sub_right,
          real_inner_smul_right, hsym]
      _ = 0 := by rw [hd, inner_zero_right]
  have hz : h1RieszSolution g d = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact (geometricResolvent_inner_self g d).symm.trans hzero
  apply h1RieszSolution_injective g
  exact hz.trans (map_zero (h1RieszSolution g)).symm

/-- The native reduced inverse at a normalized simple positive eigenfunction
maps every smooth forcing to the unique smooth orthogonal solution of the
original reduced Laplace equation. -/
theorem exists_smooth_reduced_solution (g : SmoothMetric M)
    (lam : ℝ) (hlam : 0 < lam) (u : C^∞⟮model, M; ℝ⟯)
    (heigen : letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      IsEigenfunction (u : M → ℝ) lam)
    (hnorm : ‖h1ToL2 g (smoothToH1 g u)‖ = 1)
    (hsimple : Module.finrank ℝ
      (Module.End.eigenspace (geometricResolvent g).toLinearMap (lam + 1)⁻¹) ≤ 1) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let U := h1ToL2 g (smoothToH1 g u)
    let P := InnerProductSpace.rankOne ℝ U U
    ∃ S : Lp ℝ 2 (riemannianVolume g) →L[ℝ] Lp ℝ 2 (riemannianVolume g),
      IsSelfAdjoint S ∧ S U = 0 ∧
      ((ContinuousLinearMap.id ℝ _ - (lam + 1) • geometricResolvent g).comp S =
        (geometricResolvent g).comp (ContinuousLinearMap.id ℝ _ - P)) ∧
      P.comp S = 0 ∧
      ∀ f : C^∞⟮model, M; ℝ⟯, ∃ v : C^∞⟮model, M; ℝ⟯,
        h1ToL2 g (smoothToH1 g v) = S (h1ToL2 g (smoothToH1 g f)) ∧
        (∀ x, -laplacian v x - lam * v x =
          f x - (∫ y, f y * u y ∂riemannianVolume g) * u x) ∧
        (∫ x, v x * u x ∂riemannianVolume g) = 0 ∧
        ∀ w : C^∞⟮model, M; ℝ⟯,
          (∀ x, -laplacian w x - lam * w x =
            f x - (∫ y, f y * u y ∂riemannianVolume g) * u x) →
          (∫ x, w x * u x ∂riemannianVolume g) = 0 → w = v := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := Lp ℝ 2 (riemannianVolume g)
  let J : C^∞⟮model, M; ℝ⟯ →ₗ[ℝ] E := (h1ToL2 g).toLinearMap.comp (smoothToH1 g)
  let U : E := J u
  let P : E →L[ℝ] E := InnerProductSpace.rankOne ℝ U U
  obtain ⟨S, hsa, hSU, hAS, hPS⟩ :=
    exists_reduced_geometricResolvent g lam hlam u heigen hnorm hsimple
  refine ⟨S, hsa, hSU, hAS, hPS, ?_⟩
  intro f
  let c : ℝ := ∫ x, f x * u x ∂riemannianVolume g
  let q : C^∞⟮model, M; ℝ⟯ := f - c • u
  have hinner : inner ℝ U (J f) = c := by
    rw [real_inner_comm]
    exact smooth_metricL2_inner g f u
  have hQ : J q = J f - P (J f) := by
    change J (f - c • u) = J f - inner ℝ U (J f) • U
    rw [map_sub, map_smul, hinner]
  have hshift : S (J f) - (lam + 1) • geometricResolvent g (S (J f)) =
      geometricResolvent g (J q) := by
    have h := congrArg (fun T ↦ T (J f)) hAS
    change S (J f) - (lam + 1) • geometricResolvent g (S (J f)) =
      geometricResolvent g (J f - P (J f)) at h
    rwa [← hQ] at h
  let b : E := (lam + 1) • S (J f) + J q
  let z : H1 g := h1RieszSolution g b
  have hJz : h1ToL2 g z = S (J f) := by
    change geometricResolvent g ((lam + 1) • S (J f) + J q) = S (J f)
    rw [map_add, map_smul, ← hshift]
    abel
  have hweak : ∀ t : C^∞⟮model, M; ℝ⟯,
      inner ℝ z (smoothToH1 g t) =
        (1 + lam) * inner ℝ (h1ToL2 g z) (h1ToL2 g (smoothToH1 g t)) +
          inner ℝ (h1ToL2 g (smoothToH1 g q)) (h1ToL2 g (smoothToH1 g t)) := by
    intro t
    rw [h1RieszSolution_inner]
    change inner ℝ ((lam + 1) • S (J f) + J q) (J t) = _
    rw [inner_add_left, real_inner_smul_left, hJz]
    change (lam + 1) * inner ℝ (S (J f)) (J t) + inner ℝ (J q) (J t) =
      (1 + lam) * inner ℝ (S (J f)) (J t) + inner ℝ (J q) (J t)
    rw [add_comm lam 1]
  obtain ⟨v, hv⟩ := exists_smooth_representative_of_h1_weak_forced g z lam q hweak
  have hJv : J v = S (J f) := by
    change h1ToL2 g (smoothToH1 g v) = S (J f)
    rw [hv, hJz]
  have hR : geometricResolvent g b = h1ToL2 g (smoothToH1 g v) :=
    hJz.trans hJv.symm
  have hsource := (geometricResolvent_eq_smooth_iff g b v).mp hR
  have hsmooth : smoothOneSubLaplacian g v = (lam + 1) • v + q := by
    apply smooth_metricL2_injective g
    change J (smoothOneSubLaplacian g v) = J ((lam + 1) • v + q)
    rw [map_add, map_smul, hJv]
    exact hsource.symm
  have hpde : ∀ x, -laplacian v x - lam * v x = f x - c * u x := by
    intro x
    have h := congrArg (fun w : C^∞⟮model, M; ℝ⟯ ↦ w x) hsmooth
    change v x - laplacian v x = (lam + 1) * v x + (f x - c * u x) at h
    linarith
  have hnormU : ‖U‖ = 1 := hnorm
  have hU0 : U ≠ 0 := norm_ne_zero_iff.mp (by rw [hnormU]; norm_num)
  have horth : inner ℝ U (J v) = 0 := by
    have h := congrArg (fun T ↦ T (J f)) hPS
    change inner ℝ U (S (J f)) • U = 0 at h
    rw [hJv]
    exact (smul_eq_zero.mp h).resolve_right hU0
  have horthInt : (∫ x, v x * u x ∂riemannianVolume g) = 0 := by
    rw [← smooth_metricL2_inner, real_inner_comm]
    exact horth
  refine ⟨v, hJv, hpde, horthInt, ?_⟩
  intro w hw hworth
  have hwshift : smoothOneSubLaplacian g w = (lam + 1) • w + q := by
    apply Subtype.ext
    funext x
    change w x - laplacian w x = (lam + 1) * w x + (f x - c * u x)
    have hx := hw x
    change -laplacian w x - lam * w x = f x - c * u x at hx
    linarith
  have hwR := geometricResolvent_apply_smoothOneSubLaplacian g w
  change geometricResolvent g (J (smoothOneSubLaplacian g w)) = J w at hwR
  rw [hwshift, map_add, map_smul, map_add, map_smul] at hwR
  have hwR' : J w - (lam + 1) • geometricResolvent g (J w) =
      geometricResolvent g (J q) :=
    sub_eq_iff_eq_add.mpr (hwR.symm.trans (add_comm _ _))
  have hvR : J v - (lam + 1) • geometricResolvent g (J v) =
      geometricResolvent g (J q) := by rw [hJv]; exact hshift
  have hd : (J w - J v) - (lam + 1) • geometricResolvent g (J w - J v) = 0 := by
    rw [map_sub, smul_sub]
    calc
      _ = (J w - (lam + 1) • geometricResolvent g (J w)) -
          (J v - (lam + 1) • geometricResolvent g (J v)) := by abel
      _ = 0 := by rw [hwR', hvR, sub_self]
  have hwinner : inner ℝ U (J w) = 0 := by
    rw [real_inner_comm]
    exact (smooth_metricL2_inner g w u).trans hworth
  have hdorth : inner ℝ U (J w - J v) = 0 := by
    rw [inner_sub_right, hwinner, horth, sub_self]
  apply smooth_metricL2_injective g
  exact sub_eq_zero.mp (reduced_kernel_eq_zero g (lam + 1) U S hAS
    (J w - J v) hd hdorth)

end CriticalPoint
