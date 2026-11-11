module

public import CriticalPoint.Spectral.ReducedGeometricResolvent
public import CriticalPoint.Geometry.SurfacePointJetParametrix
public import CriticalPoint.Analysis.SurfaceLocalForcedRegularity
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Point-jet Green representatives for the actual Laplacian

On a compact Hausdorff smooth Borel surface, fix a normalized smooth eigenfunction
`u` of the original metric Laplacian at a positive eigenvalue `lam`, with simple
native resolvent eigenspace. For every point `p`, scalar `a` and actual tangent
vector `b`, the functional `ell(f) = a*f(p) + mvfderiv model f p b` has a real
L1 representative `W`, smooth off `p`, with

* `∫ W*u = 0`;
* `∫ W*(-Δ_g f - lam*f) = ell(f) - ell(u)*∫ u*f` for every smooth `f`.

All integrals use the original Riemannian volume, and their integrability is
part of the conclusion. The metric bundle is exactly `⟨g.toRiemannianMetric⟩`;
the Laplacian is the production Levi-Civita trace and the differential is the
actual manifold differential. This is the Green representation needed for simultaneous value and first-derivative
surjectivity of conformal eigenfunction responses.

The proved surface parametrix gives L1 `F` and L2 `r`, both smooth off the pole,
with `∫ F*(-Δ_g f - lam*f) = ell(f) + ∫ r*f`. Testing on `u` determines
`c = ∫ r*u = -ell(u)`. Apply the genuine reduced inverse `S` to the L2 class
of `r`. Its operator identity constructs a native H1 element with L2 class
`S r` and forcing `r-c*u`. Local forced regularity gives a representative `v`
smooth off `p`; the null-singleton theorem makes it a representative globally
almost everywhere. The completed H1 Green pairing proves its smooth-test
identity, and the reduced projection identity gives `∫ v*u = 0`. Finally set
`W = F-v-(∫ F*u)*u`. Normalization and the genuine Green pairing with the
eigenfunction give the two claimed identities. No inverse, regularity or Green
representation is an additional hypothesis.

Source: Gu–Yau, `critical-points.pdf`, p.2, invokes Uhlenbeck genericity for
Theorem 1.2. Uhlenbeck (1976), p.1063 and Proposition 2.10, pp.1067–1069,
use modified Green functions and their first pole derivatives; Proposition 3.3,
pp.1072–1073, uses simultaneous value and derivative functionals. We prove the
needed one-functional representation directly from the checked prerequisites,
without relying on the Green properties stated without proof on p.1063.
-/

public section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private theorem integrable_mul_continuous (g : SmoothMetric M)
    {v t : M → ℝ} (hv : Integrable v (riemannianVolume g)) (ht : Continuous t) :
    Integrable (fun x ↦ v x * t x) (riemannianVolume g) :=
  hv.mul_of_top_left (ht.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private theorem metricL2_inner_smooth (g : SmoothMetric M)
    (V : Lp ℝ 2 (riemannianVolume g)) (v : M → ℝ)
    (hv : v =ᵐ[riemannianVolume g] V) (t : C^∞⟮model, M; ℝ⟯) :
    inner ℝ V (h1ToL2 g (smoothToH1 g t)) =
      ∫ x, v x * t x ∂riemannianVolume g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv, h1ToL2_coeFn g t] with x hx ht
  simp only [← hx, ht, Real.inner_apply]

/-- Every point value and tangent derivative functional has an integrable
representative for the actual reduced Laplace equation, smooth off its pole. -/
theorem exists_pointJet_green_representative (g : SmoothMetric M) (lam : ℝ)
    (hlam : 0 < lam) (u : C^∞⟮model, M; ℝ⟯)
    (heigen : letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      IsEigenfunction (u : M → ℝ) lam)
    (hnorm : ‖h1ToL2 g (smoothToH1 g u)‖ = 1)
    (hsimple : Module.finrank ℝ
      (Module.End.eigenspace (geometricResolvent g).toLinearMap (lam + 1)⁻¹) ≤ 1)
    (p : M) (a : ℝ) (b : TangentSpace model p) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ W : M → ℝ,
      Integrable W (riemannianVolume g) ∧
      ContMDiffOn model 𝓘(ℝ, ℝ) ∞ W ({p}ᶜ) ∧
      Integrable (fun x ↦ W x * u x) (riemannianVolume g) ∧
      (∫ x, W x * u x ∂riemannianVolume g) = 0 ∧
      ∀ f : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
        Integrable (fun x ↦ W x * (-laplacian f x - lam * f x))
          (riemannianVolume g) ∧
        Integrable (fun x ↦ u x * f x) (riemannianVolume g) ∧
        (∫ x, W x * (-laplacian f x - lam * f x) ∂riemannianVolume g) =
          a * f p + mvfderiv model f p b -
            (a * u p + mvfderiv model u p b) *
              ∫ x, u x * f x ∂riemannianVolume g := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := Lp ℝ 2 (riemannianVolume g)
  let J : C^∞⟮model, M; ℝ⟯ →ₗ[ℝ] E := (h1ToL2 g).toLinearMap.comp (smoothToH1 g)
  let U : E := J u
  change ‖U‖ = 1 at hnorm
  have hJinner (X : E) (f : M → ℝ) (hf : f =ᵐ[riemannianVolume g] X)
      (t : C^∞⟮model, M; ℝ⟯) : inner ℝ X (J t) =
        ∫ x, f x * t x ∂riemannianVolume g := metricL2_inner_smooth g X f hf t
  have hU : (u : M → ℝ) =ᵐ[riemannianVolume g] U := (h1ToL2_coeFn g u).symm
  have huL2 : MemLp (u : M → ℝ) 2 (riemannianVolume g) :=
    u.contMDiff.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hui : Integrable (u : M → ℝ) (riemannianVolume g) := huL2.integrable (by norm_num)
  obtain ⟨F, r, hFi, hrL2, hFs, hrs, hparam⟩ :=
    exists_surface_pointJet_parametrix g lam p a b
  let R : E := hrL2.toLp r
  let c := ∫ x, r x * u x ∂riemannianVolume g
  have hc : c = -(a * u p + mvfderiv model u p b) := by
    have h := (hparam u u.contMDiff).2.2
    have hz : (∫ x, F x * (-laplacian u x - lam * u x) ∂riemannianVolume g) = 0 := by
      have heq : (fun x ↦ F x * (-laplacian u x - lam * u x)) = fun _ ↦ (0 : ℝ) := by
        funext x
        rw [heigen.2.2 x, sub_self, mul_zero]
      rw [heq, integral_zero]
    rw [hz] at h
    dsimp [c]
    linarith
  have hUR : inner ℝ U R = c := by
    rw [real_inner_comm]
    exact hJinner R r hrL2.coeFn_toLp.symm u
  obtain ⟨S, _hsa, _hSU, hAS, hPS⟩ :=
    exists_reduced_geometricResolvent g lam hlam u heigen hnorm hsimple
  let V : E := S R
  let Q : E := R - c • U
  let B : E := (lam + 1) • V + Q
  let z : H1 g := h1RieszSolution g B
  have hshiftV : V - (lam + 1) • geometricResolvent g V = geometricResolvent g Q := by
    have h := congrArg (fun T ↦ T R) hAS
    change V - (lam + 1) • geometricResolvent g V =
      geometricResolvent g (R - inner ℝ U R • U) at h
    rwa [hUR] at h
  have hJz : h1ToL2 g z = V := by
    change geometricResolvent g ((lam + 1) • V + Q) = V
    rw [map_add, map_smul, ← hshiftV]
    abel
  let q : M → ℝ := fun x ↦ r x - c * u x
  have hqL2 : MemLp q 2 (riemannianVolume g) := hrL2.sub (huL2.const_mul c)
  have hqs : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ q ({p}ᶜ) :=
    hrs.sub (contMDiffOn_const.mul u.contMDiff.contMDiffOn)
  have hQ : (Q : M → ℝ) =ᵐ[riemannianVolume g] q := by
    filter_upwards [Lp.coeFn_sub R (c • U), Lp.coeFn_smul c U,
      hrL2.coeFn_toLp, hU] with x hsub hsmul hr hu
    change (R - c • U) x = r x - c * u x
    rw [hsub]
    change R x - (c • U) x = _
    rw [hsmul, hr]
    simp only [Pi.smul_apply, smul_eq_mul, ← hu]
  have hB : (B : M → ℝ) =ᵐ[riemannianVolume g]
      (fun x ↦ (1 + lam) * h1ToL2 g z x + q x) := by
    filter_upwards [Lp.coeFn_add ((lam + 1) • V) Q,
      Lp.coeFn_smul (lam + 1) V, hQ] with x hadd hsmul hqx
    change ((lam + 1) • V + Q) x = _
    rw [hadd]
    change ((lam + 1) • V) x + Q x = _
    rw [hsmul, hqx, hJz]
    simp only [Pi.smul_apply, smul_eq_mul, add_comm lam 1]
  have hweak (t : C^∞⟮model, M; ℝ⟯) :
      inner ℝ z (smoothToH1 g t) =
        ∫ x, ((1 + lam) * h1ToL2 g z x + q x) * t x ∂riemannianVolume g := by
    rw [h1RieszSolution_inner]
    exact metricL2_inner_smooth g B _ hB.symm t
  obtain ⟨v, hvs, hvlocal⟩ := exists_smoothOn_representative_of_h1_local_forcing
    g z q hqL2 ({p}ᶜ) isOpen_compl_singleton hqs lam (fun t _ ↦ hweak t)
  have hv : v =ᵐ[riemannianVolume g] V := by
    have hfull : (riemannianVolume g).restrict ({p}ᶜ) = riemannianVolume g :=
      Measure.restrict_eq_self_of_ae_mem (by
        simpa only [mem_compl_iff, mem_singleton_iff] using (riemannianVolume g).ae_ne p)
    rw [hfull, hJz] at hvlocal
    exact hvlocal
  have hvi : Integrable v (riemannianVolume g) :=
    ((Lp.memLp V).integrable (by norm_num)).congr hv.symm
  have hVorth : inner ℝ U V = 0 := by
    have h := congrArg (fun T ↦ T R) hPS
    change inner ℝ U V • U = 0 at h
    have hU0 : U ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
    exact (smul_eq_zero.mp h).resolve_right hU0
  have hvorth : (∫ x, v x * u x ∂riemannianVolume g) = 0 := by
    rw [← hJinner V v hv u, real_inner_comm]
    exact hVorth
  have huunit : (∫ x, u x * u x ∂riemannianVolume g) = 1 := by
    rw [← hJinner U u hU u]
    change inner ℝ U U = 1
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  have hus : smoothOneSubLaplacian g u = (lam + 1) • u := by
    apply Subtype.ext
    funext x
    change u x - laplacian u x = (lam + 1) * u x
    have h := heigen.2.2 x
    linarith
  have htest (t : C^∞⟮model, M; ℝ⟯) :
      (∫ x, v x * (-laplacian t x - lam * t x) ∂riemannianVolume g) =
        (∫ x, r x * t x ∂riemannianVolume g) -
          c * ∫ x, u x * t x ∂riemannianVolume g := by
    let Ht : C^∞⟮model, M; ℝ⟯ := smoothOneSubLaplacian g t - (lam + 1) • t
    have hHt (x : M) : Ht x = -laplacian t x - lam * t x := by
      change (t x - laplacian t x) - (lam + 1) * t x = _
      ring
    have hpair := h1_green_pairing g z t
    rw [h1RieszSolution_inner, hJz] at hpair
    change inner ℝ B (J t) = inner ℝ V (J (smoothOneSubLaplacian g t)) at hpair
    have hVH : inner ℝ V (J Ht) = inner ℝ Q (J t) := by
      change inner ℝ V (J (smoothOneSubLaplacian g t - (lam + 1) • t)) = _
      rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, ← hpair]
      change inner ℝ ((lam + 1) • V + Q) (J t) - (lam + 1) * inner ℝ V (J t) = _
      rw [inner_add_left, real_inner_smul_left]
      ring
    calc
      _ = inner ℝ V (J Ht) := by
        rw [hJinner V v hv Ht]
        simp only [hHt]
      _ = inner ℝ Q (J t) := hVH
      _ = inner ℝ R (J t) - c * inner ℝ U (J t) := by
        change inner ℝ (R - c • U) (J t) = _
        rw [inner_sub_left, real_inner_smul_left]
      _ = _ := by
        rw [hJinner R r hrL2.coeFn_toLp.symm t, hJinner U u hU t]
  have hutest (t : C^∞⟮model, M; ℝ⟯) :
      (∫ x, u x * (-laplacian t x - lam * t x) ∂riemannianVolume g) = 0 := by
    let Ht : C^∞⟮model, M; ℝ⟯ := smoothOneSubLaplacian g t - (lam + 1) • t
    have hHt (x : M) : Ht x = -laplacian t x - lam * t x := by
      change (t x - laplacian t x) - (lam + 1) * t x = _
      ring
    have hpair : inner ℝ U (J (smoothOneSubLaplacian g t)) =
        (lam + 1) * inner ℝ U (J t) := by
      calc
        _ = inner ℝ (smoothToH1 g u) (smoothToH1 g t) :=
          (h1_green_pairing g (smoothToH1 g u) t).symm
        _ = inner ℝ (smoothToH1 g t) (smoothToH1 g u) := real_inner_comm _ _
        _ = inner ℝ (J t) (J (smoothOneSubLaplacian g u)) :=
          h1_green_pairing g (smoothToH1 g t) u
        _ = (lam + 1) * inner ℝ U (J t) := by
          rw [hus, map_smul, real_inner_smul_right, real_inner_comm U (J t)]
    have hUH : inner ℝ U (J Ht) = 0 := by
      change inner ℝ U (J (smoothOneSubLaplacian g t - (lam + 1) • t)) = _
      rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, hpair, sub_self]
    rw [hJinner U u hU Ht] at hUH
    simpa only [hHt] using hUH
  let d := ∫ x, F x * u x ∂riemannianVolume g
  let W : M → ℝ := fun x ↦ F x - v x - d * u x
  have hWi : Integrable W (riemannianVolume g) := (hFi.sub hvi).sub (hui.const_mul d)
  have hWs : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ W ({p}ᶜ) :=
    (hFs.sub hvs).sub (contMDiffOn_const.mul u.contMDiff.contMDiffOn)
  have hWpair (t : M → ℝ) (ht : Continuous t) :
      (∫ x, W x * t x ∂riemannianVolume g) =
        (∫ x, F x * t x ∂riemannianVolume g) -
          (∫ x, v x * t x ∂riemannianVolume g) -
            d * ∫ x, u x * t x ∂riemannianVolume g := by
    have hFt := integrable_mul_continuous g hFi ht
    have hvt := integrable_mul_continuous g hvi ht
    have hut := integrable_mul_continuous g hui ht
    have hdiff : Integrable (fun x ↦ F x * t x - v x * t x) (riemannianVolume g) :=
      hFt.sub hvt
    calc
      _ = ∫ x, (F x * t x - v x * t x) - d * (u x * t x) ∂riemannianVolume g := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by dsimp [W]; ring
      _ = _ := by
        rw [integral_sub hdiff (hut.const_mul d), integral_sub hFt hvt,
          integral_const_mul]
  refine ⟨W, hWi, hWs, integrable_mul_continuous g hWi u.contMDiff.continuous, ?_, ?_⟩
  · rw [hWpair u u.contMDiff.continuous, hvorth, huunit]
    dsimp only [d]
    ring
  · intro f hf
    let t : C^∞⟮model, M; ℝ⟯ := ⟨f, hf⟩
    have hH : Continuous (fun x ↦ -laplacian f x - lam * f x) :=
      (laplacian_contMDiff f hf).continuous.neg.sub (continuous_const.mul hf.continuous)
    refine ⟨integrable_mul_continuous g hWi hH,
      integrable_mul_continuous g hui hf.continuous, ?_⟩
    rw [hWpair _ hH, hparam f hf |>.2.2]
    change (a * f p + mvfderiv model f p b + ∫ x, r x * f x ∂riemannianVolume g) -
      (∫ x, v x * (-laplacian t x - lam * t x) ∂riemannianVolume g) -
        d * (∫ x, u x * (-laplacian t x - lam * t x) ∂riemannianVolume g) = _
    rw [htest t, hutest t, hc]
    change (a * f p + mvfderiv model f p b + ∫ x, r x * f x ∂riemannianVolume g) -
      ((∫ x, r x * f x ∂riemannianVolume g) -
        -(a * u p + mvfderiv model u p b) * ∫ x, u x * f x ∂riemannianVolume g) - d * 0 = _
    ring

end CriticalPoint
