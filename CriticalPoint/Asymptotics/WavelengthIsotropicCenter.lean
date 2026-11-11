module

public import CriticalPoint.Asymptotics.SphereHelmholtzLimit
public import CriticalPoint.Analysis.PlaneWaveObstruction
import CriticalPoint.Asymptotics.WavelengthEnergyIdentity
import Mathlib.Tactic

/-! The center identity and exclusion of plane waves in Proposition 6.5 and Corollary 6.6. -/

@[expose] public noncomputable section
open Filter Set Metric Bundle Manifold VectorField
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
local notation "ℝm" => 𝓘(ℝ, ℝ)

private def chartField (Φ : PartialDiffeomorph model model Plane M ∞) (v : Plane) :
    ∀ p : M, TangentSpace model p :=
  mpullback model model Φ.symm (fun x ↦ (NormedSpace.fromTangentSpace x).symm v)

omit [IsManifold model ∞ M] in
private theorem chartField_at (Φ : PartialDiffeomorph model model Plane M ∞)
    {x : Plane} (hx : x ∈ Φ.source) (v : Plane) :
    chartField Φ v (Φ x) = mfderiv model model Φ x ((NormedSpace.fromTangentSpace x).symm v) := by
  let e := (Φ.symm.isLocalDiffeomorphAt model model ∞ (Φ.map_source hx)).mfderivToContinuousLinearEquiv
    (by simp)
  have he : (e : TangentSpace model (Φ x) →L[ℝ] _) = mfderiv model model Φ.symm (Φ x) := rfl
  have hid : (Φ.symm ∘ Φ : Plane → Plane) =ᶠ[𝓝 x] id :=
    by filter_upwards [Φ.open_source.mem_nhds hx] with y hy using Φ.left_inv hy
  have h := mfderiv_comp x (Φ.symm.mdifferentiableAt (by simp) (Φ.map_source hx))
    (Φ.mdifferentiableAt (by simp) hx)
  rw [hid.mfderiv_eq, mfderiv_id] at h
  rw [chartField, mpullback_apply, ← he, ContinuousLinearMap.inverse_equiv]
  apply e.injective
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  have hv := DFunLike.congr_fun h ((NormedSpace.fromTangentSpace x).symm v)
  exact hv

private theorem chartConstSmooth (v : Plane) (x : Plane) :
    ContMDiffAt model model.tangent ∞ (fun y : Plane ↦
      (⟨y, (NormedSpace.fromTangentSpace y).symm v⟩ : TangentBundle model Plane)) x := by
  apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
  exact contDiffAt_const

private theorem chartField_smooth (Φ : PartialDiffeomorph model model Plane M ∞)
    {x : Plane} (hx : x ∈ Φ.source) (v : Plane) :
    ContMDiffAt model model.tangent ∞ (fun y ↦ (chartField Φ v y : TangentBundle model M)) (Φ x) :=
  (chartConstSmooth v _).mpullback_vectorField_preimage
    ((Φ.symm.contMDiffOn _ (Φ.map_source hx)).contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hx)))
    ((Φ.symm.isLocalDiffeomorphAt model model ∞ (Φ.map_source hx)).isInvertible_mfderiv (by simp))
    (by simp)

private theorem chartField_bracket (Φ : PartialDiffeomorph model model Plane M ∞)
    {x : Plane} (hx : x ∈ Φ.source) (v w : Plane) :
    mlieBracket model (chartField Φ v) (chartField Φ w) (Φ x) = 0 := by
  let : IsManifold model (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let Z (a : Plane) (y : Plane) : TangentSpace model y := (NormedSpace.fromTangentSpace y).symm a
  have hz : mlieBracket model (Z v) (Z w) = 0 := by
    funext y
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    change lieBracketWithin ℝ (fun _ : Plane ↦ v) (fun _ ↦ w) univ y = 0
    rw [lieBracketWithin_univ, lieBracket_eq]
    simp
  change mlieBracket model (mpullback model model Φ.symm (Z v))
    (mpullback model model Φ.symm (Z w)) (Φ x) = _
  rw [← mpullback_mlieBracket ((chartConstSmooth v _).mdifferentiableAt (by simp))
    ((chartConstSmooth w _).mdifferentiableAt (by simp)) ((Φ.symm.contMDiffOn _ (Φ.map_source hx)).contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hx)))
    (by simp), hz, mpullback_zero, Pi.zero_apply]

omit [IsManifold model ∞ M] in
private theorem chartField_first (Φ : PartialDiffeomorph model model Plane M ∞)
    {x : Plane} (hx : x ∈ Φ.source) {f : M → ℝ} (hf : MDifferentiableAt model ℝm f (Φ x))
    (a : Plane) : fderiv ℝ (f ∘ Φ) x a = mvfderiv model f (Φ x) (chartField Φ a (Φ x)) := by
  rw [chartField_at Φ hx]
  have h := DFunLike.congr_fun (mvfderiv_comp x hf (Φ.mdifferentiableAt (by simp) hx))
    ((NormedSpace.fromTangentSpace x).symm a)
  simpa [mvfderiv_eq_fderiv] using h

private def conformalCorrection (L : Plane →L[ℝ] ℝ) (v w : Plane) : Plane :=
  (1/2 : ℝ) • (L v • w + L w • v - inner ℝ v w • (InnerProductSpace.toDual ℝ Plane).symm L)

attribute [local instance] connectionCoordinatesMetricC1

private theorem conformal_center_hessian (g : SmoothMetric M)
    (Φ : PartialDiffeomorph model model Plane M ∞) (h0 : 0 ∈ Φ.source)
    (ρ : Plane → ℝ) (hρ : DifferentiableAt ℝ ρ 0) (hρ₀ : ρ 0 = 1) (lam : ℝ)
    (hmetric : ∀ x ∈ Φ.source, ∀ v w : Plane, g.inner (Φ x)
      (mfderiv model model Φ x ((NormedSpace.fromTangentSpace x).symm v))
      (mfderiv model model Φ x ((NormedSpace.fromTangentSpace x).symm w)) =
      (ρ x / lam) * inner ℝ v w)
    (u : M → ℝ) (hu : ContMDiff model ℝm ∞ u) (v w : Plane) :
    let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    inner ℝ (hessian u (Φ 0) (chartField Φ v (Φ 0))) (chartField Φ w (Φ 0)) =
      fderiv ℝ (fderiv ℝ (u ∘ Φ)) 0 v w -
        fderiv ℝ (u ∘ Φ) 0 (conformalCorrection (fderiv ℝ ρ 0) v w) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let Y := chartField Φ
  have hGram (x : Plane) (hx : x ∈ Φ.source) (a b : Plane) :
      inner ℝ (Y a (Φ x)) (Y b (Φ x)) = ρ x / lam * inner ℝ a b := by
    simp only [Y, chartField_at Φ hx]
    exact hmetric x hx a b
  have hDGram (a b t : Plane) :
      mvfderiv model (fun p ↦ inner ℝ (Y a p) (Y b p)) (Φ 0) (Y t (Φ 0)) =
        fderiv ℝ ρ 0 t / lam * inner ℝ a b := by
    have hsm := (chartField_smooth Φ h0 a).inner_bundle (IB := model) (chartField_smooth Φ h0 b)
    rw [← chartField_first Φ h0 (hsm.mdifferentiableAt (by simp))]
    have he : ((fun p ↦ inner ℝ (Y a p) (Y b p)) ∘ Φ) =ᶠ[𝓝 0]
        (fun x ↦ ρ x / lam * inner ℝ a b) := by
      filter_upwards [Φ.open_source.mem_nhds h0] with x hx using hGram x hx a b
    rw [he.fderiv_eq]
    simp only [div_eq_mul_inv]
    rw [((hρ.hasFDerivAt.mul_const lam⁻¹).mul_const (inner ℝ a b)).fderiv]
    simp [mul_comm, mul_left_comm]
  let Γ := conformalCorrection (fderiv ℝ ρ 0) v w
  have hconn : CovariantDerivative.leviCivitaConnection model M (Y w) (Φ 0) (Y v (Φ 0)) =
      Y Γ (Φ 0) := by
    apply ext_inner_right ℝ
    intro z
    obtain ⟨z', rfl⟩ := ((Φ.isLocalDiffeomorphAt model model ∞ h0).mfderivToContinuousLinearEquiv
      (by simp)).surjective z
    let a := NormedSpace.fromTangentSpace (0 : Plane) z'
    have ha : Y a (Φ 0) = mfderiv model model Φ 0 z' := by simp [Y, chartField_at Φ h0, a]
    change inner ℝ _ (mfderiv model model Φ 0 z') = inner ℝ _ (mfderiv model model Φ 0 z')
    rw [← ha, hGram 0 h0]
    have hd (t : Plane) := (chartField_smooth Φ h0 t).mdifferentiableAt (by simp)
    have hk := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection model (M := M)).apply_eq
      model (hd v) (hd w) (hd a)
    change inner ℝ (CovariantDerivative.leviCivitaConnection model M (Y w) (Φ 0) (Y v (Φ 0)))
      (Y a (Φ 0)) = _ at hk
    simp only [chartField_bracket Φ h0, inner_zero_right, add_zero, sub_zero] at hk
    rw [hk]
    dsimp only [Y] at hDGram
    simp only [hDGram, hρ₀, Γ, conformalCorrection,
      real_inner_smul_left, inner_sub_left, inner_add_left, InnerProductSpace.toDual_symm_apply]
    rw [real_inner_comm a v]
    ring
  have hsecond : mvfderiv model (fun y ↦ mvfderiv model u y (Y w y)) (Φ 0) (Y v (Φ 0)) =
      fderiv ℝ (fderiv ℝ (u ∘ Φ)) 0 v w := by
    have hp := ((gradient_contMDiff u hu (Φ 0)).inner_bundle (IB := model)
      (chartField_smooth Φ h0 w)).mdifferentiableAt (by simp)
    have he : (fun y ↦ inner ℝ (gradient u y) (chartField Φ w y)) =
        (fun y ↦ mvfderiv model u y (Y w y)) := funext fun _ ↦ InnerProductSpace.toDual_symm_apply
    rw [he] at hp
    rw [← chartField_first Φ h0 hp]
    have he' : ((fun y ↦ mvfderiv model u y (Y w y)) ∘ Φ) =ᶠ[𝓝 0]
        (fun x ↦ fderiv ℝ (u ∘ Φ) x w) := by
      filter_upwards [Φ.open_source.mem_nhds h0] with x hx using (chartField_first Φ hx ((hu _).mdifferentiableAt (by simp)) w).symm
    have huf := (((hu.comp_contMDiffOn Φ.contMDiffOn).contDiffOn 0 h0).contDiffAt
      (Φ.open_source.mem_nhds h0))
    rw [he'.fderiv_eq, fderiv_clm_apply ((huf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
      (differentiableAt_const w), (hasFDerivAt_const w (0 : Plane)).fderiv]
    simp
  change inner ℝ (hessian u (Φ 0) (Y v (Φ 0))) (Y w (Φ 0)) = _
  rw [hessian_pairing_directional u hu (Y v) (Y w) (chartField_smooth Φ h0 w), hsecond, hconn,
    ← chartField_first Φ h0 ((hu _).mdifferentiableAt (by simp))]

namespace SphereWavelengthSequence

variable {g : SmoothMetric M} (s : SphereWavelengthSequence g)

private theorem eventually_center_identity :
    ∀ᶠ j in atTop, ∀ v w : Plane,
      fderiv ℝ (s.rescaled j) 0 v * fderiv ℝ (s.rescaled j) 0 w -
        s.rescaled j 0 * (fderiv ℝ (fderiv ℝ (s.rescaled j)) 0 v w -
          fderiv ℝ (s.rescaled j) 0 (conformalCorrection (fderiv ℝ (s.ρ j) 0) v w)) =
      ((s.rescaled j 0 ^ 2 + ‖fderiv ℝ (s.rescaled j) 0‖ ^ 2) / 2) * inner ℝ v w := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  filter_upwards [s.domains 1, s.isotropic, s.metric, s.eventually_rescaled_energy]
    with j hdom hiso hmet hen
  have h0 : 0 ∈ (s.chart j).source := hdom (by simp)
  let Φ := s.chart j
  let f := s.u j ∘ Φ
  let c := s.scale j
  let Y := chartField Φ
  have hu := (s.eigen j).1
  have hf : ContDiffAt ℝ ∞ f 0 :=
    ((hu.comp_contMDiffOn Φ.contMDiffOn).contDiffOn 0 h0).contDiffAt (Φ.open_source.mem_nhds h0)
  have hρ := ((s.factor_smooth j 0 h0).contDiffAt (Φ.open_source.mem_nhds h0)).differentiableAt (by simp)
  have hd (a : Plane) : fderiv ℝ (s.rescaled j) 0 a = c * fderiv ℝ f 0 a := by
    exact DFunLike.congr_fun (((hf.differentiableAt (by simp)).hasFDerivAt.const_mul c).fderiv) a
  intro v w
  let Γ := conformalCorrection (fderiv ℝ (s.ρ j) 0) v w
  have h₂ : fderiv ℝ (fderiv ℝ (s.rescaled j)) 0 v w = c * fderiv ℝ (fderiv ℝ f) 0 v w := by
    have he := DFunLike.congr_fun (iteratedFDeriv_const_smul_apply' (a := c)
      (hf.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp))) ![v,w]
    change fderiv ℝ (fderiv ℝ (fun x ↦ c * f x)) 0 v w = _
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_apply, smul_eq_mul] using he
  have hH := conformal_center_hessian g Φ h0 _ hρ (s.factor_center j) _ hmet _ hu v w
  have hi := hiso (Y v (Φ 0)) (Y w (Φ 0))
  have hm : inner ℝ (Y v (Φ 0)) (Y w (Φ 0)) = 1 / s.lam j * inner ℝ v w := by
    simp only [Y, chartField_at Φ h0]
    have h := hmet 0 h0 v w
    rw [s.factor_center] at h
    exact h
  rw [← chartField_first Φ h0 ((hu _).mdifferentiableAt (by simp)) v,
    ← chartField_first Φ h0 ((hu _).mdifferentiableAt (by simp)) w, hH, hm] at hi
  have he := hen 0 h0
  rw [s.factor_center, div_one] at he
  rw [he, h₂, hd, hd, hd]
  change c * fderiv ℝ f 0 v * (c * fderiv ℝ f 0 w) -
    (c * f 0) * (c * fderiv ℝ (fderiv ℝ f) 0 v w - c * fderiv ℝ f 0 Γ) = _
  dsimp only [f, Φ, Function.comp_apply] at *
  linear_combination c ^ 2 * hi

private theorem first_jet_tendsto {f : ℕ → Plane → ℝ} {A : Plane [×1]→L[ℝ] ℝ}
    (h : Tendsto (fun j ↦ iteratedFDeriv ℝ 1 (f j) 0) atTop (𝓝 A)) :
    Tendsto (fun j ↦ fderiv ℝ (f j) 0) atTop (𝓝 (continuousMultilinearCurryFin1 ℝ Plane ℝ A)) := by
  have hh := ((continuousMultilinearCurryFin1 ℝ Plane ℝ).continuous.tendsto A).comp h
  have hcur (u : Plane → ℝ) :
      continuousMultilinearCurryFin1 ℝ Plane ℝ (iteratedFDeriv ℝ 1 u 0) = fderiv ℝ u 0 := by
    ext v
    simp [continuousMultilinearCurryFin1_apply]
  simpa only [Function.comp_def, hcur] using hh

/-- The limit in Proposition 6.5 inherits the isotropic energy identity at the origin. -/
theorem isIsotropicEnergyCenter_limit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hu : Tendsto (fun j ↦ s.rescaled (φ j) 0) atTop (𝓝 (U 0)))
    (hjet : ∀ k ≤ 2, Tendsto (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j)) 0)
      atTop (𝓝 (iteratedFDeriv ℝ k U 0))) : IsIsotropicEnergyCenter U 0 := by
  apply isIsotropicEnergyCenter_of_rescaled_limit (s.rescaled ∘ φ) U 0
    (fun j ↦ conformalCorrection (fderiv ℝ (s.ρ (φ j)) 0)) hu
  · have hd := first_jet_tendsto (hjet 1 (by decide))
    have he : continuousMultilinearCurryFin1 ℝ Plane ℝ (iteratedFDeriv ℝ 1 U 0) = fderiv ℝ U 0 := by
      ext v
      simp [continuousMultilinearCurryFin1_apply]
    rwa [he] at hd
  · intro v w
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Plane) ℝ ![v,w]
    have h := (ev.continuous.tendsto _).comp (hjet 2 le_rfl)
    simpa [Function.comp_def, ev, iteratedFDeriv_two_apply] using h
  · intro v w
    have h := ((s.factor_jet_limit 1 1 (by decide)).tendsto_at (show (0 : Plane) ∈ closedBall 0 1 by simp)).comp hφ
    have hd : Tendsto (fun j ↦ fderiv ℝ (s.ρ (φ j)) 0) atTop (𝓝 0) := by
      simpa only [map_zero] using first_jet_tendsto (f := fun j ↦ s.ρ (φ j)) h
    have hc : Continuous (fun L : Plane →L[ℝ] ℝ ↦ conformalCorrection L v w) := by
      unfold conformalCorrection
      fun_prop
    simpa [conformalCorrection, Function.comp_def] using (hc.tendsto 0).comp hd
  · exact hφ.eventually s.eventually_center_identity

/-- Corollary 6.6, for the same subsequence and limit as Proposition 6.5. -/
theorem limit_ne_planeWave {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {U : Plane → ℝ}
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) U atTop K)
    (hjet : ∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k U) atTop K)
    (b γ : ℝ) (hb : b ≠ 0) (ξ : Plane) (hξ : ‖ξ‖ = 1) :
    U ≠ fun y ↦ b * Real.cos (inner ℝ ξ y + γ) := by
  have h0 : (0 : Plane) ∈ ({0} : Set Plane) := mem_singleton _
  have hi := s.isIsotropicEnergyCenter_limit hφ ((hu _ isCompact_singleton).tendsto_at h0)
    (fun k hk ↦ (hjet _ isCompact_singleton k hk).tendsto_at h0)
  rintro rfl
  exact not_isIsotropicEnergyCenter_planeWave b γ hb ξ hξ 0 hi

end SphereWavelengthSequence
end CriticalPoint
