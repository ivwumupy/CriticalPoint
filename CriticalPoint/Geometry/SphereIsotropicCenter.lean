module

public import CriticalPoint.Geometry.EigenfunctionCenterTensor
public import CriticalPoint.Geometry.SphereChartTransition
public import CriticalPoint.Analysis.SphereClutching
public import CriticalPoint.Analysis.ComplexFormClutching
import Mathlib.Topology.Sequences
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Tactic

/-! Selection of the isotropic point in Lemma 6.1 of Gu–Yau. -/

@[expose] public section
noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private abbrev SphereEnd (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] :=
  ∀ p : M, TangentSpace model p →L[ℝ] TangentSpace model p

private def pullMetric (f : ℂ → M) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  let D := mfderiv 𝓘(ℝ, ℂ) model f z
  (innerSL ℝ (E := TangentSpace model (f z))).bilinearComp D D

private def pullTensor (A : SphereEnd M) (f : ℂ → M) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  let D := mfderiv 𝓘(ℝ, ℂ) model f z
  (innerSL ℝ (E := TangentSpace model (f z))).bilinearComp ((A (f z)).comp D) D

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem chartVelocity_smooth (f : ℂ → M) (hf : ContMDiff 𝓘(ℝ, ℂ) model ∞ f)
    (v : ℂ) : ContMDiff 𝓘(ℝ, ℂ) model.tangent ∞
      (fun z ↦ (mfderiv 𝓘(ℝ, ℂ) model f z v : TangentBundle model M)) := by
  let V (z : ℂ) : TangentBundle 𝓘(ℝ, ℂ) ℂ := ⟨z, v⟩
  have hV : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ V := by
    intro z
    apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
    exact contDiffAt_const (c := v)
  intro z
  exact ((hf z).contMDiffAt_tangentMap (X := V z) (m := ∞) (by simp)).comp z (hV z)

private theorem pullMetric_continuous (f : ℂ → M) (hf : ContMDiff 𝓘(ℝ, ℂ) model ∞ f)
    (v w : ℂ) : Continuous fun z ↦ pullMetric f z v w :=
  ((chartVelocity_smooth f hf v).inner_bundle (IB := model) (chartVelocity_smooth f hf w)).continuous

private abbrev SmoothSphereEnd (A : SphereEnd M) :=
  ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
    (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
      (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (A y))

private theorem pullTensor_continuous (A : SphereEnd M) (hA : SmoothSphereEnd A)
    (f : ℂ → M) (hf : ContMDiff 𝓘(ℝ, ℂ) model ∞ f)
    (v w : ℂ) : Continuous fun z ↦ pullTensor A f z v w := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have h := ((hA (f z)).comp z (hf z)).clm_bundle_apply (chartVelocity_smooth f hf v z)
  exact (h.inner_bundle (IB := model) (chartVelocity_smooth f hf w z)).continuousAt

omit [IsManifold model ∞ M]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem scalar_of_proportional (A : SphereEnd M) {f : ℂ → M} {z : ℂ} {c : ℝ}
    (hD : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) model f z))
    (h : ∀ v w, pullTensor A f z v w = c * pullMetric f z v w) :
    A (f z) = c • ContinuousLinearMap.id ℝ _ := by
  ext a
  obtain ⟨v, rfl⟩ := hD a
  apply ext_inner_right ℝ
  intro b
  obtain ⟨w, rfl⟩ := hD b
  rw [smul_apply, id_apply, real_inner_smul_left]
  exact h v w

private def diskCoefficient (A : SphereEnd M) (hA : SmoothSphereEnd A)
    (f : ℂ → M) (hf : ContMDiff 𝓘(ℝ, ℂ) model ∞ f) :
    C(Metric.closedBall (0 : ℂ) 1, ℂ) where
  toFun z := complexFormCoefficient (pullMetric f z.val) (pullTensor A f z.val)
  continuous_toFun := by
    apply Continuous.comp (g := fun z : ℂ ↦ complexFormCoefficient (pullMetric f z) (pullTensor A f z))
      (f := Subtype.val) _ continuous_subtype_val
    unfold complexFormCoefficient ComplexForm.trace ComplexForm.anisotropy
    have h := pullMetric_continuous f hf
    have k := pullTensor_continuous A hA f hf
    have mk {a b : ℂ → ℝ} (ha : Continuous a) (hb : Continuous b) :
        Continuous (fun z ↦ Complex.mk (a z) (b z)) :=
      Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
    apply Continuous.sub <;> apply Continuous.mul
    all_goals try apply mk
    all_goals fun_prop (disch := first | apply h | apply k)

private def circleDisk : C(Circle, Metric.closedBall (0 : ℂ) 1) where
  toFun z := ⟨z.val, by simp⟩
  continuous_toFun := continuous_subtype_val.subtype_mk (fun z : Circle ↦ by simp)

private theorem degree_four (z : Circle) : (star (-((z : ℂ)^2)⁻¹))^2 = (z : ℂ)^(4 : ℤ) := by
  have hc : star (z : ℂ) = (z : ℂ)⁻¹ := (Circle.coe_inv_eq_conj z).symm
  simp [star_neg, star_inv₀, hc, pow_two]
  ring

/-- Every smooth self-adjoint tangent endomorphism on a smooth two-sphere is
scalar at some point. The metric can be any smooth Riemannian metric. -/
theorem exists_scalar_endomorphism_of_sphere (hs : IsSphereSurface M)
    (A : ∀ p : M, TangentSpace model p →L[ℝ] TangentSpace model p)
    (hA : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (A y)))
    (hsym : ∀ p, (A p).adjoint = A p) :
    ∃ p : M, ∃ c : ℝ, A p = c • ContinuousLinearMap.id ℝ _ := by
  obtain ⟨e⟩ := hs
  let F : TwoSphere → M := e.symm
  have hF : ContMDiff model model ∞ F := e.symm.contMDiff
  let N := F ∘ sphereNorthChart
  let S := F ∘ sphereSouthChart
  have hN := hF.comp sphereNorthChart_smooth
  have hS := hF.comp sphereSouthChart_smooth
  have hm (f : ℂ → M) (z v w : ℂ) : pullMetric f z v w = pullMetric f z w v := by
    let D := mfderiv 𝓘(ℝ, ℂ) model f z
    change inner ℝ (D v) (D w) = inner ℝ (D w) (D v)
    exact real_inner_comm _ _
  have ht (f : ℂ → M) (z v w : ℂ) : pullTensor A f z v w = pullTensor A f z w v := by
    let D := mfderiv 𝓘(ℝ, ℂ) model f z
    change inner ℝ (A (f z) (D v)) (D w) = inner ℝ (A (f z) (D w)) (D v)
    calc
      _ = inner ℝ ((A (f z)).adjoint (D v)) (D w) := by rw [hsym]
      _ = inner ℝ (D v) (A (f z) (D w)) := adjoint_inner_left _ _ _
      _ = _ := real_inner_comm _ _
  let a := circleDisk
  let b := a.comp ⟨(·⁻¹), continuous_inv⟩
  have heq (z : Circle) : diskCoefficient A hA N hN (a z) =
      (z : ℂ) ^ (4 : ℤ) * diskCoefficient A hA S hS (b z) := by
    let d := -((z : ℂ)^2)⁻¹
    have hd : ‖d‖ = 1 := by simp [d, norm_pow]
    have hmetric : pullMetric N z = complexFormPullback d (pullMetric S (z : ℂ)⁻¹) := by
      ext v w
      exact sphereChart_pairing_overlap F hF (fun _ v w ↦ inner ℝ v w) z.coe_ne_zero v w
    have htensor : pullTensor A N z = complexFormPullback d (pullTensor A S (z : ℂ)⁻¹) := by
      ext v w
      exact sphereChart_pairing_overlap F hF (fun p v w ↦ inner ℝ (A p v) w) z.coe_ne_zero v w
    change complexFormCoefficient (pullMetric N z) (pullTensor A N z) =
      (z : ℂ) ^ (4 : ℤ) * complexFormCoefficient (pullMetric S (z : ℂ)⁻¹) (pullTensor A S (z : ℂ)⁻¹)
    rw [hmetric, htensor, complexFormCoefficient_pullback _ _ (hm _ _) (ht _ _) d hd, degree_four]
  have finish (k : ℂ → TwoSphere) (hk : ContMDiff 𝓘(ℝ, ℂ) model ∞ k)
      (hD : ∀ z, Function.Bijective (mfderiv 𝓘(ℝ, ℂ) model k z))
      (hzero : ∃ z, diskCoefficient A hA (F ∘ k) (hF.comp hk) z = 0) :
      ∃ p : M, ∃ c : ℝ, A p = c • ContinuousLinearMap.id ℝ _ := by
    obtain ⟨z, hz⟩ := hzero
    have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) model (F ∘ k) z.val) := by
      rw [mfderiv_comp _ ((hF _).mdifferentiableAt (by simp)) ((hk _).mdifferentiableAt (by simp))]
      have he : Function.Bijective (mfderiv model model F (k z)) := by
        change Function.Bijective ⇑(mfderiv model model e.symm (k z))
        rw [← e.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
        exact ContinuousLinearEquiv.bijective _
      exact he.comp (hD z)
    have hpos : 0 < pullMetric (F ∘ k) z 1 1 + pullMetric (F ∘ k) z Complex.I Complex.I := by
      let D := mfderiv 𝓘(ℝ, ℂ) model (F ∘ k) z.val
      have hne : D (1 : ℂ) ≠ 0 := fun h ↦ (one_ne_zero (α := ℂ)) (hbij.1 (h.trans D.map_zero.symm))
      change 0 < inner ℝ (D (1 : ℂ)) (D (1 : ℂ)) + inner ℝ (D Complex.I) (D Complex.I)
      exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr hne) real_inner_self_nonneg
    obtain ⟨c, hc⟩ := (complexFormCoefficient_eq_zero_iff _ _ (hm _ _) (ht _ _) hpos).mp hz
    exact ⟨_, c, scalar_of_proportional A hbij.2 hc⟩
  rcases exists_zero_of_disk_clutching _ _ a b 4 (by decide) heq with hn | hsouth
  · exact finish sphereNorthChart sphereNorthChart_smooth sphereNorthChart_mfderiv_bijective hn
  · exact finish sphereSouthChart sphereSouthChart_smooth sphereSouthChart_mfderiv_bijective hsouth

/-- Lemma 6.1. The intrinsic center identity holds at a point of each
eigenfunction on any smooth metric on a surface diffeomorphic to the sphere. -/
theorem exists_isotropic_eigenfunction_center (hs : IsSphereSurface M)
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) :
    ∃ p : M, ∀ v w : TangentSpace model p,
      mvfderiv model u p v * mvfderiv model u p w - u p * inner ℝ (hessian u p v) w =
        (energy lam (u p) (gradient u p) / 2) * inner ℝ v w := by
  obtain ⟨p, c, hp⟩ := exists_scalar_endomorphism_of_sphere hs (eigenfunctionCenterTensor u)
    (eigenfunctionCenterTensor_contMDiff u hu.1) (eigenfunctionCenterTensor_adjoint u hu.1)
  exact ⟨p, eigenfunctionCenterTensor_isotropic_of_scalar u lam hu p hp⟩

/-- Select centers along the bounded-critical sequence and retain divergence
of the eigenvalues after extracting a convergent subsequence of centers. -/
theorem exists_convergent_isotropic_centers [CompactSpace M] (hs : IsSphereSurface M)
    (u : ℕ → M → ℝ) (lam : ℕ → ℝ) (hlim : Filter.Tendsto lam Filter.atTop Filter.atTop)
    (hu : ∀ j, IsEigenfunction (u j) (lam j)) :
    ∃ (φ : ℕ → ℕ) (p : ℕ → M) (p₀ : M), StrictMono φ ∧
      Filter.Tendsto p Filter.atTop (nhds p₀) ∧ Filter.Tendsto (lam ∘ φ) Filter.atTop Filter.atTop ∧
      ∀ j, ∀ v w : TangentSpace model (p j),
        mvfderiv model (u (φ j)) (p j) v * mvfderiv model (u (φ j)) (p j) w -
          u (φ j) (p j) * inner ℝ (hessian (u (φ j)) (p j) v) w =
          (energy (lam (φ j)) (u (φ j) (p j)) (gradient (u (φ j)) (p j)) / 2) *
            inner ℝ v w := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact Plane M
  choose p hp using fun j ↦ exists_isotropic_eigenfunction_center hs (u j) (lam j) (hu j)
  obtain ⟨p₀, φ, hφ, hc⟩ := CompactSpace.tendsto_subseq p
  exact ⟨φ, p ∘ φ, p₀, hφ, hc, hlim.comp hφ.tendsto_atTop, fun j ↦ hp (φ j)⟩

end CriticalPoint
