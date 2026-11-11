module

public import CriticalPoint.Geometry.Surface
import CriticalPoint.Algebra.RankOneProjection
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

/-!
# A smooth local frame adapted to a rank-one projection

A smooth field of symmetric, idempotent, trace-one endomorphisms of the
surface tangent bundle admits a smooth orthonormal frame on a smaller
neighborhood of any point. In this frame the field is `Qz = ⟪n,z⟫n`.
All smoothness is actual tangent/Hom-bundle smoothness, and all inner
products and norms use the given Riemannian bundle instance.

Trace one gives a center vector with nonzero image under `Q`. Extend that
vector smoothly and normalize its image on a neighborhood where it remains
nonzero. Smoothness of normalization follows from the smooth bundle inner
product, positive square root, and inversion. Idempotence makes the unit
field `n` fixed by `Q`. Choose a perpendicular center vector, extend it
smoothly, and apply Gram–Schmidt followed by another local normalization
to construct `e`. Pointwise dimension-two symmetry and trace identify the
projection from its unit fixed vector. No smooth eigenvector choice or
global orientability assumption is used.

This is the local frame construction at the start of Gu–Yau,
`critical-points.pdf`, Proposition 5.5 (§5.3), after Theorem 5.4 has supplied
the smooth projection. It does not assert existence of the analytic limit.
-/

@[expose] public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private lemma exists_smooth_extension (x : M) (v : TangentSpace model x) :
    ∃ (U : Set M) (Y : ∀ y : M, TangentSpace model y),
      IsOpen U ∧ x ∈ U ∧
      ContMDiffOn model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) U ∧ Y x = v := by
  obtain ⟨s, hs, hY⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) model Plane v
  obtain ⟨U, hUs, hU, hx⟩ := mem_nhds_iff.mp hs
  exact ⟨U, FiberBundle.extend Plane v, hU, hx, hY.mono hUs, FiberBundle.extend_apply_self Plane v⟩

variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private lemma norm_contMDiffOn {U : Set M} (Y : ∀ x : M, TangentSpace model x)
    (hY : ContMDiffOn model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M)) U)
    (hne : ∀ x ∈ U, Y x ≠ 0) :
    ContMDiffOn model 𝓘(ℝ, ℝ) ∞ (fun x ↦ ‖Y x‖) U := by
  intro x hx
  have hs := (hY x hx).inner_bundle (hY x hx)
  have hpos : 0 < inner ℝ (Y x) (Y x) := real_inner_self_pos.mpr (hne x hx)
  have h := (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp_contMDiffWithinAt x hs
  simpa only [Function.comp_def, ← norm_eq_sqrt_real_inner] using h

private lemma normalize_contMDiffOn {U : Set M} (Y : ∀ x : M, TangentSpace model x)
    (hY : ContMDiffOn model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M)) U)
    (hne : ∀ x ∈ U, Y x ≠ 0) :
    ContMDiffOn model model.tangent ∞
      (fun x ↦ ((‖Y x‖⁻¹ • Y x : TangentSpace model x) : TangentBundle model M)) U := by
  have hn := norm_contMDiffOn Y hY hne
  exact (hn.inv₀ (fun x hx ↦ norm_ne_zero_iff.mpr (hne x hx))).smul_section hY

private lemma exists_open_nonzero {U : Set M} (hU : IsOpen U)
    (Y : ∀ x : M, TangentSpace model x)
    (hY : ContMDiffOn model model.tangent ∞ (fun x ↦ (Y x : TangentBundle model M)) U)
    {x : M} (hx : x ∈ U) (hYx : Y x ≠ 0) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V, Y y ≠ 0 := by
  have hs := (hY.inner_bundle hY).contMDiffAt (hU.mem_nhds hx)
  have he : ∀ᶠ y in 𝓝 x, Y y ≠ 0 := by
    have hh : inner ℝ (Y x) (Y x) ≠ 0 := (real_inner_self_pos.mpr hYx).ne'
    filter_upwards [hs.continuousAt.eventually_ne hh] with y hy
    intro hzero
    exact hy (by simp only [hzero, inner_zero_left])
  obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) he)
  exact ⟨V, hV, hxV, fun y hy ↦ (hVsub hy).1, fun y hy ↦ (hVsub hy).2⟩

private lemma exists_unit_perpendicular {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.finrank ℝ E = 2) (n : E) (hn : n ≠ 0) :
    ∃ e : E, inner ℝ e e = 1 ∧ inner ℝ n e = 0 := by
  let : Fact (Module.finrank ℝ E = 1 + 1) := ⟨hdim⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (E := E) 1 hn
  refine ⟨(b 0 : E), ?_, Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 0).property⟩
  have he : ‖(b 0 : E)‖ = 1 := b.orthonormal.1 0
  rw [real_inner_self_eq_norm_sq, he]
  norm_num

private lemma inner_normalize_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {z : E} (hz : z ≠ 0) :
    inner ℝ (‖z‖⁻¹ • z) (‖z‖⁻¹ • z) = 1 := by
  have hnorm : ‖‖z‖⁻¹ • z‖ = 1 := by
    simpa using norm_smul_inv_norm (𝕜 := ℝ) hz
  rw [real_inner_self_eq_norm_sq, hnorm]
  norm_num

private lemma exists_local_unit_perpendicular {U : Set M} (hU : IsOpen U)
    (n : ∀ x : M, TangentSpace model x)
    (hn : ContMDiffOn model model.tangent ∞ (fun x ↦ (n x : TangentBundle model M)) U)
    (hnn : ∀ x ∈ U, inner ℝ (n x) (n x) = 1) {x : M} (hx : x ∈ U) :
    ∃ (V : Set M) (e : ∀ y : M, TangentSpace model y),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ContMDiffOn model model.tangent ∞ (fun y ↦ (e y : TangentBundle model M)) V ∧
      (∀ y ∈ V, inner ℝ (e y) (e y) = 1) ∧ ∀ y ∈ V, inner ℝ (n y) (e y) = 0 := by
  have hn0 : n x ≠ 0 := by
    intro hzero
    have h := hnn x hx
    rw [hzero, inner_zero_left] at h
    exact zero_ne_one h
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  obtain ⟨e₀, he₀, hne₀⟩ := exists_unit_perpendicular hdim (n x) hn0
  obtain ⟨U₁, W, hU₁, hx₁, hW, hWx⟩ := exists_smooth_extension x e₀
  let Z : ∀ y : M, TangentSpace model y := fun y ↦ W y - inner ℝ (n y) (W y) • n y
  have hn₁ := hn.mono (inter_subset_left (s := U) (t := U₁))
  have hW₁ := hW.mono (inter_subset_right (s := U) (t := U₁))
  have hZ : ContMDiffOn model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M))
      (U ∩ U₁) :=
    hW₁.sub_section ((hn₁.inner_bundle hW₁).smul_section hn₁)
  have hZx : Z x ≠ 0 := by
    have hEq : Z x = e₀ := by simp only [Z, hWx, hne₀, zero_smul, sub_zero]
    rw [hEq]
    intro hzero
    rw [hzero, inner_zero_left] at he₀
    exact zero_ne_one he₀
  obtain ⟨V, hV, hxV, hVsub, hZne⟩ := exists_open_nonzero (hU.inter hU₁) Z hZ ⟨hx, hx₁⟩ hZx
  let e : ∀ y : M, TangentSpace model y := fun y ↦ ‖Z y‖⁻¹ • Z y
  refine ⟨V, e, hV, hxV, hVsub.trans inter_subset_left,
    normalize_contMDiffOn Z (hZ.mono hVsub) hZne, ?_, ?_⟩
  · intro y hy
    exact inner_normalize_self (hZne y hy)
  · intro y hy
    change inner ℝ (n y) (‖Z y‖⁻¹ • Z y) = 0
    rw [real_inner_smul_right]
    have horth : inner ℝ (n y) (Z y) = 0 := by
      dsimp only [Z]
      rw [inner_sub_right, real_inner_smul_right, hnn y (hVsub hy).1, mul_one, sub_self]
    rw [horth, mul_zero]

private lemma exists_local_frame_fixed {U : Set M} (hU : IsOpen U)
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hQ : ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) U)
    (hidem : ∀ y ∈ U, ∀ z, Q y (Q y z) = Q y z)
    {x : M} (hx : x ∈ U) (hQx : Q x ≠ 0) :
    ∃ (V : Set M) (n e : ∀ y : M, TangentSpace model y),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ContMDiffOn model model.tangent ∞ (fun y ↦ (n y : TangentBundle model M)) V ∧
      ContMDiffOn model model.tangent ∞ (fun y ↦ (e y : TangentBundle model M)) V ∧
      (∀ y ∈ V, inner ℝ (n y) (n y) = 1) ∧
      (∀ y ∈ V, inner ℝ (e y) (e y) = 1) ∧
      (∀ y ∈ V, inner ℝ (n y) (e y) = 0) ∧ ∀ y ∈ V, Q y (n y) = n y := by
  classical
  obtain ⟨z₀, hz₀⟩ : ∃ z, Q x z ≠ 0 := by
    by_contra h
    apply hQx
    ext z
    change Q x z = 0
    by_contra hz
    exact h ⟨z, hz⟩
  obtain ⟨U₁, Y, hU₁, hx₁, hY, hYx⟩ := exists_smooth_extension x z₀
  let Z : ∀ y : M, TangentSpace model y := fun y ↦ Q y (Y y)
  have hZ : ContMDiffOn model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M))
      (U ∩ U₁) :=
    (hQ.mono inter_subset_left).clm_bundle_apply (hY.mono inter_subset_right)
  have hZx : Z x ≠ 0 := by simpa only [Z, hYx] using hz₀
  obtain ⟨U₂, hU₂, hx₂, hU₂sub, hZne⟩ := exists_open_nonzero (hU.inter hU₁) Z hZ ⟨hx, hx₁⟩ hZx
  let n : ∀ y : M, TangentSpace model y := fun y ↦ ‖Z y‖⁻¹ • Z y
  have hn : ContMDiffOn model model.tangent ∞ (fun y ↦ (n y : TangentBundle model M)) U₂ :=
    normalize_contMDiffOn Z (hZ.mono hU₂sub) hZne
  have hnn : ∀ y ∈ U₂, inner ℝ (n y) (n y) = 1 := by
    intro y hy
    exact inner_normalize_self (hZne y hy)
  have hQn : ∀ y ∈ U₂, Q y (n y) = n y := by
    intro y hy
    change Q y (‖Z y‖⁻¹ • Z y) = ‖Z y‖⁻¹ • Z y
    rw [map_smul]
    change ‖Z y‖⁻¹ • Q y (Q y (Y y)) = ‖Z y‖⁻¹ • Q y (Y y)
    rw [hidem y (hU₂sub hy).1]
  obtain ⟨V, e, hV, hxV, hVsub, he, hee, hne⟩ := exists_local_unit_perpendicular hU₂ n hn hnn hx₂
  exact ⟨V, n, e, hV, hxV, hVsub.trans (hU₂sub.trans inter_subset_left),
    hn.mono hVsub, he, fun y hy ↦ hnn y (hVsub hy), hee, hne, fun y hy ↦ hQn y (hVsub hy)⟩

/-- A smooth rank-one orthogonal projection on a surface has a smooth local
orthonormal frame in which it is `z ↦ ⟪n,z⟫n`, around every point of its domain. -/
theorem exists_local_orthonormal_frame_of_rankOneProjection {U : Set M} (hU : IsOpen U)
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hQ : ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) U)
    (hsym : ∀ y ∈ U, ∀ z w, inner ℝ (Q y z) w = inner ℝ z (Q y w))
    (hidem : ∀ y ∈ U, ∀ z, Q y (Q y z) = Q y z)
    (htrace : ∀ y ∈ U, LinearMap.trace ℝ (TangentSpace model y) (Q y).toLinearMap = 1)
    {x : M} (hx : x ∈ U) :
    ∃ (V : Set M) (n e : ∀ y : M, TangentSpace model y),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ContMDiffOn model model.tangent ∞ (fun y ↦ (n y : TangentBundle model M)) V ∧
      ContMDiffOn model model.tangent ∞ (fun y ↦ (e y : TangentBundle model M)) V ∧
      (∀ y ∈ V, inner ℝ (n y) (n y) = 1) ∧
      (∀ y ∈ V, inner ℝ (e y) (e y) = 1) ∧
      (∀ y ∈ V, inner ℝ (n y) (e y) = 0) ∧
      ∀ y ∈ V, ∀ z, Q y z = inner ℝ (n y) z • n y := by
  have hQx : Q x ≠ 0 := by
    intro hzero
    have ht := htrace x hx
    simp [hzero] at ht
  obtain ⟨V, n, e, hV, hxV, hVsub, hn, he, hnn, hee, hne, hQn⟩ :=
    exists_local_frame_fixed hU Q hQ hidem hx hQx
  refine ⟨V, n, e, hV, hxV, hVsub, hn, he, hnn, hee, hne, ?_⟩
  intro y hy z
  have hdim : Module.finrank ℝ (TangentSpace model y) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  exact rankOneProjection_apply_of_unit_fixed hdim (Q y) (hsym y (hVsub hy))
    (htrace y (hVsub hy)) (n y) (hnn y hy) (hQn y hy) z

end CriticalPoint
