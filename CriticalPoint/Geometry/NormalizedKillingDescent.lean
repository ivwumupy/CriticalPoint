module

public import CriticalPoint.Geometry.KillingFromProjection
import CriticalPoint.Geometry.HessianSmoothness
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! Descent of the normalized Killing field on the regular set in §5.4. -/

public section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint
noncomputable section

private theorem eq_or_neg_of_equal_norm_ker {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 2)
    (Q : E →L[ℝ] E) (ht : LinearMap.trace ℝ E Q.toLinearMap = 1)
    {a b : E} (ha : Q a = 0) (hb : Q b = 0) (hb₀ : b ≠ 0) (hn : ‖a‖ = ‖b‖) :
    a = b ∨ a = -b := by
  let K := LinearMap.ker Q.toLinearMap
  have hK : K ≠ ⊤ := by
    intro h
    have hzero := LinearMap.ker_eq_top.mp h
    simp [hzero] at ht
  have hdK := Submodule.finrank_lt hK
  let b' : K := ⟨b, hb⟩
  have hb' : b' ≠ 0 := fun h ↦ hb₀ (congrArg Subtype.val h)
  have hpos : 0 < Module.finrank ℝ K :=
    Module.finrank_pos_iff.mpr ⟨b', 0, hb'⟩
  have hdim : Module.finrank ℝ K = 1 := by omega
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hb' (⟨a, ha⟩ : K)
  have hca : c • b = a := congrArg Subtype.val hc
  have hcabs : |c| = 1 := by
    rw [← hca, norm_smul, Real.norm_eq_abs] at hn
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hb₀) (hn.trans (one_mul _).symm)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hcabs with h | h
  · simpa [h] using Or.inl (b := a = -b) hca.symm
  · exact Or.inr (by simpa [h] using hca.symm)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance normalizedKillingDescentMetricC1 :
    IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- A continuous section of the normalized kernel line is Killing wherever
the local fields of Proposition 5.4 exist. Their inner product selects a
constant sign in a neighborhood of each point. -/
theorem isKillingOn_of_normalized_kernel {U : Set M} (hU : IsOpen U)
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) (v : M → ℝ)
    (htrace : ∀ y ∈ U, LinearMap.trace ℝ (TangentSpace model y) (Q y).toLinearMap = 1)
    (hlocal : ∀ x ∈ U, ∃ (V : Set M) (Y : ∀ y : M, TangentSpace model y),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsKillingOn Y V ∧
        ∀ y ∈ V, Q y (Y y) = 0 ∧ ‖Y y‖ = Real.exp (-v y))
    (X : ∀ y : M, TangentSpace model y)
    (hX : ContinuousOn (fun y ↦ (X y : TangentBundle model M)) U)
    (hnorm : ∀ y ∈ U, Q y (X y) = 0 ∧ ‖X y‖ = Real.exp (-v y)) :
    IsKillingOn X U := by
  let cov := CovariantDerivative.leviCivitaConnection model M
  suffices H : ∀ x ∈ U, ContMDiffAt model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) x ∧
        ∀ a b, inner ℝ (cov X x a) b + inner ℝ a (cov X x b) = 0 from
    ⟨fun x hx ↦ (H x hx).1.contMDiffWithinAt, fun x hx ↦ (H x hx).2⟩
  intro x hx
  obtain ⟨V, Y, hV, hxV, hVU, hY, heY⟩ := hlocal x hx
  have hnn (y : M) (hy : y ∈ V) : Y y ≠ 0 := by
    intro h
    exact (Real.exp_ne_zero _) ((heY y hy).2.symm.trans (h ▸ norm_zero))
  have hpm (y : M) (hy : y ∈ V) : X y = Y y ∨ X y = -Y y := by
    have hd : Module.finrank ℝ (TangentSpace model y) = 2 := by
      change Module.finrank ℝ Plane = 2
      simp [Plane]
    exact eq_or_neg_of_equal_norm_ker hd (Q y) (htrace y (hVU hy))
      (hnorm y (hVU hy)).1 (heY y hy).1 (hnn y hy) ((hnorm y (hVU hy)).2.trans (heY y hy).2.symm)
  have hCY := hY.1.contMDiffAt (hV.mem_nhds hxV)
  let : IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _) := by
    obtain ⟨g, hg, hinner⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
      (IB := model) (n := ∞) (F := Plane) (E := TangentSpace model (M := M))
    exact ⟨g, hg.continuous, hinner⟩
  have hinner : ContinuousAt (fun y ↦ inner ℝ (X y) (Y y)) x :=
    (hX.continuousAt (hU.mem_nhds hx)).inner_bundle hCY.continuousAt
  have hsign : ∃ c : ℝ, ∀ᶠ y in 𝓝 x, X y = c • Y y := by
    rcases hpm x hxV with h | h
    · have hp : 0 < inner ℝ (X x) (Y x) := by rw [h]; exact real_inner_self_pos.mpr (hnn x hxV)
      refine ⟨1, ?_⟩
      filter_upwards [hV.mem_nhds hxV, hinner.eventually (Ioi_mem_nhds hp)] with y hy hypos
      rcases hpm y hy with h' | h'
      · simpa using h'
      · have hneg : inner ℝ (X y) (Y y) ≤ 0 := by rw [h', inner_neg_left]; exact neg_nonpos.mpr real_inner_self_nonneg
        exact False.elim (hneg.not_gt hypos)
    · have hm : inner ℝ (X x) (Y x) < 0 := by rw [h, inner_neg_left]; exact neg_neg_of_pos (real_inner_self_pos.mpr (hnn x hxV))
      refine ⟨-1, ?_⟩
      filter_upwards [hV.mem_nhds hxV, hinner.eventually (Iio_mem_nhds hm)] with y hy hyneg
      rcases hpm y hy with h' | h'
      · have hp : 0 ≤ inner ℝ (X y) (Y y) := h' ▸ real_inner_self_nonneg
        exact False.elim (hp.not_gt hyneg)
      · simpa using h'
  obtain ⟨c, hc⟩ := hsign
  have hZ : ContMDiffAt model model.tangent ∞
      (fun y ↦ ((c • Y y : TangentSpace model y) : TangentBundle model M)) x :=
    ContMDiffAt.const_smul_section hCY
  have hX' : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x := by
    apply hZ.congr_of_eventuallyEq
    filter_upwards [hc] with y hy
    rw [hy]
  refine ⟨hX', ?_⟩
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  have heq : cov X x = cov (c • Y) x := hcov.congr_of_eventuallyEq
    (hX'.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)) univ_mem hc
  rw [heq, hcov.smul_const c (hCY.mdifferentiableAt (by simp))]
  intro a b
  simpa [real_inner_smul_left, real_inner_smul_right, ← mul_add] using
    congrArg (c * ·) (hY.2 x hxV a b)

/-- The Killing equation extends from a dense regular set as soon as the
field has a smooth extension. In particular the smooth zero extensions at
the logarithmic ends introduce no extra equation at the punctures. -/
theorem isKillingOn_univ_of_dense {U : Set M} (hU : Dense U)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)))
    (hK : IsKillingOn X U) : IsKillingOn X univ := by
  refine ⟨hX.contMDiffOn, ?_⟩
  intro x _ a b
  let A := FiberBundle.extend Plane a
  let B := FiberBundle.extend Plane b
  have hA := FiberBundle.contMDiffAt_extend (k := ∞) model Plane a
  have hB := FiberBundle.contMDiffAt_extend (k := ∞) model Plane b
  let cov := CovariantDerivative.leviCivitaConnection model M
  have hL := leviCivita_hom_contMDiffAt X (hX x)
  have hc : ContinuousAt (fun y ↦ inner ℝ (cov X y (A y)) (B y) +
      inner ℝ (A y) (cov X y (B y))) x :=
    (((hL.clm_bundle_apply hA).inner_bundle (IB := model) hB).add
      (hA.inner_bundle (IB := model) (hL.clm_bundle_apply hB))).continuousAt
  have : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.mp (hU x)
  have he : ∀ᶠ y in 𝓝[U] x,
      inner ℝ (cov X y (A y)) (B y) + inner ℝ (A y) (cov X y (B y)) = 0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hK.2 y hy (A y) (B y)
  have hh := tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := U)))
    (tendsto_const_nhds.congr' (he.mono fun _ h ↦ h.symm))
  simpa only [A, B, FiberBundle.extend_apply_self] using hh

end
end CriticalPoint
