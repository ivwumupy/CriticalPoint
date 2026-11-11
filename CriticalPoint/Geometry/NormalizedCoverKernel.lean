module

public import CriticalPoint.Geometry.FlatCoverKernel
public import CriticalPoint.Geometry.FlatLiftKilling
public import CriticalPoint.Geometry.DevelopedMetricCover

/-! A single parallel kernel line on the developed regular locus of §5.4. -/

public section
open Bundle Filter Set Metric
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- Normalized local Killing fields lift to a single kernel line on the whole
plane. Any nonzero vector on this line annihilates the lifted logarithm. -/
theorem exists_parallel_kernel_of_normalized_killing (g : SmoothMetric M) (v : M → ℝ)
    (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (p : Plane → M) (hp : IsLocalDiffeomorph model model ∞ p)
    (hg : ∀ z a b : Plane,
      let D := mfderiv model model p z
      let ι := (NormedSpace.fromTangentSpace z).symm
      g.inner (p z) (D (ι a)) (D (ι b)) = Real.exp (-2 * v (p z)) * inner ℝ a b)
    (htrace : ∀ z, LinearMap.trace ℝ _ (Q (p z)).toLinearMap = 1)
    (hlocal : letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      ∀ z, ∃ (V : Set M) (X : ∀ x : M, TangentSpace model x),
        IsOpen V ∧ p z ∈ V ∧ ContMDiffOn model 𝓘(ℝ, ℝ) ∞ v V ∧ IsKillingOn X V ∧
          ∀ x ∈ V, Q x (X x) = 0 ∧ ‖X x‖ = Real.exp (-v x) ∧ mvfderiv model v x (X x) = 0) :
    ∃ e : Plane, e ≠ 0 ∧ ∀ z, Q (p z) (mfderiv model model p z
      ((NormedSpace.fromTangentSpace z).symm e)) = 0 ∧ fderiv ℝ (v ∘ p) z e = 0 := by
  let _ : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let P (z : Plane) := ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm).trans
    ((hp z).mfderivToContinuousLinearEquiv (by simp))
  let K (z : Plane) := LinearMap.ker ((Q (p z)).toLinearMap.comp (P z).toLinearMap)
  refine exists_constant_kernel_of_local_directions K ?_ (fderiv ℝ (v ∘ p)) ?_
  · intro z hz
    have hzero := LinearMap.ker_eq_top.mp hz
    have hQ : (Q (p z)).toLinearMap = 0 := by
      ext w
      obtain ⟨a, rfl⟩ := (P z).surjective w
      exact LinearMap.congr_fun hzero a
    simpa [hQ] using htrace z
  · intro z
    obtain ⟨V, X, hV, hz, hv, hX, hn⟩ := hlocal z
    obtain ⟨r, hr, hball⟩ := isOpen_iff.mp (hV.preimage hp.isLocalHomeomorph.continuous) z hz
    obtain ⟨e, he⟩ := exists_const_flatLift_of_normalized_killing g v p hp hg hV hv X hX
      (fun _ hx ↦ (hn _ hx).2.1) (fun _ hx ↦ (hn _ hx).2.2)
      isOpen_ball (convex_ball z r).isPreconnected hball
    have hpush (w : Plane) (hw : w ∈ ball z r) : P w e = X (p w) := by
      rw [← he w hw]
      exact push_flatLift p hp X w
    refine ⟨e, ?_, ?_⟩
    · intro h
      have hX₀ := hpush z (mem_ball_self hr)
      rw [h, map_zero] at hX₀
      exact (Real.exp_ne_zero _) ((hn _ hz).2.1.symm.trans (hX₀.symm ▸ norm_zero))
    · filter_upwards [ball_mem_nhds z hr] with w hw
      have hwV := hball hw
      have h₁ : Q (p w) (P w e) = 0 := hpush w hw ▸ (hn _ hwV).1
      refine ⟨h₁, ?_⟩
      have hD := mfderiv_comp (I := model) (I' := model) (I'' := 𝓘(ℝ, ℝ)) w
        ((hv.contMDiffAt (hV.mem_nhds hwV)).mdifferentiableAt (by simp))
        ((hp w).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hD
      have h := DFunLike.congr_fun hD ((NormedSpace.fromTangentSpace w).symm e)
      change fderiv ℝ (v ∘ p) w e = mfderiv model 𝓘(ℝ, ℝ) v (p w) (P w e) at h
      rw [h, hpush w hw]
      exact (hn _ hwV).2.2

/-- The nonsingular case of Proposition 5.6, with the cover and its
constant parallel line both constructed from the local data. -/
theorem torus_of_flat_charts_and_normalized_killing [CompactSpace M] [ConnectedSpace M]
    [T2Space M] (hM : SurfaceOrientable M) (g : SmoothMetric M) (v : M → ℝ)
    (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hchart : ∀ x : M, ∃ c, IsFlatMetricChart g v c ∧ x ∈ c.source)
    (htrace : ∀ x, LinearMap.trace ℝ _ (Q x).toLinearMap = 1)
    (hlocal : letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      ∀ x, ∃ (V : Set M) (X : ∀ y : M, TangentSpace model y),
        IsOpen V ∧ x ∈ V ∧ IsKillingOn X V ∧
          ∀ y ∈ V, Q y (X y) = 0 ∧ ‖X y‖ = Real.exp (-v y) ∧ mvfderiv model v y (X y) = 0) :
    IsTorusSurface M ∧ HasTorusMetricPresentation g := by
  obtain ⟨p, hs, hcov, hp, hg⟩ := exists_developed_metric_cover g v hchart
  obtain ⟨e, he, hdir⟩ := exists_parallel_kernel_of_normalized_killing g v Q p hp hg
    (fun z ↦ htrace (p z)) (fun z ↦ by
      obtain ⟨V, X, hV, hx, hX, hn⟩ := hlocal (p z)
      exact ⟨V, X, hV, hx, hv.contMDiffOn, hX, hn⟩)
  exact torus_of_oriented_euclidean_cover_direction hM g p hcov hp hs v
    (hv.comp hp.contMDiff).contDiff e he (fun z ↦ (hdir z).2) hg

end CriticalPoint
