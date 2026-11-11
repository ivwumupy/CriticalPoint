module

public import CriticalPoint.Asymptotics.FiniteCriticalFlatLocus
public import CriticalPoint.Geometry.RegularLocusKilling
public import CriticalPoint.Geometry.IntrinsicKillingExtension
public import CriticalPoint.Geometry.FinitePuncturedSurface

/-! Gu–Yau, Theorem 1.1. -/

public section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint

/-- Bounded critical counts force a nonzero global Killing field. -/
theorem global_killing_of_finite_critical_sequence {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (hM : SurfaceOrientable M) (g : SmoothMetric M) (hs : HasFiniteCriticalSequence g) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    HasGlobalKillingField (M := M) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨D, f, P, hD, hf, htr, hchart, hloc, hend⟩ := exists_flat_locus_of_finite_critical_sequence g hs
  let U : TopologicalSpace.Opens M := ⟨Dᶜ, hD.isClosed.isOpen_compl⟩
  let : ConnectedSpace U := connectedSpace_compl_finite_on_surface hD
  obtain ⟨r, hr, hcover⟩ := exists_flat_radius_of_logarithmic_ends g f D hchart hend
  obtain ⟨X, hX, hn⟩ := exists_killing_on_regular_locus hM g f P U hr hcover htr hf hloc
  have hzero (p : M) (hp : p ∈ D) : Tendsto (fun y ↦ ‖X y‖) (𝓝[Dᶜ] p) (𝓝 0) := by
    obtain ⟨e⟩ := (hend p hp).to_isothermalLogEnd
    have hsub : Dᶜ ⊆ ({p} : Set M)ᶜ := compl_subset_compl.mpr (singleton_subset_iff.mpr hp)
    apply (e.tendsto_exp_neg.mono_left (nhdsWithin_mono p hsub)).congr'
    filter_upwards [self_mem_nhdsWithin (s := Dᶜ) (a := p)] with y hy
    exact (hn y hy).2.symm
  obtain ⟨Y, hY, hYX, _⟩ := exists_killing_extension_across_finite g hD X hX hzero
  obtain ⟨x, hx⟩ := (dense_compl_finite_on_surface hD).nonempty
  refine ⟨Y, hY, x, fun hy ↦ ?_⟩
  have hn' := (hn x hx).2
  rw [← hYX x hx, hy, norm_zero] at hn'
  exact (Real.exp_ne_zero _) hn'.symm

end CriticalPoint
