module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Topology.Connected.Basic
import CriticalPoint.Geometry.IsothermalCoordinates
import CriticalPoint.Geometry.IsothermalLaplacian
import CriticalPoint.Analysis.PlanarUniqueContinuation
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Weak unique continuation for the original smooth surface equation

An actual smooth real scalar satisfying `Delta_g u = b*u` on a preconnected
smooth Riemannian surface vanishes everywhere if it vanishes on a nonempty
open set. The potential is merely continuous. The theorem installs exactly
the supplied metric's Riemannian bundle and retains the original manifold,
atlas, gradient, Levi-Civita connection and trace Laplacian.

At each point, the actual isothermal-coordinate existence theorem provides a
smooth open partial homeomorphism to the complex plane and its smooth inverse.
The proved native isothermal Laplacian identity transforms the original PDE
into the literal planar equation for `u` composed with that inverse, with
continuous potential `exp(2*sigma) * (b composed with the inverse chart)`.
The genuine planar weak-continuation theorem applies on any sufficiently small
ball in the actual chart target.

The set of points where the original scalar has zero germ is open and
nonempty. Near each point of its closure, choose such a target ball and a
nearby zero-germ point. The actual inverse chart transports that zero germ to
an open planar zero set; planar continuation makes the scalar zero on the
whole ball. The genuine local inverse then transports this zero neighbourhood
back to the surface. Thus the zero-germ set is also closed, and native
preconnectedness gives the stated pointwise conclusion.

This is the weak unique-continuation input in the Uhlenbeck route to the
critical-point genericity result cited by Gu–Yau, `critical-points.pdf`,
Theorem 1.2. Green duality, jet-surjectivity and transversality remain separate
results. No orientation, compactness, separation axiom, supplied coordinate
formula, analytic potential or continuation principle is assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [PreconnectedSpace M]

omit [ChartedSpace Plane M] [IsManifold model ∞ M] in
private theorem eq_zero_of_local_planar_equations {u : M → ℝ}
    (hlocal : ∀ p : M, ∃ c : OpenPartialHomeomorph M ℂ,
      p ∈ c.source ∧ ContDiffOn ℝ ∞ (u ∘ c.symm) c.target ∧
      ∃ β : ℂ → ℝ, ContinuousOn β c.target ∧
        ∀ z ∈ c.target, Laplacian.laplacian (u ∘ c.symm) z = β z * (u ∘ c.symm) z)
    {V : Set M} (hV : IsOpen V) (hVne : V.Nonempty) (huV : EqOn u 0 V) : u = 0 := by
  let Z : Set M := {p | u =ᶠ[𝓝 p] 0}
  have hZopen : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hZne : (univ ∩ Z).Nonempty := by
    obtain ⟨p, hp⟩ := hVne
    refine ⟨p, mem_univ _, ?_⟩
    filter_upwards [hV.mem_nhds hp] with y hy
    exact huV hy
  have hZclosed : closure Z ∩ univ ⊆ Z := by
    rintro p ⟨hpcl, _⟩
    obtain ⟨c, hp, huc, β, hβ, hPDE⟩ := hlocal p
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hp))
    let N : Set M := c.source ∩ c ⁻¹' Metric.ball (c p) r
    have hNopen : IsOpen N := c.isOpen_inter_preimage Metric.isOpen_ball
    have hpN : p ∈ N := ⟨hp, Metric.mem_ball_self hr⟩
    obtain ⟨q, hqN, hqZ⟩ := mem_closure_iff_nhds.mp hpcl N (hNopen.mem_nhds hpN)
    have hqzero : (u ∘ c.symm) =ᶠ[𝓝 (c q)] 0 := by
      exact (hqZ : u =ᶠ[𝓝 q] 0).comp_tendsto (c.tendsto_symm hqN.1)
    obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hqzero
    let W : Set ℂ := Metric.ball (c q) δ ∩ Metric.ball (c p) r
    have hW : IsOpen W := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hWne : W.Nonempty := ⟨c q, Metric.mem_ball_self hδ, hqN.2⟩
    have huW : EqOn (u ∘ c.symm) 0 W := fun z hz ↦ hδball hz.1
    have hzero := eqOn_zero_of_laplacian_eq_mul_of_zero_on_open
      Metric.isOpen_ball (convex_ball (c p) r).isPreconnected
      (huc.mono hball) (hβ.mono hball) (fun z hz ↦ hPDE z (hball hz))
      hW hWne inter_subset_right huW
    have hcball : ∀ᶠ y in 𝓝 p, c y ∈ Metric.ball (c p) r :=
      (c.continuousAt hp).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    change u =ᶠ[𝓝 p] 0
    filter_upwards [c.open_source.mem_nhds hp, hcball] with y hy hyb
    have he := hzero hyb
    change u (c.symm (c y)) = 0 at he
    rw [c.left_inv hy] at he
    exact he
  have hZall := isPreconnected_univ.subset_of_closure_inter_subset hZopen hZne hZclosed
  funext p
  exact (hZall (mem_univ p)).eq_of_nhds

/-- Weak unique continuation for the literal scalar potential equation of the
original smooth surface metric. A nonempty open zero set forces the original
smooth real scalar to vanish everywhere on a preconnected surface. -/
theorem eq_zero_of_surface_laplacian_eq_mul_of_zero_on_open
    (g : SmoothMetric M) (u b : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hb : Continuous b) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ x, laplacian u x = b x * u x) →
    ∀ V : Set M, IsOpen V → V.Nonempty → EqOn u 0 V → u = 0 := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hpde V hV hVne huV
  apply eq_zero_of_local_planar_equations _ hV hVne huV
  intro p
  obtain ⟨c, σ, hp, hc, hci, hσ, hg⟩ := exists_isothermal_coordinates g p
  refine ⟨c, hp, (hu.comp_contMDiffOn hci).contDiffOn,
    fun z ↦ Real.exp (2 * σ z) * b (c.symm z), ?_, ?_⟩
  · exact (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hσ.continuousOn)).mul
        (hb.comp_continuousOn c.symm.continuousOn)
  · intro z hz
    rw [laplacian_isothermal_pullback g c σ hc hci hσ hg u hu hz, hpde]
    simp only [Function.comp_apply, mul_assoc]

end CriticalPoint
