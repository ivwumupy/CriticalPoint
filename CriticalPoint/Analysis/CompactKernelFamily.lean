module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Compact families of genuine continuous-kernel integrals

For compact sets `K, S ⊆ ℂ` and a real kernel jointly continuous on `S × K`,
`compactKernelIntegral` constructs the continuous map whose value at `x : S`
is the actual integral `∫ y in K, kernel x y * f y ∂volume`. The input is only
required to be integrable for planar volume restricted to `K`; no regularity
or control outside `K` is imposed. `compactKernelFamily` is the full image of
all such inputs satisfying `∫ y in K, ‖f y‖ ∂volume ≤ B`. The principal theorem
proves that this image has compact closure in `C(S, ℝ)`, hence for the uniform
topology on the compact parameter set. Neither compact set must be nonempty,
and the bound may be any real number; a negative bound gives an empty family.

Continuity of each kernel slice on compact `K` first gives integrability of
the weighted integrand. Subtracting the genuine integrals is therefore
legitimate. The estimate by the integral of the norm bounds the difference
by a uniform kernel difference times the true L1 norm of the input.
Heine–Cantor on the compact product supplies one kernel modulus, hence uniform
equicontinuity of every L1-bounded output family and continuity of each output.
A compact-product bound for the kernel supplies a uniform bound on the actual
integrals. Finally, the bounded-continuous-function Arzelà–Ascoli theorem is
transported along the canonical isometry with `C(S, ℝ)`.

Source: Gu–Yau, Critical Points on Generic Surfaces, §4, Proposition 4.1
(p. 12), where a compact Sobolev embedding is invoked. This is the fixed-kernel
smoothing compactness prerequisite for a constructive local Rellich proof,
not the Sobolev compactness theorem itself. Approximation estimates and the
passage from smoothings to Sobolev inputs remain separate prerequisites.
For convolution the actual kernel is `kernel x y = κ (x - y)`, and the output
is the convolution of the zero extension `K.indicator f` with `κ` on `S`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Metric
open scoped Topology

namespace CriticalPoint

private theorem compactKernel_integrable
    {K S : Set ℂ} (hK : IsCompact K) {kernel : ℂ → ℂ → ℝ}
    (hkernel : ContinuousOn (Function.uncurry kernel) (S ×ˢ K))
    {f : ℂ → ℝ} (hf : IntegrableOn f K volume) (x : S) :
    IntegrableOn (fun y ↦ kernel x y * f y) K volume := by
  have hx : ContinuousOn (kernel x) K :=
    hkernel.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ ⟨x.property, hy⟩)
  exact IntegrableOn.continuousOn_mul hx hf hK

private theorem compactKernel_integral_norm_le
    {K S : Set ℂ} (hK : IsCompact K) {kernel : ℂ → ℂ → ℝ}
    {f : ℂ → ℝ} (hf : IntegrableOn f K volume) (x : S) {C : ℝ}
    (hC : ∀ y ∈ K, ‖kernel x y‖ ≤ C) :
    ‖∫ y in K, kernel x y * f y ∂volume‖ ≤ C * ∫ y in K, ‖f y‖ ∂volume := by
  calc
    ‖∫ y in K, kernel x y * f y ∂volume‖ ≤ ∫ y in K, C * ‖f y‖ ∂volume :=
      norm_integral_le_of_norm_le (hf.norm.const_mul C)
        (ae_restrict_of_forall_mem hK.measurableSet fun y hy ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _))
    _ = C * ∫ y in K, ‖f y‖ ∂volume := integral_const_mul C _

private theorem compactKernel_integral_dist_le
    {K S : Set ℂ} (hK : IsCompact K) {kernel : ℂ → ℂ → ℝ}
    (hkernel : ContinuousOn (Function.uncurry kernel) (S ×ˢ K))
    {f : ℂ → ℝ} (hf : IntegrableOn f K volume) (x z : S) {C : ℝ}
    (hC : ∀ y ∈ K, ‖kernel x y - kernel z y‖ ≤ C) :
    dist (∫ y in K, kernel x y * f y ∂volume)
      (∫ y in K, kernel z y * f y ∂volume) ≤ C * ∫ y in K, ‖f y‖ ∂volume := by
  rw [dist_eq_norm, ← integral_sub (compactKernel_integrable hK hkernel hf x)
    (compactKernel_integrable hK hkernel hf z)]
  simp_rw [← sub_mul]
  exact compactKernel_integral_norm_le hK (kernel := fun u y ↦ kernel u y - kernel z y)
    hf x hC

private theorem compactKernel_uniformEquicontinuous
    {ι : Type*} {K S : Set ℂ} (hK : IsCompact K) (hS : IsCompact S)
    {kernel : ℂ → ℂ → ℝ}
    (hkernel : ContinuousOn (Function.uncurry kernel) (S ×ˢ K))
    (F : ι → ℂ → ℝ) (hF : ∀ i, IntegrableOn (F i) K volume)
    (B : ℝ) (hB : ∀ i, (∫ y in K, ‖F i y‖ ∂volume) ≤ B) :
    UniformEquicontinuous (fun i (x : S) ↦ ∫ y in K, kernel x y * F i y ∂volume) := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  let M : ℝ := max B 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hkernel' := (hS.prod hK).uniformContinuousOn_of_continuous hkernel
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hkernel' (ε / M) (div_pos hε hM)
  refine ⟨δ, hδ, fun x z hxz i ↦ ?_⟩
  have hkernel_bound : ∀ y ∈ K, ‖kernel x y - kernel z y‖ ≤ ε / M := by
    intro y hy
    have hp : dist ((x : ℂ), y) ((z : ℂ), y) < δ := by
      simpa [Prod.dist_eq, Subtype.dist_eq] using hxz
    exact (show dist (kernel x y) (kernel z y) < ε / M from
      hmod (x, y) ⟨x.property, hy⟩ (z, y) ⟨z.property, hy⟩ hp).le
  calc
    dist (∫ y in K, kernel x y * F i y ∂volume)
        (∫ y in K, kernel z y * F i y ∂volume)
      ≤ (ε / M) * ∫ y in K, ‖F i y‖ ∂volume :=
        compactKernel_integral_dist_le hK hkernel (hF i) x z hkernel_bound
    _ ≤ (ε / M) * max B 0 :=
      mul_le_mul_of_nonneg_left ((hB i).trans (le_max_left _ _)) (div_nonneg hε.le hM.le)
    _ < (ε / M) * M := by
      apply mul_lt_mul_of_pos_left _ (div_pos hε hM)
      dsimp [M]
      linarith
    _ = ε := div_mul_cancel₀ ε (ne_of_gt hM)

/-- The genuine kernel integral, with continuity derived from kernel continuity
and source integrability, not supplied as an output hypothesis. -/
noncomputable def compactKernelIntegral
    {K S : Set ℂ} (hK : IsCompact K) (hS : IsCompact S)
    {kernel : ℂ → ℂ → ℝ}
    (hkernel : ContinuousOn (Function.uncurry kernel) (S ×ˢ K))
    (f : ℂ → ℝ) (hf : IntegrableOn f K volume) : C(S, ℝ) where
  toFun x := ∫ y in K, kernel x y * f y ∂volume
  continuous_toFun := by
    exact (compactKernel_uniformEquicontinuous hK hS hkernel (fun _ : Unit ↦ f)
      (fun _ ↦ hf) (∫ y in K, ‖f y‖ ∂volume) (fun _ ↦ le_rfl)).equicontinuous.continuous ()

/-- All genuine kernel integrals with the indicated common L1 bound. -/
def compactKernelFamily
    {K S : Set ℂ} (hK : IsCompact K) (hS : IsCompact S)
    {kernel : ℂ → ℂ → ℝ}
    (hkernel : ContinuousOn (Function.uncurry kernel) (S ×ˢ K))
    (B : ℝ) : Set C(S, ℝ) :=
  Set.range (fun f : {f : ℂ → ℝ // IntegrableOn f K volume ∧
      (∫ y in K, ‖f y‖ ∂volume) ≤ B} ↦
    compactKernelIntegral hK hS hkernel f.val f.property.1)

private theorem compactKernel_compact_of_equicontinuous
    {ι : Type*} {S : Set ℂ} (hS : IsCompact S) (F : ι → C(S, ℝ))
    (hF : Equicontinuous (fun i (x : S) ↦ F i x))
    (C : ℝ) (hC : ∀ i x, ‖F i x‖ ≤ C) :
    IsCompact (closure (Set.range F)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let e := ContinuousMap.isometryEquivBoundedOfCompact S ℝ
  have hEq : Equicontinuous
      (fun g : Set.range (e ∘ F) ↦ ((g.val : BoundedContinuousFunction S ℝ) : S → ℝ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := Metric.equicontinuousAt_iff.mp (hF x) ε hε
    refine ⟨δ, hδ, fun z hzx ↦ ?_⟩
    rintro ⟨g, i, rfl⟩
    exact hmod z hzx i
  have hcompact := BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : ℝ) C) (isCompact_closedBall _ _) (Set.range (e ∘ F))
    (by
      rintro g x ⟨i, rfl⟩
      simpa [e, Function.comp_def, mem_closedBall, dist_zero_right] using hC i x) hEq
  apply e.toHomeomorph.isCompact_image.mp
  rw [e.toHomeomorph.image_closure]
  simpa [e, Set.range_comp] using hcompact

/-- The outputs of a continuous kernel on a compact product, applied to all
functions bounded in the actual restricted-volume L1 norm, have compact
closure in `C(S, ℝ)`. Empty compacts and any real bound are permitted. -/
theorem isCompact_closure_integralKernel_family
    {K S : Set ℂ} (hK : IsCompact K) (hS : IsCompact S)
    {kernel : ℂ → ℂ → ℝ}
    (hkernel : ContinuousOn (Function.uncurry kernel) (S ×ˢ K))
    (B : ℝ) : IsCompact (closure (compactKernelFamily hK hS hkernel B)) := by
  let I := {f : ℂ → ℝ // IntegrableOn f K volume ∧
    (∫ y in K, ‖f y‖ ∂volume) ≤ B}
  let F : I → C(S, ℝ) := fun f ↦ compactKernelIntegral hK hS hkernel f.val f.property.1
  change IsCompact (closure (Set.range F))
  obtain ⟨C, hC⟩ := (hS.prod hK).exists_bound_of_continuousOn hkernel
  apply compactKernel_compact_of_equicontinuous hS F
    (compactKernel_uniformEquicontinuous hK hS hkernel (fun f : I ↦ f.val)
      (fun f ↦ f.property.1) B (fun f ↦ f.property.2)).equicontinuous
    (max C 0 * max B 0)
  intro f x
  change ‖∫ y in K, kernel x y * f.val y ∂volume‖ ≤ max C 0 * max B 0
  calc
    ‖∫ y in K, kernel x y * f.val y ∂volume‖
      ≤ max C 0 * ∫ y in K, ‖f.val y‖ ∂volume :=
        compactKernel_integral_norm_le hK f.property.1 x
          (fun y hy ↦ (hC (x, y) ⟨x.property, hy⟩).trans (le_max_left _ _))
    _ ≤ max C 0 * max B 0 :=
      mul_le_mul_of_nonneg_left (f.property.2.trans (le_max_left _ _)) (le_max_right _ _)

end CriticalPoint
